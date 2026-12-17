#!/usr/bin/env python3
r"""
===============================================================================
  pq_slice_algebra.py — Formal & Symbolic Algebra for BIP-363 (SHRINCS) and
  Monoid Slice Algebra & Tail-Anchored FXMSS
===============================================================================

Symbolic Legend:
  • 𝒩_{r,b}         ⟷  checked non-wrapping channel monoid (ChannelSpec:
                         DENSE_BIP363_SPEC r = 0; quorum_vote_spec ≤ 16 × UInt16;
                         satoshi_reserve_spec ≤ 4 × UInt64)
  • N_L ⊞_(ℓ,i) N_R ⟷  coordinate-tweaked sparse merge (BoxPlus / monoid_merge)
  • (⊥, 0_r) vs (𝟎, 0_r) ⟷ out-of-band empty sentinel (0 hashes) vs zeros(16)
  • πₕ(N), πᵥ(N)    ⟷  cryptographic digest and channel-weight projections
  • 𝒯_𝒜 = 𝒫(𝒮) ⊔ ∂𝒮 ⊔ 𝒰(𝒮) ⟷ ancestor spine, sibling antichain frontier, hidden
  • T₊, ℋ_sl (ℋ_seed), ℋ_τ ⟷ 3-kind terminal witnesses:
                         WotsLeafWitness (LEAF_KIND_WOTS_C),
                         SlAnchorWitness (LEAF_KIND_SL_ANCHOR),
                         TweakLeafWitness (LEAF_KIND_CONTRACT_TWEAK)
  • ℓ, Δ = D - ℓ    ⟷  height up from leaves, depth down from root

Verification commands:
    python3 -W error pq_slice_algebra.py
    PYTHON_NO_SHRINCS_IMPORT=1 python3 -W error pq_slice_algebra.py
    mypy --ignore-missing-imports pq_slice_algebra.py
"""

from __future__ import annotations

import hashlib
import importlib
import math
import os
import unicodedata
from dataclasses import dataclass
from typing import Any, Callable, Optional, Sequence, Union, cast

import sympy as sp
from sympy.core.function import AppliedUndef, FunctionClass, UndefinedFunction
from sympy.printing.pretty.stringpict import prettyForm


# =============================================================================
# Act 0 — Typographic Prelude, Canonical Constants & Foundation Types
# =============================================================================

_DISPLAYED_EXPRS: list[sp.Basic] = []
_SCOPES: list[dict[str, object]] = []
_CHECKS_PASSED = 0


# BIP-363 + Slice ADRS Types & Wire Constants
SL_WOTS_TW_HASH = 0
SL_WOTS_TW_PK = 1
SL_XMSS_TREE = 2
SL_FORS_TREE = 3
SL_FORS_ROOTS = 4
SL_WOTS_TW_PRF = 5
SL_FORS_PRF = 6

SF_WOTS_C_HASH = 16
SF_WOTS_C_PK = 17
SF_FXMSS_TREE = 18
SF_CONTRACT_TWEAK = 19   # Salted Pay-to-Contract / hashlock gate leaf (ℋ_τ)
SF_SL_ANCHOR = 20        # Stateless SLH-DSA tail-anchor leaf & seed tweak (ℋ_sl / ℋ_seed)
SF_WOTS_C_PRF = 21
SF_WOTS_C_GRIND = 22

ANCHOR_SUB_COMMIT = 0    # SF_SL_ANCHOR leaf compression subtag
ANCHOR_SUB_SEED = 1      # SF_SL_ANCHOR coordinate-tweaked seed derivation subtag

LEAF_KIND_WOTS_C = 0x00          # Stateful WOTS+C leaf witness
LEAF_KIND_SL_ANCHOR = 0x01       # Stateless SLH-DSA tail-anchor witness
LEAF_KIND_CONTRACT_TWEAK = 0x02  # Salted Pay-to-Contract / hashlock gate witness

D_FX = 255                       # FXMSS tree height (SHRINCS BIP-363)
FXMSS_INDEX_BITS = 32            # Wire leaf-index bit width cap (SHRINCS #185)

TAG_BOUND_MSG = b"BIP363/BoundMsg"       # BIP-340 tagged pre-hash prefix for ℋ_bnd
TAG_0MPC_COMMIT = b"BIP363/0MPCCommit"   # BIP-340 tagged commitment prefix for ℋ_cmt


def _record_scope(scope: dict[str, object]) -> None:
    _SCOPES.append(dict(scope))


def banner(title: str) -> None:
    print(f"\n{'─' * 78}\n  {title}\n{'─' * 78}")


def show(label: str, expr: sp.Basic) -> None:
    _DISPLAYED_EXPRS.append(expr)
    print(f"  {label}:")
    rendered = sp.pretty(expr, use_unicode=True, num_columns=120)
    for line in rendered.splitlines():
        print(f"    {line}")


def verify_law(label: str, condition: bool) -> None:
    global _CHECKS_PASSED
    if not condition:
        raise AssertionError(f"Symbolic law failed: {label}")
    _CHECKS_PASSED += 1
    print(f"  ✓ {label}")


def ceildiv(a: int, b: int) -> int:
    assert a >= 0 and b > 0
    return (a + b - 1) // b


def _sym_fn(name: str) -> Callable[..., sp.Expr]:
    return cast(Callable[..., sp.Expr], sp.Function(name))


# Uninterpreted cryptographic primitives (free-term / Dolev–Yao algebra)
BOT_H = sp.Symbol("⊥")     # Out-of-band sparse empty sentinel
ZERO_16 = sp.Symbol("𝟎")   # In-band all-zero 16-byte digest zeros(16)

π_h_fn = _sym_fn("πₕ")
π_v_fn = _sym_fn("πᵥ")

PRF_fn = _sym_fn("PRF")
PRF_pool_fn = _sym_fn("PRF_pool")
PRF_keygen_fn = _sym_fn("PRF_keygen")
WotsCPrf_fn = _sym_fn("WotsCPrf")

ℋ_leaf = _sym_fn("ℋ₀")         # F(0, i, xᵢ, v₀,ᵢ)
ℋ_node = _sym_fn("ℋ₊")         # Algebraic 6-arg BoxPlus compression H(ℓ, i, h_L, v_L, h_R, v_R)
ℋ_merge = _sym_fn("ℋ_⊞")       # Typed protocol 11-arg sparse monoid merge
ℋ_tweak = _sym_fn("ℋ_τ")       # Salted Pay-to-Contract / hashlock gate leaf (SF_CONTRACT_TWEAK)
ℋ_sl_seed = _sym_fn("ℋ_seed")  # Coordinate-tweaked SLH-DSA seed (SF_SL_ANCHOR, sub ANCHOR_SUB_SEED)
ℋ_sl_anchor = _sym_fn("ℋ_sl")  # Stateless SLH-DSA tail-anchor leaf (SF_SL_ANCHOR, sub ANCHOR_SUB_COMMIT)
ℋ_commit = _sym_fn("ℋ_cmt")    # Simultaneous 0-MPC commit-then-open subtree commitment
ℋ_bound = _sym_fn("ℋ_bnd")     # SHA-256 pre-hash of BoundMsg inside compact AnchorMsg
ℋ_addr = _sym_fn("ℋ_addr")     # P2MR / address hash H(pk_seed, h_{D,0}, V_total)
ℋ_chain = _sym_fn("ℋ_chain")   # Tweaked Winternitz chain step (c, s, state)
ℋ_grind = _sym_fn("ℋ_grind")   # Constant-sum counter grind hash (SF_WOTS_C_GRIND)
ℋ_fxmss = _sym_fn("ℋ_fx")      # BIP-363 FXMSS internal node compression

T_k = _sym_fn("Tₖ")             # FORS k-root compressor
T_sl = _sym_fn("T₀")            # WOTS-TW leaf compressor (stateless)
T_sf = _sym_fn("T₊")            # WOTS+C leaf compressor (stateful)

ℋ_msg_sl = _sym_fn("ℋ_msg₀")   # Stateless cross-root-bound message digest
ℋ_msg_sf = _sym_fn("ℋ_msg₊")   # Stateful cross-root-bound message digest

BoundMsg_fn = _sym_fn("BoundMsg")
AnchorMsg_fn = _sym_fn("AnchorMsg")
WotsSign_fn = _sym_fn("WotsSign")
WotsTips_fn = _sym_fn("WotsTips")
WotsRecoverMismatch_fn = _sym_fn("WotsRecoverMismatch")
SlhRootOf_fn = _sym_fn("SlhRootOf")
SlhSign_fn = _sym_fn("SlhSign")


def _is_concrete_int(val: object) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


@dataclass(frozen=True)
class ChannelSpec:
    """
    Monoid channel parameterization fitting inside T₊'s 33-byte Block-9 slack.
      • arity == 0, width_bytes == 0: dense unweighted BIP-363 (r = 0)
      • arity >= 1, width_bytes in (2, 8), arity * width_bytes <= 32:
        up to 16 × UInt16 voting channels or 4 × UInt64 satoshi PoR channels.
      • digest_bytes in (16, 32): 16 B (128-bit eTCR / committed honest-builder trees)
        or 32 B (256-bit collision resistance for untrusted-builder PoR custodies).
    """
    arity: int
    width_bytes: int
    digest_bytes: int = 16

    def __post_init__(self) -> None:
        if not (_is_concrete_int(self.arity) and _is_concrete_int(self.width_bytes) and _is_concrete_int(self.digest_bytes)):
            raise ValueError("arity, width_bytes, and digest_bytes must be non-bool ints")
        if self.digest_bytes not in (16, 32):
            raise ValueError("digest_bytes must be 16 (128-bit eTCR) or 32 (256-bit collision-resistant)")
        if self.arity == 0:
            if self.width_bytes != 0:
                raise ValueError("width_bytes must be 0 when arity == 0")
            return
        if self.arity < 1 or self.width_bytes not in (2, 8):
            raise ValueError("active channels require arity >= 1 and width_bytes in (2, 8)")
        if self.arity * self.width_bytes > 32:
            raise ValueError("channel payload exceeds 32-byte T₊ Block-9 slack bound")

    @property
    def total_bytes(self) -> int:
        return self.arity * self.width_bytes

    @property
    def max_val(self) -> int:
        if self.arity == 0:
            return 0
        return (1 << (8 * self.width_bytes)) - 1

    @property
    def zero_vec(self) -> tuple[int, ...]:
        return (0,) * self.arity


DENSE_BIP363_SPEC = ChannelSpec(arity=0, width_bytes=0, digest_bytes=16)


def quorum_vote_spec(arity: int, *, digest_bytes: int = 16) -> ChannelSpec:
    """UInt16 non-wrapping quorum/gate channel profile (up to 16 channels)."""
    return ChannelSpec(arity=arity, width_bytes=2, digest_bytes=digest_bytes)


def satoshi_reserve_spec(arity: int, *, digest_bytes: int = 32) -> ChannelSpec:
    """UInt64 non-wrapping satoshi Proof-of-Reserves channel profile (up to 4 channels, 32 B digests default)."""
    return ChannelSpec(arity=arity, width_bytes=8, digest_bytes=digest_bytes)


@dataclass(frozen=True)
class CallFrame:
    """Exact byte-level SHA-256 framing descriptor derived from field sizes."""
    name: str
    bytes_0_15: str
    bytes_16_31: str
    adrs_type: Optional[int]
    adrs_sub: Optional[int]
    total_len: int
    variable_len: bool = False

    @property
    def uses_pk_seed_midstate(self) -> bool:
        return (
            self.bytes_0_15 == "pk_seed"
            and self.bytes_16_31 == "zeros16"
            and self.total_len >= 64
        )

    @property
    def uses_tagged_midstate(self) -> bool:
        return self.bytes_0_15.startswith("tag_") and self.total_len >= 64

    @property
    def uncached_blocks(self) -> int:
        return math.ceil((self.total_len + 9) / 64)

    @property
    def online_compressions(self) -> int:
        if self.uses_pk_seed_midstate or self.uses_tagged_midstate:
            return math.ceil((self.total_len - 55) / 64)
        return self.uncached_blocks

    @property
    def domain_key(self) -> tuple[int, str, Optional[int], Optional[int]]:
        return (self.total_len, self.bytes_16_31, self.adrs_type, self.adrs_sub)

    @property
    def length_invariant_key(self) -> tuple[str, Optional[int], Optional[int]]:
        return (self.bytes_16_31, self.adrs_type, self.adrs_sub)


def online_blocks(L: Union[int, sp.Expr]) -> sp.Expr:
    """
    Online SHA-256 compressions for a padded-midstate call of total byte length L ≥ 64
    after caching Block 1 = pk_seed ‖ 0⁴⁸:
        C_online(L) = ⌈(L + 9) / 64⌉ - 1 = ⌈(L - 55) / 64⌉
    """
    return sp.ceiling((sp.sympify(L) - 55) / 64)


# ---------------------------------------------------------------------------
# Symbolic 𝒩_r & BoxPlus (⊞_(ℓ,i)) Algebra + Typed Sparse Monoid TreeNode
# ---------------------------------------------------------------------------

def _is_zero_weight(v: sp.Basic) -> bool:
    return all(x == 0 for x in v) if isinstance(v, sp.Tuple) else (v == 0)


def _check_node_tuple(nd: sp.Tuple) -> sp.Tuple:
    if len(nd) != 2:
        raise ValueError(f"Node must be a 2-tuple (h, v), got length {len(nd)}")
    if nd[0] == BOT_H and not _is_zero_weight(nd[1]):
        raise ValueError("Malformed state (⊥, v ≠ 0) outside 𝒩_r")
    return nd


def Node(h: Union[sp.Basic, str], v: Union[sp.Basic, int]) -> sp.Tuple:
    return _check_node_tuple(sp.Tuple(sp.sympify(h), sp.sympify(v)))


Ø_N = Node(BOT_H, 0)


def Ø_Nr(r: int) -> sp.Tuple:
    """Sparse empty node identity (⊥, (0, …, 0)) in product monoid 𝒩_r."""
    return Node(BOT_H, sp.Tuple(*(sp.Integer(0) for _ in range(r))))


def _v_add(v_L: sp.Basic, v_R: sp.Basic) -> sp.Basic:
    """Additive monoid sum on scalar ℤ_{≥0} or component-wise on ℤ_{≥0}^r."""
    if isinstance(v_L, sp.Tuple) and isinstance(v_R, sp.Tuple):
        if len(v_L) != len(v_R):
            raise ValueError(f"Tuple arity mismatch in ⊞: {len(v_L)} vs. {len(v_R)}")
        return sp.Tuple(*(a + b for a, b in zip(v_L, v_R)))
    if isinstance(v_L, sp.Tuple) or isinstance(v_R, sp.Tuple):
        raise ValueError("Cannot mix scalar and tuple value spaces in ⊞")
    return cast(sp.Basic, v_L + v_R)


def _is_empty_node(nd: sp.Basic) -> bool:
    return isinstance(nd, sp.Tuple) and len(nd) == 2 and nd[0] == BOT_H and _is_zero_weight(nd[1])


def π_h(expr: sp.Basic) -> sp.Basic:
    """Cryptographic digest projection πₕ(N), safe on Tuple, BoxPlus, or Symbol."""
    if isinstance(expr, BoxPlus):
        res = expr.doit()
        return _check_node_tuple(res)[0] if isinstance(res, sp.Tuple) else π_h_fn(res)
    if isinstance(expr, sp.Tuple):
        return _check_node_tuple(expr)[0]
    return π_h_fn(expr)


def π_v(expr: sp.Basic) -> sp.Basic:
    """Additive balance projection πᵥ(N), homomorphic over ⊞_(ℓ,i) for scalars and r-tuples."""
    if isinstance(expr, BoxPlus):
        return _v_add(π_v(expr.left), π_v(expr.right))
    if isinstance(expr, sp.Tuple):
        return _check_node_tuple(expr)[1]
    return π_v_fn(expr)


class BoxPlus(sp.Basic):
    """
    Unevaluated non-commutative coordinate-tweaked merge operator ⊞_(ℓ,i) on 𝒩 / 𝒩_r.
      • Subclasses sp.Basic (no meaningless scalar +, * on 2-tuple DAG terms)
      • Pretty-prints unevaluated via multi-line-safe prettyForm composition
      • .doit() collapses empty pairs (⊥, 0_r) ⊞ (⊥, 0_r) ↦ (⊥, 0_r) and folds active pairs via ℋ₊
    """

    def __new__(
        cls,
        ℓ: Union[sp.Basic, int],
        idx: Union[sp.Basic, int],
        left: sp.Basic,
        right: sp.Basic,
    ) -> BoxPlus:
        return cast(
            BoxPlus,
            super().__new__(cls, sp.sympify(ℓ), sp.sympify(idx), sp.sympify(left), sp.sympify(right)),
        )

    @property
    def ℓ(self) -> sp.Basic:
        return cast(sp.Basic, self.args[0])

    @property
    def idx(self) -> sp.Basic:
        return cast(sp.Basic, self.args[1])

    @property
    def left(self) -> sp.Basic:
        return cast(sp.Basic, self.args[2])

    @property
    def right(self) -> sp.Basic:
        return cast(sp.Basic, self.args[3])

    def doit(self, **hints: Any) -> Union[sp.Tuple, BoxPlus]:
        deep = hints.get("deep", True)
        L_val: sp.Basic = self.left.doit(**hints) if deep else self.left
        R_val: sp.Basic = self.right.doit(**hints) if deep else self.right
        if isinstance(L_val, sp.Tuple):
            _check_node_tuple(L_val)
        if isinstance(R_val, sp.Tuple):
            _check_node_tuple(R_val)
        if isinstance(L_val, sp.Tuple) and isinstance(R_val, sp.Tuple):
            v_sum = _v_add(L_val[1], R_val[1])
            if _is_empty_node(L_val) and _is_empty_node(R_val):
                return L_val
            return Node(ℋ_node(self.ℓ, self.idx, L_val[0], L_val[1], R_val[0], R_val[1]), v_sum)
        return BoxPlus(self.ℓ, self.idx, L_val, R_val)

    def _pretty(self, printer: Any) -> Any:
        pL = printer._print(self.left)
        if isinstance(self.left, BoxPlus):
            pL = prettyForm(*pL.parens())
        pR = printer._print(self.right)
        if isinstance(self.right, BoxPlus):
            pR = prettyForm(*pR.parens())
        pl = printer._print(self.ℓ)
        pi = printer._print(self.idx)
        op = prettyForm(" ⊞_(")
        op = prettyForm(*op.right(pl))
        op = prettyForm(*op.right(","))
        op = prettyForm(*op.right(pi))
        op = prettyForm(*op.right(") "))
        return prettyForm(*pL.right(op, pR))

    def _latex(self, printer: Any) -> str:
        sL = printer._print(self.left)
        if isinstance(self.left, BoxPlus):
            sL = rf"\left({sL}\right)"
        sR = printer._print(self.right)
        if isinstance(self.right, BoxPlus):
            sR = rf"\left({sR}\right)"
        return rf"{sL} \boxplus_{{{printer._print(self.ℓ)}, {printer._print(self.idx)}}} {sR}"


def boxplus_piecewise_spec(
    ℓ: sp.Basic, i: sp.Basic, h_L: sp.Basic, v_L: sp.Basic, h_R: sp.Basic, v_R: sp.Basic
) -> sp.Tuple:
    both_empty = sp.And(sp.Eq(h_L, BOT_H), sp.Eq(v_L, 0), sp.Eq(h_R, BOT_H), sp.Eq(v_R, 0))
    return Node(
        sp.Piecewise((BOT_H, both_empty), (ℋ_node(ℓ, i, h_L, v_L, h_R, v_R), True)),
        v_L + v_R,
    )


WeightElem = Union[int, sp.Expr]


@dataclass(frozen=True)
class TreeNode:
    """Typed value-committed sparse Merkle node in 𝒩_{r,b} ⊔ {(⊥, 0_r)}."""
    is_empty: bool
    digest: sp.Expr
    weights: tuple[WeightElem, ...]

    def __post_init__(self) -> None:
        for w in self.weights:
            if isinstance(w, bool):
                raise ValueError("bool cannot be used as a monoid channel weight")
            if _is_concrete_int(w) and cast(int, w) < 0:
                raise ValueError("channel weights must be non-negative")
        if self.is_empty:
            if self.digest != BOT_H:
                raise ValueError("empty node must carry BOT_H sentinel ⊥")
            if any(w != 0 for w in self.weights):
                raise ValueError("Malformed state (⊥, v ≠ 0) outside 𝒩_{r,b}")
        else:
            if self.digest == BOT_H:
                raise ValueError("active node cannot carry BOT_H sentinel ⊥")

    def to_sym(self) -> sp.Tuple:
        return Node(self.digest, sp.Tuple(*(sp.sympify(w) for w in self.weights)))


def empty_node(spec: ChannelSpec) -> TreeNode:
    return TreeNode(is_empty=True, digest=BOT_H, weights=spec.zero_vec)


def active_node(digest: sp.Expr, weights: Sequence[WeightElem]) -> TreeNode:
    return TreeNode(is_empty=False, digest=digest, weights=tuple(weights))


def monoid_merge(
    spec: ChannelSpec,
    ℓ: int,
    index: int,
    left: TreeNode,
    right: TreeNode,
    pk_seed: sp.Expr,
) -> TreeNode:
    """
    Checked sparse monoid merge ℋ_⊞ over 𝒩_{r,b}:
      • (⊥, 0_r) ⊞ (⊥, 0_r) ↦ (⊥, 0_r) in 0 SHA-256 hashes
      • Active merges enforce non-wrapping bounds ≤ spec.max_val and encode
        spec.digest_bytes alongside 2-bit empty_child_mask (0b00/0b01/0b10).
    """
    if len(left.weights) != spec.arity or len(right.weights) != spec.arity:
        raise ValueError("child weight arity mismatch")

    if left.is_empty and right.is_empty:
        return empty_node(spec)

    empty_mask = (0b10 if left.is_empty else 0) | (0b01 if right.is_empty else 0)
    summed: list[WeightElem] = []
    for wl, wr in zip(left.weights, right.weights):
        if _is_concrete_int(wl) and _is_concrete_int(wr):
            tot = cast(int, wl) + cast(int, wr)
            if tot > spec.max_val:
                raise OverflowError(f"channel sum {tot} exceeds max_val={spec.max_val}")
            summed.append(tot)
        else:
            summed.append(sp.sympify(wl) + sp.sympify(wr))

    digest = ℋ_merge(
        pk_seed,
        sp.Integer(ℓ),
        sp.Integer(index),
        sp.Integer(spec.arity),
        sp.Integer(spec.width_bytes),
        sp.Integer(spec.digest_bytes),
        sp.Integer(empty_mask),
        left.digest,
        sp.Tuple(*(sp.sympify(w) for w in left.weights)),
        right.digest,
        sp.Tuple(*(sp.sympify(w) for w in right.weights)),
    )
    return active_node(digest, summed)


# ---------------------------------------------------------------------------
# Terminal Leaf Witnesses & Layer-1 Slice Public Key / Verifier
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class WotsLeafWitness:
    """LEAF_KIND_WOTS_C (SF_WOTS_C_PK): quorum-detached 1-round stateful WOTS+C leaf."""
    height: int
    index: int
    weights: tuple[int, ...]
    R_leaf: sp.Expr
    counter: int
    sig_token: sp.Expr

    @property
    def kind(self) -> int:
        return LEAF_KIND_WOTS_C


@dataclass(frozen=True)
class SlAnchorWitness:
    """LEAF_KIND_SL_ANCHOR (SF_SL_ANCHOR): tail-slot stateless SLH-DSA anchor."""
    height: int
    index: int
    weights: tuple[int, ...]
    sl_root_leaf: sp.Expr
    sl_sig_token: sp.Expr

    @property
    def kind(self) -> int:
        return LEAF_KIND_SL_ANCHOR


@dataclass(frozen=True)
class TweakLeafWitness:
    """LEAF_KIND_CONTRACT_TWEAK (SF_CONTRACT_TWEAK): salted Pay-to-Contract / hashlock gate leaf."""
    height: int
    index: int
    weights: tuple[int, ...]
    salt: sp.Expr
    payload: sp.Expr

    @property
    def kind(self) -> int:
        return LEAF_KIND_CONTRACT_TWEAK


LeafWitness = Union[WotsLeafWitness, SlAnchorWitness, TweakLeafWitness]


@dataclass(frozen=True)
class SlicePublicKey:
    pk_seed: sp.Expr
    sl_root: sp.Expr
    sf_root: sp.Expr
    V_total: tuple[int, ...]
    spec: ChannelSpec

    def __post_init__(self) -> None:
        if len(self.V_total) != self.spec.arity:
            raise ValueError("V_total length must match ChannelSpec.arity")
        for v in self.V_total:
            if not _is_concrete_int(v) or v < 0 or v > self.spec.max_val:
                raise ValueError("V_total component out of range")

    @property
    def wire_bytes(self) -> int:
        return 32 + self.spec.digest_bytes + self.spec.total_bytes


@dataclass(frozen=True)
class SliceVerifyResult:
    ok: bool
    crown_fast_path: bool
    sign_channels_mask: tuple[int, ...]
    V_sign: tuple[int, ...]
    tweak_channels_mask: tuple[int, ...]
    V_tweak: tuple[int, ...]


def wots_recover_tips(sig_token: sp.Expr, expected_digest: sp.Expr, expected_grind: sp.Expr) -> sp.Expr:
    if (
        isinstance(sig_token, AppliedUndef)
        and sig_token.func == WotsSign_fn
        and len(sig_token.args) == 3
        and sig_token.args[1] == expected_digest
        and sig_token.args[2] == expected_grind
    ):
        return WotsTips_fn(sig_token.args[0])
    return WotsRecoverMismatch_fn(sig_token, expected_digest, expected_grind)


def slh_dsa_verify_term(
    sl_sig_token: sp.Expr,
    pk_seed_leaf: sp.Expr,
    sl_root_leaf: sp.Expr,
    ctx_tuple: sp.Expr,
    m_anchor: sp.Expr,
) -> bool:
    return bool(
        isinstance(sl_sig_token, AppliedUndef)
        and sl_sig_token.func == SlhSign_fn
        and len(sl_sig_token.args) == 5
        and sl_sig_token.args[1] == pk_seed_leaf
        and sl_sig_token.args[2] == sl_root_leaf
        and sl_sig_token.args[3] == ctx_tuple
        and sl_sig_token.args[4] == m_anchor
        and sl_root_leaf == SlhRootOf_fn(sl_sig_token.args[0], pk_seed_leaf)
    )


def bound_message_term(pk: SlicePublicKey, ctx: bytes, message: sp.Expr) -> sp.Expr:
    ctx_tup = sp.Tuple(*(sp.Integer(b) for b in ctx))
    return BoundMsg_fn(
        pk.pk_seed,
        pk.sl_root,
        pk.sf_root,
        sp.Tuple(*(sp.Integer(v) for v in pk.V_total)),
        sp.Integer(len(ctx)),
        ctx_tup,
        message,
    )


def anchor_message_term(
    pk: SlicePublicKey, ctx: bytes, height: int, index: int, weights: Sequence[int], message: sp.Expr
) -> sp.Expr:
    """Compact 37 + B_v (≤ 69 B) SLH-DSA signed message: ℋ_bnd(BoundMsg) ‖ height ‖ index ‖ weights."""
    return AnchorMsg_fn(
        ℋ_bound(bound_message_term(pk, ctx, message)),
        sp.Integer(height),
        sp.Integer(index),
        sp.Tuple(*(sp.Integer(w) for w in weights)),
    )


def make_wots_witness(
    pk: SlicePublicKey,
    ctx: bytes,
    message: sp.Expr,
    height: int,
    index: int,
    weights: Sequence[int],
    sk_leaf: sp.Expr,
    R_leaf: sp.Expr,
    counter: int = 7,
) -> WotsLeafWitness:
    """1-round non-interactive signer helper: depends ONLY on (PK, ctx, M, own leaf)."""
    digest = ℋ_msg_sf(
        R_leaf,
        pk.pk_seed,
        pk.sf_root,
        sp.Integer(height),
        sp.Integer(index),
        bound_message_term(pk, ctx, message),
    )
    grind = ℋ_grind(pk.pk_seed, sp.Integer(height), sp.Integer(index), digest, sp.Integer(counter))
    return WotsLeafWitness(
        height=height,
        index=index,
        weights=tuple(weights),
        R_leaf=R_leaf,
        counter=counter,
        sig_token=WotsSign_fn(sk_leaf, digest, grind),
    )


def make_sl_anchor_witness(
    pk: SlicePublicKey,
    ctx: bytes,
    message: sp.Expr,
    height: int,
    index: int,
    weights: Sequence[int],
    sl_sk_leaf: sp.Expr,
) -> SlAnchorWitness:
    """1-round stateless tail-slot signer helper with coordinate-tweaked pk_seed_leaf."""
    pk_seed_leaf = ℋ_sl_seed(pk.pk_seed, sp.Integer(height), sp.Integer(index))
    sl_root_leaf = SlhRootOf_fn(sl_sk_leaf, pk_seed_leaf)
    ctx_tup = sp.Tuple(*(sp.Integer(b) for b in ctx))
    m_anchor = anchor_message_term(pk, ctx, height, index, weights, message)
    return SlAnchorWitness(
        height=height,
        index=index,
        weights=tuple(weights),
        sl_root_leaf=sl_root_leaf,
        sl_sig_token=SlhSign_fn(sl_sk_leaf, pk_seed_leaf, sl_root_leaf, ctx_tup, m_anchor),
    )


def leaf_interval(height: int, index: int) -> tuple[int, int]:
    return (index << height, (index + 1) << height)


def is_canonical_dfs_prefix_free(D_max: int, coords: Sequence[tuple[int, int]]) -> bool:
    """
    True iff D_max ∈ [1, D_FX], all coordinates lie in 𝒯_{D_max} within the
    32-bit FXMSS_INDEX_BITS wire cap, in strict left-to-right DFS order, and
    mutually prefix-free (no duplicates or ancestor-descendant pairs).
    """
    if not _is_concrete_int(D_max) or not (1 <= D_max <= D_FX):
        return False
    prev_end = -1
    for h, idx in coords:
        if not (_is_concrete_int(h) and _is_concrete_int(idx)):
            return False
        if not (0 <= h < D_max and 0 <= idx < (1 << min(D_max - h, FXMSS_INDEX_BITS))):
            return False
        start, end = leaf_interval(h, idx)
        if start < prev_end:
            return False
        prev_end = end
    return True


def verify_slice_signature(
    pk: SlicePublicKey,
    ctx: bytes,
    message: sp.Expr,
    opened_leaves: Sequence[LeafWitness],
    frontier_nodes: dict[tuple[int, int], TreeNode],
    *,
    D_max: int = D_FX,
) -> SliceVerifyResult:
    """
    Pure Layer-1 slice verifier for Monoid Slice Algebra & Tail-Anchored FXMSS:
      • Validates D_max ∈ [1, 255] and 32-bit FXMSS_INDEX_BITS wire-index cap
      • Enforces canonical left-to-right DFS prefix-free leaf ordering
      • Requires |𝒮_wots| + |𝒮_sl| ≥ 1 (non-signing ℋ_τ never satisfies quorum)
      • Enforces canonical EMPTY-elision on ∂𝒮
      • Returns (ok, crown_fast_path, sign_mask, V_sign, tweak_mask, V_tweak).
    """
    fail = SliceVerifyResult(False, False, (), (), (), ())
    if not _is_concrete_int(D_max) or not (1 <= D_max <= D_FX):
        return fail

    arity = pk.spec.arity
    max_val = pk.spec.max_val

    if len(ctx) > 255 or not opened_leaves or len(opened_leaves) > 255:
        return fail
    if any(not isinstance(w, (WotsLeafWitness, SlAnchorWitness, TweakLeafWitness)) for w in opened_leaves):
        return fail

    sign_leaf_count = sum(1 for w in opened_leaves if isinstance(w, (WotsLeafWitness, SlAnchorWitness)))
    if sign_leaf_count < 1:
        return fail

    coords = [(w.height, w.index) for w in opened_leaves]
    if not is_canonical_dfs_prefix_free(D_max, coords):
        return fail

    for w in opened_leaves:
        if len(w.weights) != arity:
            return fail
        if any(not _is_concrete_int(v) or v < 0 or v > max_val for v in w.weights):
            return fail

    spine = {
        (k, idx >> (k - h))
        for h, idx in coords
        for k in range(h, D_max + 1)
    }
    expected_frontier = {
        (k, j ^ 1)
        for (k, j) in spine
        if k < D_max and (k, j ^ 1) not in spine
    }

    if not set(frontier_nodes.keys()).issubset(expected_frontier):
        return fail
    for f_nd in frontier_nodes.values():
        if f_nd.is_empty or len(f_nd.weights) != arity:
            return fail
        if any(not _is_concrete_int(v) or v < 0 or v > max_val for v in f_nd.weights):
            return fail

    recon: dict[tuple[int, int], TreeNode] = {}
    v_sign = [0] * arity
    v_tweak = [0] * arity
    v_frontier = [0] * arity

    bound_msg = bound_message_term(pk, ctx, message)
    ctx_tup = sp.Tuple(*(sp.Integer(b) for b in ctx))

    for w in opened_leaves:
        if isinstance(w, WotsLeafWitness) and w.kind == LEAF_KIND_WOTS_C:
            if not _is_concrete_int(w.counter) or not (0 <= w.counter < 65536):
                return fail
            digest = ℋ_msg_sf(
                w.R_leaf,
                pk.pk_seed,
                pk.sf_root,
                sp.Integer(w.height),
                sp.Integer(w.index),
                bound_msg,
            )
            expected_grind = ℋ_grind(
                pk.pk_seed, sp.Integer(w.height), sp.Integer(w.index), digest, sp.Integer(w.counter)
            )
            tips = wots_recover_tips(w.sig_token, digest, expected_grind)
            leaf_hash = T_sf(
                pk.pk_seed,
                sp.Integer(w.height),
                sp.Integer(w.index),
                tips,
                sp.Tuple(*(sp.Integer(v) for v in w.weights)),
            )
            recon[(w.height, w.index)] = active_node(leaf_hash, w.weights)
            for c in range(arity):
                v_sign[c] += w.weights[c]
                if v_sign[c] > max_val:
                    return fail

        elif isinstance(w, SlAnchorWitness) and w.kind == LEAF_KIND_SL_ANCHOR:
            pk_seed_leaf = ℋ_sl_seed(pk.pk_seed, sp.Integer(w.height), sp.Integer(w.index))
            m_anchor = anchor_message_term(pk, ctx, w.height, w.index, w.weights, message)
            if not slh_dsa_verify_term(w.sl_sig_token, pk_seed_leaf, w.sl_root_leaf, ctx_tup, m_anchor):
                return fail
            leaf_hash = ℋ_sl_anchor(
                pk.pk_seed,
                sp.Integer(w.height),
                sp.Integer(w.index),
                sp.Integer(arity),
                w.sl_root_leaf,
                sp.Tuple(*(sp.Integer(v) for v in w.weights)),
            )
            recon[(w.height, w.index)] = active_node(leaf_hash, w.weights)
            for c in range(arity):
                v_sign[c] += w.weights[c]
                if v_sign[c] > max_val:
                    return fail

        elif isinstance(w, TweakLeafWitness) and w.kind == LEAF_KIND_CONTRACT_TWEAK:
            leaf_hash = ℋ_tweak(
                pk.pk_seed,
                sp.Integer(w.height),
                sp.Integer(w.index),
                sp.Integer(arity),
                w.salt,
                w.payload,
                sp.Tuple(*(sp.Integer(v) for v in w.weights)),
            )
            recon[(w.height, w.index)] = active_node(leaf_hash, w.weights)
            for c in range(arity):
                v_tweak[c] += w.weights[c]
                if v_tweak[c] > max_val:
                    return fail

        else:
            return fail

    for f_coord in expected_frontier:
        nd = frontier_nodes.get(f_coord, empty_node(pk.spec))
        recon[f_coord] = nd
        for c in range(arity):
            v_frontier[c] += cast(int, nd.weights[c])
            if v_frontier[c] > max_val:
                return fail

    for lvl in range(1, D_max + 1):
        nodes_at_lvl = sorted({j for (k, j) in spine if k == lvl})
        for j in nodes_at_lvl:
            if (lvl, j) in recon:
                continue
            try:
                recon[(lvl, j)] = monoid_merge(
                    pk.spec,
                    lvl,
                    j,
                    recon[(lvl - 1, 2 * j)],
                    recon[(lvl - 1, 2 * j + 1)],
                    pk.pk_seed,
                )
            except OverflowError:
                return fail

    root = recon.get((D_max, 0))
    if root is None or root.is_empty or root.digest != pk.sf_root:
        return fail
    if tuple(cast(int, x) for x in root.weights) != pk.V_total:
        return fail
    if any(v_sign[c] + v_tweak[c] + v_frontier[c] != pk.V_total[c] for c in range(arity)):
        return fail

    left_policy = (D_max - 1, 0)
    crown_fast_path = (
        left_policy in expected_frontier
        and tuple(v_frontier) == tuple(cast(int, x) for x in recon[left_policy].weights)
    )
    return SliceVerifyResult(
        ok=True,
        crown_fast_path=crown_fast_path,
        sign_channels_mask=tuple(1 if v >= 1 else 0 for v in v_sign),
        V_sign=tuple(v_sign),
        tweak_channels_mask=tuple(1 if v >= 1 else 0 for v in v_tweak),
        V_tweak=tuple(v_tweak),
    )


Clause = tuple[dict[int, int], tuple[int, ...], int, int, tuple[int, ...]]


def evaluate_policy(
    res: SliceVerifyResult,
    clauses: Sequence[Clause],
    *,
    csv_blocks: int = 0,
) -> bool:
    """Downstream Script/policy evaluator over Layer-1 SliceVerifyResult."""
    if not res.ok:
        return False
    if not _is_concrete_int(csv_blocks) or csv_blocks < 0:
        return False

    arity = len(res.V_sign)
    all_sign_csv: set[int] = set()
    all_tweak: set[int] = set()
    for sign_w_map, tweak_req, thresh, step_csv, csv_chs in clauses:
        if not (_is_concrete_int(thresh) and _is_concrete_int(step_csv)) or thresh < 1 or step_csv < 0:
            return False
        s_set, g_set, c_set = set(sign_w_map), set(tweak_req), set(csv_chs)
        if any(not _is_concrete_int(ch) or not (0 <= ch < arity) for ch in (s_set | g_set | c_set)):
            return False
        if any(not _is_concrete_int(w) or w < 0 for w in sign_w_map.values()):
            return False
        all_sign_csv |= s_set | c_set
        all_tweak |= g_set
    if all_sign_csv & all_tweak:
        return False

    if res.crown_fast_path:
        return True

    for sign_w_map, tweak_req, thresh, step_csv, csv_chs in clauses:
        votes = sum(w for ch, w in sign_w_map.items() if res.sign_channels_mask[ch] == 1)
        gates_ok = all(res.tweak_channels_mask[ch] == 1 for ch in tweak_req)
        absent_csv = sum(1 for ch in set(csv_chs) if res.sign_channels_mask[ch] == 0)
        if votes >= thresh and gates_ok and csv_blocks >= step_csv * absent_csv:
            return True
    return False


# ---------------------------------------------------------------------------
# Glyph Discipline & Uniform-Arity Auditors (Extended for Dataclasses)
# ---------------------------------------------------------------------------

def _extract_names(obj: object, seen_refs: dict[int, object]) -> set[str]:
    names: set[str] = set()
    oid = id(obj)
    if oid in seen_refs:
        return names
    seen_refs[oid] = obj

    if isinstance(obj, FunctionClass):
        names.add(str(obj.__name__))
    elif isinstance(obj, sp.IndexedBase):
        names.update(_extract_names(obj.label, seen_refs))
    elif isinstance(obj, sp.Symbol):
        names.add(obj.name)
    elif isinstance(obj, sp.Basic):
        for sym in obj.atoms(sp.Symbol):
            names.add(sym.name)
        for ib in obj.atoms(sp.IndexedBase):
            names.update(_extract_names(ib.label, seen_refs))
        for app in obj.atoms(AppliedUndef):
            names.add(str(app.func.__name__))
    elif isinstance(obj, TreeNode):
        names.update(_extract_names(obj.digest, seen_refs))
        names.update(_extract_names(obj.weights, seen_refs))
    elif isinstance(obj, SlicePublicKey):
        for field in (obj.pk_seed, obj.sl_root, obj.sf_root):
            names.update(_extract_names(field, seen_refs))
    elif isinstance(obj, WotsLeafWitness):
        for field in (obj.R_leaf, obj.sig_token):
            names.update(_extract_names(field, seen_refs))
    elif isinstance(obj, SlAnchorWitness):
        for field in (obj.sl_root_leaf, obj.sl_sig_token):
            names.update(_extract_names(field, seen_refs))
    elif isinstance(obj, TweakLeafWitness):
        for field in (obj.salt, obj.payload):
            names.update(_extract_names(field, seen_refs))
    elif isinstance(obj, dict):
        for k_item, v_item in obj.items():
            names.update(_extract_names(k_item, seen_refs))
            names.update(_extract_names(v_item, seen_refs))
    elif isinstance(obj, (list, tuple, set, frozenset)):
        for elem in obj:
            names.update(_extract_names(elem, seen_refs))
    return names


def _assert_glyph_discipline(*containers: object) -> int:
    """
    Verify single-column Unicode glyph discipline across every Symbol,
    IndexedBase, and Function name (including symbols inside foundation
    dataclasses): no combining marks, no format chars, no wide glyphs.
    """
    names: set[str] = set()
    seen_refs: dict[int, object] = {}
    for item in containers:
        names.update(_extract_names(item, seen_refs))

    for txt in sorted(names):
        for ch in txt:
            assert unicodedata.combining(ch) == 0, f"Combining mark U+{ord(ch):04X} in {txt!r}"
            cat = unicodedata.category(ch)
            assert cat not in ("Mn", "Me", "Cf"), f"Zero-width/combining category {cat} in {txt!r}"
            eaw = unicodedata.east_asian_width(ch)
            assert eaw not in ("W", "F"), f"Double-width East-Asian glyph ({eaw}) in {txt!r}"
    return len(names)


def _extract_applied_undefs(obj: object, seen_refs: dict[int, object]) -> list[AppliedUndef]:
    found: list[AppliedUndef] = []
    oid = id(obj)
    if oid in seen_refs:
        return found
    seen_refs[oid] = obj

    if isinstance(obj, sp.Basic):
        found.extend(obj.atoms(AppliedUndef))
    elif isinstance(obj, TreeNode):
        found.extend(_extract_applied_undefs(obj.digest, seen_refs))
        found.extend(_extract_applied_undefs(obj.weights, seen_refs))
    elif isinstance(obj, SlicePublicKey):
        for field in (obj.pk_seed, obj.sl_root, obj.sf_root):
            found.extend(_extract_applied_undefs(field, seen_refs))
    elif isinstance(obj, WotsLeafWitness):
        for field in (obj.R_leaf, obj.sig_token):
            found.extend(_extract_applied_undefs(field, seen_refs))
    elif isinstance(obj, SlAnchorWitness):
        for field in (obj.sl_root_leaf, obj.sl_sig_token):
            found.extend(_extract_applied_undefs(field, seen_refs))
    elif isinstance(obj, TweakLeafWitness):
        for field in (obj.salt, obj.payload):
            found.extend(_extract_applied_undefs(field, seen_refs))
    elif isinstance(obj, dict):
        for k_item, v_item in obj.items():
            found.extend(_extract_applied_undefs(k_item, seen_refs))
            found.extend(_extract_applied_undefs(v_item, seen_refs))
    elif isinstance(obj, (list, tuple, set, frozenset)):
        for elem in obj:
            found.extend(_extract_applied_undefs(elem, seen_refs))
    return found


def _assert_uniform_arities(module_globals: dict[str, object], *containers: object) -> int:
    """Verify fixed arity across every uninterpreted symbolic function and non-empty witness coverage."""
    arities_by_fn: dict[str, set[int]] = {}
    seen_refs: dict[int, object] = {}
    for item in containers:
        for app in _extract_applied_undefs(item, seen_refs):
            fn_name = str(app.func.__name__)
            arities_by_fn.setdefault(fn_name, set()).add(len(app.args))

    for fn_name, arities in sorted(arities_by_fn.items()):
        assert len(arities) == 1, f"Inconsistent arities for {fn_name}: {sorted(arities)}"

    declared = {
        str(v.__name__)
        for v in module_globals.values()
        if isinstance(v, UndefinedFunction)
    }
    missing = declared - set(arities_by_fn)
    assert not missing, f"Unused symbolic functions declared at module scope: {sorted(missing)}"

    witness_kinds = {
        WotsLeafWitness(0, 0, (), ZERO_16, 0, ZERO_16).kind,
        SlAnchorWitness(0, 0, (), ZERO_16, ZERO_16).kind,
        TweakLeafWitness(0, 0, (), ZERO_16, ZERO_16).kind,
    }
    assert witness_kinds == {LEAF_KIND_WOTS_C, LEAF_KIND_SL_ANCHOR, LEAF_KIND_CONTRACT_TWEAK}
    return len(arities_by_fn)


# =============================================================================
# Act I — Byte-Derived SHA-256 Framing, 24-Domain Separation & shrincs.py Bridge
# =============================================================================

# Proof sketch (1.1 — Cached-Midstate & Generalized Block-9 Slack Theorem):
#   Padding pk_seed (16 B) to pk_seed ‖ 0⁴⁸ (64 B) fills SHA-256 Block 1 exactly,
#   fixing a reusable midstate across every tweakable call. For total length L ≥ 64,
#   appending ≥ 9 B Merkle–Damgård footer (0x80 ‖ BE64(8L)) yields online blocks
#   C_online(L) = ⌈(L + 9)/64⌉ - 1 = ⌈(L - 55)/64⌉.
#     • In ℋ_grind, slicing ADRS to ADRS[:10] drops fixed 0¹² so L = 116 B (116 + 9 = 125 ≤ 128),
#       keeping each grind trial at 1 online block (full 22-byte ADRS → 137 > 128 → 2 blocks).
#     • In T₊ (598 B), Block 9 leaves 640 - (598 + 9) = 33 B of slack! Appending B_v ≤ 32 B
#       (16 × UInt16 voting channels OR 4 × UInt64 satoshi PoR channels) keeps T₊ at 9 online
#       compressions (+0 extra leaf hashes), while ℋ_⊞ takes 2 blocks (16 B digests) or 2..3 (32 B).
#
# Proof sketch (1.2 — Intra-Key 24-Domain Separation & Degenerate pk_seed = 𝟎):
#   All 16 ADRS calls carry 0¹⁶ at bytes 16..31 and partition cleanly by (L, ADRS[9], sub),
#   including F_sl_fors (102 B) ≠ H_sl_fors (118 B) under shared ADRS[9] = SL_FORS_TREE = 3.
#   HMAC PRF_msg₀ / PRF_msg₊ separate ipad (0x36⁴⁸ vs 0xC9⁴⁸; 130/139 B) & opad (0x5C⁴⁸ vs 0xA3⁴⁸; 96 B).
#   BIP-340 tagged-hash Block-1 prefixes SHA256(tag)‖SHA256(tag) isolate ℋ_bnd (TAG_BOUND_MSG) and
#   ℋ_cmt (TAG_0MPC_COMMIT) across all payload sizes, while H_msg₀ (68 B) and H_msg₊ (73 B) lie
#   strictly below min ADRS (86 B) even under pk_seed = 𝟎 and R₀ = R₊.


def act_1_primitives_framing_and_bridge() -> dict[str, Any]:
    banner("Act I — Byte-Derived SHA-256 Framing, 24 Domains & Live shrincs.py Bridge")
    L_sym = sp.Symbol("L", integer=True, positive=True)
    L_tail = sp.Symbol("L_tail", integer=True, positive=True)
    B_v = sp.Symbol("B_v", integer=True, nonnegative=True)

    block_law = sp.Eq(sp.ceiling((L_sym + 9) / 64) - 1, online_blocks(L_sym), evaluate=False)
    slack_law = sp.Eq(online_blocks(598 + B_v), sp.Integer(9), evaluate=False)
    show("Online SHA-256 compressions C_online(L) [for L ≥ 64]", block_law)
    show("Block-9 slack invariance C_online(598 + B_v) [0 ≤ B_v ≤ 33 B]", slack_law)

    verify_law(
        "L = 64 + L_tail (L_tail > 0) guarantees C_online(L) ≥ 1 and matches ⌈(L+9)/64⌉ - 1",
        online_blocks(55) == 0
        and online_blocks(64) == 1
        and online_blocks(64 + L_tail).is_positive is True
        and all(online_blocks(v) == sp.ceiling((sp.Integer(v) + 9) / 64) - 1 for v in range(55, 220)),
    )

    mid = 16 + 48   # pk_seed ‖ zeros(48) = 64 B
    adrs = 22       # 1 (height/layer) + 8 (index/tree) + 1 (type) + 12 (payload)
    adrs_10 = 10    # truncated prefix ADRS[:10] for ℋ_grind

    frames = [
        CallFrame("F_sl_wots", "pk_seed", "zeros16", SL_WOTS_TW_HASH, None, mid + adrs + 16),
        CallFrame("T_sl", "pk_seed", "zeros16", SL_WOTS_TW_PK, None, mid + adrs + 35 * 16),
        CallFrame("H_sl_xmss", "pk_seed", "zeros16", SL_XMSS_TREE, None, mid + adrs + 32),
        CallFrame("F_sl_fors", "pk_seed", "zeros16", SL_FORS_TREE, None, mid + adrs + 16),
        CallFrame("H_sl_fors", "pk_seed", "zeros16", SL_FORS_TREE, None, mid + adrs + 32),
        CallFrame("T_k", "pk_seed", "zeros16", SL_FORS_ROOTS, None, mid + adrs + 10 * 16),
        CallFrame("PRF_sl_wots", "pk_seed", "zeros16", SL_WOTS_TW_PRF, None, mid + adrs + 16),
        CallFrame("PRF_sl_fors", "pk_seed", "zeros16", SL_FORS_PRF, None, mid + adrs + 16),
        CallFrame("F_sf_wots", "pk_seed", "zeros16", SF_WOTS_C_HASH, None, mid + adrs + 16),
        CallFrame("T_sf_r0", "pk_seed", "zeros16", SF_WOTS_C_PK, None, mid + adrs + 32 * 16),
        CallFrame("H_sf_fxmss", "pk_seed", "zeros16", SF_FXMSS_TREE, None, mid + adrs + 32),
        CallFrame("H_tweak_min", "pk_seed", "zeros16", SF_CONTRACT_TWEAK, ANCHOR_SUB_COMMIT, mid + adrs + 16 + 2, variable_len=True),
        CallFrame("H_sl_anchor_r1", "pk_seed", "zeros16", SF_SL_ANCHOR, ANCHOR_SUB_COMMIT, mid + adrs + 16 + 2),
        CallFrame("H_sl_seed", "pk_seed", "zeros16", SF_SL_ANCHOR, ANCHOR_SUB_SEED, mid + adrs),
        CallFrame("PRF_sf_wots", "pk_seed", "zeros16", SF_WOTS_C_PRF, None, mid + adrs + 16),
        CallFrame("H_grind", "pk_seed", "zeros16", SF_WOTS_C_GRIND, None, mid + adrs_10 + 32 + 8 + 2),
        CallFrame("H_msg_sl_outer", "R", "pk_seed", None, None, 16 + 16 + 32 + 4),
        CallFrame("H_msg_sf_outer", "R", "pk_seed", None, None, 16 + 16 + 32 + 9),
        CallFrame("PRF_msg_sl_ipad", "sk_prf^36", "ipad_00", None, None, 64 + 16 + 2 + 16 + 32, variable_len=True),
        CallFrame("PRF_msg_sf_ipad", "sk_prf^36", "ipad_FF", None, None, 64 + 16 + 9 + 2 + 16 + 32, variable_len=True),
        CallFrame("PRF_msg_sl_opad", "sk_prf^5c", "opad_00", None, None, 64 + 32),
        CallFrame("PRF_msg_sf_opad", "sk_prf^5c", "opad_FF", None, None, 64 + 32),
        CallFrame("H_bound_msg", "tag_bnd_0_15", "tag_bnd_16_31", None, None, 64 + 16 + 16 + 16 + 2 + 32, variable_len=True),
        CallFrame("H_0mpc_commit", "tag_cmt_0_15", "tag_cmt_16_31", None, None, 64 + 16 + 4 + 16 + 2 + 32, variable_len=True),
    ]
    domain_keys = [f.domain_key for f in frames]
    var_keys = [f.length_invariant_key for f in frames if f.variable_len]
    fixed_keys = [f.length_invariant_key for f in frames if not f.variable_len]
    tag_bnd_hi = hashlib.sha256(TAG_BOUND_MSG).digest()[16:32]
    tag_cmt_hi = hashlib.sha256(TAG_0MPC_COMMIT).digest()[16:32]
    reserved_16_31 = {bytes([b]) * 16 for b in (0x00, 0x36, 0xC9, 0x5C, 0xA3)}
    verify_law(
        f"All {len(frames)} byte-derived SHA-256 frames, variable-length keys & BIP-340 tags occupy disjoint domains",
        len(domain_keys) == 24
        and len(domain_keys) == len(set(domain_keys))
        and len(var_keys) == len(set(var_keys))
        and set(var_keys).isdisjoint(set(fixed_keys))
        and tag_bnd_hi != tag_cmt_hi
        and {tag_bnd_hi, tag_cmt_hi}.isdisjoint(reserved_16_31),
    )

    adrs_lens = {f.total_len for f in frames if f.adrs_type is not None}
    by_name = {f.name: f for f in frames}
    verify_law(
        "Unconditional outer separation (pk_seed=𝟎: 68≠73<86) & shared ADRS[9]=3 FORS separation (102≠118)",
        68 < 73 < min(adrs_lens)
        and by_name["F_sl_fors"].total_len == 102
        and by_name["H_sl_fors"].total_len == 118
        and by_name["PRF_msg_sl_ipad"].total_len == 130
        and by_name["PRF_msg_sf_ipad"].total_len == 139,
    )

    verify_law(
        "Derived BIP-363 online blocks: F=1, ℋ_grind=1 (ADRS[:10]), ℋ₊=1, Tₖ=3, T₊=9, T₀=10",
        (
            by_name["F_sf_wots"].online_compressions,
            by_name["H_grind"].online_compressions,
            by_name["H_sf_fxmss"].online_compressions,
            by_name["T_k"].online_compressions,
            by_name["T_sf_r0"].online_compressions,
            by_name["T_sl"].online_compressions,
        ) == (1, 1, 1, 3, 9, 10)
        and CallFrame("H_grind_full22", "pk_seed", "zeros16", SF_WOTS_C_GRIND, None, mid + adrs + 32 + 8 + 2).online_compressions == 2,
    )
    verify_law(
        "T₊ (598 + B_v) stays at 9 blocks for B_v ∈ [0, 33] (16×UInt16 & 4×UInt64); B_v=34 ↦ 10",
        all(int(online_blocks(598 + bv)) == 9 for bv in range(0, 34))
        and int(online_blocks(598 + 34)) == 10,
    )
    verify_law(
        "ℋ_⊞ takes 2 blocks (16 B digest) or 2..3 (32 B PoR digest); ℋ_seed=1; ℋ_sl=1..2",
        all(int(online_blocks(118 + 2 * bv)) == 2 for bv in range(1, 33))
        and int(online_blocks(118 + 2 * 33)) == 3
        and all(int(online_blocks(150 + 2 * bv)) == 2 for bv in (8, 16))
        and all(int(online_blocks(150 + 2 * bv)) == 3 for bv in (24, 32))
        and by_name["H_sl_seed"].online_compressions == 1
        and all(int(online_blocks(102 + bv)) == 1 for bv in range(1, 18))
        and all(int(online_blocks(102 + bv)) == 2 for bv in range(18, 33)),
    )

    # Live reference bridge against pinned BIP-363 shrincs.py when importable
    if os.environ.get("PYTHON_NO_SHRINCS_IMPORT") != "1":
        try:
            shrincs: Any = importlib.import_module("shrincs")
        except ImportError:
            print("  • shrincs.py not on sys.path; skipped live reference bridge.")
        else:
            verify_law(
                "Live shrincs.py constants & 22 B ADRS / 10 B ADRS[:10] match byte derivations",
                shrincs.WOTS_C_CONSTANT_SUM == 240
                and shrincs.SHRINCS_SF_SIGNATURE_SIZE_MIN == 548
                and shrincs.SHRINCS_SF_SIGNATURE_SIZE_MAX == 4615
                and shrincs.SHRINCS_SL_SIGNATURE_SIZE == 5777
                and len(shrincs.WotsCPk(0, 0).serialize()) == adrs
                and len(shrincs.WotsCGrind(0, 0).serialize()[:10]) == adrs_10,
            )
            seed = bytes(range(48))
            kg_res = shrincs.shrincs_keygen(seed, bytes([shrincs.FXMSS_SHAPE_UNBALANCED, 2]))
            assert not isinstance(kg_res, shrincs.Err)
            sk, pk = kg_res
            msg = b"BIP-363 live bridge test message"
            sig0 = shrincs.shrincs_sign(msg, b"", sk, 0, None)
            sig1 = shrincs.shrincs_sign(msg, b"", sk, 1, None)
            sig2 = shrincs.shrincs_sign(msg, b"", sk, 2, None)
            assert not isinstance(sig0, shrincs.Err)
            assert not isinstance(sig1, shrincs.Err)
            assert not isinstance(sig2, shrincs.Err)
            verify_law(
                "Live shrincs.py UXMSS(2) sign/verify round-trip (548/564/564 B) & tamper rejection",
                len(pk) == 48
                and len(sig0) == 548
                and len(sig1) == 564
                and len(sig2) == 564
                and shrincs.shrincs_verify(msg, sig0, b"", pk)
                and shrincs.shrincs_verify(msg, sig1, b"", pk)
                and shrincs.shrincs_verify(msg, sig2, b"", pk)
                and not shrincs.shrincs_verify(b"tampered" + msg[8:], sig0, b"", pk)
                and not shrincs.shrincs_verify(msg, sig0, b"ctx", pk),
            )
    else:
        print("  • PYTHON_NO_SHRINCS_IMPORT=1; running standalone without shrincs.py.")

    _record_scope(locals())
    return {"block_law": block_law, "slack_law": slack_law, "L_sym": L_sym, "L_tail": L_tail, "B_v": B_v}


# =============================================================================
# Act II — Parameterized Monoid 𝒩_{r,b} & Symbolic ⊞_(ℓ,i) Operator
# =============================================================================

# Proof sketch (2.1 — Inductive Global Sum & Sparse O(|𝒜|·D) Collapse):
#   At ℓ = 0, πᵥ(N₀,ᵢ) = v₀,ᵢ for active i ∈ 𝒜 and πᵥ(⊥, 0_r) = 0_r for i ∉ 𝒜.
#   Since πᵥ(N_L ⊞_(ℓ,i) N_R) = πᵥ(N_L) + πᵥ(N_R) and (⊥, 0_r) ⊞ (⊥, 0_r) = (⊥, 0_r),
#   every empty subtree collapses in 0 hashes, yielding πᵥ(N_{D,0}) = ∑_{i∈𝒜} v₀,ᵢ
#   in ≤ |𝒜|·D merges, while checked UInt16 / UInt64 addition blocks modular wraparound.


def act_2_monoid_and_boxplus_algebra() -> dict[str, Any]:
    banner("Act II — Parameterized Monoid 𝒩_{r,b} & Symbolic ⊞_(ℓ,i) Operator")
    ℓ, i, ℓ_1, i_1, ℓ_2, i_2 = sp.symbols("ℓ i ℓ₁ i₁ ℓ₂ i₂", integer=True, nonnegative=True)
    h_L, h_R, pk_seed = sp.symbols("h_L h_R pk_seed")
    v_L, v_R = sp.symbols("v_L v_R", integer=True, nonnegative=True)
    N_L, N_R = Node(h_L, v_L), Node(h_R, v_R)

    spec = boxplus_piecewise_spec(ℓ, i, h_L, v_L, h_R, v_R)
    show("Piecewise ⊞_(ℓ,i) digest πₕ", spec[0])
    show("Piecewise ⊞_(ℓ,i) balance πᵥ", spec[1])

    h_act_L = ℋ_leaf(0, 0, sp.Symbol("x₀"), 0)
    h_act_R = ℋ_leaf(0, 1, sp.Symbol("x₁"), 0)
    N_act_L, N_act_R = Node(h_act_L, 0), Node(h_act_R, 0)
    out_of_band_axioms: dict[sp.Basic, bool] = {
        sp.Eq(h_act_L, BOT_H): False,
        sp.Eq(BOT_H, h_act_L): False,
        sp.Eq(h_act_R, BOT_H): False,
        sp.Eq(BOT_H, h_act_R): False,
        sp.Eq(ZERO_16, BOT_H): False,
        sp.Eq(BOT_H, ZERO_16): False,
    }
    boundary_ok = True
    for L_case, R_case in [(Ø_N, Ø_N), (N_act_L, Ø_N), (Ø_N, N_act_R), (N_act_L, N_act_R)]:
        pw_val = spec.subs({h_L: L_case[0], v_L: L_case[1], h_R: R_case[0], v_R: R_case[1]}).subs(out_of_band_axioms)
        bp_val = BoxPlus(ℓ, i, L_case, R_case).doit()
        boundary_ok = boundary_ok and (pw_val == bp_val)
    verify_law("Piecewise spec agrees with BoxPlus.doit() across all 4 boundary cases", boundary_ok)

    N_0 = Node(sp.Symbol("h₀"), sp.Symbol("v₀", integer=True, nonnegative=True))
    N_1 = Node(sp.Symbol("h₁"), sp.Symbol("v₁", integer=True, nonnegative=True))
    sparse_tree_expr = BoxPlus(2, 0, BoxPlus(1, 0, N_0, N_1), BoxPlus(1, 1, Ø_N, Ø_N))
    show("Unevaluated depth-2 sparse tree", sparse_tree_expr)
    show("Evaluated (.doit()) with sparse collapse", sparse_tree_expr.doit())

    N_sym_L, N_sym_R = sp.symbols("N_sym_L N_sym_R")
    pi_v_box_sym = π_v(BoxPlus(ℓ, i, N_sym_L, N_sym_R))
    pi_h_sym_L = π_h(N_sym_L)
    verify_law(
        "Abstract projections πₕ(N) & πᵥ(N) satisfy BoxPlus homomorphism on opaque symbols",
        sp.simplify(pi_v_box_sym - (π_v(N_sym_L) + π_v(N_sym_R))) == 0
        and pi_h_sym_L != BOT_H
        and pi_h_sym_L == π_h_fn(N_sym_L),
    )

    verify_law("Sparse identity: (⊥, 0) ⊞_(ℓ,i) (⊥, 0) == (⊥, 0)", BoxPlus(ℓ, i, Ø_N, Ø_N).doit() == Ø_N)
    verify_law(
        "Dense in-band 𝟎 = zeros(16) is NOT short-circuited: (𝟎, 0) ⊞ (𝟎, 0) ≠ (⊥, 0)",
        BoxPlus(ℓ, i, Node(ZERO_16, 0), Node(ZERO_16, 0)).doit() == Node(ℋ_node(ℓ, i, ZERO_16, 0, ZERO_16, 0), 0)
        and BoxPlus(ℓ, i, Node(ZERO_16, 0), Node(ZERO_16, 0)).doit() != Ø_N,
    )
    verify_law(
        "Additive value commutativity: πᵥ(N_L ⊞ N_R) == πᵥ(N_R ⊞ N_L)",
        sp.simplify(π_v(BoxPlus(ℓ, i, N_L, N_R)) - π_v(BoxPlus(ℓ, i, N_R, N_L))) == 0,
    )
    eq_sub = {h_R: h_L, v_R: v_L}
    verify_law(
        "Order non-commutativity (N_L ≠ N_R) vs. symmetry at N_L == N_R",
        π_h(BoxPlus(ℓ, i, N_L, N_R)) != π_h(BoxPlus(ℓ, i, N_R, N_L))
        and π_h(BoxPlus(ℓ, i, N_L, N_R)).subs(eq_sub) == π_h(BoxPlus(ℓ, i, N_R, N_L)).subs(eq_sub),
    )
    verify_law(
        "Coordinate separation ((ℓ₁,i₁)≠(ℓ₂,i₂)) vs. empty invariance at (⊥, 0)",
        π_h(BoxPlus(ℓ_1, i_1, N_L, N_R)) != π_h(BoxPlus(ℓ_2, i_2, N_L, N_R))
        and π_h(BoxPlus(ℓ_1, i_1, Ø_N, Ø_N)) == π_h(BoxPlus(ℓ_2, i_2, Ø_N, Ø_N)) == BOT_H,
    )

    # Foundation ChannelSpec & TreeNode checked monoid guards (UInt16, UInt64, digest_bytes, >32 B, bool)
    spec_votes = quorum_vote_spec(4)
    spec_sats = satoshi_reserve_spec(4)

    overflow_u16 = False
    try:
        monoid_merge(spec_votes, 1, 0, active_node(sp.Symbol("hA"), (1, 0, 0, 0)), active_node(sp.Symbol("hB"), (65535, 0, 0, 0)), pk_seed)
    except OverflowError:
        overflow_u16 = True

    overflow_u64 = False
    try:
        monoid_merge(spec_sats, 1, 0, active_node(sp.Symbol("hA"), (1, 0, 0, 0)), active_node(sp.Symbol("hB"), ((1 << 64) - 1, 0, 0, 0)), pk_seed)
    except OverflowError:
        overflow_u64 = True

    bad_bot = False
    try:
        Node(BOT_H, 1)
    except ValueError:
        bad_bot = True

    bad_bool = False
    try:
        active_node(sp.Symbol("hBool"), (True, 0, 0, 0))  # type: ignore[arg-type]
    except ValueError:
        bad_bool = True

    bad_spec = False
    try:
        satoshi_reserve_spec(5)  # 40 B > 32 B slack
    except ValueError:
        bad_spec = True

    bad_digest_spec = False
    try:
        ChannelSpec(arity=4, width_bytes=8, digest_bytes=24)
    except ValueError:
        bad_digest_spec = True

    verify_law(
        "Checked guards reject UInt16/UInt64 overflow, (⊥, 1), bool weights, >32 B, & invalid digest width",
        overflow_u16 and overflow_u64 and bad_bot and bad_bool and bad_spec and bad_digest_spec,
    )

    btc_cap_sats = 21_000_000 * 100_000_000
    sat_root = monoid_merge(
        spec_sats,
        1,
        0,
        active_node(sp.Symbol("cust_A"), (btc_cap_sats // 2, 500_000, 0, 0)),
        active_node(sp.Symbol("cust_B"), (btc_cap_sats // 2, 500_000, 0, 0)),
        pk_seed,
    )
    sat_root_16 = monoid_merge(
        satoshi_reserve_spec(4, digest_bytes=16),
        1,
        0,
        active_node(sp.Symbol("cust_A"), (btc_cap_sats // 2, 500_000, 0, 0)),
        active_node(sp.Symbol("cust_B"), (btc_cap_sats // 2, 500_000, 0, 0)),
        pk_seed,
    )
    dense_r0 = monoid_merge(
        DENSE_BIP363_SPEC, 1, 0, active_node(h_L, ()), active_node(h_R, ()), pk_seed
    )
    verify_law(
        "PoR mandates 32 B (256-bit) collision-resistant digests (vs 16 B eTCR); r=0 projects to BIP-363",
        spec_sats.digest_bytes == 32
        and DENSE_BIP363_SPEC.digest_bytes == 16
        and spec_votes.digest_bytes == 16
        and sat_root.weights == (btc_cap_sats, 1_000_000, 0, 0)
        and sat_root.digest != sat_root_16.digest
        and dense_r0.weights == ()
        and not dense_r0.is_empty,
    )

    _record_scope(locals())
    return {"sparse_tree_expr": sparse_tree_expr, "sat_root": sat_root, "dense_r0": dense_r0}


# =============================================================================
# Act III — Topology of a Slice: 𝒫(𝒮) ⊔ ∂𝒮 ⊔ 𝒰(𝒮) & Matrix.rref() Leakage
# =============================================================================

# Proof sketch (3.1 — Exact 3-Way Partition & Mixed-Height Euler Law):
#   Every non-empty prefix-free slice 𝒮 ⊆ 𝒜 partitions the reachable DAG 𝒯_𝒜 into
#   three disjoint sets 𝒯_𝒜 = 𝒫(𝒮) ⊔ ∂𝒮 ⊔ 𝒰(𝒮) (ancestor spine, strict antichain
#   frontier, hidden interior) satisfying |∂𝒮| = |𝒫(𝒮)| - 2|𝒮| + 1, with canonical
#   left-to-right DFS ordering [i_a ≪ ℓ_a, (i_a+1) ≪ ℓ_a) preventing t! witness malleability.
#
# Proof sketch (3.2 — Exact Matrix.rref() Linear-Subspace Leakage vs. 1-Unknown Peeling):
#   Naive 1-unknown cancellation misses overlapping linear constraints (e.g. pairwise
#   snapshot sums a₀+b₀, b₀+c₀, a₀+c₀ contain zero 1-variable equations yet yield
#   RREF(A) = I₃). A private weight xⱼ is uniquely determined from exposed frontier
#   sums A·x = y iff eⱼ ∈ rowspace(A), i.e. a pivot row of RREF(A) equals eⱼᵀ.


def sib(j: sp.Basic) -> sp.Expr:
    """Algebraic sibling involution j ⊕ 1 = j + 1 - 2·(j mod 2) on ℤ_{≥0}."""
    return cast(sp.Expr, j + 1 - 2 * sp.Mod(j, 2))


def _collect_exposed_scalars(obj: object) -> list[sp.Expr]:
    """Forward Dolev–Yao traversal: skips inside AppliedUndef uninterpreted hashes."""
    found: list[sp.Expr] = []
    if isinstance(obj, TreeNode):
        for w in obj.weights:
            found.append(sp.sympify(w))
        if not obj.is_empty:
            found.append(obj.digest)
    elif isinstance(obj, SlicePublicKey):
        found.extend([obj.pk_seed, obj.sl_root, obj.sf_root])
        found.extend(sp.sympify(v) for v in obj.V_total)
    elif isinstance(obj, WotsLeafWitness):
        found.extend(sp.sympify(w) for w in obj.weights)
        found.extend([obj.R_leaf, obj.sig_token])
    elif isinstance(obj, SlAnchorWitness):
        found.extend(sp.sympify(w) for w in obj.weights)
        found.extend([obj.sl_root_leaf, obj.sl_sig_token])
    elif isinstance(obj, TweakLeafWitness):
        found.extend(sp.sympify(w) for w in obj.weights)
        found.extend([obj.salt, obj.payload])
    elif isinstance(obj, dict):
        for k, v in obj.items():
            found.extend(_collect_exposed_scalars(k))
            found.extend(_collect_exposed_scalars(v))
    elif isinstance(obj, (list, tuple, set, frozenset, sp.Tuple, sp.FiniteSet)):
        for elem in obj:
            found.extend(_collect_exposed_scalars(elem))
    elif isinstance(obj, AppliedUndef):
        found.append(obj)
    elif isinstance(obj, sp.Basic):
        found.append(cast(sp.Expr, obj))
    return found


def _mask_applied_undef(expr: sp.Basic, app_map: dict[AppliedUndef, sp.Symbol]) -> sp.Expr:
    """Replace opaque AppliedUndef subterms atomically without descending into hash arguments."""
    if isinstance(expr, AppliedUndef):
        sym = app_map.get(expr)
        if sym is None:
            sym = sp.Symbol(f"_u_{len(app_map)}")
            app_map[expr] = sym
        return sym
    if isinstance(expr, sp.Add):
        return sp.Add(*(_mask_applied_undef(a, app_map) for a in expr.args))
    if isinstance(expr, sp.Mul):
        return sp.Mul(*(_mask_applied_undef(a, app_map) for a in expr.args))
    if isinstance(expr, sp.Pow):
        return sp.Pow(_mask_applied_undef(expr.base, app_map), _mask_applied_undef(expr.exp, app_map))
    return cast(sp.Expr, expr)


def dolev_yao_rref_closure(
    exposed_obj: object,
    private_vars: Sequence[sp.Symbol],
) -> tuple[set[sp.Symbol], sp.Matrix, int, int]:
    """
    Exact Gaussian-elimination information-leakage oracle over exposed frontier weights:
      With nuisance unknowns U on the left and private_vars V on the right of [U | V],
      xⱼ identifiable ⟺ a nuisance-free row of RREF([U | V]) equals [0 | eⱼᵀ].
    Returns (leaked_symbols, rref_priv_matrix, matrix_rank, nullspace_dim).
    """
    n_priv = len(private_vars)
    if n_priv == 0:
        return set(), sp.zeros(0, 0), 0, 0

    scalars = _collect_exposed_scalars(exposed_obj)
    var_set = set(private_vars)
    app_map: dict[AppliedUndef, sp.Symbol] = {}

    linear_cands: list[tuple[sp.Poly, set[sp.Symbol]]] = []
    for expr in scalars:
        cand = expr.lhs - expr.rhs if isinstance(expr, sp.Equality) else expr
        masked = _mask_applied_undef(cand, app_map)
        syms = sorted((s for s in masked.free_symbols if isinstance(s, sp.Symbol)), key=lambda s: s.sort_key())
        if not syms:
            continue
        try:
            poly = sp.Poly(sp.expand(masked), *syms, domain="QQ")
        except (sp.PolynomialError, sp.GeneratorsNeeded, TypeError, ValueError):
            continue
        if poly.total_degree() != 1:
            continue
        used_syms = {s for s in syms if poly.coeff_monomial(s) != 0}
        if used_syms:
            linear_cands.append((poly, used_syms))

    active_syms: set[sp.Symbol] = set(var_set)
    included = [False] * len(linear_cands)
    changed = True
    while changed:
        changed = False
        for idx_c, (_, used) in enumerate(linear_cands):
            if not included[idx_c] and (used & active_syms):
                included[idx_c] = True
                active_syms |= used
                changed = True

    connected_polys = [poly for idx_c, (poly, _) in enumerate(linear_cands) if included[idx_c]]
    if not connected_polys:
        return set(), sp.zeros(0, n_priv), 0, n_priv

    nuisance_syms = sorted(active_syms - var_set, key=lambda s: s.sort_key())
    ordered_cols = list(nuisance_syms) + list(private_vars)
    n_nuis = len(nuisance_syms)

    rows: list[list[sp.Rational]] = []
    for poly in connected_polys:
        row = [
            sp.Rational(poly.coeff_monomial(col_sym)) if col_sym in poly.gens else sp.Rational(0)
            for col_sym in ordered_cols
        ]
        if any(c != 0 for c in row):
            rows.append(row)

    if not rows:
        return set(), sp.zeros(0, n_priv), 0, n_priv

    mat = sp.Matrix(rows)
    rref_full, _ = mat.rref()
    priv_rows = [
        [rref_full[r_idx, n_nuis + c_idx] for c_idx in range(n_priv)]
        for r_idx in range(rref_full.rows)
        if all(rref_full[r_idx, u_idx] == 0 for u_idx in range(n_nuis))
        and any(rref_full[r_idx, n_nuis + c_idx] != 0 for c_idx in range(n_priv))
    ]
    if not priv_rows:
        return set(), sp.zeros(0, n_priv), 0, n_priv

    rref_priv, pivots = sp.Matrix(priv_rows).rref()
    rank = len(pivots)
    leaked: set[sp.Symbol] = set()
    for r_idx in range(rref_priv.rows):
        nz = [c_idx for c_idx in range(rref_priv.cols) if rref_priv[r_idx, c_idx] != 0]
        if len(nz) == 1 and rref_priv[r_idx, nz[0]] == 1:
            leaked.add(private_vars[nz[0]])
    return leaked, rref_priv, rank, n_priv - rank


def forward_preimages_exposed(obj: object) -> set[sp.Basic]:
    """Forward-only Dolev–Yao check ensuring secret preimages never leak outside opaque hashes."""
    exposed: set[sp.Basic] = set()
    if isinstance(obj, AppliedUndef):
        exposed.add(obj)
    elif isinstance(obj, sp.Symbol):
        if obj not in (BOT_H, ZERO_16):
            exposed.add(obj)
    elif isinstance(obj, sp.Number):
        pass
    elif isinstance(obj, sp.Basic):
        for arg in obj.args:
            exposed |= forward_preimages_exposed(arg)
    elif isinstance(obj, TreeNode):
        exposed |= forward_preimages_exposed(obj.weights)
        if not obj.is_empty:
            exposed |= forward_preimages_exposed(obj.digest)
    elif isinstance(obj, SlicePublicKey):
        exposed |= forward_preimages_exposed((obj.pk_seed, obj.sl_root, obj.sf_root, obj.V_total))
    elif isinstance(obj, WotsLeafWitness):
        exposed |= forward_preimages_exposed((obj.weights, obj.R_leaf, obj.sig_token))
    elif isinstance(obj, SlAnchorWitness):
        exposed |= forward_preimages_exposed((obj.weights, obj.sl_root_leaf, obj.sl_sig_token))
    elif isinstance(obj, TweakLeafWitness):
        exposed |= forward_preimages_exposed((obj.weights, obj.salt, obj.payload))
    elif isinstance(obj, dict):
        for k, v in obj.items():
            exposed |= forward_preimages_exposed(k) | forward_preimages_exposed(v)
    elif isinstance(obj, (list, tuple, set, frozenset)):
        for elem in obj:
            exposed |= forward_preimages_exposed(elem)
    return exposed


def act_3_slice_topology_and_rref_leakage() -> dict[str, Any]:
    banner("Act III — Slice Topology 𝒫(𝒮) ⊔ ∂𝒮 ⊔ 𝒰(𝒮) & Matrix.rref() Leakage")
    m = sp.Symbol("m", integer=True, nonnegative=True)
    j_sym = sp.Symbol("j", integer=True, nonnegative=True)
    show("Algebraic sibling involution sib(j)", sib(j_sym))
    verify_law("Sibling involution (even): sib(2m) == 2m + 1", sp.simplify(sib(2 * m) - (2 * m + 1)) == 0)
    verify_law("Sibling involution (odd):  sib(2m + 1) == 2m", sp.simplify(sib(2 * m + 1) - 2 * m) == 0)

    # Mixed-height 3-way partition & Euler identity across all 63 non-empty slices
    D_pol = 3
    terminals = {(0, 0), (0, 1), (0, 2), (0, 3), (1, 2), (0, 6), (0, 7)}
    active_terms = [(0, 0), (0, 1), (0, 2), (0, 3), (1, 2), (0, 6)]
    dag_all = {
        (h, j)
        for h in range(D_pol + 1)
        for j in range(1 << (D_pol - h))
        if not any((anc, j >> (anc - h)) in terminals for anc in range(h + 1, D_pol + 1))
    }

    euler_ok = True
    for mask in range(1, 1 << len(active_terms)):
        𝒮 = {active_terms[k] for k in range(len(active_terms)) if (mask >> k) & 1}
        𝒫_sp = {(k, idx >> (k - h)) for (h, idx) in 𝒮 for k in range(h, D_pol + 1)}
        δ𝒮_fr = {(k, j ^ 1) for (k, j) in 𝒫_sp if k < D_pol and (k, j ^ 1) not in 𝒫_sp}
        𝒰_hd = {
            (hs, js)
            for (hs, js) in dag_all
            if any(hs < hf and (js >> (hf - hs)) == sf for (hf, sf) in δ𝒮_fr)
        }
        if not (
            𝒫_sp.isdisjoint(δ𝒮_fr)
            and 𝒫_sp.isdisjoint(𝒰_hd)
            and δ𝒮_fr.isdisjoint(𝒰_hd)
            and (𝒫_sp | δ𝒮_fr | 𝒰_hd) == dag_all
            and len(δ𝒮_fr) == len(𝒫_sp) - 2 * len(𝒮) + 1
        ):
            euler_ok = False
            break

    verify_law(
        "All 63 mixed-height slices partition 𝒯_𝒜 and satisfy |∂𝒮| = |𝒫(𝒮)| - 2|𝒮| + 1",
        euler_ok
        and is_canonical_dfs_prefix_free(D_pol, [(0, 0), (1, 2), (0, 6)])
        and not is_canonical_dfs_prefix_free(D_pol, [(1, 2), (0, 0)])
        and not is_canonical_dfs_prefix_free(D_pol, [(0, 4), (1, 2)]),
    )

    # Restored negative-weight frontier inflation law vs. TreeNode non-negativity guard
    Δ_neg, V_tot = sp.symbols("Δ_neg V_tot")
    neg_check = π_v(BoxPlus(1, 0, Node(sp.Symbol("h_A"), V_tot + Δ_neg), Node(sp.Symbol("h_B"), -Δ_neg)))
    neg_guard_ok = False
    try:
        active_node(sp.Symbol("h_B"), (-1,))
    except ValueError:
        neg_guard_ok = True
    verify_law(
        "Without signed weight guards, -Δ_neg hides frontier inflation; TreeNode rejects v < 0",
        sp.simplify(neg_check - V_tot) == 0 and neg_guard_ok,
    )

    # Multi-asset Proof-of-Reserves bucket vs 3-snapshot Gaussian elimination
    pk_seed, sk = sp.symbols("pk_seed sk")
    a_0, a_1, b_0, b_1, c_0 = sp.symbols("a₀ a₁ b₀ b₁ c₀", integer=True, nonnegative=True)
    spec_2 = satoshi_reserve_spec(2)
    x_2, x_3 = PRF_fn(sk, sp.Integer(2)), PRF_fn(sk, sp.Integer(3))
    bucket = monoid_merge(
        spec_2, 1, 1,
        active_node(ℋ_leaf(0, 2, x_2, sp.Tuple(a_0, a_1)), (a_0, a_1)),
        active_node(ℋ_leaf(0, 3, x_3, sp.Tuple(b_0, b_1)), (b_0, b_1)),
        pk_seed,
    )
    show("Public 2-shard PoR frontier sum πᵥ(bucket₁,₁)", bucket.to_sym()[1])

    leaked_single, rref_single, rank_single, null_single = dolev_yao_rref_closure(
        {"bucket": bucket}, (a_0, a_1, b_0, b_1)
    )
    leaked_tri, rref_tri, rank_tri, null_tri = dolev_yao_rref_closure(
        [a_0 + b_0, b_0 + c_0, a_0 + c_0], (a_0, b_0, c_0)
    )
    show("3-snapshot pairwise audit RREF(A) [peels all 3 balances]", rref_tri)

    verify_law(
        "Single PoR bucket keeps rank=2, nullity=2 (0 leaked); 3 pairwise snapshots peel via RREF=I₃",
        leaked_single == set()
        and rank_single == 2
        and null_single == 2
        and rref_single.rows == 2
        and leaked_tri == {a_0, b_0, c_0}
        and rank_tri == 3
        and null_tri == 0
        and x_2 not in forward_preimages_exposed({"bucket": bucket})
        and x_3 not in forward_preimages_exposed({"bucket": bucket}),
    )

    blind_pad = PRF_fn(sk, sp.Integer(1))
    leaked_blind, rref_blind, rank_blind, null_blind = dolev_yao_rref_closure([a_0 + blind_pad], (a_0,))
    leaked_unblind, rref_unblind, rank_unblind, null_unblind = dolev_yao_rref_closure(
        [a_0 + blind_pad, blind_pad], (a_0,)
    )
    leaked_mul, rref_mul, rank_mul, null_mul = dolev_yao_rref_closure([sp.Symbol("k_mul") * a_0], (a_0,))
    verify_law(
        "Oracle hardens against affine blinding, pad recovery, scalar mult k·a₀, a₀+sk, & 32-bit FXMSS cap",
        leaked_blind == set()
        and rref_blind.shape == (0, 1)
        and rank_blind == 0
        and null_blind == 1
        and leaked_unblind == {a_0}
        and rref_unblind == sp.Matrix([[1]])
        and rank_unblind == 1
        and null_unblind == 0
        and leaked_mul == set()
        and rref_mul.shape == (0, 1)
        and rank_mul == 0
        and null_mul == 1
        and sk in forward_preimages_exposed(a_0 + sk)
        and (not is_canonical_dfs_prefix_free(D_FX, [(0, 1 << 32)]))
        and is_canonical_dfs_prefix_free(D_FX, [(0, (1 << 32) - 1)]),
    )

    _record_scope(locals())
    return {"bucket": bucket, "rref_tri": rref_tri, "rref_single": rref_single}


# =============================================================================
# Act IV — Unary Chains & Antichain Obstructions (WOTS+C vs. WOTS-TW)
# =============================================================================

# Proof sketch (4.1 — Generating-Function Cardinality, Grinding & Zero-Variance Work):
#   P_WOTS+C(z) = ((1 - z¹⁶)/(1 - z))³² has [z²⁴⁰] = N₂₄₀ ≈ 2¹²¹·⁹⁶²⁷ constant-sum vectors
#   (hit probability p ≈ 2⁻⁶·⁰³⁷, ~65.7 grinds expected, (1 - p)⁶⁵⁵³⁶ ≈ 2⁻¹⁴⁵⁰·⁷ miss rate).
#   Verifier chain work ∑(15 - dᵢ) = 240 is strictly constant (zero DoS variance), whereas
#   WOTS-TW checksum work spans [45, 510] across 5 layers (5 × 465 = 2,325 → 467..2,792).


def chain_iter(x: sp.Basic, chain_idx: Union[sp.Basic, int], start: int, steps: int) -> sp.Basic:
    state = x
    for step in range(start, start + steps):
        state = ℋ_chain(chain_idx, sp.Integer(step), state)
    return state


def act_4_unary_chain_antichains() -> dict[str, Any]:
    banner("Act IV — Unary Chains & Antichain Obstructions (WOTS+C vs. WOTS-TW)")
    K_chain = sp.Symbol("K", integer=True, positive=True)
    W_const = sp.Symbol("W", integer=True, nonnegative=True)
    i_idx = sp.Idx("i", (0, K_chain - 1))
    d = sp.IndexedBase("d")
    d_star = sp.IndexedBase("d*")

    sum_diff = sp.Sum(d_star[i_idx] - d[i_idx], (i_idx, 0, K_chain - 1))
    sum_split = sp.Sum(d_star[i_idx], (i_idx, 0, K_chain - 1)) - sp.Sum(d[i_idx], (i_idx, 0, K_chain - 1))
    verify_law("Constant-sum difference: ∑ (d*[i] - d[i]) == ∑ d*[i] - ∑ d[i]", sp.simplify(sum_diff.doit() - sum_split) == 0)
    verify_law(
        "When ∑ d*[i] == ∑ d[i] == W: ∑ (d*[i] - d[i]) == 0",
        sp.simplify(sum_split.subs({sp.Sum(d_star[i_idx], (i_idx, 0, K_chain - 1)): W_const, sp.Sum(d[i_idx], (i_idx, 0, K_chain - 1)): W_const})) == 0,
    )

    ε = sp.Symbol("ε", integer=True, nonnegative=True)
    deltas: list[sp.Expr] = [1 + ε] + [sp.Symbol(f"δ_{j}", integer=True, nonnegative=True) for j in range(1, 32)]
    total_delta = sp.Add(*deltas)
    verify_law(
        "WOTS+C antichain: forward-only d* ≠ d gives ∑ δᵢ > 0 (contradicting ∑ δᵢ = 0)",
        total_delta.is_positive is True and sp.Eq(total_delta, 0) == sp.false,
    )

    i32 = sp.Idx("i", (0, 31))
    work_sym = sp.Sum(15 - d[i32], (i32, 0, 31))
    show("WOTS+C fixed verifier chain work", sp.Eq(work_sym, sp.Integer(240), evaluate=False))
    fixed_work = work_sym.doit().subs(sp.Sum(d[i32], (i32, 0, 31)).doit(), 240)
    verify_law("WOTS+C zero-variance verifier work: ∑_{i=0}^{31} (15 - d[i]) == 240", fixed_work == 240)

    z = sp.Symbol("z")
    gf_wots_c = ((1 - z ** 16) / (1 - z)) ** 32
    show("WOTS+C generating function P_WOTS+C(z)", gf_wots_c)
    N_240 = sum((-1) ** j * sp.binomial(32, j) * sp.binomial(271 - 16 * j, 31) for j in range(16))
    verify_law("Exact inclusion–exclusion 2¹²¹ < N₂₄₀ < 2¹²² (~65.68 expected trials)", 2 ** 121 < N_240 < 2 ** 122)
    exhaust_log2 = (65536 * sp.log(1 - sp.Rational(N_240, 2 ** 128), 2)).evalf(25)
    verify_law("Exact UInt16 grind exhaustion (1 - p)⁶⁵⁵³⁶ ≈ 2⁻¹⁴⁵⁰·⁷ ∈ (2⁻¹⁴⁵¹, 2⁻¹⁴⁵⁰)", -1451 < exhaust_log2 < -1450)

    γ_0, γ_1, γ_2 = sp.symbols("γ₀ γ₁ γ₂", integer=True, nonnegative=True)
    checksum_delta = 256 * γ_0 + 16 * γ_1 + γ_2
    verify_law(
        "WOTS-TW checksum antichain (≥ 0 ≠ -∑ δᵢ < 0) & 5-layer spread 467 + 5·465 == 2792",
        checksum_delta.is_nonnegative is True
        and (-total_delta).is_negative is True
        and sp.Eq(checksum_delta, -total_delta) == sp.false
        and 467 + 5 * (510 - 45) == 2792,
    )

    x_0, c, c_1, c_2 = sp.symbols("x₀ c c₁ c₂")
    cocycle_composed = chain_iter(chain_iter(x_0, c, 0, 4), c, 4, 7)
    cocycle_direct = chain_iter(x_0, c, 0, 11)
    verify_law(
        "Tweaked Winternitz cocycle C_c(4→11)(C_c(0→4)(x₀)) == C_c(0→11)(x₀) & step/chain isolation",
        cocycle_composed == cocycle_direct
        and chain_iter(chain_iter(x_0, c, 0, 4), c, 0, 7) != cocycle_direct
        and chain_iter(x_0, c_1, 0, 4) != chain_iter(x_0, c_2, 0, 4),
    )
    _record_scope(locals())
    return {"gf_wots_c": gf_wots_c, "N_240": N_240, "z": z}


# =============================================================================
# Act V — Self-Describing FXMSS Topologies (UXMSS ∪ BXMSS) & (254, 1) Isolation
# =============================================================================

# Proof sketch (5.1 — Monotonic Wire-Length Separation & Cross-Shape Seed Isolation):
#   Across Δ = 255 - ℓ_leaf ∈ {1, …, 255}, Size_SF(Δ) ∈ [548, 4,615] B (< 5,777 B)
#   and Cost_SF(Δ) = 254 + Δ ∈ [255, 509] compressions (max 0.465 C/B at Δ = 1).
#   256 of the 287 prescribed FXMSS shapes share leaf coordinate (254, 1); WotsCPrf
#   injects (shape, depth) so leaf keys and roots ρ₊ diverge across shapes.


def fxmss_climb(pk_seed: sp.Basic, ℓ_leaf: int, idx_leaf: int, leaf_pk: sp.Basic, auth: list[sp.Basic]) -> sp.Basic:
    """Shape-agnostic BIP-363 FXMSS verifier: zero shape/depth inputs."""
    assert 0 <= ℓ_leaf < D_FX
    assert 0 <= idx_leaf < (1 << min(D_FX - ℓ_leaf, FXMSS_INDEX_BITS))
    assert len(auth) == D_FX - ℓ_leaf
    node = leaf_pk
    cur_ℓ, cur_i = ℓ_leaf, idx_leaf
    for sib_node in auth:
        p_ℓ, p_i = cur_ℓ + 1, cur_i // 2
        if cur_i % 2 == 0:
            node = ℋ_fxmss(pk_seed, p_ℓ, p_i, node, sib_node)
        else:
            node = ℋ_fxmss(pk_seed, p_ℓ, p_i, sib_node, node)
        cur_ℓ, cur_i = p_ℓ, p_i
    assert cur_ℓ == D_FX and cur_i == 0
    return node


def act_5_fxmss_self_describing_trees() -> dict[str, Any]:
    banner("Act V — Self-Describing FXMSS Topologies (UXMSS ∪ BXMSS) & (254, 1)")
    Δ = sp.Symbol("Δ", integer=True, positive=True)
    size_sf = 1 + 16 + sp.ceiling(sp.Min(Δ, 32) / 8) + (2 + 32 * 16 + 16 * Δ)
    cost_sf = 240 + 1 + 9 + 4 + Δ
    show("Stateful wire size Size_SF(Δ) [bytes]", size_sf)
    show("Stateful verify cost Cost_SF(Δ) [compressions; |M|=32B, cached midstate]", cost_sf)

    verify_law("Size_SF(1) == 548 B and Size_SF(255) == 4,615 B (< 5,777 B)", size_sf.subs(Δ, 1) == 548 and size_sf.subs(Δ, 255) == 4615)
    verify_law("Cost_SF(1) == 255 and Cost_SF(255) == 509 compressions", cost_sf.subs(Δ, 1) == 255 and cost_sf.subs(Δ, 255) == 509)
    verify_law(
        "Without cached pk_seed‖0⁴⁸ midstate, Cost_SF adds +(242 + Δ) ↦ 496 + 2Δ",
        sp.simplify((cost_sf + 240 + 1 + 1 + Δ) - (496 + 2 * Δ)) == 0,
    )

    pk_seed, sk_seed, ρ_sl, R, M = sp.symbols("pk_seed sk_seed ρ₀ R M")

    def f_leaf(ℓ_v: int, i_v: int, shape: int, depth: int) -> sp.Basic:
        return T_sf(pk_seed, ℓ_v, i_v, PRF_keygen_fn(sk_seed, pk_seed, WotsCPrf_fn(ℓ_v, i_v, shape, depth)), sp.Tuple())

    ux_254_1 = f_leaf(254, 1, 0, 2)
    ux_253_1 = f_leaf(253, 1, 0, 2)
    ux_253_0 = f_leaf(253, 0, 0, 2)
    ux_254_0 = ℋ_fxmss(pk_seed, 254, 0, ux_253_0, ux_253_1)
    ρ_ux2 = ℋ_fxmss(pk_seed, 255, 0, ux_254_0, ux_254_1)

    verify_law("Shape-agnostic climb verifies UXMSS(2) ctr=0 [auth len 1]", fxmss_climb(pk_seed, 254, 1, ux_254_1, [ux_254_0]) == ρ_ux2)
    verify_law("Shape-agnostic climb verifies UXMSS(2) ctr=1 [auth len 2]", fxmss_climb(pk_seed, 253, 1, ux_253_1, [ux_253_0, ux_254_1]) == ρ_ux2)
    verify_law("Shape-agnostic climb verifies UXMSS(2) ctr=2 [auth len 2]", fxmss_climb(pk_seed, 253, 0, ux_253_0, [ux_253_1, ux_254_1]) == ρ_ux2)
    verify_law("Single-key leaf vs. internal node role separation at (254, 0): T₊ ≠ ℋ_fx", f_leaf(254, 0, 0, 2) != ux_254_0)

    bx_254_0 = f_leaf(254, 0, 1, 1)
    bx_254_1 = f_leaf(254, 1, 1, 1)
    ρ_bx1 = ℋ_fxmss(pk_seed, 255, 0, bx_254_0, bx_254_1)
    verify_law("Shape-agnostic climb verifies BXMSS(1) ctr=0 & ctr=1", fxmss_climb(pk_seed, 254, 0, bx_254_0, [bx_254_1]) == ρ_bx1 and fxmss_climb(pk_seed, 254, 1, bx_254_1, [bx_254_0]) == ρ_bx1)

    ux1_root = ℋ_fxmss(pk_seed, 255, 0, f_leaf(254, 0, 0, 1), f_leaf(254, 1, 0, 1))
    bm_ux1 = BoundMsg_fn(pk_seed, ρ_sl, ux1_root, sp.Tuple(), sp.Integer(0), sp.Tuple(), M)
    bm_bx1 = BoundMsg_fn(pk_seed, ρ_sl, ρ_bx1, sp.Tuple(), sp.Integer(0), sp.Tuple(), M)
    verify_law(
        "Cross-shape seed isolation at shared (254, 1): ρ₊,ux ≠ ρ₊,bx and ℋ_msg₊ diverges",
        ux1_root != ρ_bx1
        and ℋ_msg_sf(R, pk_seed, ux1_root, sp.Integer(254), sp.Integer(1), bm_ux1)
        != ℋ_msg_sf(R, pk_seed, ρ_bx1, sp.Integer(254), sp.Integer(1), bm_bx1),
    )
    _record_scope(locals())
    return {"size_sf": size_sf, "cost_sf": cost_sf}


# =============================================================================
# Act VI — Multi-Slice Overlap (FORS), 2⁴⁰ Hypertree & Composite SHRINCS
# =============================================================================

# Proof sketch (6.1 — Poisson-Amortized Hypertree Ceiling Q = 2⁴⁰ at D_ht = 45):
#   With L_ht = 5 layers of height 9 (2⁴⁵ FORS keys; D_fors = 13, k = 10), after Q signatures
#   multiplicity Γ ~ Poisson(λ = Q / 2⁴⁵) gives -log₂ P_HT(2⁴⁰) ≈ 130.24 ≥ 128 bits at
#   5,777 B (26.5% smaller than FIPS-205 128s), dropping to ~78.29 bits if pushed to Q = 2⁵⁰.
#   Composite PK = (pk_seed, ρ₀, ρ₊) enforces cross-root binding and blocks rogue ρ₀ = ρ₊ replay.


def act_6_multi_slice_and_composite() -> dict[str, Any]:
    banner("Act VI — Multi-Slice Overlap (FORS), 2⁴⁰ Hypertree & Composite SHRINCS")
    𝒮_1, 𝒮_2, 𝒮_3 = sp.FiniteSet(1, 5, 10), sp.FiniteSet(2, 5, 12), sp.FiniteSet(7, 10, 14)
    𝒦_q = sp.Union(𝒮_1, 𝒮_2, 𝒮_3)
    𝒮_star = sp.FiniteSet(1, 7, 13)
    verify_law("Uncovered leaf 𝒮* \\ 𝒦₃ == {13}", (𝒮_star - 𝒦_q) == sp.FiniteSet(13))

    k_sub, M_pool, M_sub, q = sp.symbols("k M M_sub q", positive=True)
    P_cover = (1 - (1 - k_sub / M_pool) ** q) ** k_sub
    show("Multi-slice set-cover bound P_cover(k, M, q)", P_cover)
    verify_law(
        "Subtree parameterization M = k·M_sub & FORS q=1 bound == 2⁻¹³⁰",
        sp.simplify(P_cover.subs(M_pool, k_sub * M_sub) - (1 - (1 - 1 / M_sub) ** q) ** k_sub) == 0
        and P_cover.subs({k_sub: 10, M_pool: 10 * 2 ** 13, q: 1}) == sp.Rational(1, 2 ** 130),
    )

    Q, D_ht, D_fors = sp.symbols("Q D_ht D_fors", positive=True)
    γ = sp.Symbol("γ", integer=True, positive=True)
    λ = Q / sp.Integer(2) ** D_ht
    P_HT = sp.Sum(
        (λ ** γ * sp.exp(-λ) / sp.factorial(γ)) * (1 - (1 - sp.Integer(2) ** (-D_fors)) ** γ) ** k_sub,
        (γ, 1, sp.oo),
    )
    show("Symbolic hypertree-amortized FORS bound P_HT", P_HT)
    P_HT_shrincs = P_HT.subs({Q: sp.Integer(2) ** 40, D_ht: 45, D_fors: 13, k_sub: 10})
    show("BIP-363 instantiation (Q = 2⁴⁰, D_ht = 45, λ = 1/32)", P_HT_shrincs)

    r_leaf = 1 - sp.Rational(1, 2 ** 13)
    p_ht_40 = sp.Add(*((-1) ** j * sp.binomial(10, j) * sp.exp(-sp.Rational(1, 32) * (1 - r_leaf ** j)) for j in range(11))).evalf(80)
    p_ht_50 = sp.Add(*((-1) ** j * sp.binomial(10, j) * sp.exp(-sp.Integer(32) * (1 - r_leaf ** j)) for j in range(11))).evalf(80)
    verify_law(
        "Closed-form P_HT(2⁴⁰) < 2⁻¹²⁸ (~130.24 bits) while P_HT(2⁵⁰) > 2⁻¹²⁸ (~78.29 bits)",
        p_ht_40 < sp.Rational(1, 2 ** 128) < p_ht_50,
    )

    pk_seed, ρ_sl, ρ_sf, ρ_rogue = sp.symbols("pk_seed ρ₀ ρ₊ ρ_rogue")
    R, M, idx_leaf = sp.symbols("R M i_leaf")
    PK_full = sp.Tuple(pk_seed, ρ_sl, ρ_sf)
    PK_stateless_only = sp.Tuple(pk_seed, ρ_sl, ZERO_16)
    PK_rogue = sp.Tuple(pk_seed, ρ_rogue, ρ_rogue)
    show("Composite SHRINCS public key PK", PK_full)

    t_k_expr = T_k(pk_seed, sp.Integer(0), sp.Symbol("t_idx"), sp.Symbol("kp_idx"), sp.Symbol("fors_roots"))
    t_sl_expr = T_sl(pk_seed, sp.Integer(0), sp.Symbol("t_idx"), sp.Symbol("kp_idx"), sp.Symbol("wots_tw_tips"))
    verify_law("Stateless compressors Tₖ (FORS roots) & T₀ (WOTS-TW tips) occupy separate domains", t_k_expr != t_sl_expr)

    def _bound_dense(p_seed: sp.Basic, r_sl: sp.Basic, r_sf: sp.Basic) -> sp.Expr:
        return BoundMsg_fn(p_seed, r_sl, r_sf, sp.Tuple(), sp.Integer(0), sp.Tuple(), M)

    def composite_accepts(
        PK_tup: sp.Tuple, tag: int, msg_digest: sp.Basic, computed_root: sp.Basic, idx: Union[int, sp.Basic] = idx_leaf
    ) -> bool:
        p_seed, r_sl, r_sf = PK_tup
        if tag == 255:
            return bool(msg_digest == ℋ_msg_sl(R, p_seed, r_sl, r_sf, M) and computed_root == r_sl)
        if 0 <= tag < D_FX:
            bm = _bound_dense(p_seed, r_sl, r_sf)
            return bool(
                msg_digest == ℋ_msg_sf(R, p_seed, r_sf, sp.Integer(tag), sp.sympify(idx), bm)
                and computed_root == r_sf
            )
        return False

    sf_md_full = ℋ_msg_sf(R, pk_seed, ρ_sf, sp.Integer(254), idx_leaf, _bound_dense(pk_seed, ρ_sl, ρ_sf))
    sl_md_full = ℋ_msg_sl(R, pk_seed, ρ_sl, ρ_sf, M)
    sl_md_only = ℋ_msg_sl(R, pk_seed, ρ_sl, ZERO_16, M)
    climbed_root = fxmss_climb(pk_seed, 254, 1, sp.Symbol("leaf_pk"), [sp.Symbol("sib_254")])
    sf_md_zero = ℋ_msg_sf(R, pk_seed, ZERO_16, sp.Integer(254), sp.Integer(1), _bound_dense(pk_seed, ρ_sl, ZERO_16))

    verify_law(
        "Cross-root binding, ρ₊ = 𝟎 stateless-only lock & rogue equal-root replay barrier",
        composite_accepts(PK_full, 254, sf_md_full, ρ_sf)
        and (not composite_accepts(PK_full, 253, sf_md_full, ρ_sf))
        and composite_accepts(PK_full, 255, sl_md_full, ρ_sl)
        and (not composite_accepts(PK_stateless_only, 255, sl_md_full, ρ_sl))
        and climbed_root != ZERO_16
        and (not composite_accepts(PK_stateless_only, 254, sf_md_zero, climbed_root, idx=1))
        and composite_accepts(PK_stateless_only, 255, sl_md_only, ρ_sl)
        and (not composite_accepts(PK_rogue, 255, ℋ_msg_sf(R, pk_seed, ρ_rogue, sp.Integer(254), idx_leaf, _bound_dense(pk_seed, ρ_rogue, ρ_rogue)), ρ_rogue))
        and (not composite_accepts(PK_rogue, 254, ℋ_msg_sl(R, pk_seed, ρ_rogue, ρ_rogue, M), ρ_rogue)),
    )
    _record_scope(locals())
    return {"P_HT_shrincs": P_HT_shrincs, "PK_full": PK_full}


# =============================================================================
# Act VII — Leaf-Local PSBT Detachment & Tail-Anchored Quorum Vaults
# =============================================================================

# Proof sketch (7.1 — Leaf-Local PSBT Detachment, Commit-then-Open & Tail-Anchored FXMSS):
#   Dropping interactive R = ⨁ R_p and omitting peer coordinates 𝒮 \ {(ℓ_p, i_p)} from
#   BoundMsg makes every partial witness (LEAF_KIND_WOTS_C and tail LEAF_KIND_SL_ANCHOR)
#   idempotent per (leaf_p, M): aborting co-signers burn 0 leaves of honest peers. Simultaneous
#   commit-then-open ℋ_cmt on (h_p, V_p) prevents 2⁶⁴ spine-junction rushing across 16 B digests.
#   Placing each party's stateless anchor ℋ_sl in slot (2^d - 1) of its existing BXMSS(d) subtree
#   adds +0 Merkle levels to normal spends while retaining 2⁴⁰-budget seed recovery via compact
#   ≤ 69 B AnchorMsg (ℋ_bnd(BoundMsg) ‖ coord ‖ weights) and tweaked ℋ_seed(pk_seed, ℓ, i).


def _build_vault_tree(
    spec: ChannelSpec,
    pk_seed: sp.Expr,
    D_max: int,
    right_branch: TreeNode,
    p_secrets: tuple[tuple[sp.Expr, sp.Expr], ...],
) -> dict[tuple[int, int], TreeNode]:
    assert D_max == 4 and len(p_secrets) == 3
    nodes: dict[tuple[int, int], TreeNode] = {}
    basis = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]

    for p_idx, ((sk_wots, sl_sk), e_p) in enumerate(zip(p_secrets, basis)):
        i_wots, i_sl = 2 * p_idx, 2 * p_idx + 1
        nodes[(0, i_wots)] = active_node(
            T_sf(pk_seed, 0, i_wots, WotsTips_fn(sk_wots), sp.Tuple(*e_p)),
            e_p,
        )
        pk_seed_p = ℋ_sl_seed(pk_seed, 0, i_sl)
        sl_root_p = SlhRootOf_fn(sl_sk, pk_seed_p)
        nodes[(0, i_sl)] = active_node(
            ℋ_sl_anchor(pk_seed, 0, i_sl, spec.arity, sl_root_p, sp.Tuple(*e_p)),
            e_p,
        )
        nodes[(1, p_idx)] = monoid_merge(spec, 1, p_idx, nodes[(0, i_wots)], nodes[(0, i_sl)], pk_seed)

    nodes[(1, 3)] = empty_node(spec)
    nodes[(2, 0)] = monoid_merge(spec, 2, 0, nodes[(1, 0)], nodes[(1, 1)], pk_seed)
    nodes[(2, 1)] = monoid_merge(spec, 2, 1, nodes[(1, 2)], nodes[(1, 3)], pk_seed)
    nodes[(3, 0)] = monoid_merge(spec, 3, 0, nodes[(2, 0)], nodes[(2, 1)], pk_seed)
    nodes[(3, 1)] = right_branch
    nodes[(4, 0)] = monoid_merge(spec, 4, 0, nodes[(3, 0)], nodes[(3, 1)], pk_seed)
    return nodes


def slice_wire_bytes(
    spec: ChannelSpec,
    *,
    wots_depths: Sequence[int],
    sl_depths: Sequence[int],
    active_frontier_nodes: int,
    total_frontier_slots: int,
    tweak_specs: Sequence[tuple[int, int]] = (),
) -> int:
    slice_hdr = 1 + 1 + 1 + ceildiv(total_frontier_slots, 8)
    leaf_hdr_fixed = 1 + 1 + spec.total_bytes
    wots_bytes = sum(leaf_hdr_fixed + ceildiv(min(d, FXMSS_INDEX_BITS), 8) + 16 + 2 + 512 for d in wots_depths)
    sl_bytes = sum(leaf_hdr_fixed + ceildiv(min(d, FXMSS_INDEX_BITS), 8) + 16 + 5776 for d in sl_depths)
    tweak_bytes = sum(leaf_hdr_fixed + ceildiv(min(d, FXMSS_INDEX_BITS), 8) + 16 + 2 + plen for d, plen in tweak_specs)
    frontier_bytes = active_frontier_nodes * (spec.digest_bytes + spec.total_bytes)
    return slice_hdr + wots_bytes + sl_bytes + tweak_bytes + frontier_bytes


def slice_compressions_range(
    spec: ChannelSpec,
    *,
    num_wots: int,
    num_sl: int,
    total_merges: int,
    tweak_payload_lens: Sequence[int] = (),
    msg_bytes: int = 32,
    ctx_bytes: int = 0,
) -> tuple[int, int]:
    midstate_init = 1
    bound_msg_blocks = CallFrame(
        "H_bound_msg", "tag_bnd_0_15", "tag_bnd_16_31", None, None,
        64 + 16 + 16 + spec.digest_bytes + spec.total_bytes + 2 + ctx_bytes + msg_bytes,
        variable_len=True,
    ).online_compressions
    merge_blks = CallFrame(
        "H_merge", "pk_seed", "zeros16", SF_FXMSS_TREE, None,
        64 + 22 + 2 * spec.digest_bytes + 2 * spec.total_bytes,
    ).online_compressions
    base = midstate_init + bound_msg_blocks + total_merges * merge_blks
    wots_leaf_cost = 254 * num_wots
    h_sl_blks = CallFrame(
        "anchor", "pk_seed", "zeros16", SF_SL_ANCHOR, ANCHOR_SUB_COMMIT, 64 + 22 + 16 + spec.total_bytes
    ).online_compressions
    anchor_msg_len = 37 + spec.total_bytes
    h_msg_sl_extra = max(
        0,
        ceildiv(16 + 16 + 16 + 2 + ctx_bytes + anchor_msg_len + 9, 64) - 2,
    )
    sl_min = (2 + h_msg_sl_extra + 467 + h_sl_blks) * num_sl
    sl_max = (2 + h_msg_sl_extra + 2792 + h_sl_blks) * num_sl
    tweak_cost = sum(
        CallFrame(
            "tweak", "pk_seed", "zeros16", SF_CONTRACT_TWEAK, ANCHOR_SUB_COMMIT,
            64 + 22 + 16 + spec.total_bytes + plen,
        ).online_compressions
        for plen in tweak_payload_lens
    )
    return (base + wots_leaf_cost + tweak_cost + sl_min, base + wots_leaf_cost + tweak_cost + sl_max)


def act_7_tail_anchored_quorum_vaults() -> dict[str, Any]:
    banner("Act VII — Leaf-Local PSBT Detachment & Tail-Anchored Quorum Vaults")
    spec = quorum_vote_spec(3)
    D_max = 4
    pk_seed, M, R_1, R_2, R_3 = sp.symbols("pk_seed M R₁ R₂ R₃")
    p_secrets = (
        (sp.Symbol("sk_w1"), sp.Symbol("sk_sl1")),
        (sp.Symbol("sk_w2"), sp.Symbol("sk_sl2")),
        (sp.Symbol("sk_w3"), sp.Symbol("sk_sl3")),
    )
    nodes = _build_vault_tree(spec, pk_seed, D_max, empty_node(spec), p_secrets)
    root = nodes[(4, 0)]

    pk = SlicePublicKey(
        pk_seed=pk_seed,
        sl_root=ZERO_16,
        sf_root=root.digest,
        V_total=cast(tuple[int, ...], root.weights),
        spec=spec,
    )
    clauses_2of3: tuple[Clause, ...] = (({0: 1, 1: 1, 2: 1}, (), 2, 0, ()),)
    ctx = b"bitcoin-tx-v1"

    Ψ_fn = _sym_fn("Ψ")
    Ψ_pred = sp.Eq(
        Ψ_fn(sp.Symbol("V_∂𝒮"), sp.Symbol("V_{D-1,0}"), sp.Symbol("V_sign"), sp.Symbol("V_tweak"), sp.Symbol("S_sign")),
        sp.Or(
            sp.And(sp.Symbol("(D-1,0)∈∂𝒮"), sp.Eq(sp.Symbol("V_∂𝒮"), sp.Symbol("V_{D-1,0}")), sp.Symbol("|𝒮_sign|≥1")),
            sp.And(sp.Symbol("quorum(1[V_sign≥1])≥T"), sp.Symbol("gates(V_tweak)"), sp.Symbol("CSV≥step·δ_sign")),
        ),
        evaluate=False,
    )
    show("Tail-Anchored 3-party vault root weight V_total = πᵥ(N₄,₀)", root.to_sym()[1])
    show("Crown Split Policy Predicate Ψ (RIGHT fast-path, LEFT 0-MPC quorum)", Ψ_pred)

    commit_1 = ℋ_commit(
        pk_seed, sp.Integer(1), nodes[(1, 1)].digest, sp.Tuple(*nodes[(1, 1)].weights), sp.Symbol("r_blind_1")
    )
    verify_law(
        "0-MPC commit-then-open hides peer subtree digest h_{1,1} (blocks 2⁶⁴ spine birthday grinding)",
        nodes[(1, 1)].digest not in forward_preimages_exposed(commit_1)
        and sp.Symbol("r_blind_1") not in forward_preimages_exposed(commit_1),
    )

    w_p1_sf = make_wots_witness(pk, ctx, M, 0, 0, (1, 0, 0), p_secrets[0][0], R_1, counter=11)
    w_p2_sf = make_wots_witness(pk, ctx, M, 0, 2, (0, 1, 0), p_secrets[1][0], R_2, counter=22)
    w_p3_sf = make_wots_witness(pk, ctx, M, 0, 4, (0, 0, 1), p_secrets[2][0], R_3, counter=33)

    w_p1_sl = make_sl_anchor_witness(pk, ctx, M, 0, 1, (1, 0, 0), p_secrets[0][1])
    w_p2_sl = make_sl_anchor_witness(pk, ctx, M, 0, 3, (0, 1, 0), p_secrets[1][1])
    w_p3_sl = make_sl_anchor_witness(pk, ctx, M, 0, 5, (0, 0, 1), p_secrets[2][1])

    res_norm = verify_slice_signature(pk, ctx, M, [w_p1_sf, w_p2_sf], {(0, 1): nodes[(0, 1)], (0, 3): nodes[(0, 3)], (2, 1): nodes[(2, 1)]}, D_max=D_max)
    res_abort_sf = verify_slice_signature(pk, ctx, M, [w_p1_sf, w_p3_sf], {(0, 1): nodes[(0, 1)], (1, 1): nodes[(1, 1)], (0, 5): nodes[(0, 5)]}, D_max=D_max)
    res_mixed = verify_slice_signature(pk, ctx, M, [w_p1_sf, w_p2_sl], {(0, 1): nodes[(0, 1)], (0, 2): nodes[(0, 2)], (2, 1): nodes[(2, 1)]}, D_max=D_max)
    res_disaster = verify_slice_signature(pk, ctx, M, [w_p1_sl, w_p3_sl], {(0, 0): nodes[(0, 0)], (1, 1): nodes[(1, 1)], (0, 4): nodes[(0, 4)]}, D_max=D_max)

    verify_law(
        "Leaf-Local PSBT & Tail-Anchored FXMSS: nominal, abort-retry, mixed & seed-restore verify under one 54 B PK (ρ₀ = 𝟎)",
        pk.wire_bytes == 54
        and pk.V_total == (2, 2, 2)
        and evaluate_policy(res_norm, clauses_2of3)
        and evaluate_policy(res_abort_sf, clauses_2of3)
        and evaluate_policy(res_mixed, clauses_2of3)
        and evaluate_policy(res_disaster, clauses_2of3)
        and (not res_norm.crown_fast_path)
        and res_mixed.V_sign == (1, 1, 0),
    )

    p1_digest = ℋ_msg_sf(R_1, pk.pk_seed, pk.sf_root, sp.Integer(0), sp.Integer(0), bound_message_term(pk, ctx, M))
    bad_grind = ℋ_grind(pk.pk_seed, sp.Integer(0), sp.Integer(0), p1_digest, sp.Integer(999))
    mismatch_grind_expr = wots_recover_tips(w_p1_sf.sig_token, p1_digest, bad_grind)

    res_self_vote = verify_slice_signature(pk, ctx, M, [w_p1_sf, w_p1_sl], {(1, 1): nodes[(1, 1)], (2, 1): nodes[(2, 1)]}, D_max=D_max)
    res_bad_order = verify_slice_signature(pk, ctx, M, [w_p2_sf, w_p1_sf], {(0, 1): nodes[(0, 1)], (0, 3): nodes[(0, 3)], (2, 1): nodes[(2, 1)]}, D_max=D_max)
    transplanted = SlAnchorWitness(0, 3, (0, 1, 0), w_p1_sl.sl_root_leaf, w_p1_sl.sl_sig_token)
    res_transplant = verify_slice_signature(pk, ctx, M, [w_p1_sf, transplanted], {(0, 1): nodes[(0, 1)], (0, 2): nodes[(0, 2)], (2, 1): nodes[(2, 1)]}, D_max=D_max)
    res_bad_msg = verify_slice_signature(pk, ctx, sp.Symbol("M_evil"), [w_p1_sf, w_p2_sl], {(0, 1): nodes[(0, 1)], (0, 2): nodes[(0, 2)], (2, 1): nodes[(2, 1)]}, D_max=D_max)
    res_bad_ctx = verify_slice_signature(pk, b"wrong-ctx", M, [w_p1_sf, w_p2_sl], {(0, 1): nodes[(0, 1)], (0, 2): nodes[(0, 2)], (2, 1): nodes[(2, 1)]}, D_max=D_max)
    res_explicit_empty = verify_slice_signature(pk, ctx, M, [w_p1_sf, w_p2_sf], {(0, 1): nodes[(0, 1)], (0, 3): nodes[(0, 3)], (2, 1): nodes[(2, 1)], (3, 1): empty_node(spec)}, D_max=D_max)

    verify_law(
        "Tail-Anchored FXMSS rejects self-voting, DFS misordering, transplant, ℋ_grind tamper, M/ctx tamper & explicit ⊥",
        res_self_vote.ok
        and res_self_vote.V_sign == (2, 0, 0)
        and res_self_vote.sign_channels_mask == (1, 0, 0)
        and (not evaluate_policy(res_self_vote, clauses_2of3))
        and isinstance(mismatch_grind_expr, AppliedUndef)
        and mismatch_grind_expr.func == WotsRecoverMismatch_fn
        and (not res_bad_order.ok)
        and (not res_transplant.ok)
        and (not res_bad_msg.ok)
        and (not res_bad_ctx.ok)
        and (not res_explicit_empty.ok),
    )

    clauses_csv: tuple[Clause, ...] = (
        ({0: 1, 1: 1, 2: 1}, (), 2, 0, ()),
        ({0: 1, 1: 1, 2: 1}, (), 1, 10, (0, 1, 2)),
    )
    res_solo_p1 = verify_slice_signature(
        pk, ctx, M, [w_p1_sf], {(0, 1): nodes[(0, 1)], (1, 1): nodes[(1, 1)], (2, 1): nodes[(2, 1)]}, D_max=D_max
    )
    crown_res = SliceVerifyResult(True, True, (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0))
    verify_law(
        "Degraded CSV needs 20 blocks (even on self-vote); verifier & policy reject bad D_max, witness & clauses",
        res_solo_p1.ok
        and (not evaluate_policy(res_solo_p1, clauses_csv, csv_blocks=0))
        and (not evaluate_policy(res_solo_p1, clauses_csv, csv_blocks=10))
        and evaluate_policy(res_solo_p1, clauses_csv, csv_blocks=20)
        and (not evaluate_policy(res_self_vote, clauses_csv, csv_blocks=10))
        and evaluate_policy(res_self_vote, clauses_csv, csv_blocks=20)
        and (not verify_slice_signature(pk, ctx, M, [w_p1_sf], {}, D_max=0).ok)
        and (not verify_slice_signature(pk, ctx, M, [w_p1_sf], {}, D_max=256).ok)
        and (not verify_slice_signature(pk, ctx, M, [w_p1_sf, cast(Any, object())], {}, D_max=D_max).ok)
        and (not evaluate_policy(crown_res, (({0: 1}, (), 0, 0, ()),)))
        and (not evaluate_policy(crown_res, (({0: -1}, (), 1, 0, ()),)))
        and (not evaluate_policy(crown_res, (({9: 1}, (), 1, 0, ()),)))
        and (not evaluate_policy(crown_res, (({0: 1}, (0,), 1, 0, ()),))),
    )

    # Exact 2-of-3 BXMSS(10) + tail SF_SL_ANCHOR wire-size & SHA-256 verification benchmark (adjacent vs non-adjacent)
    w_norm = slice_wire_bytes(spec, wots_depths=(13, 13), sl_depths=(), active_frontier_nodes=21, total_frontier_slots=22)
    c_norm = slice_compressions_range(spec, num_wots=2, num_sl=0, total_merges=23)
    w_mix = slice_wire_bytes(spec, wots_depths=(13,), sl_depths=(13,), active_frontier_nodes=21, total_frontier_slots=22)
    c_mix = slice_compressions_range(spec, num_wots=1, num_sl=1, total_merges=23)
    w_dis = slice_wire_bytes(spec, wots_depths=(), sl_depths=(13, 13), active_frontier_nodes=21, total_frontier_slots=22)
    c_dis = slice_compressions_range(spec, num_wots=0, num_sl=2, total_merges=23)

    w_dis_na = slice_wire_bytes(spec, wots_depths=(), sl_depths=(13, 13), active_frontier_nodes=21, total_frontier_slots=23)
    c_norm_na = slice_compressions_range(spec, num_wots=2, num_sl=0, total_merges=24)
    c_mix_na = slice_compressions_range(spec, num_wots=1, num_sl=1, total_merges=24)
    c_dis_na = slice_compressions_range(spec, num_wots=0, num_sl=2, total_merges=24)

    w_twk_bench = slice_wire_bytes(spec, wots_depths=(13, 13), sl_depths=(), active_frontier_nodes=21, total_frontier_slots=22, tweak_specs=((13, 32),))
    c_twk_bench = slice_compressions_range(spec, num_wots=2, num_sl=0, total_merges=23, tweak_payload_lens=(32,))

    print("  • Benchmark (54 B PK, BXMSS(10) + tail ℋ_sl, exact B1 framing):")
    print(f"    Nominal  (P1+P2 / P1+P3) : {w_norm:6,d} B | {c_norm[0]} / {c_norm_na[0]} compressions | {c_norm_na[0]/w_norm:.3f} C/B")
    print(f"    Mixed    (P1+P2 / P1+P3) : {w_mix:6,d} B | {c_mix[0]}..{c_mix[1]} / {c_mix_na[0]}..{c_mix_na[1]} | {c_mix_na[1]/w_mix:.3f} C/B")
    print(f"    Recovery (P1+P2 / P1+P3) : {w_dis:6,d} B | {c_dis[0]}..{c_dis[1]} / {c_dis_na[0]}..{c_dis_na[1]} | {c_dis_na[1]/w_dis_na:.3f} C/B")

    verify_law(
        "2-of-3 BXMSS(10) wire (1,548 / 6,810 / 12,072 B) & exact B1 compressions P1+P2 / P1+P3 (≤ 0.467 C/B)",
        w_norm == 1548
        and w_mix == 6810
        and w_dis == 12072
        and w_dis_na == 12072
        and c_norm == (557, 557)
        and c_mix == (773, 3098)
        and c_dis == (989, 5639)
        and c_norm_na == (559, 559)
        and c_mix_na == (775, 3100)
        and c_dis_na == (991, 5641)
        and slice_compressions_range(satoshi_reserve_spec(4), num_wots=0, num_sl=1, total_merges=1) == (478, 2803)
        and (w_dis - w_mix) == 5262
        and w_twk_bench > w_norm
        and c_twk_bench[0] > c_norm[0]
        and (c_dis_na[1] / w_dis_na) < 0.483,
    )
    _record_scope(locals())
    return {"pk": pk, "Ψ_pred": Ψ_pred, "res_mixed": res_mixed}


# =============================================================================
# Act VIII — Watch-Only Pay-to-Contract (ℋ_τ), Weight-Gated Escalation & Root Pools
# =============================================================================

# Proof sketch (8.1 — Silent Pay-to-Contract, Hashlock Gates & Hardened Root Pools):
#   Holding only (pk_seed, N_{D-1,0}, N_crown, vk) with 0 sk access, a watch-only server
#   commits per-invoice tweaks τ_k = (PRF(vk, k), m_k) via ℋ_τ into C_k. Because BoundMsg
#   detaches opened peer sets for 1-round PSBT signing, zero-weight ℋ_τ (v_twk = 0_r) is
#   strictly for off-chain Silent Pay-to-Contract unless M commits m_k (any relay can strip
#   or graft zero-weight reveals without changing w_crown, altering wtxid). Nonzero Hashlock
#   Gate weights (v_twk = e_gate) defeat stripping by setting crown_fast_path = False whenever
#   ℋ_τ remains unopened on ∂𝒮. Unlinkability uses PRF_pool(vk, pool_tag, k) root pools.


def act_8_pay_to_contract_and_root_pools() -> dict[str, Any]:
    banner("Act VIII — Watch-Only Pay-to-Contract (ℋ_τ), Weight-Gated Escalation & Root Pools")
    spec = quorum_vote_spec(4)
    D_max = 4
    pk_seed, sk_crown, vk, m_inv1, m_inv2, M, R_crn = sp.symbols(
        "pk_seed sk_crown vk m_inv1 m_inv2 M R_crn"
    )
    p_secrets = (
        (sp.Symbol("sk_w1"), sp.Symbol("sk_sl1")),
        (sp.Symbol("sk_w2"), sp.Symbol("sk_sl2")),
        (sp.Symbol("sk_w3"), sp.Symbol("sk_sl3")),
    )
    basis4 = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0)]
    z4 = (0, 0, 0, 0)
    gate_e3 = (0, 0, 0, 1)

    def _build_policy_spine(
        p_seed: sp.Basic, secs: tuple[tuple[sp.Expr, sp.Expr], ...]
    ) -> TreeNode:
        lnodes: dict[tuple[int, int], TreeNode] = {}
        for p_idx, ((sk_w, sl_sk), e_p) in enumerate(zip(secs, basis4)):
            lnodes[(0, 2 * p_idx)] = active_node(
                T_sf(p_seed, 0, 2 * p_idx, WotsTips_fn(sk_w), sp.Tuple(*e_p)), e_p
            )
            pk_s_p = ℋ_sl_seed(p_seed, 0, 2 * p_idx + 1)
            sl_r_p = SlhRootOf_fn(sl_sk, pk_s_p)
            lnodes[(0, 2 * p_idx + 1)] = active_node(
                ℋ_sl_anchor(p_seed, 0, 2 * p_idx + 1, spec.arity, sl_r_p, sp.Tuple(*e_p)), e_p
            )
            lnodes[(1, p_idx)] = monoid_merge(
                spec, 1, p_idx, lnodes[(0, 2 * p_idx)], lnodes[(0, 2 * p_idx + 1)], p_seed
            )
        lnodes[(1, 3)] = empty_node(spec)
        lnodes[(2, 0)] = monoid_merge(spec, 2, 0, lnodes[(1, 0)], lnodes[(1, 1)], p_seed)
        lnodes[(2, 1)] = monoid_merge(spec, 2, 1, lnodes[(1, 2)], lnodes[(1, 3)], p_seed)
        return monoid_merge(spec, 3, 0, lnodes[(2, 0)], lnodes[(2, 1)], p_seed)

    n_pol = _build_policy_spine(pk_seed, p_secrets)
    n_crown = active_node(T_sf(pk_seed, 2, 2, WotsTips_fn(sk_crown), sp.Tuple(*z4)), z4)

    N_pol_sym = Node(sp.Symbol("h_pol"), sp.Symbol("V_pol"))
    N_crown_sym = Node(sp.Symbol("h_crn"), sp.Symbol("0_r"))
    N_twk_sym = Node(
        ℋ_tweak(pk_seed, 1, 6, spec.arity, PRF_fn(vk, sp.Symbol("k")), sp.Symbol("m_k"), sp.Symbol("v_τ")),
        sp.Symbol("v_τ"),
    )
    watch_box_expr = BoxPlus(4, 0, N_pol_sym, BoxPlus(3, 1, N_crown_sym, BoxPlus(2, 3, N_twk_sym, Ø_Nr(4))))
    show("Watch-only commitment tweak expression C_k", watch_box_expr)

    def watch_only_build(
        k_idx: int, payload: sp.Expr, v_twk: tuple[int, ...]
    ) -> tuple[SlicePublicKey, TreeNode, sp.Expr]:
        κ_k = PRF_fn(vk, sp.Integer(k_idx))
        n_twk = active_node(ℋ_tweak(pk_seed, 1, 6, spec.arity, κ_k, payload, sp.Tuple(*v_twk)), v_twk)
        n_2_3 = monoid_merge(spec, 2, 3, n_twk, empty_node(spec), pk_seed)
        n_3_1 = monoid_merge(spec, 3, 1, n_crown, n_2_3, pk_seed)
        c_root = monoid_merge(spec, 4, 0, n_pol, n_3_1, pk_seed)
        pk_k = SlicePublicKey(pk_seed, ZERO_16, c_root.digest, cast(tuple[int, ...], c_root.weights), spec)
        return pk_k, n_2_3, κ_k

    pk_sil, n23_sil, κ_1 = watch_only_build(1, m_inv1, z4)
    w_crn_sil = make_wots_witness(pk_sil, b"", M, 2, 2, z4, sk_crown, R_crn, counter=5)
    twk_sil = TweakLeafWitness(1, 6, z4, κ_1, m_inv1)
    res_sil_hidden = verify_slice_signature(pk_sil, b"", M, [w_crn_sil], {(3, 0): n_pol, (2, 3): n23_sil}, D_max=D_max)
    res_sil_reveal = verify_slice_signature(pk_sil, b"", M, [w_crn_sil, twk_sil], {(3, 0): n_pol}, D_max=D_max)

    pk_gate, n23_gate, κ_2 = watch_only_build(2, m_inv2, gate_e3)
    w_crn_gate = make_wots_witness(pk_gate, b"", M, 2, 2, z4, sk_crown, R_crn, counter=6)
    res_gate_skip = verify_slice_signature(pk_gate, b"", M, [w_crn_gate], {(3, 0): n_pol, (2, 3): n23_gate}, D_max=D_max)
    res_gate_reveal = verify_slice_signature(pk_gate, b"", M, [w_crn_gate, TweakLeafWitness(1, 6, gate_e3, κ_2, m_inv2)], {(3, 0): n_pol}, D_max=D_max)
    res_twk_only = verify_slice_signature(pk_gate, b"", M, [TweakLeafWitness(1, 6, gate_e3, κ_2, m_inv2)], {(3, 0): n_pol, (2, 2): n_crown}, D_max=D_max)

    clauses_2of3_gated: tuple[Clause, ...] = (({0: 1, 1: 1, 2: 1}, (3,), 2, 0, ()),)
    wit_1 = (pk_sil, [w_crn_sil], {(3, 0): n_pol, (2, 3): n23_sil})
    wit_sil_reveal = (pk_sil, [w_crn_sil, twk_sil], {(3, 0): n_pol})
    wit_2 = (pk_gate, [w_crn_gate], {(3, 0): n_pol, (2, 3): n23_gate})

    verify_law(
        "Weight-Gated Escalation: v=0_r is off-chain silent P2C (strippable); v=e₃ blocks relay stripping",
        res_sil_hidden.ok and res_sil_hidden.crown_fast_path and evaluate_policy(res_sil_hidden, clauses_2of3_gated)
        and res_sil_reveal.ok and res_sil_reveal.crown_fast_path and evaluate_policy(res_sil_reveal, clauses_2of3_gated)
        and m_inv1 in forward_preimages_exposed(wit_sil_reveal)
        and m_inv1 not in forward_preimages_exposed(wit_1)
        and res_gate_skip.ok and (not res_gate_skip.crown_fast_path) and (not evaluate_policy(res_gate_skip, clauses_2of3_gated))
        and res_gate_reveal.ok and res_gate_reveal.crown_fast_path and res_gate_reveal.V_tweak == gate_e3
        and evaluate_policy(res_gate_reveal, clauses_2of3_gated)
        and (not res_twk_only.ok),
    )

    addr_1 = ℋ_addr(pk_sil.pk_seed, pk_sil.sf_root, sp.Tuple(*pk_sil.V_total))
    addr_2 = ℋ_addr(pk_gate.pk_seed, pk_gate.sf_root, sp.Tuple(*pk_gate.V_total))

    def _build_and_spend_pool(
        pool_id: int,
    ) -> tuple[SliceVerifyResult, tuple[SlicePublicKey, list[WotsLeafWitness], dict[tuple[int, int], TreeNode]]]:
        p_seed = PRF_pool_fn(vk, sp.Symbol("pool_tag"), sp.Integer(pool_id))
        p_secs = (
            (sp.Symbol(f"sk_w1_p{pool_id}"), sp.Symbol(f"sk_sl1_p{pool_id}")),
            (sp.Symbol(f"sk_w2_p{pool_id}"), sp.Symbol(f"sk_sl2_p{pool_id}")),
            (sp.Symbol(f"sk_w3_p{pool_id}"), sp.Symbol(f"sk_sl3_p{pool_id}")),
        )
        n_pol_p = _build_policy_spine(p_seed, p_secs)
        sk_cp, r_cp, msg_cp = sp.symbols(f"sk_crn_p{pool_id} R_crn_p{pool_id} M_p{pool_id}")
        n_crn_p = active_node(T_sf(p_seed, 2, 2, WotsTips_fn(sk_cp), sp.Tuple(*z4)), z4)
        n_twk_p = active_node(
            ℋ_tweak(p_seed, 1, 6, spec.arity, PRF_fn(vk, sp.Integer(pool_id)), sp.Symbol(f"m_p{pool_id}"), sp.Tuple(*z4)),
            z4,
        )
        n_23_p = monoid_merge(spec, 2, 3, n_twk_p, empty_node(spec), p_seed)
        n_31_p = monoid_merge(spec, 3, 1, n_crn_p, n_23_p, p_seed)
        c_root_p = monoid_merge(spec, 4, 0, n_pol_p, n_31_p, p_seed)
        pk_p = SlicePublicKey(p_seed, ZERO_16, c_root_p.digest, cast(tuple[int, ...], c_root_p.weights), spec)
        w_cp = make_wots_witness(pk_p, b"", msg_cp, 2, 2, z4, sk_cp, r_cp, counter=pool_id)
        frontier_p = {(3, 0): n_pol_p, (2, 3): n_23_p}
        res_p = verify_slice_signature(pk_p, b"", msg_cp, [w_cp], frontier_p, D_max=D_max)
        return res_p, (pk_p, [w_cp], frontier_p)

    res_pool_1, spend_pool_1 = _build_and_spend_pool(101)
    res_pool_2, spend_pool_2 = _build_and_spend_pool(102)

    verify_law(
        "Pre-spend ℋ_addr hides {pk_seed, n_pol, vk}; verified PRF_pool root pools are Dolev–Yao disjoint",
        addr_1 != addr_2
        and {pk_seed, n_pol.digest, vk, m_inv1}.isdisjoint(forward_preimages_exposed(addr_1))
        and {pk_seed, n_pol.digest}.issubset(forward_preimages_exposed(wit_1) & forward_preimages_exposed(wit_2))
        and res_pool_1.ok and evaluate_policy(res_pool_1, clauses_2of3_gated)
        and res_pool_2.ok and evaluate_policy(res_pool_2, clauses_2of3_gated)
        and forward_preimages_exposed(spend_pool_1).isdisjoint(forward_preimages_exposed(spend_pool_2))
        and {vk}.isdisjoint(forward_preimages_exposed(spend_pool_1) | forward_preimages_exposed(spend_pool_2)),
    )
    _record_scope(locals())
    return {"watch_box_expr": watch_box_expr, "addr_1": addr_1, "addr_2": addr_2}


# =============================================================================
# Act IX — Epilogue: Classical Linear Projection vs. Post-Quantum Slice Duality
# =============================================================================

# Proof sketch (9.1 — Duality of One-Time Security (q = 1) & State-Reuse Collapse (q = 2)):
#   • Schnorr over 𝔽_p²: q = 1 leaks affine line {(x, s - e·x)}, preserving sensitivity
#     ∂s*/∂x = e* - e ≠ 0; q = 2 nonce reuse intersects two lines at x = (s₁ - s₂)/(e₁ - e₂)
#     in O(1), while Shor breaks q = 0 classically given X = xG.
#   • WOTS+C over [0, 15]³²: q = 1 slice d⁽¹⁾ is maximal against forward hashing; q = 2
#     reuse drops preimages to meet ḏ = d⁽¹⁾ ∧ d⁽²⁾ with slack σ = 240 - ∑ ḏᵢ ≥ 1,
#     exposing ≥ 17 unsaturated chains and collapsing random reuse cost from ~2¹²⁸ to ~2³⁸·⁶.


def act_9_classical_vs_pq_duality() -> dict[str, Any]:
    banner("Act IX — Epilogue: Classical Linear Projection vs. PQ Slice Duality")
    x, r, e, s, e_star = sp.symbols("x r e s e*")
    e_1, e_2, s_1, s_2 = sp.symbols("e₁ e₂ s₁ s₂")

    sol_q1 = sp.linsolve([r + e * x - s], (r, x))
    (r_line, x_line) = list(sol_q1)[0]
    s_star_expr = sp.simplify(r_line + e_star * x_line)
    sol_q2 = sp.linsolve([r + e_1 * x - s_1, r + e_2 * x - s_2], (x, r))

    show("Schnorr q = 1 affine line (r, x)", sol_q1)
    show("Forged s* sensitivity ∂s*/∂x", sp.diff(s_star_expr, x))
    show("Schnorr q = 2 nonce-reuse solution (x, r)", sol_q2)

    verify_law("q = 1 leaves secret slope e* - e ≠ 0", sp.simplify(sp.diff(s_star_expr, x) - (e_star - e)) == 0)
    verify_law(
        "q = 2 nonce reuse uniquely recovers x = (s₁ - s₂)/(e₁ - e₂)",
        sp.simplify(list(sol_q2)[0][0] - (s_1 - s_2) / (e_1 - e_2)) == 0,
    )

    i_idx = sp.Idx("i", (0, 31))
    ḏ = sp.IndexedBase("ḏ")
    slack_expr = 240 - sp.Sum(ḏ[i_idx], (i_idx, 0, 31))
    show("WOTS+C q = 2 meet slack σ (where ḏᵢ = min(d⁽¹⁾ᵢ, d⁽²⁾ᵢ))", slack_expr)

    d_first = [7, 8] * 16
    d_second = [6, 9] + [7, 8] * 15
    meet_vals = [min(a, b) for a, b in zip(d_first, d_second)]
    d_forge = [6, 8, 8, 8] + [7, 8] * 14
    verify_law(
        "Distinct equal-sum vectors drop meet sum < 240 (≥ 17 coords ≤ 14) & yield new forgery d_forge",
        sum(d_first) == 240
        and sum(d_second) == 240
        and (240 - sum(meet_vals)) >= 1
        and sum(1 for mv in meet_vals if mv < 15) >= 17
        and sum(d_forge) == 240
        and all(0 <= df <= 15 and df >= mv for df, mv in zip(d_forge, meet_vals))
        and d_forge not in (d_first, d_second),
    )
    _record_scope(locals())
    return {"sol_q1": sol_q1, "sol_q2": sol_q2, "slack_expr": slack_expr, "ḏ": ḏ}


# =============================================================================
# Main Presentation Driver
# =============================================================================

def main() -> None:
    results = [
        act_1_primitives_framing_and_bridge(),
        act_2_monoid_and_boxplus_algebra(),
        act_3_slice_topology_and_rref_leakage(),
        act_4_unary_chain_antichains(),
        act_5_fxmss_self_describing_trees(),
        act_6_multi_slice_and_composite(),
        act_7_tail_anchored_quorum_vaults(),
        act_8_pay_to_contract_and_root_pools(),
        act_9_classical_vs_pq_duality(),
    ]
    checked_count = _assert_glyph_discipline(globals(), results, _DISPLAYED_EXPRS, _SCOPES)
    arity_count = _assert_uniform_arities(globals(), results, _DISPLAYED_EXPRS, _SCOPES)
    verify_law(f"Single-column Unicode glyph discipline verified across {checked_count} distinct names", checked_count > 0)
    verify_law(f"Uniform fixed arities & zero unused primitives verified across {arity_count} symbolic functions", arity_count > 0)
    banner(f"Summary — All {_CHECKS_PASSED} Laws, {checked_count} Names & {arity_count} Fixed-Arity Primitives Verified")


if __name__ == "__main__":
    main()
