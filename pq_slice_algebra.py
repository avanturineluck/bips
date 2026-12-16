r"""
===============================================================================
  Unified Algebraic Presentation:
    Sparse Value-Committed Merkle Trees  &  BIP-363 (SHRINCS)
===============================================================================

From first principles, both constructions instantiate a single core idea:
  Constrained selective leakage over a tweakable hash-and-value DAG.

Every state element lives in  𝒩 = ({0,1}^{8n} × ℤ_{≥0}^r) ⊔ {(⊥, 0_r)},  N = (h, v),
and every construction is a specialization of the same underlying operators:
  1. Vertical binary fold (v ∈ ℤ_{≥0}): Sparse Value-Committed Tree via ⊞_(ℓ,i)
  2. Vertical binary fold (v ≡ 0):      BIP-363 Shape-Agnostic FXMSS & FORS trees
  3. Horizontal unary chain (k = 1):     BIP-363 WOTS+C (∑ dᵢ = 240) & WOTS-TW
  4. Product monoid lift (v ∈ ℤ_{≥0}^r): MPC-free policy trees, native (D-1, 1) happy & tweaks

Glossary (Unified SymPy Glyphs ⟷ Specification / BIP-363 Identifiers):
  • ⊥, (⊥, 0_r)     ⟷  out-of-band empty sentinel (elided on wire via ∂𝒮 bitmap; 0¹⁶ + occ=0 in ℋ₊)
  • 𝟎               ⟷  in-band 16-byte all-zero digest zeros(16) = 0¹⁶
  • ⊞_(ℓ,i)         ⟷  coordinate-tweaked non-commutative merge operator
  • Ñ, ĥ, ṽ         ⟷  verifier-reconstructed node, digest, and integer value
  • pk_seed, PK     ⟷  16-byte seed pk_seed; 48-byte PK = (pk_seed, ρ₀, ρ₊)
  • ρ₀, ρ₊          ⟷  BIP-363 sl_root (stateless root) and sf_root (stateful root)
  • ℋ₀, ℋ₊, ℋ_chain ⟷  leaf hash F, parent merge H, tweaked chain step wots_*_chain_iter
  • ℋ_τ, ℋ_addr, Ψ  ⟷  tweak leaf hash, output address hash, policy dispatch predicate
  • Tₖ, T₀, T₊      ⟷  FORS compression T_k, WOTS-TW T_sl, WOTS+C T_sf
  • ℋ_msg₀, ℋ_msg₊  ⟷  cross-root-bound H_msg_sl (stateless), H_msg_sf (stateful)
  • 𝒮, 𝒫(𝒮), ∂𝒮, 𝒰(𝒮) ⟷  target slice, ancestor spine, co-slice frontier, hidden interior
  • ℓ, Δ = D - ℓ    ⟷  height up from leaves, depth down from root

Run with:
    python3 -W error pq_slice_algebra.py
"""

from __future__ import annotations

import unicodedata
import sympy as sp
from sympy.core.function import AppliedUndef, FunctionClass
from sympy.printing.pretty.stringpict import prettyForm


# =============================================================================
# Act 0 — Typographic Prelude & Presentation Harness
# =============================================================================

_DISPLAYED_EXPRS: list[sp.Basic] = []
_SCOPES: list[dict[str, object]] = []


def _record_scope(scope: dict[str, object]) -> None:
    _SCOPES.append(dict(scope))


def banner(title: str) -> None:
    print(f"\n{'─' * 78}\n  {title}\n{'─' * 78}")


def show(label: str, expr: sp.Basic) -> None:
    _DISPLAYED_EXPRS.append(expr)
    print(f"  {label}:")
    rendered = sp.pretty(expr, use_unicode=True, num_columns=100)
    for line in rendered.splitlines():
        print(f"    {line}")


def verify_law(label: str, condition: bool) -> None:
    assert condition, f"Symbolic law failed: {label}"
    print(f"  ✓ {label}")


def _extract_names(obj: object, seen_ids: set[int]) -> set[str]:
    names: set[str] = set()
    oid = id(obj)
    if oid in seen_ids:
        return names
    seen_ids.add(oid)

    if isinstance(obj, FunctionClass):
        names.add(obj.__name__)
    elif isinstance(obj, sp.IndexedBase):
        names.update(_extract_names(obj.label, seen_ids))
    elif isinstance(obj, sp.Symbol):
        names.add(obj.name)
    elif isinstance(obj, sp.Basic):
        for sym in obj.atoms(sp.Symbol):
            names.add(sym.name)
        for ib in obj.atoms(sp.IndexedBase):
            names.update(_extract_names(ib.label, seen_ids))
        for app in obj.atoms(AppliedUndef):
            names.add(app.func.__name__)
    elif isinstance(obj, dict):
        for k_item, v_item in obj.items():
            names.update(_extract_names(k_item, seen_ids))
            names.update(_extract_names(v_item, seen_ids))
    elif isinstance(obj, (list, tuple, set, frozenset)):
        for elem in obj:
            names.update(_extract_names(elem, seen_ids))
    return names


def _assert_glyph_discipline(*containers: object) -> int:
    """
    Scan every Symbol, IndexedBase, and Function name in the provided containers
    and verify single-column Unicode glyph discipline: no combining marks, no
    format/enclosing characters, and no wide/fullwidth East-Asian glyphs.
    """
    names: set[str] = set()
    seen_ids: set[int] = set()
    for item in containers:
        names.update(_extract_names(item, seen_ids))

    for txt in sorted(names):
        for ch in txt:
            assert unicodedata.combining(ch) == 0, f"Combining mark U+{ord(ch):04X} in {txt!r}"
            cat = unicodedata.category(ch)
            assert cat not in ("Mn", "Me", "Cf"), f"Zero-width/combining category {cat} in {txt!r}"
            eaw = unicodedata.east_asian_width(ch)
            assert eaw not in ("W", "F"), f"Double-width East-Asian glyph ({eaw}) in {txt!r}"
    return len(names)


# =============================================================================
# Act I — Tweakable Hash Free-Term Algebra & BIP-363 Block Calculus
# =============================================================================

# Uninterpreted cryptographic primitives (free-term / Dolev–Yao algebra)
PRF = sp.Function("PRF")
PRF_keygen = sp.Function("PRF_keygen")
WotsCPrf = sp.Function("WotsCPrf")
ℋ_leaf = sp.Function("ℋ₀")         # F(0, i, xᵢ, v₀,ᵢ)
ℋ_node = sp.Function("ℋ₊")         # H(ℓ, i, h_L, v_L, h_R, v_R)
ℋ_tweak = sp.Function("ℋ_τ")       # non-signing data / contract tweak leaf
ℋ_addr = sp.Function("ℋ_addr")     # on-chain output address hash H(pk_seed, h_{D,0}, V_total)
ℋ_chain = sp.Function("ℋ_chain")   # tweaked chain step (c, s, state) -> next state
ℋ_grind = sp.Function("ℋ_grind")   # constant-sum counter hash
ℋ_fxmss = sp.Function("ℋ_fx")      # FXMSS internal node compression
T_k = sp.Function("Tₖ")             # FORS k-root compressor
T_sl = sp.Function("T₀")            # WOTS-TW leaf compressor (stateless)
T_sf = sp.Function("T₊")            # WOTS+C leaf compressor (stateful)
ℋ_msg_sl = sp.Function("ℋ_msg₀")   # stateless cross-root-bound message digest
ℋ_msg_sf = sp.Function("ℋ_msg₊")   # stateful cross-root-bound message digest

# Proof sketch (1.1 — Cached-Midstate & Single-Compression Alignment):
#   Padding pk_seed (16 B) to pk_seed ‖ 0⁴⁸ (64 B) fills SHA-256 Block 1 exactly,
#   fixing a reusable midstate across every tweakable call under PK. In ℋ_grind,
#   slicing ADRS to ADRS[:10] retains (ℓ, i, type = 22) and drops only fixed 0¹²,
#   giving input length L = 64 + 10 + 32 + 8 + 2 = 116 B. Appending the minimal
#   9 B Merkle–Damgård footer (0x80 ‖ BE64(928)) gives 116 + 9 = 125 ≤ 128 B
#   (3 B zero fill making 12 B total padding 0x80 ‖ 0³ ‖ BE64(928)), fitting
#   inside Block 2 so each counter trial costs ⌈(116 + 9)/64⌉ - 1 = 1 online block.
#
# Proof sketch (1.2 — Intra-Key Tweakable Hash Domain Separation):
#   Every SHA-256 call under a key occupies a disjoint domain:
#     • L = 102 B:  ℋ₀/F has ADRS[9] ∈ {0, 3, 16};  PRF has ADRS[9] ∈ {5, 6, 21}
#     • L = 116 B:  ℋ_grind has ADRS[9] = 22
#     • L = 118 B:  ℋ₊/H has ADRS[9] ∈ {2, 3, 18}
#     • L = 246 B:  Tₖ  has ADRS[9] = 4   (3 online blocks)
#     • L = 598 B:  T₊  has ADRS[9] = 17  (9 online blocks)
#     • L = 646 B:  T₀  has ADRS[9] = 1   (10 online blocks)
#   These seven place 0¹⁶ in bytes 16..31. For message hashing, ℋ_msg₀ / ℋ_msg₊
#   place pk_seed in bytes 16..31 (separating inner passes from 0¹⁶ whenever
#   pk_seed ≠ 0¹⁶), while unconditional separation—both against all L ≥ 102 B
#   ADRS calls and between ℋ_msg₀ and ℋ_msg₊ even under pk_seed = 0¹⁶ or ρ₀ = ρ₊—
#   holds at the outer SHA-256 passes: 68 B ending in 0⁴ (ℋ_msg₀) vs. 73 B ending
#   in ℓ_leaf(1) ‖ i_leaf(8) (ℋ_msg₊); PRF_msg₀ / PRF_msg₊ separate HMAC keys via
#   sk_prf ‖ 0x00⁴⁸ vs. sk_prf ‖ 0xFF⁴⁸.


def online_blocks(L: int | sp.Expr) -> sp.Expr:
    """
    Online SHA-256 compressions for a padded-midstate call of total byte length L ≥ 64
    after caching Block 1 = pk_seed ‖ 0⁴⁸:
        C_online(L) = ⌈(L + 9) / 64⌉ - 1 = ⌈(L - 55) / 64⌉
    """
    return sp.ceiling((sp.sympify(L) - 55) / 64)


def act_1_primitives_and_blocks() -> dict:
    banner("Act I — Tweakable Hash Free-Term Algebra & BIP-363 Block Calculus")
    L_sym = sp.Symbol("L", integer=True, positive=True)
    L_tail = sp.Symbol("L_tail", integer=True, positive=True)
    block_law = online_blocks(L_sym)
    show(
        "Online SHA-256 compressions C_online(L) [for L ≥ 64]",
        sp.Eq(sp.ceiling((L_sym + 9) / 64) - 1, block_law, evaluate=False),
    )

    verify_law(
        "Precondition L = 64 + L_tail (L_tail > 0) guarantees C_online(L) ≥ 1 (vs. C_online(55) = 0)",
        online_blocks(55) == 0
        and online_blocks(64) == 1
        and online_blocks(65) == 1
        and online_blocks(64 + L_tail).is_positive is True
        and all(online_blocks(v) == sp.ceiling((sp.Integer(v) + 9) / 64) - 1 for v in range(55, 195)),
    )

    lengths = (102, 116, 118, 246, 598, 646)
    expected = (1, 1, 1, 3, 9, 10)
    computed = tuple(int(online_blocks(val)) for val in lengths)
    verify_law(
        f"BIP-363 online blocks for {lengths} == {expected}",
        computed == expected,
    )
    _record_scope(locals())
    return {"block_law": block_law, "L_sym": L_sym, "L_tail": L_tail}


# =============================================================================
# Act II — Value-Committed Node Space 𝒩 & Symbolic ⊞_(ℓ,i) Operator
# =============================================================================

BOT_H = sp.Symbol("⊥")     # Out-of-band sparse empty sentinel
ZERO_16 = sp.Symbol("𝟎")   # In-band all-zero 16-byte digest zeros(16)
π_h_fn = sp.Function("πₕ")
π_v_fn = sp.Function("πᵥ")


def _is_zero_weight(v: sp.Basic) -> bool:
    return all(x == 0 for x in v) if isinstance(v, sp.Tuple) else (v == 0)


def _check_node_tuple(nd: sp.Tuple) -> sp.Tuple:
    if len(nd) != 2:
        raise ValueError(f"Node must be a 2-tuple (h, v), got length {len(nd)}")
    if nd[0] == BOT_H and not _is_zero_weight(nd[1]):
        raise ValueError("Malformed state (⊥, v ≠ 0) outside 𝒩_r")
    return nd


def Node(h: sp.Basic | str, v: sp.Basic | int) -> sp.Tuple:
    return _check_node_tuple(sp.Tuple(sp.sympify(h), sp.sympify(v)))


Ø_N = Node(BOT_H, 0)


def Ø_Nr(r: int) -> sp.Tuple:
    """Sparse empty node identity (⊥, (0, …, 0)) in product monoid 𝒩_r."""
    return Node(BOT_H, sp.Tuple(*(sp.Integer(0) for _ in range(r))))


def _v_add(v_L: sp.Basic, v_R: sp.Basic) -> sp.Basic:
    """Additive monoid sum on scalar ℤ_{≥0} or component-wise on ℤ_{≥0}^r (never Tuple concat)."""
    if isinstance(v_L, sp.Tuple) and isinstance(v_R, sp.Tuple):
        if len(v_L) != len(v_R):
            raise ValueError(f"Tuple arity mismatch in ⊞: {len(v_L)} vs. {len(v_R)}")
        return sp.Tuple(*(a + b for a, b in zip(v_L, v_R)))
    if isinstance(v_L, sp.Tuple) or isinstance(v_R, sp.Tuple):
        raise ValueError("Cannot mix scalar and tuple value spaces in ⊞")
    return v_L + v_R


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

    def __new__(cls, ℓ: sp.Basic | int, idx: sp.Basic | int, left: sp.Basic, right: sp.Basic):
        return super().__new__(cls, sp.sympify(ℓ), sp.sympify(idx), sp.sympify(left), sp.sympify(right))

    @property
    def ℓ(self) -> sp.Basic:
        return self.args[0]

    @property
    def idx(self) -> sp.Basic:
        return self.args[1]

    @property
    def left(self) -> sp.Basic:
        return self.args[2]

    @property
    def right(self) -> sp.Basic:
        return self.args[3]

    def doit(self, **hints) -> sp.Tuple | BoxPlus:
        deep = hints.get("deep", True)
        L_val = self.left.doit(**hints) if deep and hasattr(self.left, "doit") else self.left
        R_val = self.right.doit(**hints) if deep and hasattr(self.right, "doit") else self.right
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

    def _pretty(self, printer):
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

    def _latex(self, printer):
        sL = printer._print(self.left)
        if isinstance(self.left, BoxPlus):
            sL = rf"\left({sL}\right)"
        sR = printer._print(self.right)
        if isinstance(self.right, BoxPlus):
            sR = rf"\left({sR}\right)"
        return rf"{sL} \boxplus_{{{printer._print(self.ℓ)}, {printer._print(self.idx)}}} {sR}"


def boxplus_piecewise_spec(ℓ: sp.Basic, i: sp.Basic, h_L: sp.Basic, v_L: sp.Basic, h_R: sp.Basic, v_R: sp.Basic) -> sp.Tuple:
    both_empty = sp.And(sp.Eq(h_L, BOT_H), sp.Eq(v_L, 0), sp.Eq(h_R, BOT_H), sp.Eq(v_R, 0))
    return Node(
        sp.Piecewise((BOT_H, both_empty), (ℋ_node(ℓ, i, h_L, v_L, h_R, v_R), True)),
        v_L + v_R,
    )


# Proof sketch (2.1 — Inductive Global Sum & Sparse O(|𝒜|·D) Collapse):
#   By structural induction on height ℓ ∈ {0, …, D}: at ℓ = 0, πᵥ(N₀,ᵢ) = v₀,ᵢ
#   for i ∈ 𝒜 and πᵥ(⊥, 0) = 0 for i ∉ 𝒜. Since πᵥ(N_L ⊞_(ℓ,i) N_R) = πᵥ(N_L) + πᵥ(N_R)
#   and (⊥, 0) ⊞_(ℓ,i) (⊥, 0) = (⊥, 0), every subtree disjoint from 𝒜 collapses to (⊥, 0)
#   without invoking ℋ₊, yielding πᵥ(N_{D,0}) = ∑_{i∈𝒜} v₀,ᵢ in ≤ |𝒜|·D hashes.
#
# Proof sketch (2.2 — Tree-Branch Splicing Obstruction):
#   Splicing a left sub-witness from Σ_{𝒮₁} with a right sub-witness from Σ_{𝒮₂}
#   across distinct secrets or weight assignments fails at their lowest common
#   spine junction (ℓ, j) ∈ 𝒫(𝒮*): verification requires both local conservation
#   πᵥ(N_{ℓ,j}) = v_{ℓ-1,2j} + v_{ℓ-1,2j+1} and digest equality
#   πₕ(N_{ℓ,j}) = ℋ₊(ℓ, j, h_L, v_L, h_R, v_R). Even if external weights are
#   chosen to preserve V_total, any altered child digest or weight propagates
#   injectively up 𝒫(𝒮*) to ĥ_{D,0} ≠ h_{D,0} unless ℋ₊ is inverted.


def act_2_value_committed_algebra() -> dict:
    banner("Act II — Value-Committed Node Space 𝒩 & Symbolic ⊞_(ℓ,i)")
    ℓ, i, ℓ_1, i_1, ℓ_2, i_2 = sp.symbols("ℓ i ℓ₁ i₁ ℓ₂ i₂", integer=True, nonnegative=True)
    h_L, h_R = sp.symbols("h_L h_R")
    v_L, v_R = sp.symbols("v_L v_R", integer=True, nonnegative=True)
    N_L, N_R = Node(h_L, v_L), Node(h_R, v_R)

    spec = boxplus_piecewise_spec(ℓ, i, h_L, v_L, h_R, v_R)
    show("Piecewise ⊞_(ℓ,i) digest πₕ", spec[0])
    show("Piecewise ⊞_(ℓ,i) balance πᵥ", spec[1])

    # Verify exact boundary equivalence between boxplus_piecewise_spec and BoxPlus.doit()
    h_act_L = ℋ_leaf(0, 0, sp.Symbol("x₀"), 0)
    h_act_R = ℋ_leaf(0, 1, sp.Symbol("x₁"), 0)
    N_act_L, N_act_R = Node(h_act_L, 0), Node(h_act_R, 0)
    out_of_band_axioms = {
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

    verify_law("Sparse identity: (⊥, 0) ⊞_(ℓ,i) (⊥, 0) == (⊥, 0)", BoxPlus(ℓ, i, Ø_N, Ø_N).doit() == Ø_N)
    verify_law(
        "Dense in-band 𝟎 = zeros(16) is NOT short-circuited: (𝟎, 0) ⊞ (𝟎, 0) == (ℋ₊(..., 𝟎, 0, 𝟎, 0), 0) ≠ (⊥, 0)",
        BoxPlus(ℓ, i, Node(ZERO_16, 0), Node(ZERO_16, 0)).doit() == Node(ℋ_node(ℓ, i, ZERO_16, 0, ZERO_16, 0), 0)
        and BoxPlus(ℓ, i, Node(ZERO_16, 0), Node(ZERO_16, 0)).doit() != Ø_N,
    )
    verify_law(
        "Additive value commutativity: πᵥ(N_L ⊞ N_R) == πᵥ(N_R ⊞ N_L)",
        sp.simplify(π_v(BoxPlus(ℓ, i, N_L, N_R)) - π_v(BoxPlus(ℓ, i, N_R, N_L))) == 0,
    )
    eq_sub = {h_R: h_L, v_R: v_L}
    verify_law(
        "Order non-commutativity (under N_L ≠ N_R) vs. symmetry at N_L == N_R",
        π_h(BoxPlus(ℓ, i, N_L, N_R)) != π_h(BoxPlus(ℓ, i, N_R, N_L))
        and π_h(BoxPlus(ℓ, i, N_L, N_R)).subs(eq_sub) == π_h(BoxPlus(ℓ, i, N_R, N_L)).subs(eq_sub),
    )
    verify_law(
        "Coordinate separation (under (ℓ₁,i₁)≠(ℓ₂,i₂), active) vs. empty invariance at (⊥,0)",
        π_h(BoxPlus(ℓ_1, i_1, N_L, N_R)) != π_h(BoxPlus(ℓ_2, i_2, N_L, N_R))
        and π_h(BoxPlus(ℓ_1, i_1, Ø_N, Ø_N)) == π_h(BoxPlus(ℓ_2, i_2, Ø_N, Ø_N)) == BOT_H,
    )

    bad_bot_rejected = False
    try:
        Node(BOT_H, 1)
    except ValueError:
        bad_bot_rejected = True
    bad_arity_rejected = False
    try:
        π_v(sp.Tuple(1, 2, 3))
    except ValueError:
        bad_arity_rejected = True
    verify_law("Malformed node guards reject (⊥, 1) and 3-tuple projections via ValueError", bad_bot_rejected and bad_arity_rejected)

    # Symbolic Symbol operands degrade safely into πₕ / πᵥ functions without crashing
    sym_L, sym_R = sp.symbols("A_sym B_sym")
    sym_box = BoxPlus(ℓ - 1, 2 * i + 1, sym_L, sym_R)
    verify_law(
        "Symbolic Symbol operands in BoxPlus project safely via πᵥ and πₕ",
        π_v(sym_box) == π_v_fn(sym_L) + π_v_fn(sym_R) and π_h(sym_box) == π_h_fn(sym_box),
    )

    # Zero-weight projection restricted to dense active nodes matches BIP-363 Merkle fold
    zero_proj = BoxPlus(ℓ, i, Node(h_L, 0), Node(h_R, 0)).doit()
    verify_law("Zero-weight dense projection (v ≡ 0 ↦ BIP-363 Merkle fold): πᵥ == 0", π_v(zero_proj) == 0)
    _record_scope(locals())
    return {"sparse_tree_expr": sparse_tree_expr, "sym_box": sym_box, "spec": spec}


# =============================================================================
# Act III — Topology of a Slice: 𝒫(𝒮), ∂𝒮, 𝒰(𝒮) & Global Conservation
# =============================================================================

# Proof sketch (3.1 — Exact 3-Way Partition 𝒯_D = 𝒫(𝒮) ⊔ ∂𝒮 ⊔ 𝒰(𝒮) & Antichain Cut):
#   For non-empty 𝒮 ⊆ {0, …, 2^D - 1}, the root (D, 0) ∈ 𝒫(𝒮). Take any (ℓ', j') ∉ 𝒫(𝒮)
#   and walk upward to its first ancestor (ℓ + 1, p) ∈ 𝒫(𝒮). Its child (ℓ, s) along that
#   path satisfies (ℓ, s) ∉ 𝒫(𝒮) while sibling (ℓ, s ⊕ 1) ∈ 𝒫(𝒮), so (ℓ, s) ∈ ∂𝒮.
#   Because every proper ancestor of (ℓ, s) lies in 𝒫(𝒮) and 𝒫(𝒮) ∩ ∂𝒮 = ∅, no node
#   in ∂𝒮 is an ancestor of another (∂𝒮 is a strict antichain). Hence (ℓ', j') belongs
#   uniquely to ∂𝒮 (if ℓ' = ℓ) or 𝒰(𝒮) (if ℓ' < ℓ), and the leaf intervals
#   {[s·2^ℓ, (s+1)·2^ℓ) : (ℓ, s) ∈ ∂𝒮} partition {0, …, 2^D - 1} \ 𝒮.
#
# Proof sketch (3.2 — Upper-Spine Coalescence: Shared Tree vs. Disjoint Forest):
#   Whenever two slice leaves i, i' ∈ 𝒮 share a (D - ℓ)-bit prefix (⌊i/2^ℓ⌋ = ⌊i'/2^ℓ⌋ = j)
#   and split at height ℓ - 1, both children (ℓ - 1, 2j) and (ℓ - 1, 2j + 1) lie in 𝒫(𝒮),
#   removing both from ∂𝒮 (as in PORS / Merkle multiproofs). In FORS, placing each of the
#   k leaves in a separate height-a subtree keeps paths disjoint until Tₖ, fixing |∂𝒮| = k·a.
#
# Proof sketch (3.3 — Zero Preimage Leakage of 𝒰(𝒮), Balance Exposure & Dual Guard):
#   Every hidden leaf u ∉ 𝒮 lies beneath a unique frontier root (ℓ, s) ∈ ∂𝒮 behind
#   ℓ + 1 ≥ 1 nested evaluations of ℋ₊ and ℋ₀, so PRF(sk, u) lies outside the
#   forward Dolev–Yao closure of Σ_𝒮 (though frontier node weights πᵥ(N_{ℓ,s}) = v_{ℓ,s}
#   intentionally expose aggregate co-slice subtree sums unless blinded). Balancing
#   an inflated weight +Δ against a negative frontier weight -Δ < 0 preserves ∑ v = V_total,
#   but fails both the domain check v_{ℓ,s} ∈ ℤ_{≥0} and digest binding inside ℋ₊.


def sib(j: sp.Basic) -> sp.Expr:
    """Algebraic sibling involution j ⊕ 1 = j + 1 - 2·(j mod 2) on ℤ_{≥0}."""
    return j + 1 - 2 * sp.Mod(j, 2)


def tree_coords(D: int) -> sp.FiniteSet:
    return sp.FiniteSet(*(
        sp.Tuple(sp.Integer(ℓ), sp.Integer(i))
        for ℓ in range(D + 1)
        for i in range(2 ** (D - ℓ))
    ))


def _dolev_yao_exposed(obj: object) -> set[sp.Basic]:
    """
    Collect all terms extractable under forward-only Dolev–Yao access and iterative
    linear/scalar cancellation over exposed containers (dict, list, tuple, set, sp.Tuple,
    sp.FiniteSet), without inverting uninterpreted primitives (ℋ₀, ℋ₊, PRF, ...).
    """
    exposed: set[sp.Basic] = set()

    def _walk(item: object) -> None:
        if isinstance(item, dict):
            for k_it, v_it in item.items():
                _walk(k_it)
                _walk(v_it)
        elif isinstance(item, (list, tuple, set, frozenset, sp.Tuple, sp.FiniteSet)):
            for elem in item:
                _walk(elem)
        elif isinstance(item, sp.Basic):
            exposed.add(item)

    _walk(obj)
    changed = True
    while changed:
        changed = False
        for term in list(exposed):
            if term.is_Add or term.is_Mul:
                unknown = [arg for arg in term.args if arg.free_symbols and arg not in exposed]
                if len(unknown) <= 1:
                    for arg in term.args:
                        if arg not in exposed:
                            exposed.add(arg)
                            changed = True
    return exposed


def act_3_slice_topology_and_conservation() -> dict:
    banner("Act III — Slice Topology 𝒫(𝒮), ∂𝒮, 𝒰(𝒮) & Global Conservation")
    m = sp.Symbol("m", integer=True, nonnegative=True)
    verify_law("Sibling involution (even): sib(2m) == 2m + 1", sp.simplify(sib(2 * m) - (2 * m + 1)) == 0)
    verify_law("Sibling involution (odd):  sib(2m + 1) == 2m", sp.simplify(sib(2 * m + 1) - 2 * m) == 0)

    D = 3
    sk = sp.Symbol("sk")
    𝒜 = {1, 3, 6}
    𝒮 = {1, 6}
    sub = lambda n: str(n).translate(str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉"))

    # Construct symbolic sparse tree of depth D = 3
    nodes: dict[tuple[int, int], sp.Tuple] = {}
    secrets: dict[int, sp.Basic] = {}
    for i_idx in range(2 ** D):
        if i_idx in 𝒜:
            xᵢ = PRF(sk, sp.Integer(i_idx))
            v_leaf = sp.Symbol(f"v₀,{sub(i_idx)}", integer=True, nonnegative=True)
            nodes[(0, i_idx)] = Node(ℋ_leaf(0, i_idx, xᵢ, v_leaf), v_leaf)
            secrets[i_idx] = xᵢ
        else:
            nodes[(0, i_idx)] = Ø_N

    for ℓ_val in range(1, D + 1):
        for j_val in range(2 ** (D - ℓ_val)):
            nodes[(ℓ_val, j_val)] = BoxPlus(
                ℓ_val, j_val, nodes[(ℓ_val - 1, 2 * j_val)], nodes[(ℓ_val - 1, 2 * j_val + 1)]
            ).doit()

    root_C = nodes[(D, 0)]
    show("Public root weight V_total = πᵥ(N₃,₀)", π_v(root_C))

    # Partition 𝒯_D into 𝒫(𝒮), ∂𝒮, 𝒰(𝒮)
    𝒫_𝒮 = sp.FiniteSet(*(
        sp.Tuple(sp.Integer(ℓ_val), sp.Integer(i_val // (2 ** ℓ_val)))
        for i_val in 𝒮
        for ℓ_val in range(D + 1)
    ))
    δ𝒮_coords = []
    for coord in 𝒫_𝒮:
        ℓ_val, j_val = int(coord[0]), int(coord[1])
        if ℓ_val < D:
            sib_coord = sp.Tuple(sp.Integer(ℓ_val), sp.Integer(j_val ^ 1))
            if sib_coord not in 𝒫_𝒮:
                δ𝒮_coords.append(sib_coord)
    δ𝒮_set = sp.FiniteSet(*δ𝒮_coords)
    𝒰_𝒮 = sp.FiniteSet(*(
        sp.Tuple(sp.Integer(ℓ_sub), sp.Integer(j_sub))
        for coord in δ𝒮_set
        for ℓ_sub in range(int(coord[0]))
        for j_sub in range(
            int(coord[1]) * (2 ** (int(coord[0]) - ℓ_sub)),
            (int(coord[1]) + 1) * (2 ** (int(coord[0]) - ℓ_sub)),
        )
    ))
    𝒯_D = tree_coords(D)

    verify_law("Disjointness: 𝒫(𝒮) ∩ ∂𝒮 == ∅", 𝒫_𝒮.intersect(δ𝒮_set) == sp.EmptySet)
    verify_law("Disjointness: 𝒫(𝒮) ∩ 𝒰(𝒮) == ∅", 𝒫_𝒮.intersect(𝒰_𝒮) == sp.EmptySet)
    verify_law("Disjointness: ∂𝒮 ∩ 𝒰(𝒮) == ∅", δ𝒮_set.intersect(𝒰_𝒮) == sp.EmptySet)
    verify_law("Completeness: 𝒫(𝒮) ⊔ ∂𝒮 ⊔ 𝒰(𝒮) == 𝒯_3", sp.Union(𝒫_𝒮, δ𝒮_set, 𝒰_𝒮) == 𝒯_D)

    # Build both actual Dolev–Yao proof Σ_𝒮 and opaque symbolic frontier
    real_frontier = {(int(c[0]), int(c[1])): nodes[(int(c[0]), int(c[1]))] for c in δ𝒮_set}
    actual_sigma_S = {
        "leaked_leaves": {i_val: (secrets[i_val], nodes[(0, i_val)][1]) for i_val in 𝒮 if i_val in 𝒜},
        "frontier": real_frontier,
    }
    hidden_prf = PRF(sk, sp.Integer(3))
    dy_exposed = _dolev_yao_exposed(actual_sigma_S)
    verify_law(
        "Non-vacuous preimage hiding: PRF(sk, 3) is inside frontier (1, 1) hash yet unexposed",
        (hidden_prf in real_frontier[(1, 1)][0].atoms(PRF))
        and (hidden_prf not in dy_exposed)
        and all(not nd[1].atoms(PRF) for nd in real_frontier.values())
        and (π_v(real_frontier[(1, 1)]) == nodes[(0, 3)][1]),
    )

    opaque_frontier = {
        (int(c[0]), int(c[1])): Node(
            sp.Symbol(f"ĥ{sub(int(c[0]))},{sub(int(c[1]))}"),
            sp.Symbol(f"ṽ{sub(int(c[0]))},{sub(int(c[1]))}", integer=True, nonnegative=True),
        )
        for c in δ𝒮_set
    }

    def reconstruct(frontier_map: dict[tuple[int, int], sp.Tuple]) -> tuple[dict, bool]:
        recon = {}
        ok = all(nd[1].is_nonnegative is True for nd in frontier_map.values())
        for i_val in 𝒮:
            if i_val in 𝒜:
                v_i = nodes[(0, i_val)][1]
                ok = ok and (v_i.is_nonnegative is True)
                recon[(0, i_val)] = Node(ℋ_leaf(0, i_val, secrets[i_val], v_i), v_i)
            else:
                recon[(0, i_val)] = Ø_N
        for ℓ_val in range(1, D + 1):
            for c in 𝒫_𝒮:
                if int(c[0]) == ℓ_val:
                    j_val = int(c[1])
                    L_k, R_k = (ℓ_val - 1, 2 * j_val), (ℓ_val - 1, 2 * j_val + 1)
                    L_nd = recon[L_k] if L_k in recon else frontier_map[L_k]
                    R_nd = recon[R_k] if R_k in recon else frontier_map[R_k]
                    recon[(ℓ_val, j_val)] = BoxPlus(ℓ_val, j_val, L_nd, R_nd).doit()
        return recon, ok

    recon_op, ok_op = reconstruct(opaque_frontier)
    slice_sum = sum((nodes[(0, i_val)][1] for i_val in 𝒮), sp.Integer(0))
    frontier_op_sum = sum((nd[1] for nd in opaque_frontier.values()), sp.Integer(0))
    show("Opaque slice conservation πᵥ(Ñ₃,₀)", sp.Eq(sp.Symbol("V_slice") + sp.Symbol("V_∂𝒮"), π_v(recon_op[(D, 0)]), evaluate=False))
    verify_law("Opaque conservation holds symbolically", ok_op and sp.simplify(π_v(recon_op[(D, 0)]) - slice_sum - frontier_op_sum) == 0)

    recon_real, ok_real = reconstruct(real_frontier)
    verify_law("Completeness: reconstructed Ñ₃,₀ == C", ok_real and recon_real[(D, 0)] == root_C)

    # Anti-inflation rejection with negative balancing -Δ_neg (using in-band digest ZERO_16)
    Δ_neg = sp.Symbol("Δ_neg", integer=True, positive=True)
    f_keys = sorted(real_frontier.keys())
    bad_frontier = dict(real_frontier)
    k0, k1 = f_keys[0], f_keys[1]
    bad_frontier[k0] = Node(ZERO_16, -Δ_neg)
    k1_h = ZERO_16 if real_frontier[k1][0] == BOT_H else real_frontier[k1][0]
    bad_frontier[k1] = Node(k1_h, real_frontier[k1][1] + real_frontier[k0][1] + Δ_neg)
    recon_bad, ok_bad = reconstruct(bad_frontier)
    verify_law(
        "Anti-inflation: negative weight (-Δ_neg) fails v ≥ 0 AND root digest",
        (not ok_bad) and sp.simplify(π_v(recon_bad[(D, 0)]) - π_v(root_C)) == 0 and π_h(recon_bad[(D, 0)]) != π_h(root_C),
    )
    _record_scope(locals())
    return {"𝒫_𝒮": 𝒫_𝒮, "δ𝒮": δ𝒮_set, "𝒰_𝒮": 𝒰_𝒮, "opaque_frontier": opaque_frontier, "root_C": root_C}


# =============================================================================
# Act IV — Unary Chains & Antichain Obstructions (WOTS+C vs. WOTS-TW)
# =============================================================================

# Proof sketch (4.1 — Generating-Function Cardinality, Grinding Rate & UInt16 Exhaustion):
#   Valid constant-sum slices d ∈ {0, …, 15}³² with ∑_{i=0}^{31} dᵢ = 240 are counted by
#     N₂₄₀ = [z²⁴⁰] (∑_{m=0}^{15} z^m)³² = ∑_{j=0}^{15} (-1)^j C(32, j) C(271 - 16j, 31) ≈ 2¹²¹·⁹⁶²⁷
#   out of 16³² = 2¹²⁸ digests. A uniform ℋ_grind trial hits ∑ dᵢ = 240 with probability
#   N₂₄₀ / 2¹²⁸ ≈ 2⁻⁶·⁰³⁷³ (≈ 65.68 expected trials; failing across all 65,536 UInt16 counters
#   with exact probability (1 - N₂₄₀/2¹²⁸)⁶⁵⁵³⁶ ≈ 2⁻¹⁴⁵⁰·⁷), while matching any specific
#   observed codeword y ∈ {0, …, 15}³² still occurs with probability 2⁻¹²⁸.
#
# Proof sketch (4.2 — Verification Work Variance of WOTS-TW vs. Fixed-Work WOTS+C):
#   For message nibble sum W = ∑_{i=0}^{31} dᵢ ∈ [0, 480], WOTS-TW appends 3 base-16
#   checksum digits C_tw = 480 - W = 256·c₀ + 16·c₁ + c₂ (c₀ ∈ {0, 1}, c₁, c₂ ∈ {0..15}),
#   requiring (480 - W) + (45 - c₀ - c₁ - c₂) ∈ [45, 510] verifier ℋ_chain calls (attaining
#   45 on W ∈ {465..480} and 510 at W = 0, C_tw = (1, 14, 0)₁₆). WOTS+C omits the 3 checksum
#   chains (saving 48 B) and fixes verifier chain work identically at ∑ (15 - dᵢ) = 480 - 240 = 240.
#
# Proof sketch (4.3 — Two-Time Reuse Collapse q = 2 on a Single WOTS+C Leaf):
#   Revealing two distinct constant-sum slices d⁽¹⁾ ≠ d⁽²⁾ (∑ d⁽¹⁾ᵢ = ∑ d⁽²⁾ᵢ = 240)
#   on the same WOTS+C leaf exposes chain states at the coordinate-wise meet
#   ḏᵢ = min(d⁽¹⁾ᵢ, d⁽²⁾ᵢ) = (d⁽¹⁾ ∧ d⁽²⁾)ᵢ. Because d⁽¹⁾ ≠ d⁽²⁾ have equal sums,
#   at least one coordinate satisfies ḏ_{i*} < d⁽¹⁾_{i*}, yielding positive slack
#   σ = 240 - ∑_{i=0}^{31} ḏᵢ ≥ 1. By pigeonhole over [0, 15]³², ∑ ḏᵢ ≤ 239 means at
#   most ⌊239/15⌋ = 15 coordinates saturate at 15, leaving ≥ 17 coordinates ≤ 14 and
#   hence ≥ 15 brand-new valid constant-sum-240 codewords inside {d* ≥ ḏ} ∩ [0, 15]³².
#   (Worst-case σ = 1 leaves ~2¹²³·⁹ ℋ_grind cost, whereas typical random q = 2 reuse
#   has E[σ] ≈ 84.5 spanning ~2⁸⁹·⁴ codewords and collapsing median grind cost to ~2³⁸·⁶.)


def chain_iter(x0: sp.Basic, chain_idx: sp.Basic | int, start: int, steps: int) -> sp.Basic:
    """
    Coordinate- and step-tweaked Winternitz chain segment C_c(start -> start + steps):
        x^{(start + steps)} = ℋ_chain(c, start + steps - 1, … ℋ_chain(c, start, x^{(start)}))
    """
    state = x0
    for step in range(start, start + steps):
        state = ℋ_chain(sp.sympify(chain_idx), sp.Integer(step), state)
    return state


def act_4_unary_chain_antichains() -> dict:
    banner("Act IV — Unary Chains & Antichain Obstructions (WOTS+C vs. WOTS-TW)")
    K_chain = sp.Symbol("K", integer=True, positive=True)
    W_const = sp.Symbol("W", integer=True, nonnegative=True)
    i_idx = sp.Idx("i", (0, K_chain - 1))
    d = sp.IndexedBase("d")
    d_star = sp.IndexedBase("d*")

    # General constant-sum difference identity
    sum_diff = sp.Sum(d_star[i_idx] - d[i_idx], (i_idx, 0, K_chain - 1))
    sum_split = sp.Sum(d_star[i_idx], (i_idx, 0, K_chain - 1)) - sp.Sum(d[i_idx], (i_idx, 0, K_chain - 1))
    verify_law("Constant-sum difference: ∑ (d*[i] - d[i]) == ∑ d*[i] - ∑ d[i]", sp.simplify(sum_diff.doit() - sum_split) == 0)
    verify_law(
        "When ∑ d*[i] == ∑ d[i] == W: ∑ (d*[i] - d[i]) == 0",
        sp.simplify(sum_split.subs({sp.Sum(d_star[i_idx], (i_idx, 0, K_chain - 1)): W_const, sp.Sum(d[i_idx], (i_idx, 0, K_chain - 1)): W_const})) == 0,
    )

    # WOTS+C forward-only contradiction (k = 32, W = 240)
    ε = sp.Symbol("ε", integer=True, nonnegative=True)
    deltas = [1 + ε] + [sp.Symbol(f"δ_{j}", integer=True, nonnegative=True) for j in range(1, 32)]
    total_delta = sum(deltas)
    verify_law(
        "WOTS+C antichain: forward-only d* ≠ d gives ∑ δᵢ > 0 (contradicting ∑ δᵢ = 0)",
        total_delta.is_positive is True and sp.Eq(total_delta, 0) == sp.false,
    )

    # Zero-variance verifier work on WOTS+C
    i32 = sp.Idx("i", (0, 31))
    work_expr = sp.Sum(15 - d[i32], (i32, 0, 31)).doit()
    sum_d_32 = sp.Sum(d[i32], (i32, 0, 31)).doit()
    fixed_work = work_expr.subs(sum_d_32, 240)
    verify_law("WOTS+C zero-variance verifier work: ∑_{i=0}^{31} (15 - d[i]) == 240", fixed_work == 240)

    # Symbolic generating function & exact inclusion–exclusion N_240 check
    z = sp.Symbol("z")
    gf_wots_c = ((1 - z ** 16) / (1 - z)) ** 32
    show("WOTS+C generating function P_WOTS+C(z)", gf_wots_c)
    N_240 = sum((-1) ** j * sp.binomial(32, j) * sp.binomial(271 - 16 * j, 31) for j in range(16))
    verify_law("Exact inclusion–exclusion 2¹²¹ < N₂₄₀ < 2¹²² (~65.68 expected trials)", 2 ** 121 < N_240 < 2 ** 122)
    exhaust_log2 = (65536 * sp.log(1 - sp.Rational(N_240, 2 ** 128), 2)).evalf(25)
    verify_law("Exact UInt16 grind exhaustion (1 - p)⁶⁵⁵³⁶ ≈ 2⁻¹⁴⁵⁰·⁷ ∈ (2⁻¹⁴⁵¹, 2⁻¹⁴⁵⁰)", -1451 < exhaust_log2 < -1450)

    # WOTS-TW checksum antichain contradiction
    γ_0, γ_1, γ_2 = sp.symbols("γ₀ γ₁ γ₂", integer=True, nonnegative=True)
    checksum_delta = 256 * γ_0 + 16 * γ_1 + γ_2
    verify_law(
        "WOTS-TW checksum antichain: forward-only checksum (≥ 0) ≠ -∑ δᵢ (< 0)",
        checksum_delta.is_nonnegative is True and (-total_delta).is_negative is True and sp.Eq(checksum_delta, -total_delta) == sp.false,
    )

    # Step-indexed & chain-tweaked Winternitz cocycle checks
    x_0, c, c_1, c_2 = sp.symbols("x₀ c c₁ c₂")
    verify_law(
        "Tweaked Winternitz cocycle: C_c(4→11)(C_c(0→4)(x₀)) == C_c(0→11)(x₀)",
        chain_iter(chain_iter(x_0, c, 0, 4), c, 4, 7) == chain_iter(x_0, c, 0, 11),
    )
    verify_law(
        "Step & chain non-shiftability: C_c(0→7)(C_c(0→4)(x₀)) ≠ C_c(0→11)(x₀) and c₁ ≠ c₂",
        chain_iter(chain_iter(x_0, c, 0, 4), c, 0, 7) != chain_iter(x_0, c, 0, 11)
        and chain_iter(x_0, c_1, 0, 4) != chain_iter(x_0, c_2, 0, 4),
    )
    _record_scope(locals())
    return {"gf_wots_c": gf_wots_c, "N_240": N_240, "z": z}


# =============================================================================
# Act V — Self-Describing FXMSS Topologies (UXMSS ∪ BXMSS)
# =============================================================================

# Proof sketch (5.1 — Monotonic Wire-Length Separation & Compressions-per-Byte Bound):
#   Across all leaf depths Δ = 255 - ℓ_leaf ∈ {1, …, 255}, stateful wire length
#   Size_SF(Δ) = 531 + 16·Δ + ⌈min(Δ, 32)/8⌉ increases strictly from 548 B (Δ = 1)
#   to 4,615 B (Δ = 255) < 5,777 B = Size_SL, separating stateful and stateless
#   signatures by both indicator byte (ℓ_leaf < 255 vs. 255) and total length.
#   Stateful verification uses Cost_SF(Δ) = 240 + 1 + 9 + 4 + Δ = 254 + Δ ∈ [255, 509]
#   SHA-256 compressions (assuming |M| = 32 B, empty ctx, and cached pk_seed‖0⁴⁸
#   midstate; without that midstate, 240 F + 1 ℋ_grind + 1 T₊ + Δ ℋ_fx calls add
#   +(242 + Δ) compressions, and len(ctx) = 255 adds +4), attaining its global
#   per-byte maximum at Δ = 1: 255 / 548 ≈ 0.4653 C/B.
#
# Proof sketch (5.2 — Cross-Shape Seed Isolation at Maximum-Overlap Leaf (254, 1)):
#   Among the 287 prescribed FXMSS geometries (UXMSS depths 1..255, BXMSS depths 1..32),
#   leaf coordinate (ℓ, i) = (254, 1) is occupied by 256 shapes (every UXMSS(d) at
#   ctr = 0 and BXMSS(1) at ctr = 1). Embedding (shape, depth) inside signer-only
#   WotsCPrf derives independent leaf keys and roots ρ₊,₁ ≠ ρ₊,₂; hashing
#   ρ₊ (alongside ρ₀) inside ℋ_msg₊(R, pk_seed, ρ₊, ρ₀, ℓ, i, M) then separates
#   ℋ_grind inputs without exposing (shape, depth) to the shape-agnostic verifier.


D_FX = 255


def fxmss_climb(pk_seed: sp.Basic, ℓ_leaf: int, idx_leaf: int, leaf_pk: sp.Basic, auth: list[sp.Basic]) -> sp.Basic:
    """Shape-agnostic BIP-363 FXMSS verifier: zero shape/depth inputs."""
    assert 0 <= ℓ_leaf < D_FX
    assert 0 <= idx_leaf < (1 << min(D_FX - ℓ_leaf, 32))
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


def act_5_fxmss_self_describing_trees() -> dict:
    banner("Act V — Self-Describing FXMSS Topologies (UXMSS ∪ BXMSS)")
    Δ = sp.Symbol("Δ", integer=True, positive=True)
    size_sf = 1 + 16 + sp.ceiling(sp.Min(Δ, 32) / 8) + (2 + 32 * 16 + 16 * Δ)
    cost_sf = 240 + 1 + 9 + 4 + Δ
    show("Stateful wire size Size_SF(Δ) [bytes]", size_sf)
    show("Stateful verify cost Cost_SF(Δ) [compressions; |M|=32B, empty ctx, cached midstate]", cost_sf)

    verify_law("Size_SF(1) == 548 B and Size_SF(255) == 4615 B (< 5777 B)", size_sf.subs(Δ, 1) == 548 and size_sf.subs(Δ, 255) == 4615)
    verify_law("Cost_SF(1) == 255 and Cost_SF(255) == 509 compressions", cost_sf.subs(Δ, 1) == 255 and cost_sf.subs(Δ, 255) == 509)
    verify_law(
        "Without cached pk_seed‖0⁴⁸ midstate, Cost_SF adds +(242 + Δ) ↦ 496 + 2Δ",
        sp.simplify((cost_sf + 240 + 1 + 1 + Δ) - (496 + 2 * Δ)) == 0,
    )

    pk_seed, sk_seed, ρ_sl, R, M = sp.symbols("pk_seed sk_seed ρ₀ R M")

    def f_leaf(ℓ_v: int, i_v: int, shape: int, depth: int) -> sp.Basic:
        return T_sf(pk_seed, ℓ_v, i_v, PRF_keygen(sk_seed, pk_seed, WotsCPrf(ℓ_v, i_v, shape, depth)))

    # Symbolic UXMSS(depth=2): leaves at (254, 1), (253, 1), (253, 0)
    ux_254_1 = f_leaf(254, 1, 0, 2)
    ux_253_1 = f_leaf(253, 1, 0, 2)
    ux_253_0 = f_leaf(253, 0, 0, 2)
    ux_254_0 = ℋ_fxmss(pk_seed, 254, 0, ux_253_0, ux_253_1)
    ρ_ux2 = ℋ_fxmss(pk_seed, 255, 0, ux_254_0, ux_254_1)

    verify_law("Shape-agnostic climb verifies UXMSS(2) ctr=0 [auth len 1]", fxmss_climb(pk_seed, 254, 1, ux_254_1, [ux_254_0]) == ρ_ux2)
    verify_law("Shape-agnostic climb verifies UXMSS(2) ctr=1 [auth len 2]", fxmss_climb(pk_seed, 253, 1, ux_253_1, [ux_253_0, ux_254_1]) == ρ_ux2)
    verify_law("Shape-agnostic climb verifies UXMSS(2) ctr=2 [auth len 2]", fxmss_climb(pk_seed, 253, 0, ux_253_0, [ux_253_1, ux_254_1]) == ρ_ux2)
    verify_law(
        "Single-key leaf vs. internal node role separation at (254, 0) [sm-tcr-excl]: T₊ ≠ ℋ_fx",
        f_leaf(254, 0, 0, 2) != ux_254_0,
    )

    # Symbolic BXMSS(depth=1): leaves at (254, 0), (254, 1)
    bx_254_0 = f_leaf(254, 0, 1, 1)
    bx_254_1 = f_leaf(254, 1, 1, 1)
    ρ_bx1 = ℋ_fxmss(pk_seed, 255, 0, bx_254_0, bx_254_1)
    verify_law("Shape-agnostic climb verifies BXMSS(1) ctr=0 [auth len 1]", fxmss_climb(pk_seed, 254, 0, bx_254_0, [bx_254_1]) == ρ_bx1)
    verify_law("Shape-agnostic climb verifies BXMSS(1) ctr=1 [auth len 1]", fxmss_climb(pk_seed, 254, 1, bx_254_1, [bx_254_0]) == ρ_bx1)

    # Cross-shape seed isolation at shared coordinate (254, 1) with cross-root binding
    ux1_root = ℋ_fxmss(pk_seed, 255, 0, f_leaf(254, 0, 0, 1), f_leaf(254, 1, 0, 1))
    verify_law(
        "Cross-shape seed isolation at (254, 1): ρ₊,ux ≠ ρ₊,bx and ℋ_msg₊ diverges",
        ux1_root != ρ_bx1
        and ℋ_msg_sf(R, pk_seed, ux1_root, ρ_sl, 254, 1, M) != ℋ_msg_sf(R, pk_seed, ρ_bx1, ρ_sl, 254, 1, M),
    )
    _record_scope(locals())
    return {"size_sf": size_sf, "cost_sf": cost_sf}


# =============================================================================
# Act VI — Multi-Slice Overlap (FORS), 2⁴⁰ Hypertree & Composite SHRINCS
# =============================================================================

# Proof sketch (6.1 — FORS Independence Equality vs. PORS Negative-Association Bound):
#   After q queries revealing k leaves out of M total leaves (𝒦_q = ⋃_{t=1}^q 𝒮_t):
#   in FORS (1 leaf per tree across k independent trees of size M/k = 2^a), coverage
#   events across trees are independent, so Pr[𝒮* ⊆ 𝒦_q] = (1 - (1 - k/M)^q)^k holds
#   with exact equality (2⁻¹³⁰ at q = 1 for k = 10, a = 13). In PORS (k leaves sampled
#   without replacement from one M-leaf tree), indicator variables are negatively
#   associated, making (1 - (1 - k/M)^q)^k a strict upper bound.
#
# Proof sketch (6.2 — Poisson-Amortized Hypertree Ceiling Q = 2⁴⁰ at D_ht = 45):
#   With L_ht = 5 layers of height D_xmss = 9, the stateless hypertree addresses 2⁴⁵ FORS
#   instances (D_fors = 13, k_sub = 10). After Q signatures, multiplicity Γ on a target
#   FORS key follows Binomial(Q, 2⁻⁴⁵) ≈ Poisson(λ = Q / 2⁴⁵), giving per-ℋ_msg₀-query
#   ITSR coverage probability (so q_H offline hash trials incur advantage ≤ q_H·P_HT(Q)):
#     P_HT(Q) = ∑_{γ≥1} (λ^γ e^{-λ} / γ!)·(1 - (1 - 2⁻¹³)^γ)¹⁰ = ∑_{j=0}^{10} (-1)^j C(10, j) e^{-λ(1 - r^j)}
#   with r = 1 - 2⁻¹³. At Q = 2⁴⁰ (λ = 1/32), -log₂ P_HT(2⁴⁰) ≈ 130.24 ≥ 128 bits at 5,777 B
#   (26.46% smaller than FIPS-205 D_ht = 63, D_fors = 12, k_sub = 14 at Q = 2⁶⁴, 7,856 B);
#   pushing past the budget to Q = 2⁵⁰ (λ = 32) concentrates Γ near 32 and drops to ~78.3 bits.
#
# Proof sketch (6.3 — Cross-Root Binding, Rogue Equal-Root & Stateless-Only Lock ρ₊ = 𝟎):
#   Each path's digest commits to the opposite root via narrow cross-root binding
#   (ρ₊ inside ℋ_msg₀ and ρ₀ inside ℋ_msg₊); BIP-363 claims no BUFF properties
#   (message binding against a malicious signer is only ~2⁷⁰ compressions). Even under
#   a rogue key setting ρ₀ = ρ₊, cross-path replay fails across four barriers: indicator
#   dispatch (ℓ_leaf < 255 vs. 255), disjoint wire lengths ([548, 4615] vs. 5777),
#   distinct outer digests ℋ_msg₊ (73 B) ≠ ℋ_msg₀ (68 B), and disjoint ADRS[9] tags
#   ({16, 17, 18} vs. {0..4}). Setting ρ₊ = 𝟎 (external stateless-only PK outside
#   shrincs_keygen) makes any stateful FXMSS climb ℋ_fx(…) = 𝟎 unreachable without
#   finding a preimage of 0¹⁶ under ℋ_fx, while stateless recovery bound to (pk_seed, ρ₀, 𝟎)
#   remains valid.


def act_6_multi_slice_and_composite() -> dict:
    banner("Act VI — Multi-Slice Overlap, 2⁴⁰ Hypertree & Composite SHRINCS")
    # Set-cover knowledge union & probability bound
    𝒮_1, 𝒮_2, 𝒮_3 = sp.FiniteSet(1, 5, 10), sp.FiniteSet(2, 5, 12), sp.FiniteSet(7, 10, 14)
    𝒦_q = sp.Union(𝒮_1, 𝒮_2, 𝒮_3)
    𝒮_star = sp.FiniteSet(1, 7, 13)
    verify_law("Uncovered leaf 𝒮* \\ 𝒦₃ == {13}", (𝒮_star - 𝒦_q) == sp.FiniteSet(13))

    k_sub, M_pool, M_sub, q = sp.symbols("k M M_sub q", positive=True)
    P_cover = (1 - (1 - k_sub / M_pool) ** q) ** k_sub
    show("Multi-slice set-cover bound P_cover(k, M, q)", P_cover)
    verify_law(
        "Subtree parameterization M = k·M_sub simplifies cleanly",
        sp.simplify(P_cover.subs(M_pool, k_sub * M_sub) - (1 - (1 - 1 / M_sub) ** q) ** k_sub) == 0,
    )
    verify_law(
        "BIP-363 FORS single-query collision (k=10, M_sub=2¹³, q=1) == 2⁻¹³⁰",
        P_cover.subs({k_sub: 10, M_pool: 10 * 2 ** 13, q: 1}) == sp.Rational(1, 2 ** 130),
    )

    # Symbolic Poisson-amortized hypertree bound & finite binomial closed-form check
    Q, D_ht, D_fors = sp.symbols("Q D_ht D_fors", positive=True)
    γ = sp.Symbol("γ", integer=True, positive=True)
    λ = Q / sp.Integer(2) ** D_ht
    P_HT = sp.Sum(
        (λ ** γ * sp.exp(-λ) / sp.factorial(γ)) * (1 - (1 - sp.Integer(2) ** (-D_fors)) ** γ) ** k_sub,
        (γ, 1, sp.oo),
    )
    show("Symbolic hypertree-amortized FORS bound P_HT", P_HT)
    P_HT_shrincs = P_HT.subs({Q: sp.Integer(2) ** 40, D_ht: 45, D_fors: 13, k_sub: 10})
    show("BIP-363 SHRINCS instantiation (Q = 2⁴⁰, D_ht = 45, λ = 1/32)", P_HT_shrincs)

    r_leaf = 1 - sp.Rational(1, 2 ** 13)
    p_ht_40 = sum((-1) ** j * sp.binomial(10, j) * sp.exp(-sp.Rational(1, 32) * (1 - r_leaf ** j)) for j in range(11)).evalf(80)
    p_ht_50 = sum((-1) ** j * sp.binomial(10, j) * sp.exp(-sp.Integer(32) * (1 - r_leaf ** j)) for j in range(11)).evalf(80)
    verify_law(
        "Closed-form P_HT(2⁴⁰) < 2⁻¹²⁸ (~130.24 bits) while P_HT(2⁵⁰) > 2⁻¹²⁸ (~78.29 bits)",
        p_ht_40 < sp.Rational(1, 2 ** 128) < p_ht_50,
    )

    # Composite PK = (pk_seed, ρ₀, ρ₊) with cross-root binding
    pk_seed, ρ_sl, ρ_sf, ρ_rogue = sp.symbols("pk_seed ρ₀ ρ₊ ρ_rogue")
    R, M, idx_leaf = sp.symbols("R M i_leaf")

    PK_full = sp.Tuple(pk_seed, ρ_sl, ρ_sf)
    PK_stateless_only = sp.Tuple(pk_seed, ρ_sl, ZERO_16)
    PK_rogue = sp.Tuple(pk_seed, ρ_rogue, ρ_rogue)
    show("Composite SHRINCS public key PK", PK_full)

    def composite_accepts(
        PK_tup: sp.Tuple,
        tag: int,
        msg_digest: sp.Basic,
        computed_root: sp.Basic,
        idx: int | sp.Basic = idx_leaf,
    ) -> bool:
        p_seed, r_sl, r_sf = PK_tup
        if tag == 255:
            return msg_digest == ℋ_msg_sl(R, p_seed, r_sl, r_sf, M) and computed_root == r_sl
        if 0 <= tag < D_FX:
            return (
                msg_digest == ℋ_msg_sf(R, p_seed, r_sf, r_sl, sp.Integer(tag), sp.sympify(idx), M)
                and computed_root == r_sf
            )
        return False

    sf_md_full = ℋ_msg_sf(R, pk_seed, ρ_sf, ρ_sl, sp.Integer(254), idx_leaf, M)
    sl_md_full = ℋ_msg_sl(R, pk_seed, ρ_sl, ρ_sf, M)
    sl_md_only = ℋ_msg_sl(R, pk_seed, ρ_sl, ZERO_16, M)

    verify_law(
        "Stateful path verifies against ρ₊ (with bound tag, idx & cross-bound ρ₀)",
        composite_accepts(PK_full, 254, sf_md_full, ρ_sf) and (not composite_accepts(PK_full, 253, sf_md_full, ρ_sf)),
    )
    verify_law("Stateless path verifies against ρ₀ (with cross-bound ρ₊)", composite_accepts(PK_full, 255, sl_md_full, ρ_sl))
    verify_law(
        "Cross-root binding: mutating ρ₊ ↦ 𝟎 rejects stateless sig created for PK_full",
        not composite_accepts(PK_stateless_only, 255, sl_md_full, ρ_sl),
    )

    leaf_sym, sib_sym = sp.symbols("leaf_pk sib_254")
    climbed_root = fxmss_climb(pk_seed, 254, 1, leaf_sym, [sib_sym])
    sf_md_zero = ℋ_msg_sf(R, pk_seed, ZERO_16, ρ_sl, sp.Integer(254), sp.Integer(1), M)
    verify_law(
        "Stateless-only lock (ρ₊ = 𝟎): FXMSS climb ℋ_fx(…) ≠ 𝟎 rejects stateful, ρ₀ recovery passes",
        climbed_root != ZERO_16
        and (not composite_accepts(PK_stateless_only, 254, sf_md_zero, climbed_root, idx=1))
        and composite_accepts(PK_stateless_only, 254, sf_md_zero, ZERO_16, idx=1)
        and composite_accepts(PK_stateless_only, 255, sl_md_only, ρ_sl),
    )
    verify_law(
        "Rogue equal roots (ρ₀ = ρ₊): ℋ_msg₊ ≠ ℋ_msg₀ blocks cross-path replay in both directions",
        (not composite_accepts(PK_rogue, 255, ℋ_msg_sf(R, pk_seed, ρ_rogue, ρ_rogue, sp.Integer(254), idx_leaf, M), ρ_rogue))
        and (not composite_accepts(PK_rogue, 254, ℋ_msg_sl(R, pk_seed, ρ_rogue, ρ_rogue, M), ρ_rogue)),
    )
    _record_scope(locals())
    return {"P_HT_shrincs": P_HT_shrincs, "PK_full": PK_full}


# =============================================================================
# Act VII — Tuple Policy Trees, Native Top-Split count=0 & MPC-Free Tweaks
# =============================================================================

# Proof sketch (7.1 — Product Monoid 𝒩_r, 22 B ADRS Framing & SHA-256 Block Cost):
#   Lifting node states from scalar ℤ_{≥0} to the product monoid ℤ_{≥0}^r
#   gives 𝒩_r = ({0,1}^{8n} × ℤ_{≥0}^r) ⊔ {(⊥, 0_r)}, enforcing r simultaneous
#   non-canceling conservation laws V_𝒮^(a) + V_{∂𝒮}^(a) = V_total^(a) (a < r).
#   Inside BIP-363's cached-midstate SHA-256 framing (64 B pk_seed‖0⁴⁸ + 22 B ADRS):
#     • Packing 8-byte internal ADRS index i (while FXMSS wire leaf_index stays ≤ 32-bit),
#       2-bit child occupancy occ, and arity r fits inside 22 B ADRS; ℋ_msg₊ fixes
#       |R| = 16 B and full 32 B md (keeping ℋ_grind at 1 online block).
#     • Leaf WOTS+C compressor T₊ hashes 64 + 22 + 512 + B_v = 598 + B_v bytes;
#       since 598 + 33 + 9 = 640 ≤ 10·64, B_v ≤ 33 B (r ≤ 16 UInt16 channels = 32 B)
#       adds +0 extra SHA-256 compressions to T₊ (remaining at 9 online blocks).
#     • Parent merge ℋ₊ hashes 118 + 2·B_v bytes, taking ⌈(127 + 2·B_v)/64⌉ - 1 = 2
#       online compressions across 1 ≤ B_v ≤ 32 B (vs. 1 block for digest-only ℋ₊).
#
# Proof sketch (7.2 — Zero-ZK Coordinate Isolation, Checked UInt16 & Indicator CSV):
#   Parties coin-toss pk_seed, build local L_p-leaf FXMSS/WOTS+C subtrees over
#   assigned basis vector e_p (`0` MPC), and inspect each opaque root (h_p, V_p)
#   in the clear (`0` ZK setup proof) for V_p^(b) = 0 (b ∉ Allowed(p)). Because ℤ_{≥0}^r
#   has no non-zero additive inverses, checked per-channel sums (< 2¹⁶) block hidden
#   positive weight beneath h_p—whereas unchecked modular UInt16 arithmetic wraps via
#   v + (2¹⁶ - v) ≡ 0 (mod 2¹⁶). Evaluating quorum clauses and Mode B timelocks strictly
#   on signing-only channel sums V_sign^(p) = ∑_{u ∈ 𝒮_sign} v_u^(p) via indicators
#   𝟙[V_sign^(p) ≥ 1] and missing-signer deficit δ_α = |Q_α| - ∑_{p ∈ Q_α} 𝟙[V_sign^(p) ≥ 1]
#   blocks multi-leaf RBF self-voting, TWEAK-channel quorum spoofing, and CSV gaming;
#   optional hybrid HTLC fallbacks conjoin 𝟙[V_tweak^(g) ≥ 1] under a GLOBAL
#   cross-clause partition (⋃_α (Q_α ∪ CSV_α)) ∩ (⋃_β G_β) = ∅ so no 0-ZK party
#   can disguise a TWEAK subtree behind another clause's signer channel.
#
# Proof sketch (7.3 — BIP-363 Top-Split Native Mode A Guard & Mixed-Height Euler Law):
#   Orienting the root split N_{D,0} = N_{D-1,0} ⊞ N_{D-1,1} with multi-party policy
#   at LEFT (D-1, 0) (0-anchored indices: all nodes up to Δ ≤ 33 and left-bounded
#   subtrees up to Δ ≤ 255 satisfy BIP-363's 32-bit wire leaf_index bound i < 2³²,
#   whereas RIGHT (D-1, 1) forces i ≥ 2^(Δ-1) and caps every subtree at Δ ≤ 32) and
#   happy/tweak domain at RIGHT (D-1, 1) (UXMSS ctr = 0 slot) yields an intrinsic
#   prefix-free Euler partition 𝒯_𝒜 = 𝒫(𝒮) ⊔ ∂𝒮 ⊔ 𝒰(𝒮) with |∂𝒮| = |𝒫(𝒮)| - 2|𝒮| + 1
#   and native Mode A dispatch requiring zero extra root fields:
#     Ψ_happy ≡ ((D-1, 0) ∈ ∂𝒮) ∧ (V_{∂𝒮} = v_{D-1,0}) ∧ (|𝒮_sign| ≥ 1).
#   A rogue fallback insider under (D-1, 0) planting a 0_r leaf places (D-1, 0) ∈ 𝒫(𝒮),
#   excluding (D-1, 0) from ∂𝒮. Setting N_{D-1,1} = (⊥, 0_r) cryptographically disables
#   happy mode (`occ = (1, 0)`). Over non-canceling ℤ_{≥0}^r, (D-1, 0) ∈ ∂𝒮 implies
#   V_{∂𝒮} = v_{D-1,0} ⟺ ∀ f ∈ ∂𝒮 ∩ Subtree(D-1, 1), v_f = 0_r: thus zero-weight T₊
#   leaves under (D-1, 1) act as a 1-of-k hot/UXMSS pool, zero-weight ℋ_τ leaves act
#   as silent commitments, and nonzero-weight (τ_shift, e_gate) leaves under (D-1, 1)
#   form a strict AND conjunction requiring every nonzero gate leaf to open for happy_ok.


def is_prefix_free_coords(D_max: int, coords: list[tuple[int, int]] | set[tuple[int, int]]) -> bool:
    """Verify coordinates lie in 𝒯_{D_max} with no duplicates or ancestor-descendant pairs."""
    seen: set[tuple[int, int]] = set()
    for ℓ_c, i_c in coords:
        if not (0 <= ℓ_c <= D_max and 0 <= i_c < (1 << (D_max - ℓ_c))):
            return False
        if (ℓ_c, i_c) in seen:
            return False
        seen.add((ℓ_c, i_c))
    for ℓ_c, i_c in seen:
        for anc_ℓ in range(ℓ_c + 1, D_max + 1):
            if (anc_ℓ, i_c >> (anc_ℓ - ℓ_c)) in seen:
                return False
    return True


def dag_partition(
    D_max: int,
    terms_set: set[tuple[int, int]],
    slice_set: set[tuple[int, int]],
) -> tuple[set[tuple[int, int]], set[tuple[int, int]], set[tuple[int, int]], set[tuple[int, int]]]:
    """Exact 3-way partition 𝒯_𝒜 = 𝒫(𝒮) ⊔ ∂𝒮 ⊔ 𝒰(𝒮) above prefix-free terminals 𝒜."""
    assert is_prefix_free_coords(D_max, terms_set) and (D_max, 0) not in terms_set
    assert slice_set and slice_set.issubset(terms_set)
    𝒯_dag = {
        (ℓ_k, j_k)
        for ℓ_k in range(D_max + 1)
        for j_k in range(1 << (D_max - ℓ_k))
        if not any((anc_ℓ, j_k >> (anc_ℓ - ℓ_k)) in terms_set for anc_ℓ in range(ℓ_k + 1, D_max + 1))
    }
    𝒫_sp = {
        (ℓ_k, i_u >> (ℓ_k - ℓ_u))
        for (ℓ_u, i_u) in slice_set
        for ℓ_k in range(ℓ_u, D_max + 1)
    }
    δ𝒮_fr = {
        (ℓ_k, j_k ^ 1)
        for (ℓ_k, j_k) in 𝒫_sp
        if ℓ_k < D_max and (ℓ_k, j_k ^ 1) not in 𝒫_sp
    }
    𝒰_hd = {
        (ℓ_sub, j_sub)
        for (ℓ_sub, j_sub) in 𝒯_dag
        if any(ℓ_sub < ℓ_f and (j_sub >> (ℓ_f - ℓ_sub)) == s_f for (ℓ_f, s_f) in δ𝒮_fr)
    }
    return 𝒯_dag, 𝒫_sp, δ𝒮_fr, 𝒰_hd


def act_7_tuple_policy_trees() -> dict:
    banner("Act VII — Tuple Policy Trees, Native count=0 & MPC-Free Tweaks")
    # 1. Exact SHA-256 block calculus for T₊ (0 extra blocks up to B_v=33 B) and ℋ₊ (2 blocks)
    verify_law(
        "T₊ absorbs B_v ∈ [0, 33] B (r ≤ 16 UInt16 channels) for +0 extra blocks (= 9; B_v=34 ↦ 10)",
        all(int(online_blocks(598 + bv)) == 9 for bv in range(0, 34))
        and int(online_blocks(598 + 34)) == 10,
    )
    verify_law(
        "ℋ₊ tuple merge costs 2 online compressions across 1 ≤ B_v ≤ 32 B (B_v=33 ↦ 3)",
        all(int(online_blocks(118 + 2 * bv)) == 2 for bv in range(1, 33))
        and int(online_blocks(118 + 2 * 33)) == 3,
    )

    # 2. Checked coordinate isolation vs. unchecked UInt16 modular wraparound
    ε_iso, v_sib = sp.symbols("ε_iso v_sib", integer=True, nonnegative=True)
    verify_law(
        "Checked ℤ_{≥0} coordinate isolation vs. unchecked UInt16 wraparound (1 + 65535 ≡ 0 mod 2¹⁶)",
        (1 + ε_iso + v_sib).is_positive is True
        and sp.Eq(1 + ε_iso + v_sib, 0) == sp.false
        and ((1 + (2 ** 16 - 1)) % (2 ** 16)) == 0,
    )

    # 3. BIP-363-aligned mixed-height 4-channel policy tree (D = 3, r = 4: P₁, P₂, P₃, gate)
    #    LEFT  (2, 0) = Multi-party policy subtree (0-anchored: all nodes Δ≤33 & left-bounded Δ≤255 fit i < 2³²)
    #    RIGHT (2, 1) = count = 0 Happy & Tweak domain (BIP-363 UXMSS ctr = 0 branch, subtree Δ ≤ 32)
    D_pol, r_pol = 3, 4
    pk_seed = sp.Symbol("pk_seed")
    y_happy, τ_0, τ_shift = sp.symbols("y_happy τ₀ τ_shift")
    y_p1a, y_p1b, y_p2, y_p3 = sp.symbols("y_p1a y_p1b y_p2 y_p3")

    z4 = sp.Tuple(0, 0, 0, 0)
    e_0 = sp.Tuple(1, 0, 0, 0)
    e_1 = sp.Tuple(0, 1, 0, 0)
    e_2 = sp.Tuple(0, 0, 1, 0)
    e_3 = sp.Tuple(0, 0, 0, 1)

    # Left policy domain (2, 0): P1 has 2 RBF leaves at (0,0),(0,1); P2 at (0,2); P3 at (0,3)
    node_0_0 = Node(T_sf(pk_seed, 0, 0, y_p1a, e_0), e_0)
    node_0_1 = Node(T_sf(pk_seed, 0, 1, y_p1b, e_0), e_0)
    node_0_2 = Node(T_sf(pk_seed, 0, 2, y_p2, e_1), e_1)
    node_0_3 = Node(T_sf(pk_seed, 0, 3, y_p3, e_2), e_2)
    node_1_0 = BoxPlus(1, 0, node_0_0, node_0_1).doit()
    node_1_1 = BoxPlus(1, 1, node_0_2, node_0_3).doit()
    node_2_0 = BoxPlus(2, 0, node_1_0, node_1_1).doit()

    # Right happy/tweak domain (2, 1): variable-height happy leaf at (1, 2), silent tweak at (0, 6), Ø at (0, 7)
    node_1_2 = Node(T_sf(pk_seed, 1, 2, y_happy, z4), z4)
    node_0_6 = Node(ℋ_tweak(pk_seed, 0, 6, τ_0, z4), z4)
    node_0_7 = Ø_Nr(r_pol)
    node_1_3 = BoxPlus(1, 3, node_0_6, node_0_7).doit()
    node_2_1 = BoxPlus(2, 1, node_1_2, node_1_3).doit()

    C_root = BoxPlus(3, 0, node_2_0, node_2_1).doit()

    Ψ_fn = sp.Function("Ψ")
    Ψ_pred = sp.Eq(
        Ψ_fn(sp.Symbol("V_∂𝒮"), sp.Symbol("V_{D-1,0}"), sp.Symbol("V_sign"), sp.Symbol("V_tweak"), sp.Symbol("S_sign")),
        sp.Or(
            sp.And(sp.Symbol("(D-1,0)∈∂𝒮"), sp.Eq(sp.Symbol("V_∂𝒮"), sp.Symbol("V_{D-1,0}")), sp.Symbol("|𝒮_sign|≥1")),
            sp.And(sp.Symbol("quorum(V_sign)≥T"), sp.Symbol("gates(V_tweak)"), sp.Symbol("CSV≥step·δ_sign")),
        ),
        evaluate=False,
    )
    show("Tuple policy root weight V_total = πᵥ(N₃,₀)", π_v(C_root))
    show("Native Top-Split Policy Predicate Ψ (RIGHT happy, LEFT policy)", Ψ_pred)
    verify_law("4-channel monoid root matches V_total = (2, 1, 1, 0)", π_v(C_root) == sp.Tuple(2, 1, 1, 0))

    # 4. Exhaustive mixed-height prefix-free partition & generalized Euler identity
    𝒜_full = {(0, 0), (0, 1), (0, 2), (0, 3), (1, 2), (0, 6), (0, 7)}
    𝒜_act = [(0, 0), (0, 1), (0, 2), (0, 3), (1, 2), (0, 6)]
    euler_full_ok = True
    for mask in range(1, 1 << len(𝒜_act)):
        𝒮_sub = {𝒜_act[k_i] for k_i in range(len(𝒜_act)) if (mask >> k_i) & 1}
        𝒯_dag, 𝒫_sp, δ𝒮_fr, 𝒰_hd = dag_partition(D_pol, 𝒜_full - {(0, 7)}, 𝒮_sub)
        if not (
            𝒫_sp.isdisjoint(δ𝒮_fr)
            and 𝒫_sp.isdisjoint(𝒰_hd)
            and δ𝒮_fr.isdisjoint(𝒰_hd)
            and (𝒫_sp | δ𝒮_fr | 𝒰_hd) == 𝒯_dag
            and len(δ𝒮_fr) == len(𝒫_sp) - 2 * len(𝒮_sub) + 1
        ):
            euler_full_ok = False
            break
    verify_law(
        "Mixed-height DAG 𝒯_𝒜 partitions cleanly & satisfies |∂𝒮| = |𝒫(𝒮)| - 2|𝒮| + 1 (all 63 slices)",
        euler_full_ok and (not is_prefix_free_coords(D_pol, [(2, 0), (0, 0)])),
    )

    # 5. Symbolic tuple policy verifier checking canonical framing, native Mode A/Mode B & attack laws
    def verify_tuple_policy(
        C_target: sp.Tuple,
        sign_map: dict[tuple[int, int], tuple[sp.Basic, sp.Tuple]],
        tweak_map: dict[tuple[int, int], tuple[sp.Basic, sp.Tuple]],
        frontier_map: dict[tuple[int, int], sp.Tuple],
        *,
        csv_blocks: int = 0,
        clauses: tuple[tuple[dict[int, int], tuple[int, ...], int, int, tuple[int, ...]], ...] = (),
    ) -> bool:
        if isinstance(csv_blocks, bool) or not isinstance(csv_blocks, (int, sp.Integer)) or int(csv_blocks) < 0:
            return False
        all_sign_csv_chs: set[int] = set()
        all_tweak_chs: set[int] = set()
        for sign_w_map, tweak_req_chs, thresh_val, step_csv, csv_chs in clauses:
            s_set = set(sign_w_map)
            c_set = set(csv_chs)
            g_set = set(tweak_req_chs)
            if not all(isinstance(ch, int) and not isinstance(ch, bool) and 0 <= ch < r_pol for ch in (s_set | c_set | g_set)):
                return False
            if (
                isinstance(thresh_val, bool)
                or isinstance(step_csv, bool)
                or not isinstance(thresh_val, (int, sp.Integer))
                or not isinstance(step_csv, (int, sp.Integer))
                or int(thresh_val) < 1
                or int(step_csv) < 0
            ):
                return False
            if any(isinstance(wv, bool) or not isinstance(wv, (int, sp.Integer)) or int(wv) < 0 for wv in sign_w_map.values()):
                return False
            all_sign_csv_chs |= s_set | c_set
            all_tweak_chs |= g_set
        if all_sign_csv_chs & all_tweak_chs:
            return False
        if not sign_map:
            return False
        if set(sign_map) & set(tweak_map):
            return False
        all_coords = list(sign_map.keys()) + list(tweak_map.keys())
        if (D_pol, 0) in all_coords or not is_prefix_free_coords(D_pol, all_coords):
            return False

        𝒫_sp = {(ℓ_k, i_u >> (ℓ_k - ℓ_u)) for (ℓ_u, i_u) in all_coords for ℓ_k in range(ℓ_u, D_pol + 1)}
        expected_dS = {(ℓ_k, j_k ^ 1) for (ℓ_k, j_k) in 𝒫_sp if ℓ_k < D_pol and (ℓ_k, j_k ^ 1) not in 𝒫_sp}
        if not set(frontier_map.keys()).issubset(expected_dS):
            return False

        def _valid_vec(vt: object) -> bool:
            return (
                isinstance(vt, (tuple, sp.Tuple))
                and len(vt) == r_pol
                and all(not isinstance(x, bool) and isinstance(x, (int, sp.Integer)) and 0 <= int(x) <= 65535 for x in vt)
            )

        if not (isinstance(C_target, (tuple, sp.Tuple)) and len(C_target) == 2 and _valid_vec(C_target[1])):
            return False
        V_tot_vec = tuple(int(x) for x in C_target[1])

        recon: dict[tuple[int, int], sp.Tuple] = {}
        V_sign_acc = [0] * r_pol
        V_tweak_acc = [0] * r_pol
        V_dS_acc = [0] * r_pol

        # w_arg represents the verifier-reconstructed 32 WOTS+C chain endpoints C(d → 15)(y)
        for (ℓ_u, i_u), entry in sign_map.items():
            if not (isinstance(entry, (tuple, sp.Tuple)) and len(entry) == 2):
                return False
            w_arg, v_u = entry
            if not _valid_vec(v_u):
                return False
            recon[(ℓ_u, i_u)] = Node(T_sf(pk_seed, ℓ_u, i_u, w_arg, v_u), v_u)
            for ch in range(r_pol):
                V_sign_acc[ch] += int(v_u[ch])

        for (ℓ_t, i_t), entry in tweak_map.items():
            if not (isinstance(entry, (tuple, sp.Tuple)) and len(entry) == 2):
                return False
            τ_arg, v_t = entry
            if not _valid_vec(v_t):
                return False
            recon[(ℓ_t, i_t)] = Node(ℋ_tweak(pk_seed, ℓ_t, i_t, τ_arg, v_t), v_t)
            for ch in range(r_pol):
                V_tweak_acc[ch] += int(v_t[ch])

        for f_coord in expected_dS:
            if f_coord in frontier_map:
                nd = frontier_map[f_coord]
                if not (isinstance(nd, (tuple, sp.Tuple)) and len(nd) == 2):
                    return False
                fh, fv = nd[0], nd[1]
                if fh == BOT_H or not _valid_vec(fv):
                    return False
            else:
                nd = Ø_Nr(r_pol)
                fv = nd[1]
            recon[f_coord] = nd
            for ch in range(r_pol):
                V_dS_acc[ch] += int(fv[ch])

        for ℓ_k in range(1, D_pol + 1):
            for j_k in sorted({cj for (cl, cj) in 𝒫_sp if cl == ℓ_k}):
                if (ℓ_k, j_k) in recon:
                    continue
                L_nd = recon[(ℓ_k - 1, 2 * j_k)]
                R_nd = recon[(ℓ_k - 1, 2 * j_k + 1)]
                if any(int(L_nd[1][ch]) + int(R_nd[1][ch]) > 65535 for ch in range(r_pol)):
                    return False
                recon[(ℓ_k, j_k)] = BoxPlus(ℓ_k, j_k, L_nd, R_nd).doit()

        if recon.get((D_pol, 0)) != C_target:
            return False
        if any(V_sign_acc[ch] + V_tweak_acc[ch] + V_dS_acc[ch] != V_tot_vec[ch] for ch in range(r_pol)):
            return False

        left_pol = (D_pol - 1, 0)
        happy_ok = (left_pol in expected_dS) and (tuple(V_dS_acc) == tuple(int(x) for x in recon[left_pol][1]))
        quorum_ok = any(
            sum(w_val for ch, w_val in sign_w_map.items() if V_sign_acc[ch] >= 1) >= thresh_val
            and all(V_tweak_acc[ch] >= 1 for ch in tweak_req_chs)
            and csv_blocks >= step_csv * sum(1 for ch in set(csv_chs) if V_sign_acc[ch] == 0)
            for sign_w_map, tweak_req_chs, thresh_val, step_csv, csv_chs in clauses
        )
        return happy_ok or quorum_ok

    clauses_2of3 = (({0: 1, 1: 1, 2: 1}, (), 2, 0, ()),)
    clauses_decay = (({0: 1, 1: 1, 2: 1}, (), 2, 0, ()), ({0: 1, 1: 1, 2: 1}, (), 1, 10, (0, 1, 2)))
    clauses_htlc = (({0: 1, 1: 1, 2: 1}, (), 2, 0, ()), ({0: 1, 1: 1, 2: 1}, (3,), 1, 0, ()))
    clauses_bad = (({0: 1, 3: 1}, (3,), 1, 0, ()),)
    clauses_cross_bad = (({0: 1, 1: 1}, (), 2, 0, ()), ({1: 1}, (0,), 1, 0, ()))
    clauses_dup_csv = (({0: 1, 1: 1, 2: 1}, (), 1, 10, (0, 0, 1, 2)),)
    clauses_zero_thresh = (({0: 1, 1: 1, 2: 1}, (), 0, 0, ()),)

    # Law 1: Native Mode A happy spend (+ silent tweak reveal with omitted empty (0,7))
    verify_law(
        "Native Mode A happy spend (1,2) & silent tweak reveal (0,6) hide left policy subtree (2,0)",
        verify_tuple_policy(C_root, {(1, 2): (y_happy, z4)}, {}, {(1, 3): node_1_3, (2, 0): node_2_0}, clauses=clauses_2of3)
        and verify_tuple_policy(C_root, {(1, 2): (y_happy, z4)}, {(0, 6): (τ_0, z4)}, {(2, 0): node_2_0}, clauses=clauses_2of3),
    )

    # Law 2: Silent tweak / empty leaf non-spendability on count = 0
    verify_law(
        "ADRS & |𝒮_sign|≥1 guard: silent tweak (0,6) alone or mislabeled as SIGN fails verification",
        (not verify_tuple_policy(C_root, {}, {(0, 6): (τ_0, z4)}, {(1, 2): node_1_2, (2, 0): node_2_0}, clauses=clauses_2of3))
        and (not verify_tuple_policy(C_root, {(0, 6): (τ_0, z4)}, {}, {(1, 2): node_1_2, (2, 0): node_2_0}, clauses=clauses_2of3)),
    )

    # Law 3: MPC-free 2-of-3 fallback spend hides right happy domain (2,1)
    verify_law(
        "MPC-free 2-of-3 fallback {(0,0), (0,3)} verifies while keeping (2,1) opaque in ∂𝒮",
        verify_tuple_policy(
            C_root,
            {(0, 0): (y_p1a, e_0), (0, 3): (y_p3, e_2)},
            {},
            {(0, 1): node_0_1, (0, 2): node_0_2, (2, 1): node_2_1},
            clauses=clauses_2of3,
        ),
    )

    # Law 4: Native Top-Split blocks rogue insider planting 0_4 leaf under (2,0)
    rogue_0_0 = Node(T_sf(pk_seed, 0, 0, y_p1a, z4), z4)
    rogue_0_1 = Node(T_sf(pk_seed, 0, 1, y_p1b, sp.Tuple(2, 0, 0, 0)), sp.Tuple(2, 0, 0, 0))
    rogue_1_0 = BoxPlus(1, 0, rogue_0_0, rogue_0_1).doit()
    C_rogue = BoxPlus(3, 0, BoxPlus(2, 0, rogue_1_0, node_1_1).doit(), node_2_1).doit()
    verify_law(
        "Native Top-Split blocks Eq 4.3.4 rogue insider 0_4 leaf inside (2,0) [even at V_rogue==V_total]",
        π_v(rogue_1_0) == π_v(node_1_0)
        and not verify_tuple_policy(
            C_rogue,
            {(0, 0): (y_p1a, z4)},
            {},
            {(0, 1): rogue_0_1, (1, 1): node_1_1, (2, 1): node_2_1},
            clauses=clauses_2of3,
        ),
    )

    # Law 5: Indicator anti-self-voting & indicator-deficit CSV timelock
    conc_0_0 = Node(T_sf(pk_seed, 0, 0, y_p1a, sp.Tuple(2, 0, 0, 0)), sp.Tuple(2, 0, 0, 0))
    conc_0_1 = Node(T_sf(pk_seed, 0, 1, y_p1b, z4), z4)
    C_conc = BoxPlus(3, 0, BoxPlus(2, 0, BoxPlus(1, 0, conc_0_0, conc_0_1).doit(), node_1_1).doit(), node_2_1).doit()
    verify_law(
        "Indicator quorum blocks 2-leaf RBF self-vote & indicator CSV blocks weight-concentrated timelock",
        (not verify_tuple_policy(
            C_root,
            {(0, 0): (y_p1a, e_0), (0, 1): (y_p1b, e_0)},
            {},
            {(1, 1): node_1_1, (2, 1): node_2_1},
            clauses=clauses_2of3,
        ))
        and (not verify_tuple_policy(
            C_conc,
            {(0, 0): (y_p1a, sp.Tuple(2, 0, 0, 0))},
            {},
            {(0, 1): conc_0_1, (1, 1): node_1_1, (2, 1): node_2_1},
            csv_blocks=10,
            clauses=clauses_decay,
        ))
        and verify_tuple_policy(
            C_conc,
            {(0, 0): (y_p1a, sp.Tuple(2, 0, 0, 0))},
            {},
            {(0, 1): conc_0_1, (1, 1): node_1_1, (2, 1): node_2_1},
            csv_blocks=20,
            clauses=clauses_decay,
        )
        and verify_tuple_policy(
            C_conc,
            {(0, 0): (y_p1a, sp.Tuple(2, 0, 0, 0))},
            {},
            {(0, 1): conc_0_1, (1, 1): node_1_1, (2, 1): node_2_1},
            csv_blocks=20,
            clauses=clauses_dup_csv,
        ),
    )

    # Law 6: Mode B N_{2,1}=Ø, canonical empty-frontier elision, shifted gate & global HTLC isolation
    C_modeB = BoxPlus(3, 0, node_2_0, Ø_Nr(r_pol)).doit()
    gated_0_6 = Node(ℋ_tweak(pk_seed, 0, 6, τ_shift, e_3), e_3)
    gated_1_3 = BoxPlus(1, 3, gated_0_6, Ø_Nr(r_pol)).doit()
    gated_2_1 = BoxPlus(2, 1, node_1_2, gated_1_3).doit()
    C_gated = BoxPlus(3, 0, node_2_0, gated_2_1).doit()
    rogue_twk_0_0 = Node(ℋ_tweak(pk_seed, 0, 0, τ_shift, e_0), e_0)
    C_cross_zk = BoxPlus(3, 0, BoxPlus(2, 0, BoxPlus(1, 0, rogue_twk_0_0, node_0_1).doit(), node_1_1).doit(), node_2_1).doit()
    verify_law(
        "Canonical ∂𝒮 elision, shifted gate V_∂𝒮 = V_{2,0}, bool guards & global HTLC partition hold",
        (not verify_tuple_policy(C_modeB, {(1, 2): (y_happy, z4)}, {}, {(2, 0): node_2_0}, clauses=clauses_2of3))
        and verify_tuple_policy(C_modeB, {(0, 0): (y_p1a, e_0), (0, 2): (y_p2, e_1)}, {}, {(0, 1): node_0_1, (0, 3): node_0_3}, clauses=clauses_2of3)
        and (not verify_tuple_policy(C_gated, {(1, 2): (y_happy, z4)}, {}, {(1, 3): gated_1_3, (2, 0): node_2_0}, clauses=clauses_2of3))
        and (not verify_tuple_policy(C_gated, {(0, 0): (y_p1a, e_0)}, {(0, 6): (τ_shift, e_3)}, {(0, 1): node_0_1, (1, 1): node_1_1, (1, 2): node_1_2}, clauses=clauses_2of3))
        and verify_tuple_policy(C_gated, {(1, 2): (y_happy, z4)}, {(0, 6): (τ_shift, e_3)}, {(2, 0): node_2_0}, clauses=clauses_2of3)
        and (not verify_tuple_policy(C_gated, {(1, 2): (y_happy, z4)}, {(0, 6): (τ_shift, e_3)}, {(2, 0): node_2_0, (0, 7): Ø_Nr(r_pol)}, clauses=clauses_2of3))
        and (not verify_tuple_policy(C_gated, {(1, 2): (y_happy, z4)}, {(0, 6): (τ_shift, e_3)}, {(2, 0): sp.Integer(42)}, clauses=clauses_2of3))
        and (not verify_tuple_policy(C_root, {(1, 2): (y_happy, (True, 0, 0, 0))}, {}, {(1, 3): node_1_3, (2, 0): node_2_0}, clauses=clauses_2of3))
        and verify_tuple_policy(C_gated, {(0, 0): (y_p1a, e_0), (0, 2): (y_p2, e_1)}, {}, {(0, 1): node_0_1, (0, 3): node_0_3, (2, 1): gated_2_1}, clauses=clauses_2of3)
        and (not verify_tuple_policy(C_gated, {(0, 0): (y_p1a, e_0)}, {}, {(0, 1): node_0_1, (1, 1): node_1_1, (2, 1): gated_2_1}, clauses=clauses_htlc))
        and verify_tuple_policy(C_gated, {(0, 0): (y_p1a, e_0)}, {(0, 6): (τ_shift, e_3)}, {(0, 1): node_0_1, (1, 1): node_1_1, (1, 2): node_1_2}, clauses=clauses_htlc)
        and (not verify_tuple_policy(C_gated, {(0, 0): (y_p1a, e_0)}, {(0, 6): (τ_shift, e_3)}, {(0, 1): node_0_1, (1, 1): node_1_1, (1, 2): node_1_2}, clauses=clauses_bad))
        and (not verify_tuple_policy(C_cross_zk, {(0, 2): (y_p2, e_1)}, {(0, 0): (τ_shift, e_0)}, {(0, 1): node_0_1, (0, 3): node_0_3, (2, 1): node_2_1}, clauses=clauses_cross_bad))
        and (not verify_tuple_policy(C_gated, {(1, 2): (y_happy, z4)}, {}, {(1, 3): gated_1_3, (2, 0): node_2_0}, clauses=clauses_zero_thresh))
        and (not verify_tuple_policy(C_root, {(1, 2): (y_happy, z4)}, {}, {(1, 3): node_1_3, (2, 0): node_2_0}, csv_blocks=-1, clauses=clauses_2of3))
        and (not verify_tuple_policy(C_root, {(1, 2): (y_happy, z4)}, {}, {(1, 3): node_1_3, (2, 0): node_2_0}, csv_blocks=True, clauses=clauses_2of3)),
    )

    _record_scope(locals())
    return {"C_root": C_root, "Ψ_pred": Ψ_pred, "ε_iso": ε_iso, "v_sib": v_sib}


# =============================================================================
# Act VIII — Blinding, Reserve Sharding, 0-MPC Threshold & Watch-Only Tweaking
# =============================================================================

# Proof sketch (8.1 — Leaf Preimage & Salted Tweak Dictionary Blinding [0 MPC]):
#   Active signing leaves hash 128-bit secrets x_u = PRF(sk_p, u) (or 32 WOTS+C
#   endpoints) inside ℋ₀ / T₊, while tweak leaves hash a high-entropy view-key salt
#   κ_t = PRF(vk, k) alongside low-entropy payload m_t inside τ_t = (κ_t, m_t) under ℋ_τ.
#   For every unrevealed coordinate u ∉ 𝒮, both x_u and κ_t sit beneath ≥ 1
#   uninterpreted hash node in ∂𝒮 outside the forward Dolev–Yao closure of Σ_𝒮,
#   blocking offline dictionary guesses on payloads or small weights with 0 MPC.
#
# Proof sketch (8.2 — Partial Neighbor Hiding via Sparse Multi-Asset Sharding [0 MPC]):
#   In a multi-asset Proof-of-Reserves tree over 𝒩_r (e.g. r = 2 channels (BTC, USD)),
#   splitting neighbor balances across sparse leaves under frontier roots (ℓ, s) ∈ ∂𝒮
#   keeps every neighbor secret PRF(sk, u) ∈ 𝒰(𝒮) unexposed while exposing only coarse
#   co-slice bucket sums v_{ℓ,s} = ∑_{u ∈ Subtree(ℓ,s)} v_u on ∂𝒮. A 2-leaf frontier
#   bucket v_a + v_b = B_sum over ℤ_{≥0}^r admits ∏_{c=0}^{r-1} (B_sum^(c) + 1)
#   indistinguishable non-negative splits (hiding v_{ℓ,s} itself requires an external
#   homomorphic commitment or STARK / MPCitH range proof).
#
# Proof sketch (8.3 — O(m) Threshold Signing for Known M & Spine Coalescence [0 MPC, 0 ZK]):
#   For known message M, m parties coin-toss pk_seed and R = ⨁_{p ∈ Q} R_p via
#   commit-then-open (or local R_p) to block rushing-signer bias, graft independent
#   L_p-leaf subtrees (h_p, L_p·e_p) under left branch (D-1, 0) in O(m) subtrees (vs.
#   C(m, t) script leaves), and each active signer p ∈ Q grinds an INDEPENDENT 2-byte
#   UInt16 counter count_p for leaf (ℓ_p, i_p) (a shared counter across t ≥ 3 leaves
#   succeeds per trial only at ~2⁻⁶·⁰⁴ᵗ ≪ 2⁻¹⁶). Per BIP-363 Store-then-Sign, each
#   signer MUST durably advance/burn its leaf slot BEFORE computing its 32-chain WOTS+C
#   witness (covering crash/fault/aborted/retried sessions for M, since fresh R' ≠ R
#   yields d⁽²⁾ ≠ d⁽¹⁾). Non-signers p ∉ Q stay hidden behind ∂𝒮, while shared ancestors
#   in 𝒫(𝒮) coalesce: at depth Δ, two adjacent sibling co-signers have |𝒫(𝒮)| = Δ + 2
#   (Δ ℋ₊ merges vs. 2Δ, saving Δ merges) and |∂𝒮| = Δ - 1 (vs. 2Δ, saving Δ + 1 wire nodes).
#
# Proof sketch (8.4 — Offline Watch-Only Commitment Tweaking & Pre-Spend Blinding [0 MPC]):
#   Holding only pk_seed, opaque public subtree roots N_{D-1,0} = (h_pol, V_total) (plus
#   optional N_happy), and a shared view key vk—with every signing seed sk_p air-gapped
#   offline—a watch-only server derives per-invoice tweak τ_k = (PRF(vk, k), m_k) and
#   folds N_tweak^(k) = (ℋ_τ(pk_seed, ℓ_t, i_t, τ_k, v_k), v_k) via ⊞ into distinct
#   commitments C_k = (pk_seed, h_{D,0}^(k), V_total + v_k) (0 MPC). Hashing each root
#   into output address ℋ_addr(pk_seed, h_{D,0}^(k), V_total + v_k) hides pk_seed,
#   h_pol, and vk pre-spend (pre-spend unlinkability), and signers spend upon receiving τ_k.
#
# Proof sketch (8.5 — Post-Spend CKDpub Linkability Boundary & Hardened Root-Pool Remedy):
#   Unlike elliptic-curve CKDpub (P_k = P + t_k·G, which re-randomizes the public key
#   algebraically), spending two commitments C₁, C₂ tweaked from one static base
#   (pk_seed, N_{D-1,0}) exposes {pk_seed, h_pol} in the intersection of their
#   post-spend Dolev–Yao witness closures (linking the spends on-chain) while consuming
#   a distinct WOTS+C leaf slot per spend (q = 1 per leaf). Deriving a hardened root pool
#   {(pk_seed_k, h_{D,0}^(k), V_total^(k))} via shared view key pk_seed_k = PRF(vk, "pool", k)
#   lets all m parties in a 0-MPC deployment pre-generate independent local subtrees
#   from private sk_p without MPC (concrete ℋ₊ binds each pool's pk_seed_k midstate,
#   left implicit in BoxPlus), keeping vk hidden and symbolic witness closures disjoint—while
#   public structural constants like (ℓ, i) and V_total still require standardized shapes.


def act_8_blinding_and_derivation_laws() -> dict:
    banner("Act VIII — Blinding, Reserve Sharding, 0-MPC Threshold & Watch-Only Tweaking")
    pk_s, sk_s, vk_s, m_low = sp.symbols("pk_seed sk vk m_low")

    # 8.1 Leaf preimage & salted tweak dictionary blinding (D = 2, r = 2)
    x_0, x_1 = PRF(sk_s, sp.Integer(0)), PRF(sk_s, sp.Integer(1))
    κ_1, κ_2 = PRF(vk_s, sp.Integer(1)), PRF(vk_s, sp.Integer(2))
    v_0, v_1, z2 = sp.Tuple(1, 0), sp.Tuple(0, 1), sp.Tuple(0, 0)
    nd_0 = Node(ℋ_leaf(0, 0, x_0, v_0), v_0)
    nd_1 = Node(ℋ_leaf(0, 1, x_1, v_1), v_1)
    nd_2 = Node(ℋ_tweak(pk_s, 0, 2, sp.Tuple(κ_1, m_low), z2), z2)
    nd_2_alt = Node(ℋ_tweak(pk_s, 0, 2, sp.Tuple(κ_2, m_low), z2), z2)
    f_1_1 = BoxPlus(1, 1, nd_2, Ø_Nr(2)).doit()
    Σ_blind = {"open_0": (x_0, v_0), "frontier": {(0, 1): nd_1, (1, 1): f_1_1}}
    dy_blind = _dolev_yao_exposed(Σ_blind)
    verify_law(
        "8.1 Dictionary & salted-tweak blinding: PRF(sk,1) & PRF(vk,1) hidden behind ∂𝒮; salt separates m_low",
        (x_1 in nd_1[0].atoms(PRF))
        and (κ_1 in f_1_1[0].atoms(PRF))
        and (x_1 not in dy_blind)
        and (κ_1 not in dy_blind)
        and (m_low not in dy_blind)
        and (nd_2[0] != nd_2_alt[0]),
    )

    # 8.2 Partial neighbor hiding via multi-asset reserve sharding (r = 2: BTC, USD)
    a_0, a_1, b_0, b_1 = sp.symbols("a₀ a₁ b₀ b₁", integer=True, nonnegative=True)
    B_0, B_1 = sp.symbols("B₀ B₁", integer=True, nonnegative=True)
    v_a, v_b = sp.Tuple(a_0, a_1), sp.Tuple(b_0, b_1)
    x_2, x_3 = PRF(sk_s, sp.Integer(2)), PRF(sk_s, sp.Integer(3))
    bucket_1_1 = BoxPlus(1, 1, Node(ℋ_leaf(0, 2, x_2, v_a), v_a), Node(ℋ_leaf(0, 3, x_3, v_b), v_b)).doit()
    sol_shard = sp.linsolve([π_v(bucket_1_1)[0] - B_0, π_v(bucket_1_1)[1] - B_1], (a_0, a_1, b_0, b_1))
    show("Multi-asset PoR 2-shard frontier decomposition (a₀, a₁, b₀, b₁)", sol_shard)
    sol_tup = list(sol_shard)[0]
    dy_por = _dolev_yao_exposed({"bucket": bucket_1_1})
    dy_por_cancel = _dolev_yao_exposed({"bucket": bucket_1_1, "leak": {a_0}})
    conc_splits = sum(
        1
        for b0_val in range(6)
        for b1_val in range(6)
        if all(comp >= 0 for comp in sol_tup.subs({B_0: 3, B_1: 4, b_0: b0_val, b_1: b1_val}))
    )
    verify_law(
        "8.2 Multi-asset PoR sharding: sol_tup yields 20 splits at (3, 4); shards hidden unless linear-peeled",
        sol_tup == sp.Tuple(B_0 - b_0, B_1 - b_1, b_0, b_1)
        and {b_0, b_1}.issubset(sol_tup.free_symbols)
        and conc_splits == (3 + 1) * (4 + 1) == 20
        and (a_0 + b_0 in dy_por)
        and (a_1 + b_1 in dy_por)
        and {a_0, a_1, b_0, b_1}.isdisjoint(dy_por)
        and (b_0 in dy_por_cancel)
        and {a_1, b_1}.isdisjoint(dy_por_cancel)
        and (x_2 not in dy_por)
        and (x_3 not in dy_por),
    )

    # 8.3 O(m) threshold signing for known M, spine coalescence & non-signer hiding
    Δ_th = sp.Symbol("Δ", integer=True, positive=True)
    spine_adj = Δ_th + 2
    merges_adj = sp.simplify(spine_adj - 2)
    saved_merges = sp.simplify(2 * Δ_th - merges_adj)
    frontier_adj = sp.simplify(spine_adj - 2 * 2 + 1)
    saved_wire_nodes = sp.simplify(2 * Δ_th - frontier_adj)
    y_1, y_2, y_3 = sp.symbols("y_p1 y_p2 y_p3")
    f_p3 = BoxPlus(1, 1, Node(T_sf(pk_s, 0, 2, y_3, sp.Tuple(0, 0, 1)), sp.Tuple(0, 0, 1)), Ø_Nr(3)).doit()
    dy_2of3 = _dolev_yao_exposed({"signers": (y_1, y_2), "frontier": {(1, 1): f_p3}})
    verify_law(
        "8.3 Threshold coalescence: |∂𝒮|=Δ-1 saves Δ+1 wire nodes & Δ merges; C(20,10)=184756≫20; y_p3 hidden",
        frontier_adj == Δ_th - 1
        and saved_wire_nodes == Δ_th + 1
        and merges_adj == Δ_th
        and saved_merges == Δ_th
        and sp.binomial(20, 10) == 184756 > 20
        and (y_3 in f_p3[0].atoms(sp.Symbol))
        and (y_3 not in dy_2of3),
    )

    # 8.4 Offline watch-only commitment tweaking & pre-spend address blinding (0 sk access!)
    h_pol, h_hap = sp.symbols("h_pol h_hap")
    V_pol = sp.Tuple(sp.Symbol("V_p0", integer=True, nonnegative=True), sp.Symbol("V_p1", integer=True, nonnegative=True))
    N_pol_opq = Node(h_pol, V_pol)
    N_hap_opq = Node(h_hap, z2)
    m_inv1, m_inv2 = sp.symbols("m_inv1 m_inv2")

    def watch_only_tweak(
        pk_val: sp.Basic,
        N_pol_o: sp.Tuple,
        N_hap_o: sp.Tuple,
        vk_val: sp.Basic,
        k_val: int,
        m_pay: sp.Basic,
        v_twk: sp.Tuple,
    ) -> tuple[sp.Tuple, sp.Tuple]:
        N_twk = Node(ℋ_tweak(pk_val, 0, 6, sp.Tuple(PRF(vk_val, sp.Integer(k_val)), m_pay), v_twk), v_twk)
        N_1_3 = BoxPlus(1, 3, N_twk, Ø_Nr(2)).doit()
        N_2_1 = BoxPlus(2, 1, N_hap_o, N_1_3).doit()
        return BoxPlus(3, 0, N_pol_o, N_2_1).doit(), N_1_3

    C_inv1, _ = watch_only_tweak(pk_s, N_pol_opq, N_hap_opq, vk_s, 1, m_inv1, z2)
    C_inv2, _ = watch_only_tweak(pk_s, N_pol_opq, N_hap_opq, vk_s, 2, m_inv2, z2)
    C_inv_gate, _ = watch_only_tweak(pk_s, N_pol_opq, N_hap_opq, vk_s, 3, m_inv1, sp.Tuple(0, 1))
    addr_1 = ℋ_addr(pk_s, π_h(C_inv1), π_v(C_inv1))
    addr_2 = ℋ_addr(pk_s, π_h(C_inv2), π_v(C_inv2))
    dy_addr1 = _dolev_yao_exposed(addr_1)
    verify_law(
        "8.4 Watch-only tweak: 0 sk needed; distinct C₁≠C₂ & blinded addresses hide {pk_seed, h_pol, h_hap, vk}",
        (sk_s not in (C_inv1.atoms(sp.Symbol) | addr_1.atoms(sp.Symbol)))
        and (π_h(C_inv1) != π_h(C_inv2))
        and (addr_1 != addr_2)
        and (π_v(C_inv_gate) == sp.Tuple(V_pol[0], V_pol[1] + 1))
        and dy_addr1.isdisjoint(_dolev_yao_exposed(addr_2))
        and {pk_s, h_pol, h_hap, vk_s}.isdisjoint(dy_addr1),
    )

    # 8.5 Post-spend CKDpub witness linkage vs. hardened root-pool unlinkability
    #     Happy subtree at (1, 2) holds two distinct one-time WOTS+C slots (0, 4) and (0, 5)
    y_slot1, y_slot2 = sp.symbols("y_hap1 y_hap2")
    slot_0_4 = Node(T_sf(pk_s, 0, 4, y_slot1, z2), z2)
    slot_0_5 = Node(T_sf(pk_s, 0, 5, y_slot2, z2), z2)
    N_hap_2slot = BoxPlus(1, 2, slot_0_4, slot_0_5).doit()
    C_sub1, N_1_3_s1 = watch_only_tweak(pk_s, N_pol_opq, N_hap_2slot, vk_s, 1, m_inv1, z2)
    C_sub2, N_1_3_s2 = watch_only_tweak(pk_s, N_pol_opq, N_hap_2slot, vk_s, 2, m_inv2, z2)

    Σ_spend1 = {"pk_seed": pk_s, "leaf": (0, 4), "sig": y_slot1, "frontier": {(0, 5): slot_0_5, (1, 3): N_1_3_s1, (2, 0): N_pol_opq}}
    Σ_spend2 = {"pk_seed": pk_s, "leaf": (0, 5), "sig": y_slot2, "frontier": {(0, 4): slot_0_4, (1, 3): N_1_3_s2, (2, 0): N_pol_opq}}

    def _recon_from_happy_witness(sig_wit: dict) -> sp.Tuple:
        ℓ_cur, i_cur = sig_wit["leaf"]
        nd = Node(T_sf(sig_wit["pk_seed"], ℓ_cur, i_cur, sig_wit["sig"], z2), z2)
        while ℓ_cur < 3:
            sib = sig_wit["frontier"][(ℓ_cur, i_cur ^ 1)]
            p_ℓ, p_i = ℓ_cur + 1, i_cur >> 1
            nd = BoxPlus(p_ℓ, p_i, sib if (i_cur & 1) else nd, nd if (i_cur & 1) else sib).doit()
            ℓ_cur, i_cur = p_ℓ, p_i
        assert (ℓ_cur, i_cur) == (3, 0)
        return nd

    recon_sub1 = _recon_from_happy_witness(Σ_spend1)
    recon_sub2 = _recon_from_happy_witness(Σ_spend2)

    pool_tag = sp.Symbol("pool")

    def _build_hardened_pool(pool_idx: int) -> tuple[sp.Tuple, dict, sp.Basic]:
        pk_k = PRF(vk_s, pool_tag, sp.Integer(pool_idx))
        N_pol_k = Node(T_sf(pk_k, 2, 0, PRF_keygen(sk_s, pk_k, WotsCPrf(2, 0, 0, pool_idx)), sp.Tuple(1, 0)), sp.Tuple(1, 0))
        y_k0 = PRF_keygen(sk_s, pk_k, WotsCPrf(0, 4, 1, pool_idx))
        y_k1 = PRF_keygen(sk_s, pk_k, WotsCPrf(0, 5, 1, pool_idx))
        slot_k0 = Node(T_sf(pk_k, 0, 4, y_k0, z2), z2)
        slot_k1 = Node(T_sf(pk_k, 0, 5, y_k1, z2), z2)
        N_hap_k = BoxPlus(1, 2, slot_k0, slot_k1).doit()
        C_k, N_1_3_k = watch_only_tweak(pk_k, N_pol_k, N_hap_k, vk_s, pool_idx, m_low, z2)
        Σ_k = {"pk_seed": pk_k, "leaf": (0, 4), "sig": y_k0, "frontier": {(0, 5): slot_k1, (1, 3): N_1_3_k, (2, 0): N_pol_k}}
        return C_k, Σ_k, pk_k

    C_pool1, Σ_pool1, pk_1 = _build_hardened_pool(101)
    C_pool2, Σ_pool2, pk_2 = _build_hardened_pool(102)
    dy_pool1 = _dolev_yao_exposed(Σ_pool1)
    dy_pool2 = _dolev_yao_exposed(Σ_pool2)
    nonconst_pool1 = {t for t in dy_pool1 if t.free_symbols}
    nonconst_pool2 = {t for t in dy_pool2 if t.free_symbols}
    verify_law(
        "8.5 Witness-bound q=1 spends link {pk_seed, h_pol}; master-derived hardened pool yields ∅ leakage",
        Σ_spend1["leaf"] != Σ_spend2["leaf"]
        and recon_sub1 == C_sub1
        and recon_sub2 == C_sub2
        and _recon_from_happy_witness({**Σ_spend1, "sig": y_slot2}) != C_sub1
        and (y_slot1 not in _dolev_yao_exposed(Σ_spend2))
        and (y_slot2 not in _dolev_yao_exposed(Σ_spend1))
        and {pk_s, h_pol}.issubset(_dolev_yao_exposed(Σ_spend1) & _dolev_yao_exposed(Σ_spend2))
        and pk_1 != pk_2
        and _recon_from_happy_witness(Σ_pool1) == C_pool1
        and _recon_from_happy_witness(Σ_pool2) == C_pool2
        and {sk_s, vk_s, m_low}.issubset(C_pool1.atoms(sp.Symbol) & C_pool2.atoms(sp.Symbol))
        and {sk_s, vk_s, m_low}.isdisjoint(dy_pool1 | dy_pool2)
        and nonconst_pool1.isdisjoint(nonconst_pool2),
    )

    _record_scope(locals())
    return {
        "sol_shard": sol_shard,
        "addr_1": addr_1,
        "frontier_adj": frontier_adj,
        "saved_wire_nodes": saved_wire_nodes,
        "saved_merges": saved_merges,
    }


# =============================================================================
# Act IX — Epilogue: Classical Linear Projection vs. Post-Quantum Slice Duality
# =============================================================================

# Proof sketch (9.1 — Duality of One-Time Security (q = 1) & State-Reuse Collapse (q = 2)):
#   • Classical (Schnorr over 𝔽_p²): in the scalar / Generic Group Model (GGM) view,
#     one linear leak s = r + e·x leaves the 1D affine line {(x, s - e·x) : x ∈ 𝔽_p},
#     so any forged s* = r + e*·x = s + (e* - e)·x retains sensitivity ∂s*/∂x = e* - e ≠ 0.
#     Once public curve points (X = xG, R = rG) are published, (x, r) is uniquely pinned
#     even at q = 0 (broken by Shor's algorithm, unlike WOTS+C's quantum preimage hardness).
#     Reusing nonce r across e₁ ≠ e₂ intersects two lines at x = (s₁ - s₂)/(e₁ - e₂)
#     in deterministic O(1) time for every distinct challenge pair.
#   • Post-Quantum (WOTS+C over [0, 15]³²): one slice d⁽¹⁾ on hyperplane ∑ dᵢ = 240
#     is maximal against forward hashing ({d* ≥ d⁽¹⁾ : ∑ d*ᵢ = 240} = {d⁽¹⁾}). Reusing the
#     leaf across d⁽¹⁾ ≠ d⁽²⁾ drops known preimages to the meet ḏ = d⁽¹⁾ ∧ d⁽²⁾ with
#     slack σ = 240 - ∑ ḏᵢ ≥ 1, guaranteeing ≥ 17 unsaturated coords (≤ 14) and ≥ 15 new
#     constant-sum-240 codewords inside {d* ≥ ḏ} ∩ [0, 15]³² (worst-case σ = 1 costs
#     ~2¹²³·⁹ ℋ_grind trials; typical random reuse E[σ] ≈ 84.5 collapses cost to ~2³⁸·⁶).


def act_9_classical_vs_pq_duality() -> dict:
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

    # Symbolic WOTS+C meet slack & concrete [0, 15]³² pigeonhole forgery witness
    i_idx = sp.Idx("i", (0, 31))
    ḏ = sp.IndexedBase("ḏ")
    slack_expr = 240 - sp.Sum(ḏ[i_idx], (i_idx, 0, 31))
    show("WOTS+C q = 2 meet slack σ (where ḏᵢ = min(d⁽¹⁾ᵢ, d⁽²⁾ᵢ))", slack_expr)

    d_first = [7, 8] + [7, 8] * 15
    d_second = [6, 9] + [7, 8] * 15
    meet_vals = [min(a, b) for a, b in zip(d_first, d_second)]
    d_forge = [6, 8, 8, 8] + [7, 8] * 14
    verify_law(
        "Distinct equal-sum vectors drop meet sum < 240 (≥ 17 coords ≤ 14) & yield new forgery d_forge",
        sum(d_first) == 240
        and sum(d_second) == 240
        and (240 - sum(meet_vals)) > 0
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
        act_1_primitives_and_blocks(),
        act_2_value_committed_algebra(),
        act_3_slice_topology_and_conservation(),
        act_4_unary_chain_antichains(),
        act_5_fxmss_self_describing_trees(),
        act_6_multi_slice_and_composite(),
        act_7_tuple_policy_trees(),
        act_8_blinding_and_derivation_laws(),
        act_9_classical_vs_pq_duality(),
    ]
    checked_count = _assert_glyph_discipline(globals(), results, _DISPLAYED_EXPRS, _SCOPES)
    banner(f"Summary — All 9 Acts & {checked_count} Distinct Symbol/Function Names Verified")


if __name__ == "__main__":
    main()
