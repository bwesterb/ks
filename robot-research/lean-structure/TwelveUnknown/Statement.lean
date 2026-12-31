import TwelveUnknown.Angles

/-! # At most twelve unknown rays: the statements (math-model 072g and 072h)

`x : V → E` is a Kochen-Specker system in space, `E = ℝ³`: finitely many rays, given by nonzero vectors, no two on one line, that cannot be coloured
(`TriangleRules.IsKS`; colouring: no two rays at a right angle are both 1, every base has a 1).  `IsSmallestKS x`: no system has fewer rays; it has at most 31.
`Assignment x y`: a **placement**, nonzero vectors `y v` with all right angles of `x`; `y` may have more right angles, and `y = x` is allowed.

`K` is a field of real numbers, `b` a basis of space whose inner products are in `K` (`GramIn K b`, "a metric over K").  `IsKRay K b p`: some nonzero multiple of `p` has its three
coordinates in `K`.  `unknown K b y`: the rays that are not over `K`.

**`Within K b n C`**: there is one field `L ⊇ K` of degree at most `n` over `K` such that all rays of `C` are over `L`.
(`K.relfinrank L` is the degree `[L : K]`, with the value 0 for infinite degree; that is why "≠ 0" is part of it.)

**`cost k`**, the table of 072g: 1 for k ≤ 2, 2 for 3-4, 4 for 5-7, 8 for 8, 16 for 9-11, 32 for 12 (and 13).

**`LoosePair x f g p q s t`**: the bases `f 0, f 1, f 2` and `g 0, g 1, g 2`, six different rays; `f 0` and `g 0` are at a right angle; `f 1, f 2, g 1, g 2` have one further right angle each,
with `p, q, s, t` outside; there are no other right angles; `p, q, s, t` are 1 in every colouring of the other rays.  `sixSet f g`: the six rays.

HYPOTHESES (results of computations outside Lean, never proved here)
* `TableTwelve` (072g section 4), a statement on graphs with at most twelve vertices, see `Marked.lean`;
* `TableThirteen` (072h section 2), the same for thirteen vertices; used only where thirteen rays are allowed;
* `Thresholds`, the earlier results 057zzg, 051e, 051c, 051s, 051f on what few rays can force, see `Bridge.lean`. -/

open scoped InnerProductSpace
open TriangleRules LinearRelations OneOffPlanes

namespace TwelveUnknown

/-- **072g, completion theorem**, and 072h with thirteen: `Small k` is `k ≤ 12`, or `k = 13` and `TableThirteen`.  All rays are over one field of degree at most `cost k`, or there is a pair of
loose bases that can be moved while all other rays stay (`Exceptional`: then n ≥ 30, one further number and a square root give all rays, and arbitrarily near there is a placement with
the same bound, the other rays fixed and no new right angle). -/
def CompletionTheorem : Prop := ∀ (V : Type) [Fintype V] (x y : V → E) (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E), IsSmallestKS x → Thresholds → TableTwelve → GramIn K b →
  RealEmbeddings.Assignment x y → Small (unknown K b y).ncard →
  Within K b (cost (unknown K b y).ncard) (Set.range y) ∨ ∃ L f g p q s t, Exceptional K L b x y (cost (unknown K b y).ncard) f g p q s t

/-- **072g, as first stated there**: arbitrarily near the system itself there is a placement with the same right angles, in which the rays over `K` stay and all rays are over one field of degree
at most `cost k`. -/
def NearbyTheorem : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E), IsSmallestKS x → Thresholds → TableTwelve → GramIn K b →
  Small (unknown K b x).ncard → ∀ ε > 0, ∃ z : V → E, (∀ v, IsKRay K b (x v) → z v = x v) ∧ (∀ v, ‖z v - x v‖ < ε) ∧ (∀ v w, ⟪z v, z w⟫_ℝ = 0 ↔ ⟪x v, x w⟫_ℝ = 0) ∧
    Within K b (cost (unknown K b x).ncard) (Set.range z)

/-- **Motions** (072g section 7, 072h): `y t`, for `t` in the interval `J`, are placements that depend continuously on `t`; `stationary` are the rays with a constant direction.  A connected
component of the moving rays has at least thirteen members (fourteen, with `TableThirteen`) or is a pair of loose bases. -/
def MotionTheorem : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (J : Set ℝ) (y : ℝ → V → E) (v : V), IsSmallestKS x → Thresholds → TableTwelve → IsPreconnected J → Motion x J y →
  v ∉ stationary y J →
  (13 ≤ (component x (stationary y J) v).ncard ∧ (TableThirteen → 14 ≤ (component x (stationary y J) v).ncard)) ∨
    ∃ f g p q s t, LoosePair x f g p q s t ∧ sixSet f g = component x (stationary y J) v

/-- **There is at most one pair of loose bases**, and only with at least thirty rays.  No table is used. -/
def OnePairTheorem : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (f g f' g' : Fin 3 → V) (p q s t p' q' s' t' : V), IsSmallestKS x → Thresholds → LoosePair x f g p q s t →
  LoosePair x f' g' p' q' s' t' → sixSet f g = sixSet f' g' ∧ 30 ≤ Fintype.card V

/-- **The field of the angles** (072g, "Intrinsic field"), for a set `S` with at most twelve (thirteen) rays outside it that contains a right angle.  `partField x S`: the field `L` of the squared
cosines between rays of `S`; `cosField x`: the field `F` of all squared cosines.  Then `[F : L] ≤ 64`; or there is a pair of loose bases outside `S`, `F` is algebraic over `L(r)` for one
number `r`, and arbitrarily near there is a system with `S` fixed, the same right angles and degree at most 64. -/
def AngleTheorem : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (S : Set V) (p q : V), IsSmallestKS x → Thresholds → TableTwelve → Small (Sᶜ).ncard → p ∈ S → q ∈ S → ⟪x p, x q⟫_ℝ = 0 →
  let L := LinearRelations.partField x S
  (L.relfinrank (CosineField.cosField x) ≠ 0 ∧ L.relfinrank (CosineField.cosField x) ≤ 64) ∨
  ((∃ f g p q s t, LoosePair x f g p q s t ∧ Disjoint S (sixSet f g)) ∧ 30 ≤ Fintype.card V ∧
    (∃ r : ℝ, ∀ u ∈ CosineField.cosField x, IsAlgebraic (RaySign.slopeField L r) u) ∧
    ∀ ε > 0, ∃ z : V → E, (∀ v ∈ S, z v = x v) ∧ (∀ v, ‖z v - x v‖ < ε) ∧ (∀ v w, ⟪z v, z w⟫_ℝ = 0 ↔ ⟪x v, x w⟫_ℝ = 0) ∧
      L.relfinrank (CosineField.cosField z) ≠ 0 ∧ L.relfinrank (CosineField.cosField z) ≤ 64)

end TwelveUnknown
