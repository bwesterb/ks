import SixUntouched.External
import LooseFull.Statement

/-!
# An external pole misses seven bases from sixteen onward: statements (math-model 101zi)

From other libraries: `E` (Euclidean 3-space); `IsKS x`: nonzero vectors on different lines without a
colouring; `allBases x`: ALL bases of the family (`T` of them); `Orth x v w`: a right angle;
`Horizontal x p h`: at a right angle to `p`; `Active x p u`: neither horizontal nor on the line of `p`;
`untouched x (allBases x) p`: the bases without a horizontal ray; `mult x (allBases x) p u`: the number
of them through `u`; `SixUntouched.Absent x p`: no ray on the line of `p` (an external direction).
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches SixUntouched
open Classical
namespace ExternalSeven

variable {V : Type} [Fintype V]

/-- An **anchor**: a ray in an untouched base. -/
def Anchor (x : V → E) (p : E) (u : V) : Prop := mult x (allBases x) p u ≠ 0

/-- **`e`**: the anchors at a right angle to a horizontal ray without a common base. -/
noncomputable def extras (x : V → E) (p : E) : Finset V := Finset.univ.filter fun u => Anchor x p u ∧
  ∃ h, Horizontal x p h ∧ Orth x h u ∧ ¬∃ t ∈ allBases x, h ∈ t ∧ u ∈ t

/-- **`b`**: the horizontal rays `h` with a side `{h, u, v}`, `u` and `v` anchors, and with no other
neighbour, apart from rays in no base. -/
noncomputable def thin (x : V → E) (p : E) : Finset V := Finset.univ.filter fun h => Horizontal x p h ∧
  ∃ u v, {h, u, v} ∈ allBases x ∧ Anchor x p u ∧ Anchor x p v ∧ h ≠ u ∧ h ≠ v ∧
    ∀ w, Orth x h w → (∃ t ∈ allBases x, w ∈ t) → w = u ∨ w = v

/-- The situation of 101zi: no colouring, the direction `p` is external, just six bases are untouched. -/
structure Six (x : V → E) (p : E) : Prop where
  ks : IsKS x
  pole : p ≠ 0
  absent : Absent x p
  six : (untouched x (allBases x) p).card = 6

/-- **101zi, first bound**: an anchor in two untouched bases gives `N ≥ 2T - 1 + e`. -/
def Repeated : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (p : E), Six x p →
  (∃ u, 2 ≤ mult x (allBases x) p u) → 2 * (allBases x).card + (extras x p).card ≤ Fintype.card V + 1

/-- **101zi, second bound**: otherwise `N ≥ 2T + 6 - ⌊(T - 6 + b)/2⌋`. -/
def AllDifferent : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (p : E), Six x p →
  (∀ u, mult x (allBases x) p u ≤ 1) →
    2 * (allBases x).card + 6 ≤ Fintype.card V + ((allBases x).card - 6 + (thin x p).card) / 2

/-- **101zi, corollary**: at most thirty rays, at least sixteen bases: every external direction leaves at
least seven bases untouched. -/
def SevenUntouched : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 →
  16 ≤ (allBases x).card → ∀ p : E, p ≠ 0 → Absent x p → 7 ≤ (untouched x (allBases x) p).card

/-! ### The tight case (§4) -/

/-- The horizontal rays with a horizontal neighbour (the text: two in each of the `q` paired groups). -/
noncomputable def paired (x : V → E) (p : E) : Finset V := Finset.univ.filter fun h => Horizontal x p h ∧
  ∃ k, Horizontal x p k ∧ Orth x h k

/-- The other horizontal rays (`a` of them). -/
noncomputable def lonely (x : V → E) (p : E) : Finset V := Finset.univ.filter fun h => Horizontal x p h ∧
  ¬∃ k, Horizontal x p k ∧ Orth x h k

/-- The anchors in two untouched bases (`p` of them). -/
noncomputable def doubles (x : V → E) (p : E) : Finset V := Finset.univ.filter fun u => mult x (allBases x) p u = 2

/-- The anchors in one untouched base and at a right angle to no horizontal ray. -/
noncomputable def apart (x : V → E) (p : E) : Finset V := Finset.univ.filter fun u => mult x (allBases x) p u = 1 ∧
  ¬∃ h, Horizontal x p h ∧ Orth x h u

/-- The anchors at a right angle to `h`. -/
noncomputable def near (x : V → E) (p : E) (h : V) : Finset V := Finset.univ.filter fun u => Anchor x p u ∧ Orth x h u

/-- **101zi §4**: a ray-critical family with a repeated anchor and `N = 2T - 1`. -/
def Tight : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (p : E), Six x p → OneCut.RayCritical x →
  (∃ u, 2 ≤ mult x (allBases x) p u) → Fintype.card V + 1 = 2 * (allBases x).card →
    extras x p = ∅ ∧
    (∀ h ∈ paired x p, ∃ u, near x p h = {u} ∧ mult x (allBases x) p u = 1) ∧
    (∀ h ∈ lonely x p, ∃ u v, u ≠ v ∧ near x p h = {u, v} ∧ mult x (allBases x) p u = 1 ∧ mult x (allBases x) p v = 1 ∧
      2 ≤ ((allBases x).filter fun t => h ∈ t).card) ∧
    ∃ q, q ≤ 2 ∧ (paired x p).card = 2 * q ∧ (apart x p).card + 2 * q = 4 ∧
      (doubles x p).card + (lonely x p).card = 7 ∧ (doubles x p).card ≤ 6 ∧
      ((allBases x).card = 15 → 3 + q ≤ (doubles x p).card)

/-- **101zi §4, last statement**: at fifteen bases, without perpendicular horizontal rays, `(p, a)` is
`(3, 4)` or `(4, 3)`. -/
def TightFifteen : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (p : E), Six x p → OneCut.RayCritical x →
  (∃ u, 2 ≤ mult x (allBases x) p u) → Fintype.card V = 29 → (allBases x).card = 15 → paired x p = ∅ →
    ((doubles x p).card = 3 ∧ (lonely x p).card = 4) ∨ ((doubles x p).card = 4 ∧ (lonely x p).card = 3)

/-- At fifteen bases and at most thirty rays with just six untouched: a repeated anchor, at least 29 rays, and
`e = 0` at 29, `e ≤ 1` at 30. -/
def AtFifteen : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (p : E), Six x p → Fintype.card V ≤ 30 →
  (allBases x).card = 15 → (∃ u, 2 ≤ mult x (allBases x) p u) ∧ 29 + (extras x p).card ≤ Fintype.card V

/-- A ray-critical family has `b = 0`. -/
def NoThin : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (p : E), OneCut.RayCritical x → p ≠ 0 → Absent x p →
  thin x p = ∅

/-! ### Hypothesis: 057zk

The other two hypotheses are `SixUntouched.EveryPlane` (057zh: at least six untouched bases through thirty
rays) and `LooseFull.ThirteenBases` (087g: at least thirteen bases through 29 rays). -/

/-- **057zk**: `r(x) + r(y) ≤ T - 7` for two different rays of at most thirty. -/
def AnyTwo : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → ∀ u v, u ≠ v →
  ((allBases x).filter fun t => u ∈ t).card + ((allBases x).filter fun t => v ∈ t).card + 7 ≤ (allBases x).card

end ExternalSeven
