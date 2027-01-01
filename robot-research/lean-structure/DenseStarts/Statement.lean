import SeventyFive.Statement
import SevenStarts.Statement
import OneCut.Statement
import TwoThreefold.Statement
import DenseStarts.Numbers

/-!
# A base and two more rays when there are many right angles: statements (034g §1)

From other libraries: `E` (Euclidean 3-space); `SeventyTwo.Rays x`: nonzero vectors on different lines;
`angles x`: the number of ALL right angles among them; `deg x v`: the number of rays at a right angle to `v`;
`AtMost j M`: any `j` rays have at most `M` right angles; `orthGraph x`: the graph of all right angles;
`SevenStarts.Built G K v`: `v` is in `K` or has two different neighbours that are built (so it is their common
perpendicular); `IsKS x`: nonzero vectors on different lines without a colouring; `OneCut.RayCritical x`: `IsKS x`,
and without any single ray there is a colouring; `bases G`: ALL triangles of `G`; `mul G v`: the number of bases
through `v`.
-/

open Classical TriangleRules SeventyTwo
open scoped InnerProductSpace
open TwoThreefold (bases mul)

namespace DenseStarts

/-- The rays of `D` give all rays by repeated common perpendiculars. -/
def Fills {V : Type} (x : V → E) (D : Finset V) : Prop := ∀ v, SevenStarts.Built (orthGraph x) (D : Set V) v

/-- **One row of the table of 034g §1**: `n` different rays, each at a right angle to three others, at least
`m` right angles.  Any `s0` rays (or more) and one further ray that is suitably chosen give all rays; any
`h + 1` rays give all rays. -/
def Row (n m s0 h : ℕ) : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Rays x → Fintype.card V = n →
  (∀ v, 3 ≤ deg x v) → m ≤ angles x →
  (∀ D : Finset V, s0 ≤ D.card → ∃ v, Fills x (insert v D)) ∧ ∀ D : Finset V, h + 1 ≤ D.card → Fills x D

/-- The four rows by hand. -/
def HandRows : Prop := Row 29 70 7 15 ∧ Row 30 72 8 16 ∧ Row 30 73 7 16 ∧ Row 31 76 8 16

/-- The four rows with 104f. -/
def DenseRows : Prop := Row 29 69 7 14 ∧ Row 30 72 7 14 ∧ Row 30 75 6 12 ∧ Row 31 75 8 15

/-- **The values of 104f that are used** (computer-assisted there): at most 24, 26, 28, 31, 33, 36 right angles
on 13, …, 18 different rays.  The values 16, 18, 21 at 10, 11, 12 are proved (library SixStarts). -/
def Values104f : Prop := ∀ j, 13 ≤ j → j ≤ 18 → AtMost j (table104f j)

/-! ### Kochen-Specker systems (034g, the KS consequence and §6) -/

section
variable {V : Type} [Fintype V] (x : V → E)

/-- `v` is interior for the base `B`: in the frame `B` no coordinate of `v` is zero. -/
def Interior (B : Finset V) (v : V) : Prop := ∀ b ∈ B, ⟪x v, x b⟫_ℝ ≠ 0

/-- A ray-critical system on 29 rays with at least 69 right angles, or on 30 rays with at least 72. -/
structure DenseKS : Prop where
  critical : OneCut.RayCritical x
  dense : Fintype.card V = 29 ∧ 69 ≤ angles x ∨ Fintype.card V = 30 ∧ 72 ≤ angles x
end

/-- **The KS consequence of 034g**: some base and two more rays, both interior to it, give all rays. -/
def TwoMoreRays : Prop := ∀ (V : Type) [Fintype V] (x : V → E), DenseKS x →
  ∃ B ∈ bases (orthGraph x), ∃ u v, Interior x B u ∧ Interior x B v ∧ Fills x (insert v (insert u B))

/-- **Any end base of a path of three bases** `B, F, H` that share two different rays `z`, `w` will do, and the first
further ray can be either new member `g` of the far base `H`. -/
def AnyEndBase : Prop := ∀ (V : Type) [Fintype V] (x : V → E), DenseKS x →
  ∀ B ∈ bases (orthGraph x), ∀ F ∈ bases (orthGraph x), ∀ H ∈ bases (orthGraph x), B ≠ F → F ≠ H → ∀ z w, z ≠ w →
    z ∈ B → z ∈ F → w ∈ F → w ∈ H → ∀ g ∈ H, g ≠ w →
      Interior x B g ∧ ∃ v, Interior x B v ∧ Fills x (insert v (insert g B))

/-- **Three more rays are enough for every base.** -/
def ThreeMoreRays : Prop := ∀ (V : Type) [Fintype V] (x : V → E), DenseKS x →
  ∀ B ∈ bases (orthGraph x), ∃ a b c, Fills x (insert c (insert b (insert a B)))

/-- **At 75 right angles on 30 rays two more rays are enough for every base.** -/
def TwoFromEvery : Prop := ∀ (V : Type) [Fintype V] (x : V → E), OneCut.RayCritical x → Fintype.card V = 30 →
  75 ≤ angles x → ∀ B ∈ bases (orthGraph x), ∃ a b, Fills x (insert b (insert a B))

/-! Hypotheses: results of other texts (all computer-assisted there) -/

/-- **056x**: at least twelve bases, at most thirty rays. -/
def Twelve056x : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 →
  12 ≤ (bases (orthGraph x)).card

/-- **056ay**: each ray is in at most `T - 10` of the `T` bases. -/
def Ten056ay : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 →
  ∀ v, mul (orthGraph x) v + 10 ≤ (bases (orthGraph x)).card

/-- **066k**: with twelve bases, two rays that are each in two bases are at a right angle only inside a base. -/
def Ordinary066k : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 →
  (bases (orthGraph x)).card = 12 → ∀ v w, mul (orthGraph x) v = 2 → mul (orthGraph x) w = 2 →
    (orthGraph x).Adj v w → ∃ t ∈ bases (orthGraph x), v ∈ t ∧ w ∈ t

/-- **047f**: at least fifteen rays are interior to every base (the text: to every orthogonal frame). -/
def Fifteen047f : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 →
  ∀ B ∈ bases (orthGraph x), 15 ≤ (Finset.univ.filter fun v => Interior x B v).card

end DenseStarts
