import SignField.Main

/-!
# A set of ones after deleting any ray: definitions (math-model 064j and 064k)

Definitions only.  Theorems: `Main.lean` (064j), `Signs.lean` (064k); controls: `Examples.lean`.

From other libraries: `E` (Euclidean 3-space), `IsKS x` (nonzero vectors on different lines without a colouring), `orthGraph x` (joined: two different rays at a right angle; its triangles are
the bases), all from `lean-rules`; `OneCut.RayCritical x` (`IsKS x`, and a colouring as soon as any one ray is deleted); `OneFailure.Base G a b c` (three pairwise joined points);
`SignField.DeletionColouring G S v` (**`S` is the set of ones of a colouring after deleting `v`**: independent, without `v`, with a ray in every base that does not contain `v`);
`SevenPairs.reached x Y` (**the closure of `Y`**: again and again add each ray at a right angle to two different rays that are there); `LinearRelations.MeetsBases x Y` (`Y` has a ray in every
base); `SignField.tri`, `SignField.signField`, `LinearRelations.partField` (the signed products `t`, and the fields `E` and `L` of 064k).
-/

open scoped InnerProductSpace
open TriangleRules

namespace AnyDeletion

/-- **The theorem of 059c, a hypothesis here** (partly by computer in the text): at most 30 rays, none superfluous; a set that meets every base generates every ray, or leaves out at least 20. -/
def LeavesTwenty : Prop :=
  ∀ (V : Type) [Fintype V] (x : V → E), OneCut.RayCritical x → Fintype.card V ≤ 30 → ∀ Y : Set V, LinearRelations.MeetsBases x Y →
    SevenPairs.reached x Y = Set.univ ∨ 20 ≤ (SevenPairs.reached x Y)ᶜ.ncard

/-- **The theorem of 059d, a hypothesis here** (partly by computer in the text): the same through 31 rays, with at least 18 left out. -/
def LeavesEighteen : Prop :=
  ∀ (V : Type) [Fintype V] (x : V → E), OneCut.RayCritical x → Fintype.card V ≤ 31 → ∀ Y : Set V, LinearRelations.MeetsBases x Y →
    SevenPairs.reached x Y = Set.univ ∨ 18 ≤ (SevenPairs.reached x Y)ᶜ.ncard

/-- **What the closure of `S` and `v` looks like from inside** (sections 1 to 4 of 064j use only this).  `x` are the rays of the closure, `T` a maximal independent set of them without `v`.
`hard` is the observation of section 1, in the form in which it is used: an independent set `c` misses a base as soon as all the rays of `T` and `v` that are not in `c` are at a right angle to
one direction `p`; so in particular if there are at most two of them. -/
structure Inside {V : Type} (x : V → E) (T : Set V) (v : V) : Prop where
  rays : BowTies.IsRays x
  colouring : SignField.DeletionColouring (orthGraph x) T v
  maximal : ∀ w ∉ T, w ≠ v → ∃ t ∈ T, (orthGraph x).Adj w t
  blocked : ∃ t ∈ T, (orthGraph x).Adj v t
  third : ∀ y ∉ T, y ≠ v → ∀ a b, ∃ c, (orthGraph x).Adj y c ∧ c ≠ a ∧ c ≠ b
  hard : ∀ c : Set V, (∀ a ∈ c, ∀ b ∈ c, ¬(orthGraph x).Adj a b) → ∀ p : E, p ≠ 0 → (∀ n, n ∈ T ∨ n = v → n ∉ c → ⟪x n, p⟫_ℝ = 0) →
    ∃ a b d, OneFailure.Base (orthGraph x) a b d ∧ a ∉ c ∧ b ∉ c ∧ d ∉ c

end AnyDeletion
