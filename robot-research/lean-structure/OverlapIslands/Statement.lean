import Islands.Main

/-!
# More area with exactly one failure, more islands, more sectors: statements

Definitions and statements (as `Prop`s) only; proofs in the other files, main theorems in `Main.lean`.
Source: math-model 039 (`islands/039-harmonic-overlap.md`).

From `Islands` (math-model 038): `Uncolourable x T` (`T` is a finite list of orthogonal triples of the nonzero vectors
`x v`, and no set of rays without two orthogonal members meets all of them), `single x T` (the directions at which exactly
one base of `T` has no ray at less than 45 degrees), `islands x T`, `occupied x T` (pairs of a base and one of its four
sectors with an island in them), `AllApart x T` (different islands lie in different sectors), `F 1` (the largest share of
one island).  From `StarBases`: `sh A`, the share of the sphere that the cone `A` takes.  From `lean-rules`: `IsKS`.
-/

open Classical TriangleRules OneMistake Islands

namespace OverlapIslands

open StarBases (sh)

/-- The rays that lie in bases of `T`. -/
noncomputable def rays {V : Type} (T : Finset (Finset V)) : Finset V := T.biUnion id

/-- Different members of bases lie on different lines. -/
def Distinct {V : Type} (x : V → E) (T : Finset (Finset V)) : Prop :=
  ∀ s ∈ T, ∀ t ∈ T, ∀ v ∈ s, ∀ w ∈ t, v ≠ w → ∀ r : ℝ, x w ≠ r • x v

/-- **Area, eleven bases.**  On at most 29 rays exactly one base fails on more than 0.693376 of the sphere, on at most
30 rays on more than 0.689026.  Repeated lines are allowed (they count as several rays). -/
def AreaEleven : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Uncolourable x T → T.card = 11 →
    ((rays T).card ≤ 29 → 0.693376 < sh (single x T)) ∧ ((rays T).card ≤ 30 → 0.689026 < sh (single x T))

/-- **Islands, eleven bases on at most 30 rays**: at least 34.  If there are exactly 34, they lie in 34 different
sectors. -/
def IslandsEleven : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Uncolourable x T → T.card = 11 → (rays T).card ≤ 30 →
    34 ≤ (islands x T).ncard ∧ ((islands x T).ncard = 34 → AllApart x T ∧ (occupied x T).ncard = 34)

/-- **Occupied sectors, eleven bases**: at least 28 on at most 30 rays, at least 29 on at most 29 rays. -/
def SectorsEleven : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Uncolourable x T → Distinct x T → T.card = 11 →
    ((rays T).card ≤ 30 → 28 ≤ (occupied x T).ncard) ∧ ((rays T).card ≤ 29 → 29 ≤ (occupied x T).ncard)

/-- **The same for a Kochen-Specker system** on at most 30 (29) rays whose orthogonal triples are exactly eleven. -/
def ElevenKS : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → (bases x).card = 11 → Fintype.card V ≤ 30 →
    0.689026 < sh (single x (bases x)) ∧ 34 ≤ (islands x (bases x)).ncard ∧ 28 ≤ (occupied x (bases x)).ncard ∧
    ((islands x (bases x)).ncard = 34 → AllApart x (bases x)) ∧
    (Fintype.card V ≤ 29 → 0.693376 < sh (single x (bases x)) ∧ 29 ≤ (occupied x (bases x)).ncard)

/-- **Exactly 34 islands on at most 29 rays**: every island is large, and one is nearly as large as possible
(`F 1 = 0.020529…`). -/
def Tight : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Uncolourable x T → T.card = 11 → (rays T).card ≤ 29 →
    (islands x T).ncard = 34 → (∀ P ∈ islands x T, 0.0159 < sh P) ∧ ∃ P ∈ islands x T, 0.02039 < sh P

/-- **The rows for 10, 12 and 13 bases.**  Areas and islands as in the table of math-model 039.  Occupied sectors: 35 for ten
bases and 23 for twelve bases on at most 29 rays, as in the table; 22 for twelve bases on 30 rays and 17 for thirteen, one
less than in the table (23, 18). -/
def OtherRows : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Uncolourable x T →
    (T.card = 10 →
      ((rays T).card ≤ 30 → 0.805822 < sh (single x T) ∧ 40 ≤ (islands x T).ncard ∧
        ((islands x T).ncard = 40 → AllApart x T) ∧ (Distinct x T → 35 ≤ (occupied x T).ncard)) ∧
      ((rays T).card ≤ 29 → 0.810744 < sh (single x T))) ∧
    (T.card = 12 →
      ((rays T).card ≤ 30 → 0.574874 < sh (single x T) ∧ 29 ≤ (islands x T).ncard ∧
        (Distinct x T → 22 ≤ (occupied x T).ncard)) ∧
      ((rays T).card ≤ 29 → 0.578697 < sh (single x T) ∧ (Distinct x T → 23 ≤ (occupied x T).ncard))) ∧
    (T.card = 13 →
      ((rays T).card ≤ 30 → 0.462477 < sh (single x T) ∧ 23 ≤ (islands x T).ncard ∧
        ((islands x T).ncard = 23 → AllApart x T) ∧ (Distinct x T → 17 ≤ (occupied x T).ncard)) ∧
      ((rays T).card ≤ 29 → 0.46581 < sh (single x T)))

end OverlapIslands
