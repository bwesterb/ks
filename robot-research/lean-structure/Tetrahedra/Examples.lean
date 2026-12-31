import Tetrahedra.Main

/-!
# Controls

* `five_occurs`, `six_occurs`: the hypotheses of `TwoPatterns` can be met, on 16 and on 18 rays.
* `needs_separated`: without `Separated` the theorem is false: 9 bases on 17 rays with a boundary of size seven.
* `each_extra_occurs`: each of the four further right angles occurs in a placement, with 15 colourings.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays)
open EvenBases (mult used)
open ParityBlocks

namespace Tetrahedra.Examples

set_option maxRecDepth 100000

theorem five_occurs : ∃ (x : Fin 16 → E) (T : Finset (Finset (Fin 16))), RealRays x ∧ Bases x T ∧ Separated T ∧ (used T).card = 16 ∧ (boundary T).card = 5 := by
  obtain ⟨⟨c, h1, -, h2, h3, h4⟩, -⟩ := whole_examples
  exact ⟨_, _, h1, h2, h3, by decide +kernel, by rw [h4]; decide⟩

theorem six_occurs : ∃ (x : Fin 18 → E) (T : Finset (Finset (Fin 18))), RealRays x ∧ Bases x T ∧ Separated T ∧ (used T).card = 18 ∧ (boundary T).card = 6 := by
  obtain ⟨-, h1, -, h2, h3, h4⟩ := whole_examples
  exact ⟨_, _, h1, h2, h3, by decide +kernel, by rw [h4]; decide⟩

theorem needs_separated : ∃ (x : Fin 18 → E) (T : Finset (Finset (Fin 18))), RealRays x ∧ Bases x T ∧ (used T).card = 17 ∧ (boundary T).card = 7 := by
  obtain ⟨-, h1, -, h2, -⟩ := whole_examples
  refine ⟨_, (fam six).erase {15, 16, 17}, h1, h2.sub (erase_subset _ _), by decide +kernel, ?_⟩
  have : boundary ((fam six).erase {15, 16, 17}) = {0, 1, 2, 3, 4, 15, 16} := by ext v; rw [mem_boundary]; revert v; decide +kernel
  rw [this]; decide

theorem each_extra_occurs : ∀ e ∈ pairs, ∃ y, Placed nine y ∧ ⟪y e.1, y e.2⟫_ℝ = 0 ∧ (colourings y).ncard = 15 := fun e he => by
  obtain ⟨r, u, h, c⟩ := exclusive.2 e he
  have z := (model_iff h e.1 e.2 (pairs_lt e he).1.ne).2 (Or.inr (Or.inl c))
  have p := model_placed h
  exact ⟨_, p, z, ((colourings_five _ p).2.1 e he z).1⟩

end Tetrahedra.Examples
