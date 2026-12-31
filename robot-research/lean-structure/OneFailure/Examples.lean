import OneFailure.ConwayKochen
import OneFailure.Obstacle

/-!
# Controls

* `ConwayKochen.alone`, `number`, `sizes`, `three_single`: the hypotheses are met by 66 selections in a ray-critical system of 31 rays, and there each generates alone.
* `Obstacle36.obstacle_occurs`: beyond the order bound "`S` alone" fails, exactly in the way that `Obstacle` describes.
* `uncolourable_needed` (here): for a colourable set of rays (one base, `S` empty) one axis does not generate.
* `ck_theorem` (here): the statements that need no search, applied to Conway and Kochen.
-/

open scoped InnerProductSpace
open TriangleRules SevenPairs
open Exchange.Examples (ck ck_isKS)

namespace OneFailure.Examples

/-- The three coordinate axes. -/
noncomputable def frame (i : Fin 3) : E := EuclideanSpace.single i 1

/-- **Without "no colouring" the theorem is false**: one base, `S = ∅`; the first axis reaches only itself. -/
theorem uncolourable_needed : IsOneFailure (orthGraph frame) ∅ id ∧ reached frame (insert (id 0) ∅) ≠ Set.univ := by
  have adj : ∀ i j : Fin 3, i ≠ j → (orthGraph frame).Adj i j := fun i j h => ⟨h, by simp [frame, EuclideanSpace.inner_single_left, h]⟩
  refine ⟨⟨adj, by simp, by simp, fun a b c h => Or.inr (Or.inr (Or.inr fun i => ?_))⟩, fun e => ?_⟩
  · have h1 := h.1.1; have h2 := h.2.1.1; have h3 := h.2.2.1
    clear h; simp only [id]; revert i a b c; decide
  · have : reached frame (insert (id 0) ∅) ⊆ {0} := reached_least (by simp) fun v a ha b hb hab _ _ => absurd (ha.trans hb.symm) hab
    have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := this (e ▸ Set.mem_univ _)
    exact absurd h1 (by simp)

/-- Conway and Kochen: the compulsory pairs, the four interiors and the four selected rays for every one of the 66 selections. -/
theorem ck_theorem {S : Set (Fin 31)} {F : Fin 3 → Fin 31} (h : IsOneFailure (orthGraph ck) S F) :
    (∀ i, ∃ s y z, Compulsory ck S F i s y z) ∧ 4 ≤ S.ncard ∧ ∀ i, ∃ Y ⊆ reached ck (insert (F i) S), LinearRelations.MeetsBases ck Y ∧ 11 ≤ Y.ncard :=
  ⟨compulsory ck_isKS h, four_selected ck_isKS h, fun i => by
    obtain ⟨Y, h1, h2, -, h3⟩ := start_set ck_isKS h i
    exact ⟨Y, h1, h2, h3⟩⟩

end OneFailure.Examples
