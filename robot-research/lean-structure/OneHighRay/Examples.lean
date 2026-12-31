import OneHighRay.Main
import TwoExtraEnds.Examples

/-!
# Controls

* `met`: five bases on eleven of the 31 rays of Conway and Kochen meet all hypotheses of `OneHigh`, with exactly two shared mates, so the bound
  2 is reached.
* `ck_control`: the whole system of Conway and Kochen has no colouring; ray 0 lies in three bases and all hypotheses hold except `OnlyAt` and the
  bound 2 (it has four shared mates).  So these two hypotheses cannot both be left out.
* An uncolourable list in which only the bound 2 fails is not known.
-/

open TriangleRules Exchange Cutting Exchange.Examples
open scoped InnerProductSpace

namespace OneHighRay.Examples

/-- Three bases through ray 0, and two bases that share a ray with them. -/
def L : Finset (Finset (Fin 31)) := {{0, 3, 15}, {0, 10, 20}, {0, 24, 27}, {1, 7, 15}, {10, 18, 21}}

/-- **The hypotheses of `OneHigh` hold here**, with exactly two shared mates. -/
theorem met : IsRays ck ∧ (∀ t ∈ L, IsBase ck t) ∧ (Partial.raysOf L).card ≤ 31 ∧ 3 ≤ (OneException.marked L 0).card ∧ OnlyAt ck L 0 ∧
    (extraNbrs ck L 0).card + (sharedMates L 0).card = 2 := by
  refine ⟨⟨ck_isKS.ne_zero, ck_isKS.not_parallel⟩, fun t ht => ?_, (Finset.card_le_univ _).trans (by simp), ?_, ?_, ?_⟩
  · simp only [L, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> exact Cutting.Examples.ck_base (by decide +kernel)
  · refine le_trans (by decide : 3 ≤ ({{0, 3, 15}, {0, 10, 20}, {0, 24, 27}} : Finset (Finset (Fin 31))).card) (Finset.card_le_card fun A hA => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl <;> exact OneException.mem_marked.2 ⟨by decide, by decide⟩
  · rintro v w ⟨A, hA, B, hB, n, h1, h2, ⟨C, hC, hw⟩, e, g1, g2⟩
    have key : ¬∃ A ∈ L, ∃ B ∈ L, A ≠ B ∧ ∃ v ∈ A, v ∈ B ∧ v ≠ 0 ∧ ∃ C ∈ L, ∃ w ∈ C, dot (z v) (z w) = 0 ∧ w ∉ A ∧ w ∉ B := by decide +kernel
    by_contra h
    exact key ⟨A, hA, B, hB, n, v, h1, h2, h, C, hC, w, hw, ck_orth.1 e, g1, g2⟩
  · have e1 : extraNbrs ck L 0 = ∅ := Finset.eq_empty_of_forall_notMem fun w hw => by
      have key : ¬∃ A ∈ L, ∃ w ∈ A, w ≠ 0 ∧ dot (z 0) (z w) = 0 ∧ ¬∃ B ∈ L, 0 ∈ B ∧ w ∈ B := by decide +kernel
      obtain ⟨⟨A, hA, h1⟩, h0, h2, h3⟩ := mem_extraNbrs.1 hw
      exact key ⟨A, hA, w, h1, h0, ck_orth.1 h2, fun ⟨B, hB, b1, b2⟩ => h3 B hB b1 b2⟩
    have e2 : sharedMates L 0 = {10, 15} := by
      ext w
      have key : ∀ w : Fin 31, ((∃ A ∈ L, w ∈ A) ∧ w ≠ 0 ∧ (∃ A ∈ L, 0 ∈ A ∧ w ∈ A) ∧ ∃ A ∈ L, ∃ B ∈ L, A ≠ B ∧ w ∈ A ∧ w ∈ B) ↔ w ∈ ({10, 15} : Finset (Fin 31)) := by
        decide +kernel
      exact mem_sharedMates.trans (key w)
    rw [e1, e2]; decide

/-- The theorem on this list. -/
theorem met_colouring : ∃ c : Set (Fin 31), NoRightAngle ck c ∧ ∀ t ∈ L, ∃! a, a ∈ t ∧ a ∈ c :=
  one_high_ray ck L 0 met.1 met.2.1 met.2.2.1 met.2.2.2.1 met.2.2.2.2.1 met.2.2.2.2.2.le

/-- **`OnlyAt` and the bound 2 cannot both be left out**: the 31 rays of Conway and Kochen. -/
theorem ck_control : IsRays ck ∧ (∀ t ∈ bases ck, IsBase ck t) ∧ (Partial.raysOf (bases ck)).card ≤ 31 ∧ 3 ≤ (OneException.marked (bases ck) 0).card ∧
    SevenCaps.Uncolourable ck (bases ck) ∧ 4 ≤ (sharedMates (bases ck) 0).card ∧ ¬OnlyAt ck (bases ck) 0 := by
  obtain ⟨c1, c2, c3, c4, -⟩ := TwoExtraEnds.Examples.ck_ends
  have m : ∀ {a b d : Fin 31}, good (a, b, d) = true → ({a, b, d} : Finset (Fin 31)) ∈ bases ck := fun h => mem_bases.2 (Cutting.Examples.ck_base h)
  have m1 : ({0, 3, 15} : Finset (Fin 31)) ∈ bases ck := m (by decide +kernel)
  have m2 : ({0, 10, 20} : Finset (Fin 31)) ∈ bases ck := m (by decide +kernel)
  have m3 : ({0, 24, 27} : Finset (Fin 31)) ∈ bases ck := m (by decide +kernel)
  have m4 : ({1, 7, 15} : Finset (Fin 31)) ∈ bases ck := m (by decide +kernel)
  have m5 : ({2, 4, 15} : Finset (Fin 31)) ∈ bases ck := m (by decide +kernel)
  have m6 : ({3, 13, 30} : Finset (Fin 31)) ∈ bases ck := m (by decide +kernel)
  have m7 : ({10, 18, 21} : Finset (Fin 31)) ∈ bases ck := m (by decide +kernel)
  have m8 : ({8, 11, 20} : Finset (Fin 31)) ∈ bases ck := m (by decide +kernel)
  refine ⟨c1, c2, c3, ?_, c4, ?_, fun ho => ?_⟩
  · refine le_trans (by decide : 3 ≤ ({{0, 3, 15}, {0, 10, 20}, {0, 24, 27}} : Finset (Finset (Fin 31))).card) (Finset.card_le_card fun A hA => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl <;> exact OneException.mem_marked.2 ⟨by assumption, by decide⟩
  · refine le_trans (by decide : 4 ≤ ({3, 10, 15, 20} : Finset (Fin 31)).card) (Finset.card_le_card fun w hw => ?_)
    have sm : ∀ {A B : Finset (Fin 31)} {w}, A ∈ bases ck → B ∈ bases ck → A ≠ B → w ≠ 0 → 0 ∈ A → w ∈ A → w ∈ B → w ∈ sharedMates (bases ck) 0 :=
      fun {A B w} hA hB n n0 h1 h2 h3 => by
        exact mem_sharedMates.2 ⟨⟨A, hA, h2⟩, n0, ⟨A, hA, h1, h2⟩, A, hA, B, hB, n, h2, h3⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact sm m1 m6 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact sm m2 m7 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact sm m1 m4 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact sm m2 m8 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have := ho 15 2 ⟨_, m1, _, m4, by decide, by decide, by decide, ⟨_, m5, by decide⟩, ck_orth.2 (by decide +kernel), by decide, by decide⟩
    exact absurd this (by decide)

end OneHighRay.Examples
