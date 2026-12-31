import NineCuts.Main
import SevenApart.Examples

/-!
# Controls for 027h and 027i
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open EightMargin (ForcesPole)
open TwoTerminals (absCos Extends)

namespace NineCuts

/-- **`ForcesPole` can be met**, by at most thirteen bases.  (Whether nine can do it is not known here.) -/
theorem forces_met : ∃ (v : E) (F : Finset (Finset Line)), v ≠ 0 ∧ IsRays vec ∧ (∀ t ∈ F, IsBase vec t) ∧ F.card ≤ 13 ∧ ForcesPole vec v F := by
  obtain ⟨A, -, -, nA, -⟩ := exists_frame
  have a : Line := Projectivization.mk ℝ A (fun h => by rw [h, norm_zero] at nA; norm_num at nA)
  obtain ⟨F, -, h1, h2, h3⟩ := zero_from_thirteen a
  exact ⟨vec a, F, vec_ne a, isRays_vec, h2, h1, h3⟩

/-- **The number nine matters**: the facts used for the cuts are false for fourteen bases. -/
theorem not_level_fourteen : ¬Level 14 := fun h => by
  obtain ⟨v, F, h1, h2, h3, h4, h5⟩ := forces_met
  exact (both_self h1).1 (h.zero vec v F h2 h1 h3 (by omega)) h5

/-- **`7/8` cannot be replaced by `0.7197`** in `six_bases`. -/
theorem six_not_below : ∃ (a b : Line) (F : Finset (Finset Line)), (∀ t ∈ F, IsBase vec t) ∧ F.card ≤ 6 ∧ 7197 / 10000 < absCos (vec a) (vec b) ∧
    ¬Extends vec a b F := by
  obtain ⟨A, B, -, nA, nB, -, AB, -⟩ := exists_frame
  have p := p6_bounds
  have e : √(1 - p6 ^ 2) ^ 2 = 1 - p6 ^ 2 := Real.sq_sqrt (by nlinarith)
  have AA : ⟪A, A⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, nA]; norm_num
  have BB : ⟪B, B⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, nB]; norm_num
  have BA : ⟪B, A⟫_ℝ = 0 := by rw [real_inner_comm]; exact AB
  have nY : ‖p6 • A + √(1 - p6 ^ 2) • B‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, AA, BB, AB, BA]
    linear_combination e
  have n0 : ∀ {z : E}, ‖z‖ = 1 → z ≠ 0 := fun h h' => by rw [h', norm_zero] at h; norm_num at h
  have h : absCos (vec (Projectivization.mk ℝ A (n0 nA))) (vec (Projectivization.mk ℝ _ (n0 nY))) = p6 := by
    refine (TwoTerminals.absCos_rep nA nY (n0 nA) (n0 nY)).trans ?_
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, AA, AB, mul_one, mul_zero, add_zero, abs_of_nonneg (by linarith)]
  obtain ⟨F, hF, o⟩ := six_suffice (by linarith) le_rfl _ _ h
  exact ⟨_, _, F, o.1, hF, by rw [h]; linarith, o.2⟩

/-- **`ForcesPole` is needed for the crossing edges**: two bases without any crossing edge (all inner products between them are nonzero). -/
theorem forcing_needed : ∃ (x : Fin 6 → E) (C D : Finset (Finset (Fin 6))) (v : E), IsRays x ∧ v ≠ 0 ∧ (∀ t ∈ C ∪ D, IsBase x t) ∧ C.card = 1 ∧ D.card = 1 ∧
    ∀ a b, ¬Crossing x v C D a b := by
  let f : Fin 6 → ℤ := ![1, 0, 0, 1, 2, 2]
  let g : Fin 6 → ℤ := ![0, 1, 0, 2, 1, -2]
  let h : Fin 6 → ℤ := ![0, 0, 1, 2, -2, 1]
  have gr : ∀ i j, f i * f j + g i * g j + h i * h j = 0 → ⟪SevenApart.vec (f i) (g i) (h i), SevenApart.vec (f j) (g j) (h j)⟫_ℝ = 0 := fun i j e => by
    rw [SevenApart.vec_inner, e, Int.cast_zero]
  have R : IsRays fun i => SevenApart.vec (f i) (g i) (h i) := SevenApart.vec_rays (by decide) (by decide)
  refine ⟨fun i => SevenApart.vec (f i) (g i) (h i), {{0, 1, 2}}, {{3, 4, 5}}, SevenApart.vec 1 2 3, R, fun e => ?_, ?_, rfl, rfl, ?_⟩
  · have := SevenApart.vec_inner 1 2 3 1 2 3
    rw [e, inner_zero_left] at this; norm_num at this
  · intro t ht
    simp only [Finset.mem_union, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact SimpleGraph.is3Clique_iff.2 ⟨0, 1, 2, ⟨by decide, gr _ _ (by decide)⟩, ⟨by decide, gr _ _ (by decide)⟩, ⟨by decide, gr _ _ (by decide)⟩, rfl⟩
    · exact SimpleGraph.is3Clique_iff.2 ⟨3, 4, 5, ⟨by decide, gr _ _ (by decide)⟩, ⟨by decide, gr _ _ (by decide)⟩, ⟨by decide, gr _ _ (by decide)⟩, rfl⟩
  · rintro a b ⟨⟨s, hs, ha⟩, ⟨t, ht, hb⟩, -, -, o⟩
    rw [Finset.mem_singleton] at hs ht
    subst hs; subst ht
    rw [SevenApart.vec_inner, Int.cast_eq_zero] at o
    revert a b
    decide

/-- **The tests refuse** a table that is too good by 3 in 10^11, and entries that are too small by one unit. -/
theorem tests_refuse : EightMargin.knotsOK 32 table6 (84361421832 + 3) 84895007773 391911617 = false ∧ linesOK 32 table6 30 (84371421833 + 3) = false ∧
    linesOK 32 table6 29 84371421833 = false ∧ stepOK (10 ^ 12) (tab.set 6 719779418356) 6 = false := by decide +kernel

end NineCuts
