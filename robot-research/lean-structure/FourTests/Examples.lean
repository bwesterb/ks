import FourTests.Main

/-! Controls: the hypotheses can be met, and the key hypotheses are needed. -/

open Matrix

namespace FourTests

/-- The three coordinate vectors with their own labels, threshold `c`. -/
noncomputable def axes : Fin 3 → Test := fun i => ⟨Pi.single i 1, i, c⟩

theorem axes_good : ∀ j, (axes j).Good := fun j => ⟨by simp [axes], le_rfl, c_lt_one⟩
theorem axes_two : TwoLabels axes := ⟨0, 1, by simp [axes]⟩
theorem axes_pass : Passes axes 1 := fun j => by simpa [axes, Test.score, Matrix.col, Matrix.one_apply] using c_lt_one

/-- The hypotheses of the maximiser theorem can be met. -/
theorem axes_log : ∃! W, LogMax axes (fun _ => 1) W ∧ W ∈ SO3 := log_maximiser _ axes _ axes_good axes_two (fun _ => one_pos) ⟨1, subset_convexHull ℝ _ one_mem, axes_pass⟩

/-- The hypotheses of the theorem on signs can be met. -/
theorem axes_unoriented : (∃ P : M3, Pᵀ * P = 1 ∧ ∀ j, (axes j).t < |(axes j).score P|) ↔ ∃ R ∈ SO3, Passes axes R :=
  unoriented_rays _ axes id (fun j => ⟨(axes_good j).unit, le_rfl⟩) (fun _ => rfl)
    (by convert one_mem using 1; ext i k; simp [axes, Matrix.one_apply, Pi.single_apply, eq_comm]) (fun j => by simp [axes])

/-- **The threshold is needed**: with thresholds below `c` an average can pass while no frame does. -/
theorem average_needs_45 : ¬ ∀ (ι : Type) [Fintype ι] (T : ι → Test), (∀ j, (T j).x ⬝ᵥ (T j).x = 1 ∧ 0 < (T j).t ∧ (T j).t < 1) → (∃ W ∈ Averages, Passes T W) → ∃ R ∈ SO3, Passes T R := fun h => by
  obtain ⟨m, e, h1, h2, -, h3⟩ := below_fails (c / 2) (half_pos c_pos) (half_lt_self c_pos)
  exact h3 (h _ _ (fun j => ⟨(h1 j).1, by rw [(h1 j).2]; exact half_pos c_pos, by rw [(h1 j).2]; linarith [c_lt_one, c_pos]⟩) h2)

/-- **Three tests do not suffice.** -/
theorem three_fail : ¬ ∀ (ι : Type) [Fintype ι] (T : ι → Test), (∀ j, (T j).Good) → Sublists 3 T → ∃ R ∈ SO3, Passes T R := fun h => by
  obtain ⟨h1, h2, h3⟩ := four_needed c le_rfl c_lt_one
  obtain ⟨R, hR, hp⟩ := h _ _ h1 h2
  exact h3 ⟨R, subset_convexHull ℝ _ hR, hp⟩

/-- **Two labels are needed in the lemma**: the single test `e₁`, label 1, is maximal at the identity and at a half turn. -/
theorem one_label_not_unique : ∃ (T : Fin 1 → Test) (U : M3), (T 0).Good ∧ U ∈ SO3 ∧ (T 0).score U = 1 ∧ (T 0).score 1 = 1 ∧ U ≠ 1 := by
  refine ⟨fun _ => ⟨Pi.single 0 1, 0, c⟩, rot ![1, 0, 0, 0], ⟨by simp, le_rfl, c_lt_one⟩, rot_mem (by simp [len]), ?_, ?_, fun e => ?_⟩
  · simp [Test.score, rot, Matrix.col]
  · simp [Test.score, Matrix.col]
  · have := congrFun (congrFun e 1) 1
    simp [rot] at this; linarith

/-- **The orientation matters in (6)**: the triple `e₁, e₂, -e₃` has product sum `L = 0` and violates the inequality, so no frame fits it. -/
theorem left_handed : ¬ ∃ R ∈ SO3, c < ![1, 0, 0] ⬝ᵥ R.col 0 ∧ c < ![0, 1, 0] ⬝ᵥ R.col 1 ∧ c < ![0, 0, -1] ⬝ᵥ R.col 2 := fun h => by
  have := scalar_test ![1, 0, 0] ![0, 1, 0] ![0, 0, -1] (by simp [dotProduct, Fin.sum_univ_three]) (by simp [dotProduct, Fin.sum_univ_three]) (by simp [dotProduct, Fin.sum_univ_three]) h
  simp [dotProduct, Fin.sum_univ_three, Matrix.det_fin_three] at this
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

end FourTests
