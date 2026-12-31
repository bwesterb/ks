import SharedRaySix.Classify

/-! Integer coordinates of the four arrangements for the metrics of the text. -/

open scoped InnerProductSpace
open TriangleRules SevenAndThree

namespace SharedRaySix

/-- The diagonal metrics. -/
def met : Fin 4 → Fin 3 → ℕ := ![![2, 2, 1], ![1, 1, 1], ![1, 1, 1], ![2, 1, 2]]
def iA : Fin 3 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
def iB : Fin 4 → Fin 3 → Fin 3 → ℤ :=
  ![![![1, 3, 0], ![-3, 1, 0], ![0, 0, 1]], ![![1, 2, 0], ![-2, 1, 0], ![0, 0, 1]],
    ![![1, 1, 0], ![-1, 1, 0], ![0, 0, 1]], ![![1, 1, 0], ![-1, 2, 0], ![0, 0, 1]]]
def iC : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℤ :=
  ![![![![0, 1, 1], ![-3, 1, -2], ![-1, -1, 2]], ![![-1, 0, 1], ![-1, -3, -2], ![1, -1, 2]],
      ![![0, 1, -1], ![3, -1, -2], ![-1, -1, -2]], ![![-1, 0, -1], ![1, 3, -2], ![1, -1, -2]]],
    ![![![0, 1, 1], ![-2, 1, -1], ![-1, -1, 1]], ![![-1, 0, 1], ![-1, -2, -1], ![1, -1, 1]],
      ![![0, 1, -1], ![2, -1, -1], ![-1, -1, -1]], ![![-1, 0, -1], ![1, 2, -1], ![1, -1, -1]]],
    ![![![0, 1, 1], ![-1, 1, -1], ![-2, -1, 1]], ![![-1, 0, 1], ![-1, -1, -1], ![1, -2, 1]],
      ![![0, 1, -1], ![1, -1, -1], ![-2, -1, -1]], ![![-1, 0, -1], ![1, 1, -1], ![1, -2, -1]]],
    ![![![0, 1, 1], ![-1, 2, -1], ![-3, -2, 1]], ![![-1, 0, 1], ![-1, -1, -1], ![1, -4, 1]],
      ![![0, 2, -1], ![1, -2, -2], ![-3, -1, -1]], ![![-1, 0, -1], ![1, 1, -1], ![1, -4, -1]]]]

/-- The vector with integer coordinates `r`. -/
noncomputable def real (k : Fin 4) (r : Fin 3 → ℤ) : E :=
  vec (√(met k 0) * r 0) (√(met k 1) * r 1) (√(met k 2) * r 2)

theorem inner_real (k : Fin 4) (r s : Fin 3 → ℤ) :
    ⟪real k r, real k s⟫_ℝ = ((met k 0 * r 0 * s 0 + met k 1 * r 1 * s 1 + met k 2 * r 2 * s 2 : ℤ) : ℝ) := by
  have e : ∀ i, √((met k i : ℝ)) * √((met k i : ℝ)) = met k i := fun i => Real.mul_self_sqrt (Nat.cast_nonneg _)
  unfold real
  rw [inner_vec]; push_cast
  linear_combination (r 0 * s 0 : ℝ) * e 0 + (r 1 * s 1 : ℝ) * e 1 + (r 2 * s 2 : ℝ) * e 2

theorem sqrt_half : √(1 / 2 : ℝ) = √2 / 2 := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
  have : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  linarith

/-- The scalars from the model to integer coordinates. -/
noncomputable def cA : Fin 4 → Fin 3 → ℝ := ![![√2, √2, 1], ![1, 1, 1], ![1, 1, 1], ![√2, 1, √2]]
noncomputable def cB : Fin 4 → Fin 3 → ℝ := ![![√2, √2, 1], ![1, 1, 1], ![1, 1, 1], ![√2, 2, √2]]
noncomputable def cC : Fin 4 → Fin 4 → Fin 3 → ℝ :=
  ![fun _ => ![√2, 2, 2 * √2 / 3], fun _ => ![1, 1, 1 / 2], fun _ => ![1, 1, 1],
    ![![1, √2, √2], ![√2, √2, 2], ![2, 2 * √2, 2 * √2], ![√2, √2, 2]]]

theorem int_A (k : Fin 4) : SameLines (fun a => real k (iA a)) axes := by
  have q : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have s0 : √(2 : ℝ) ≠ 0 := by positivity
  refine sameLines_of fun a => ⟨cA k a, ?_, ?_⟩
  · fin_cases k <;> fin_cases a <;> simp [cA]
  · fin_cases k <;> fin_cases a <;> change vec _ _ _ = _ • vec _ _ _ <;> rw [smul_vec] <;> apply vec_congr <;>
      simp [met, iA, cA]

theorem int_B (k : Fin 4) : SameLines (fun a => real k (iB k a)) (second (slope k)) := by
  have q : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h := sqrt_half
  refine sameLines_of fun a => ⟨cB k a, ?_, ?_⟩
  · fin_cases k <;> fin_cases a <;> simp [cB]
  · fin_cases k <;> fin_cases a <;> change vec _ _ _ = _ • vec _ _ _ <;> rw [smul_vec] <;> apply vec_congr <;>
      simp [met, iB, cB, slope, -one_div, -Real.sqrt_inv, h] <;> linarith

theorem int_C (k j : Fin 4) : SameLines (fun a => real k (iC k j a)) (further k j) := by
  have q : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h := sqrt_half
  have q2 : √(2 : ℝ) ^ 2 = 2 := by rw [pow_two, q]
  have q3 : √(2 : ℝ) ^ 3 = 2 * √2 := by rw [pow_succ, q2]
  have q4 : √(2 : ℝ) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, q2]; norm_num
  refine sameLines_of fun a => ⟨cC k j a, ?_, ?_⟩
  · fin_cases k <;> fin_cases j <;> fin_cases a <;> simp [cC]
  · unfold further
    rw [h]
    fin_cases k <;> fin_cases j <;> fin_cases a <;> change vec _ _ _ = _ • vec _ _ _ <;> rw [smul_vec] <;>
      apply vec_congr <;> simp [met, iC, cC] <;> ring_nf <;> (try simp only [q2, q3, q4]) <;> ring_nf

end SharedRaySix
