import Pentagon.General
import Pentagon.Graphs
import Interval.Examples

/-! Controls. -/

open scoped InnerProductSpace

namespace Pentagon

open TriangleRules Interval

/-- The hypotheses can be met: five different rays forming a ring, and two different such rings with a common diagonal. -/
theorem rings_exist : ∃ a b, IsRing a ∧ Distinct a ∧ IsRing b ∧ Distinct b ∧ diag a 0 = diag b 0 ∧
    diag a 1 ≠ diag b 1 := by
  obtain ⟨a, a1, a2, a3⟩ := exists_ring one_pos one_pos
  obtain ⟨b, b1, b2, b3⟩ := exists_ring one_pos two_pos
  refine ⟨a, b, a1, a2, b1, b2, by rw [a3, b3]; rfl, ?_⟩
  rw [a3, b3]; simp only [pt, surf, Matrix.cons_val]; norm_num

/-- The example of 005: right angles, paths, `D ≥ 0` and all five bounds `D ≤ H(x i)` hold, still the point is not in
the hull. -/
theorem hull_is_stronger : let x : Fin 5 → ℝ := ![3 / 15, 10 / 15, 10 / 15, 3 / 15, 3 / 15]
    (∀ i, x (i + 4) + x (i + 1) ≤ 1) ∧ (∀ i, 1 ≤ x i + x (i + 2) + x (i + 3)) ∧ 0 ≤ defect x ∧
    (∀ i, defect x ≤ H (x i)) ∧ ¬Tan x 0 1 1 ∧ x ∉ hull := by
  intro x
  have d : defect x = ((1 : ℕ) : ℝ) / (15 : ℕ) := by rw [defect_eq]; simp [x]; norm_num
  have t : ¬Tan x 0 1 1 := by
    unfold Tan
    rw [show (0 + 2 : Fin 5) = 2 from rfl, show (0 + 3 : Fin 5) = 3 from rfl, wt0, wt2, wt3, defect_eq]
    simp [x]; norm_num
  refine ⟨?_, ?_, by rw [d]; positivity, ?_, t, fun h => ?_⟩
  · intro i; fin_cases i <;> simp [x] <;> norm_num
  · intro i; fin_cases i <;> simp [x] <;> norm_num
  · intro i
    rw [d]
    fin_cases i
    · simpa [x] using okH_sound (d := 15) (D := 1) (x := 3) (by norm_num) (by decide)
    · simpa [x] using okH_sound (d := 15) (D := 1) (x := 10) (by norm_num) (by decide)
    · simpa [x] using okH_sound (d := 15) (D := 1) (x := 10) (by norm_num) (by decide)
    · simpa [x] using okH_sound (d := 15) (D := 1) (x := 3) (by norm_num) (by decide)
    · simpa [x] using okH_sound (d := 15) (D := 1) (x := 3) (by norm_num) (by decide)
  · rw [hull_eq_halves] at h; exact t (h.2.2.2 0 1 1 one_pos one_pos)

/-- The witness of 010: two points of the hull with the same `x 0` that break the inequality for two rings, by 1/12.
So 010 does not follow from inequalities for single rings. -/
theorem overlap_is_new : ∃ a ∈ hull, ∃ b ∈ hull, a 0 = b 0 ∧ defect a + wt b 0 + wt b 2 = 1 + 1 / 12 := by
  refine ⟨![3 / 12, 4 / 12, 6 / 12, 6 / 12, 4 / 12], ?_, ![3 / 12, 0, 9 / 12, 9 / 12, 3 / 12], ?_, rfl, ?_⟩
  · rw [hullPoly]
    refine ⟨?_, fun i => ?_, fun i => ?_⟩
    · rw [defect_eq]; simp; norm_num
    · fin_cases i <;> simp only [wt, defect_eq] <;> simp <;> norm_num
    · fin_cases i <;> simp only [wt, defect_eq] <;> simp <;> norm_num
  · rw [hullPoly]
    refine ⟨?_, fun i => ?_, fun i => ?_⟩
    · rw [defect_eq]; simp; norm_num
    · fin_cases i <;> simp only [wt, defect_eq] <;> simp <;> norm_num
    · fin_cases i <;> simp only [wt, defect_eq] <;> simp <;> norm_num
  · simp only [wt0, wt2, defect_eq]; simp; norm_num

/-- The closure in the hull theorem is needed: a corner is in the hull, and no mixture of rings of different rays. -/
theorem closure_needed : corner 0 ∈ hull ∧ corner 0 ∉ convexHull ℝ genuine := by
  have d : defect (corner 0) = 0 := by rw [defect_eq]; simp [corner, Fin.ext_iff]; norm_num
  constructor
  · rw [← hullTheorem]; exact closure_mono (subset_convexHull ℝ _) (corner_closure 0)
  · rw [hullOpen]
    rintro (h | h)
    · have := (genuine_iff.1 h).2; rw [d] at this; exact lt_irrefl _ this
    · have := h.1; rw [d] at this; exact lt_irrefl _ this

/-- is the row one of the new ones? -/
def Line.isNew : Line → Bool
  | .five .. => true
  | .two .. => true
  | _ => false

/-- one more on the multiplier of each new row -/
def Line.bump : Line → Line
  | .five a b c d e P Q D m => .five a b c d e P Q D (m + 1)
  | L => L

/-- Without the new rows, or with a changed multiplier, the certificates are refused. -/
theorem refused : check angle38 (angle38_cert.filter fun L => !L.isNew) = false ∧
    check order28_09 (order28_09_cert.filter fun L => !L.isNew) = false ∧
    check order28_33 (order28_33_cert.filter fun L => !L.isNew) = false ∧
    check angle38 (angle38_cert.map Line.bump) = false ∧ check angle38 [] = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The Conway-Kochen system has no certificate at all. -/
theorem ck_passes (C : List Line) : check Interval.ck C = false := by
  by_contra h
  exact not_embeddable (by simpa using h) ck_embeddable

end Pentagon
