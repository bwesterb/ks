import HighMultiplicity.Raw

/-!
# A circle bound in whole numbers

Three tangents of the circle bound, at the heights `1/√3`, `754/1179`, `760/1161`: `cN r k` is the least of the three.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace HighMultiplicity

open Classical TriangleRules
open PatternRule SharedWinner FlatBudget
open ReflectedRepairs (mass)

/-- An upper bound for the cost of winning one of `r` bases and losing to one of `k` blockers, in units of `10⁻⁷`. -/
def cN (r k : ℕ) : ℕ := min (116430 * r + 118508 * k) (min (72547 * r + 171983 * k) (446600 * k))

lemma num_75 : (-2701476000 / 10 ^ 11 : ℝ) < F (754/1179) ∧ F (754/1179) < -2701466000 / 10 ^ 11 := by
  have h1 : (58830855000 / 10 ^ 11 : ℝ) < Real.arctan (503/754) ∧ Real.arctan (503/754) < 58830866000 / 10 ^ 11 :=
    atan_bounds (l := 66710875331 / 10 ^ 11) (r := 66710875332 / 10 ^ 11) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [atanSum, Finset.sum_range_succ]) (by norm_num [atanSum, Finset.sum_range_succ])
  have h2 : (40325277000 / 10 ^ 11 : ℝ) < Real.arctan (503/1179) ∧ Real.arctan (503/1179) < 40325278500 / 10 ^ 11 :=
    atan_bounds (l := 42663273960 / 10 ^ 11) (r := 42663273961 / 10 ^ 11) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [atanSum, Finset.sum_range_succ]) (by norm_num [atanSum, Finset.sum_range_succ])
  obtain ⟨e1, e2⟩ := eta_rat (z := 754/1179) (s := 503/1179) (by norm_num) (by norm_num)
  rw [show (503/1179 / (754/1179) : ℝ) = 503/754 by norm_num] at e1
  rw [e2, e1]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma q75 : z1 ≤ (754/1179 : ℝ) ∧ (754/1179 : ℝ) ≤ z2 := by
  have := z1_sq; have := z1_pos; have := z2_sq; have := z2_pos
  constructor <;> nlinarith

/-- **`cN` is a circle bound.** -/
theorem cN_bound : CircleBound fun r k => (cN r k : ℝ) := by
  intro ι κ _ _ _ a B U h
  have b0 := ls_split h le_rfl (by have := z1_sq; have := z1_pos; have := z2_sq; have := z2_pos; nlinarith)
  have b1 := ls_split h q75.1 q75.2
  have b2 := ls_split h q6.1 q6.2
  have n1 := num_75
  have n2 := num_six
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have hi : (0:ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hk : (0:ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  show mass _ ≤ ((cN _ _ : ℕ) : ℝ)
  unfold cN mass
  generalize (Fintype.card ι) = r at *
  generalize (Fintype.card κ) = k at *
  -- one tangent
  have tan : ∀ (α β : ℝ) (c d : ℕ), Real.pi * dir.real (LS a B U) ≤ r * α + k * β → 10 ^ 7 * α ≤ Real.pi * c →
      10 ^ 7 * β ≤ Real.pi * d → 10 ^ 7 * dir.real (LS a B U) ≤ ((c * r + d * k : ℕ) : ℝ) := by
    intro α β c d h1 h2 h3
    refine of_pi ?_
    have := mul_le_mul_of_nonneg_left h2 hi
    have := mul_le_mul_of_nonneg_left h3 hk
    push_cast; linarith
  rw [Nat.cast_min, Nat.cast_min]
  refine le_min ?_ (le_min ?_ ?_)
  · exact tan _ _ _ _ b2 (by norm_num at n2 ⊢; linarith) (by norm_num at n2 ⊢; linarith)
  · exact tan _ _ _ _ b1 (by norm_num at n1 ⊢; linarith) (by norm_num at n1 ⊢; linarith)
  · have z : (0.57735 : ℝ) < z1 := by have := z1_sq; have := z1_pos; nlinarith
    have := tan _ _ 0 446600 b0 (by rw [F_z1]; push_cast; linarith) (by rw [F_z1]; push_cast; nlinarith)
    simpa using this

/-- Twice the cost of a high ray, in whole numbers. -/
def hN (r z j m : ℕ) : ℕ :=
  let c := min (2 * cN r (m + z)) (m * cN r 2 + z * cN (r - 1) 2)
  if j = 2 then min c (2 * (cN (r - 1) 2 + capped (m + z - 2))) else c

lemma high_cN (r z j m : ℕ) : high (fun r k => (cN r k : ℝ)) r z j m = (hN r z j m : ℝ) / 2 := by
  have two : (0:ℝ) ≤ 2 := by norm_num
  unfold high hN
  split_ifs <;> push_cast [Nat.cast_min]
  · rw [← min_div_div_right two, ← min_div_div_right two]; congr 2 <;> ring
  · rw [← min_div_div_right two]; congr 1; ring

end HighMultiplicity
