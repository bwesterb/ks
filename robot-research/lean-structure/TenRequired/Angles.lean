import TenRequired.Check
import WeightedWinners.Angular

/-! # The tables are right: cosines, rows, coefficients -/

namespace TenRequired

open Real WeightedWinners

set_option maxRecDepth 100000

/-- The mesh: 240 steps in a quarter turn. -/
noncomputable def hD : ℝ := π / 480

lemma hD_pos : 0 < hD := by unfold hD; positivity
lemma hD_eq : hh 480 = hD := by unfold hh hD; norm_num

lemma cos_15 : (9781476007338056379285667 / 10 ^ 25 : ℝ) ≤ cos (π / (15 : ℕ)) ∧
    cos (π / (15 : ℕ)) ≤ 9781476007338056379285668 / 10 ^ 25 := by
  have s5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have s3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have s50 := sqrt_nonneg (5:ℝ)
  have s30 := sqrt_nonneg (3:ℝ)
  have c2 : cos (2 * (π / 5)) = (√5 - 1) / 4 := by
    rw [cos_two_mul, cos_pi_div_five]; linear_combination (1 / 8) * s5
  have hs : 0 ≤ sin (2 * (π / 5)) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
  have s2 : sin (2 * (π / 5)) ^ 2 = 1 - ((√5 - 1) / 4) ^ 2 := by rw [← c2]; linarith [sin_sq_add_cos_sq (2 * (π / 5))]
  have e : cos (π / (15 : ℕ)) = (√5 - 1) / 4 * (1 / 2) + sin (2 * (π / 5)) * (√3 / 2) := by
    rw [← c2, ← cos_pi_div_three, ← sin_pi_div_three, ← cos_sub]; congr 1; push_cast; ring
  have a1 : (2236067977499789696409173668 / 10 ^ 27 : ℝ) ≤ √5 := le_sqrt_of_sq_le (by norm_num)
  have a2 : √5 ≤ (2236067977499789696409173669 / 10 ^ 27 : ℝ) := (sqrt_le_left (by norm_num)).2 (by norm_num)
  have b1 : (1732050807568877293527446341 / 10 ^ 27 : ℝ) ≤ √3 := le_sqrt_of_sq_le (by norm_num)
  have b2 : √3 ≤ (1732050807568877293527446342 / 10 ^ 27 : ℝ) := (sqrt_le_left (by norm_num)).2 (by norm_num)
  have d1 : (951056516295153572116439333 / 10 ^ 27 : ℝ) ≤ sin (2 * (π / 5)) := by
    refine le_of_sq_le_sq ?_ hs
    rw [s2]; nlinarith
  have d2 : sin (2 * (π / 5)) ≤ (951056516295153572116439334 / 10 ^ 27 : ℝ) := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [s2]; nlinarith
  rw [e]
  have m1 := mul_le_mul d1 b1 (by norm_num) hs
  have m2 := mul_le_mul d2 b2 s30 (by norm_num)
  constructor
  · norm_num at m1 a1 ⊢; linarith
  · norm_num at m2 a2 ⊢; linarith

lemma cos_480 : (9999785816641292023250811 / 10 ^ 25 : ℝ) ≤ cos (π / 480) ∧ cos (π / 480) ≤ 9999785816641292023250815 / 10 ^ 25 := by
  have h1 := cos_half (a := 9945218953682733369226918 / 10 ^ 25) (b := 9945218953682733369226921 / 10 ^ 25) (m := 15) (by norm_num) cos_15 (by norm_num) (by norm_num) (by norm_num)
  have h2 := cos_half (a := 9986295347545738737844919 / 10 ^ 25) (b := 9986295347545738737844922 / 10 ^ 25) (m := 30) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num)
  have h3 := cos_half (a := 9996573249755572800367607 / 10 ^ 25) (b := 9996573249755572800367611 / 10 ^ 25) (m := 60) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num)
  have h4 := cos_half (a := 9999143275740070322489219 / 10 ^ 25) (b := 9999143275740070322489223 / 10 ^ 25) (m := 120) (by norm_num) h3 (by norm_num) (by norm_num) (by norm_num)
  have h5 := cos_half (a := 9999785816641292023250811 / 10 ^ 25) (b := 9999785816641292023250815 / 10 ^ 25) (m := 240) (by norm_num) h4 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h5; norm_num; exact h5

theorem one_ok : Enc (10 ^ 15) hD 1 one480 := by
  obtain ⟨c1, c2⟩ := cos_480
  have s0 : 0 ≤ sin (π / 480) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
  have sq := sin_sq_add_cos_sq (π / 480)
  have c0 : (0:ℝ) ≤ 9999785816641292023250811 / 10 ^ 25 := by norm_num
  have q1 := pow_le_pow_left₀ c0 c1 2
  have q2 := pow_le_pow_left₀ (c0.trans c1) c2 2
  have l : (6544937967351 / 10 ^ 15 : ℝ) ≤ sin (π / 480) := le_of_sq_le_sq (by norm_num at q2 ⊢; linarith) s0
  have u : sin (π / 480) ≤ (6544937967352 / 10 ^ 15 : ℝ) := le_of_sq_le_sq (by norm_num at q1 ⊢; linarith) (by norm_num)
  constructor <;> norm_num [one480, hD] at c1 c2 l u ⊢ <;> linarith

lemma len_cosT : cosT.length = 240 := by decide +kernel

theorem cos_ok : ∀ i (hi : i < ((10 ^ 15, 10 ^ 15, 0, 0) :: cosT).length),
    Enc (10 ^ 15) hD i (((10 ^ 15, 10 ^ 15, 0, 0) :: cosT)[i]) := by
  intro i hi
  refine (fun this => ?_ : _ → _) (steps_sound (P := 10 ^ 15) (by norm_num) one_ok cosT (10 ^ 15, 10 ^ 15, 0, 0) 0
    (by constructor <;> norm_num) (by decide +kernel) (fun j hj => ?_) i hi)
  · rwa [zero_add] at this
  · have hj : j ≤ 240 := by rw [len_cosT] at hj; omega
    have hj : (j:ℝ) ≤ 240 := by exact_mod_cast hj
    have hπ := pi_pos
    unfold hD
    exact cos_nonneg_of_neg_pi_div_two_le_of_le (by have : 0 ≤ (j:ℝ) * (π / 480) := by positivity
                                                    linarith) (by nlinarith)

/-- The table with its first entry, lower ends only. -/
def cosL : List ℕ := 10 ^ 15 :: cosT.map fun e => e.1

/-- `10¹⁵ cos (k π / 480)`, rounded. -/
def cosI (k : ℕ) : ℤ :=
  let r := min (k % 960) (960 - k % 960)
  if r ≤ 240 then (cosL.getD r 0 : ℤ) else -(cosL.getD (480 - r) 0 : ℤ)

def widthOK : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | e :: l => Nat.ble e.2.1 (e.1 + 2000) && widthOK l

lemma widthOK_get : ∀ (l : List (ℕ × ℕ × ℕ × ℕ)), widthOK l = true → ∀ i (hi : i < l.length), (l[i]).2.1 ≤ (l[i]).1 + 2000
  | [], _, i, hi => by simp at hi
  | e :: l, h, i, hi => by
      simp only [widthOK, Bool.and_eq_true, Nat.ble_eq] at h
      cases i with
      | zero => simpa using h.1
      | succ i => simpa using widthOK_get l h.2 i (by simpa using hi)

lemma cosL_ok {r : ℕ} (hr : r ≤ 240) : |10 ^ 15 * cos (r * hD) - (cosL.getD r 0 : ℕ)| ≤ 2000 := by
  have hl : r < ((10 ^ 15, 10 ^ 15, 0, 0) :: cosT : List (ℕ × ℕ × ℕ × ℕ)).length := by
    rw [List.length_cons, len_cosT]; omega
  have h := cos_ok r hl
  have w := widthOK_get ((10 ^ 15, 10 ^ 15, 0, 0) :: cosT) (by decide +kernel) r hl
  have e : cosL = ((10 ^ 15, 10 ^ 15, 0, 0) :: cosT : List (ℕ × ℕ × ℕ × ℕ)).map fun e => e.1 := rfl
  rw [e, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map]
  have h1 := h.cl; have h2 := h.ch
  generalize ((10 ^ 15, 10 ^ 15, 0, 0) :: cosT : List (ℕ × ℕ × ℕ × ℕ))[r] = t at *
  have w : (t.2.1 : ℝ) ≤ t.1 + 2000 := by exact_mod_cast w
  push_cast at h1 h2
  rw [abs_le]; constructor <;> linarith

theorem cosI_ok (k : ℕ) : |10 ^ 15 * cos (k * hD) - cosI k| ≤ 2000 := by
  set r := min (k % 960) (960 - k % 960) with hr
  have h2 : k % 960 < 960 := Nat.mod_lt _ (by norm_num)
  have e : cos (k * hD) = cos (r * hD) := by
    have h1 : k = 960 * (k / 960) + k % 960 := (Nat.div_add_mod k 960).symm
    have h3 : cos (k * hD) = cos ((k % 960 : ℕ) * hD) := by
      have : (k : ℝ) * hD = (k % 960 : ℕ) * hD + (k / 960 : ℕ) * (2 * π) := by
        have : (k : ℝ) = 960 * (k / 960 : ℕ) + (k % 960 : ℕ) := by exact_mod_cast h1
        rw [this]; unfold hD; ring
      rw [this, cos_add_nat_mul_two_pi]
    rcases min_choice (k % 960) (960 - k % 960) with h | h
    · rw [h3, hr, h]
    · rw [h3, hr, h, ← cos_neg, ← cos_add_two_pi]
      congr 1; rw [Nat.cast_sub h2.le]; unfold hD; push_cast; ring
  have r1 : r ≤ 480 := by omega
  unfold cosI
  simp only [← hr]
  rw [e]
  split
  · next h => exact_mod_cast cosL_ok h
  · next h =>
    have := cosL_ok (r := 480 - r) (by omega)
    rw [Nat.cast_sub r1, show (((480 : ℕ) : ℝ) - r) * hD = π - r * hD by unfold hD; push_cast; ring, cos_pi_sub] at this
    rw [← abs_neg]; push_cast at this ⊢
    convert this using 2; ring

end TenRequired
