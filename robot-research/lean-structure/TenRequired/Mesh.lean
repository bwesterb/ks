import TenRequired.Angles

/-! # The contact inequality at the knots -/

namespace TenRequired

open Real

set_option maxRecDepth 100000

/-- Twice the sum of `K` over the nine inner products, for the two mark angles `x`, `y`. -/
noncomputable def trigS (x y : ℝ) : ℝ := ∑ m : Fin 7, ∑ n : Fin 7, bt m n * cos (m * (4 * x)) * cos (n * (4 * y))

noncomputable def acc : ℝ := 2443 / 200000

/-- The penalty, as a function of the squared inner product of two marks. -/
noncomputable def bump (z : ℝ) : ℝ := max 0 (acc * ((z - 1 / 2) * (3 / 4 - z)))

/-- `G` at the knots. -/
noncomputable def gv (i : ℕ) : ℝ := (gI.getD (min i (240 - i)) 0 : ℤ) / 10 ^ 10

def bh (m n : ℕ) : ℤ := (bH.getD m []).getD n 0

def rowOf (i : ℕ) : Row :=
  ((List.range 7).map (fun m => cosI (4 * m * i)),
    (List.range 7).map (fun n => dot ((List.range 7).map (fun m => bh m n)) ((List.range 7).map (fun m => cosI (4 * m * i)))),
    10 ^ 15 + cosI (2 * i), gI.getD i 0)

theorem rows_eq : rows = (List.range 121).map rowOf := by decide +kernel

lemma pairsOK_get : ∀ (l : List Row), pairsOK l = true → ∀ i j (hj : j < l.length) (hij : i ≤ j),
    pairOK (l[i]'(hij.trans_lt hj)) l[j] = true
  | [], _, i, j, hj, _ => by simp at hj
  | a :: l, h, i, j, hj, hij => by
      simp only [pairsOK, Bool.and_eq_true, List.all_eq_true] at h
      cases i with
      | zero => exact h.1 _ (List.getElem_mem hj)
      | succ i =>
        cases j with
        | zero => omega
        | succ j => simpa using pairsOK_get l h.2 i j (by simpa using hj) (by omega)

lemma pair_ok {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 120) : pairOK (rowOf i) (rowOf j) = true := by
  have h := pairs_ok
  rw [rows_eq] at h
  have := pairsOK_get _ h i j (by simp; omega) hij
  rwa [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range] at this

lemma dot_range (f g : ℕ → ℤ) : dot ((List.range 7).map f) ((List.range 7).map g) = ∑ n : Fin 7, f n * g n := by
  have : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := by decide
  rw [this]
  simp only [List.map_cons, List.map_nil, dot, Fin.sum_univ_succ, Fin.sum_univ_zero]
  rfl

noncomputable def bR (m n : ℕ) : ℝ := (bh m n : ℤ)
noncomputable def cR (k : ℕ) : ℝ := (cosI k : ℤ)
noncomputable def gR (k : ℕ) : ℝ := (gI.getD k 0 : ℤ)

lemma bh_ok (m n : Fin 7) : |bt m n - bR m n / 10 ^ 15| ≤ 1 / 10 ^ 15 ∧ |bR m n / 10 ^ 15| ≤ 2 / 10 ^ 3 := by
  have h : ∀ m n : Fin 7, |(bI.getD m []).getD n 0 * 10 ^ 15 - bh m n * (bD : ℤ)| ≤ (bD : ℤ) ∧ |bh m n| ≤ (2 * 10 ^ 12 : ℤ) := by decide +kernel
  obtain ⟨h1, h2⟩ := h m n
  have D0 : (0:ℝ) < (bD : ℕ) := by norm_num [bD]
  have h1 : |(((bI.getD m []).getD n 0 : ℤ) : ℝ) * 10 ^ 15 - bR m n * ((bD : ℕ) : ℝ)| ≤ ((bD : ℕ) : ℝ) := by unfold bR; exact_mod_cast h1
  have h2 : |bR m n| ≤ 2 * 10 ^ 12 := by unfold bR; exact_mod_cast h2
  constructor
  · unfold bt
    rw [div_sub_div _ _ D0.ne' (by norm_num), abs_div, abs_of_pos (mul_pos D0 (by norm_num : (0:ℝ) < 10 ^ 15)),
      div_le_div_iff₀ (by positivity) (by norm_num), mul_comm ((bD : ℕ) : ℝ) (bR m n)]
    nlinarith
  · rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 10 ^ 15), div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith

lemma term_err {b b' c c' d d' : ℝ} (h1 : |b - b'| ≤ 1 / 10 ^ 15) (h2 : |b'| ≤ 2 / 10 ^ 3) (hc : |c| ≤ 1) (hd : |d| ≤ 1)
    (h3 : |c - c'| ≤ 2 / 10 ^ 12) (h4 : |d - d'| ≤ 2 / 10 ^ 12) : b * c * d ≤ b' * c' * d' + 2 / 10 ^ 14 := by
  have c1 : |c'| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub c' c
    rw [abs_sub_comm] at this; norm_num at h3; linarith
  have t1 : |(b - b') * c * d| ≤ 1 / 10 ^ 15 * 1 * 1 := by rw [abs_mul, abs_mul]; gcongr
  have t2 : |b' * (c - c') * d| ≤ 2 / 10 ^ 3 * (2 / 10 ^ 12) * 1 := by rw [abs_mul, abs_mul]; gcongr
  have t3 : |b' * c' * (d - d')| ≤ 2 / 10 ^ 3 * 2 * (2 / 10 ^ 12) := by rw [abs_mul, abs_mul]; gcongr
  have := le_abs_self ((b - b') * c * d)
  have := le_abs_self (b' * (c - c') * d)
  have := le_abs_self (b' * c' * (d - d'))
  linarith

lemma cosR (k : ℕ) : |cos (k * hD) - cR k / 10 ^ 15| ≤ 2 / 10 ^ 12 := by
  have h := cosI_ok k
  change |10 ^ 15 * cos (k * hD) - cR k| ≤ 2000 at h
  rw [show cos (k * hD) - cR k / 10 ^ 15 = (10 ^ 15 * cos (k * hD) - cR k) / 10 ^ 15 by field_simp, abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 10 ^ 15), div_le_iff₀ (by norm_num)]
  norm_num at h ⊢; exact h

lemma sq_cos (i : ℕ) : |cos (i * hD) ^ 2 - (10 ^ 15 + cR (2 * i) : ℝ) / (2 * 10 ^ 15)| ≤ 1 / 10 ^ 12 := by
  have h := cosR (2 * i)
  have e : cos (((2 * i : ℕ) : ℝ) * hD) = 2 * cos (i * hD) ^ 2 - 1 := by
    rw [← cos_two_mul]; congr 1; push_cast; ring
  rw [e] at h
  rw [abs_le] at h ⊢
  constructor <;> [have := h.1; have := h.2] <;> ring_nf at this ⊢ <;> linarith

lemma mesh' {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 120) :
    trigS (i * hD) (j * hD) + bump (cos (i * hD) ^ 2 * cos (j * hD) ^ 2) - gv i - gv j ≤ 63691430 / 10 ^ 10 := by
  have h := pair_ok hij hj
  simp only [pairOK, rowOf, decide_eq_true_eq, dot_range] at h
  rw [show pM = 63691429 from rfl] at h
  have h : ((∑ n : Fin 7, (∑ m : Fin 7, bR m n * cR (4 * m * i)) * cR (4 * n * j)) * (32 * 10 ^ 20) +
      max 0 (2443 * (((10 ^ 15 + cR (2 * i)) * (10 ^ 15 + cR (2 * j)) - 2 * 10 ^ 30) *
        (3 * 10 ^ 30 - (10 ^ 15 + cR (2 * i)) * (10 ^ 15 + cR (2 * j))))) : ℝ) ≤
      (63691429 + gR i + gR j) * (32 * 10 ^ 55) := by unfold bR cR gR; exact_mod_cast h
  have g1 : ∀ k ≤ 120, gv k = gR k / 10 ^ 10 := by
    intro k hk; unfold gv gR; rw [min_eq_left (by omega)]
  rw [g1 i (hij.trans hj), g1 j hj]
  have hS : trigS (i * hD) (j * hD) ≤
      (∑ n : Fin 7, (∑ m : Fin 7, bR m n * cR (4 * m * i)) * cR (4 * n * j)) / 10 ^ 45 + 98 / 10 ^ 14 := by
    have ang : ∀ (m i : ℕ), cos (m * (4 * (i * hD))) = cos (((4 * m * i : ℕ) : ℝ) * hD) := by
      intro m i; congr 1; push_cast; ring
    have t : ∀ m n : Fin 7, bt m n * cos (m * (4 * (i * hD))) * cos (n * (4 * (j * hD))) ≤
        bR m n / 10 ^ 15 * (cR (4 * m * i) / 10 ^ 15) * (cR (4 * n * j) / 10 ^ 15) + 2 / 10 ^ 14 := by
      intro m n
      have e1 := ang m i
      have e2 := ang n j
      rw [e1, e2]
      exact term_err (bh_ok m n).1 (bh_ok m n).2 (abs_cos_le_one _) (abs_cos_le_one _) (cosR _) (cosR _)
    refine (Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => t m n).trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_comm, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun m _ => by ring
    · norm_num
  have hB : bump (cos (i * hD) ^ 2 * cos (j * hD) ^ 2) ≤
      max 0 (2443 * (((10 ^ 15 + cR (2 * i)) * (10 ^ 15 + cR (2 * j)) - 2 * 10 ^ 30) *
        (3 * 10 ^ 30 - (10 ^ 15 + cR (2 * i)) * (10 ^ 15 + cR (2 * j))))) / (32 * 10 ^ 65) + 1 / 10 ^ 11 := by
    have a := sq_cos i
    have b := sq_cos j
    have p1 := cos_sq_le_one (i * hD)
    have p2 := cos_sq_le_one (j * hD)
    have p3 := sq_nonneg (cos (i * hD))
    have p4 := sq_nonneg (cos (j * hD))
    set u : ℝ := (10 ^ 15 + cR (2 * i) : ℝ) / (2 * 10 ^ 15) with hu
    set v : ℝ := (10 ^ 15 + cR (2 * j) : ℝ) / (2 * 10 ^ 15) with hv
    have e1 : (10 ^ 15 + cR (2 * i) : ℝ) = u * (2 * 10 ^ 15) := by rw [hu]; field_simp
    have e2 : (10 ^ 15 + cR (2 * j) : ℝ) = v * (2 * 10 ^ 15) := by rw [hv]; field_simp
    rw [e1, e2]
    generalize cos (i * hD) ^ 2 = U at *
    generalize cos (j * hD) ^ 2 = V at *
    have ev : |U * V - u * v| ≤ 3 / 10 ^ 12 := by
      rw [show U * V - u * v = (U - u) * V + (V - v) * U - (U - u) * (V - v) by ring]
      have q1 : |(U - u) * V| ≤ 1 / 10 ^ 12 * 1 := by rw [abs_mul, abs_of_nonneg p4]; gcongr
      have q2 : |(V - v) * U| ≤ 1 / 10 ^ 12 * 1 := by rw [abs_mul, abs_of_nonneg p3]; gcongr
      have q3 : |(U - u) * (V - v)| ≤ 1 / 10 ^ 12 * (1 / 10 ^ 12) := by rw [abs_mul]; gcongr
      have r1 := abs_sub ((U - u) * V + (V - v) * U) ((U - u) * (V - v))
      have r2 := abs_add_le ((U - u) * V) ((V - v) * U)
      linarith
    have hz0 : 0 ≤ U * V := mul_nonneg p3 p4
    have hz1 : U * V ≤ 1 := by nlinarith
    generalize U * V = Z at *
    rw [show u * (2 * 10 ^ 15) * (v * (2 * 10 ^ 15)) = u * v * (4 * 10 ^ 30) by ring]
    generalize u * v = z at *
    obtain ⟨w1, w2⟩ := abs_le.1 ev
    have m0 := le_max_left (0:ℝ) (2443 * ((z * (4 * 10 ^ 30) - 2 * 10 ^ 30) * (3 * 10 ^ 30 - z * (4 * 10 ^ 30))))
    have m1 := le_max_right (0:ℝ) (2443 * ((z * (4 * 10 ^ 30) - 2 * 10 ^ 30) * (3 * 10 ^ 30 - z * (4 * 10 ^ 30))))
    set M := max (0:ℝ) (2443 * ((z * (4 * 10 ^ 30) - 2 * 10 ^ 30) * (3 * 10 ^ 30 - z * (4 * 10 ^ 30))))
    refine max_le (by positivity) ?_
    have m2 : acc * ((z - 1 / 2) * (3 / 4 - z)) ≤ M / (32 * 10 ^ 65) := by
      rw [le_div_iff₀ (by norm_num)]
      refine le_trans (le_of_eq ?_) m1
      unfold acc; ring
    have m3 : (Z - 1 / 2) * (3 / 4 - Z) - (z - 1 / 2) * (3 / 4 - z) ≤ 1 / 10 ^ 11 := by
      have : (Z - 1 / 2) * (3 / 4 - Z) - (z - 1 / 2) * (3 / 4 - z) = (Z - z) * (5 / 4 - Z - z) := by ring
      rw [this]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      have : |5 / 4 - Z - z| ≤ 3 := by norm_num at w1 w2; rw [abs_le]; constructor <;> linarith
      refine (mul_le_mul ev this (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have : acc * ((Z - 1 / 2) * (3 / 4 - Z)) ≤ acc * ((z - 1 / 2) * (3 / 4 - z)) + 1 / 10 ^ 11 := by
      unfold acc at *; norm_num at m3 ⊢; linarith
    linarith
  have h' := div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 32 * 10 ^ 65)
  rw [add_div] at h'
  have e : (∑ n : Fin 7, (∑ m : Fin 7, bR m n * cR (4 * m * i)) * cR (4 * n * j)) * (32 * 10 ^ 20) / (32 * 10 ^ 65)
    = (∑ n : Fin 7, (∑ m : Fin 7, bR m n * cR (4 * m * i)) * cR (4 * n * j)) / 10 ^ 45 := by
    rw [div_eq_div_iff (by norm_num) (by norm_num)]; ring
  rw [e] at h'
  have e' : ((63691429 + gR i + gR j) * (32 * 10 ^ 55) / (32 * 10 ^ 65) : ℝ) =
      63691429 / 10 ^ 10 + gR i / 10 ^ 10 + gR j / 10 ^ 10 := by ring
  rw [e'] at h'
  norm_num at hS hB h' ⊢
  linarith

lemma bt_symm (m n : Fin 7) : bt m n = bt n m := by
  have : ∀ m n : Fin 7, (bI.getD m []).getD n 0 = (bI.getD n []).getD m 0 := by decide +kernel
  unfold bt; rw [this]

lemma trigS_symm (x y : ℝ) : trigS x y = trigS y x := by
  unfold trigS
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by rw [bt_symm]; ring

/-- **The contact inequality at the knots.** -/
theorem mesh {i j : ℕ} (hi : i ≤ 120) (hj : j ≤ 120) :
    trigS (i * hD) (j * hD) + bump (cos (i * hD) ^ 2 * cos (j * hD) ^ 2) - gv i - gv j ≤ 63691430 / 10 ^ 10 := by
  rcases le_total i j with h | h
  · exact mesh' h hj
  · have := mesh' h hi
    rw [trigS_symm, mul_comm (cos (j * hD) ^ 2)] at this
    linarith

end TenRequired
