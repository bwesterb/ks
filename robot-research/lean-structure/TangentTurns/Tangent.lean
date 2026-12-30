import TangentTurns.Statement
import TurnsHarmonic.Joint

/-!
# The penalty `(1 - √2 tan β)₊`, and one entry of an orthogonal matrix

(Shared with the library `MarkedComparisons` (042c): written there, copied here because 040c comes first.)
-/

open Matrix

namespace TangentTurns

open Turns TurnsHarmonic

/-! ### The function `pn` -/

theorem pn_nonneg (d : ℝ) : 0 ≤ pn d := le_max_left _ _

theorem pn_ge (d : ℝ) : 1 - √(2 * (1 - d) / (1 + d)) ≤ pn d := le_max_right _ _

theorem pn_one : pn 1 = 1 := by simp [pn]

theorem pn_le_one (d : ℝ) : pn d ≤ 1 := max_le zero_le_one (by linarith [Real.sqrt_nonneg (2 * (1 - d) / (1 + d))])

theorem pn_mono {d e : ℝ} (h0 : 0 ≤ d) (h : d ≤ e) : pn d ≤ pn e := by
  refine max_le_max le_rfl (sub_le_sub_left (Real.sqrt_le_sqrt ?_) _)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- With `p ≤ r` the squares of two numbers, `d = (r - p)/(p + r)`: the penalty is `(1 - √2 √(p/r))₊`. -/
theorem pn_ratio {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) :
    pn ((r - p) / (p + r)) = max 0 (1 - √2 * √(p / r)) := by
  have : 0 < p + r := by linarith
  have e : 2 * (1 - (r - p) / (p + r)) / (1 + (r - p) / (p + r)) = 2 * (p / r) := by
    have h1 : 1 + (r - p) / (p + r) = 2 * r / (p + r) := by field_simp; ring
    have h2 : 1 - (r - p) / (p + r) = 2 * p / (p + r) := by field_simp; ring
    rw [h1, h2]; field_simp
  rw [pn, e, Real.sqrt_mul (by norm_num)]

/-- The penalty in angles. -/
theorem pen_eq {θ : ℝ} (h : |θ| ≤ Real.pi / 4) : pen θ = max 0 (1 - √2 * Real.tan |θ|) := by
  have hpi := Real.pi_pos
  have c0 : 0 < Real.cos |θ| := Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg θ], by linarith⟩
  have e1 : Real.cos (2 * θ) = Real.cos (2 * |θ|) := by
    rw [← Real.cos_abs (2 * θ), abs_mul, abs_two]
  have c2 : 0 ≤ Real.cos (2 * |θ|) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg θ], by linarith⟩
  have t0 : 0 ≤ Real.tan |θ| := Real.tan_nonneg_of_nonneg_of_le_pi_div_two (abs_nonneg _) (by linarith)
  have sc := Real.sin_sq_add_cos_sq |θ|
  rw [pen, pn, e1, abs_of_nonneg c2]
  have e : 2 * (1 - Real.cos (2 * |θ|)) / (1 + Real.cos (2 * |θ|)) = 2 * Real.tan |θ| ^ 2 := by
    rw [Real.cos_two_mul, Real.tan_eq_sin_div_cos, div_pow,
      show 1 - (2 * Real.cos |θ| ^ 2 - 1) = 2 * Real.sin |θ| ^ 2 by linarith,
      show 1 + (2 * Real.cos |θ| ^ 2 - 1) = 2 * Real.cos |θ| ^ 2 by ring]
    field_simp
  rw [e, Real.sqrt_mul (by norm_num), Real.sqrt_sq t0]

/-- A linear lower bound, exact at `d = 1/3`, the end of the zero branch. -/
theorem pn_linear {d : ℝ} (_h0 : 0 ≤ d) (h1 : d ≤ 1) : 109 / 100 * (d - 1 / 3) ≤ pn d := by
  by_cases h : d ≤ 1 / 3
  · exact le_trans (by linarith) (pn_nonneg d)
  push Not at h
  refine le_trans ?_ (pn_ge d)
  have : √(2 * (1 - d) / (1 + d)) ≤ 1 - 109 / 100 * (d - 1 / 3) := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 h.le) (sq_nonneg (d - 13 / 20)), mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 h1)]
  linarith

/-- **The product inequality** in the form that is used: an entry that is 0 at the opposite place. -/
theorem zero_opposite {a D F X Y : ℝ} (ha : 0 ≤ a) (_hX : 0 ≤ X) (_hY : 0 ≤ Y) (hD : |D| ≤ 1) (hF : |F| ≤ 1)
    (hX2 : X ^ 2 = (1 - D) * (1 - F)) (hY2 : Y ^ 2 = (1 + D) * (1 + F)) (h : X ≤ a * Y) :
    1 - 2 * a ≤ pn |D| + pn |F| := by
  by_cases d1 : |D| = 1
  · rw [d1, pn_one]; linarith [pn_nonneg |F|]
  by_cases f1 : |F| = 1
  · rw [f1, pn_one]; linarith [pn_nonneg |D|]
  have d2 := lt_of_le_of_ne hD d1
  have f2 := lt_of_le_of_ne hF f1
  obtain ⟨d3, d4⟩ := abs_lt.1 d2
  obtain ⟨f3, f4⟩ := abs_lt.1 f2
  have r : ∀ t : ℝ, |t| < 1 → 0 ≤ (1 - |t|) / (1 + |t|) ∧ (1 - |t|) / (1 + |t|) ≤ (1 - t) / (1 + t) := by
    intro t ht
    have := abs_nonneg t
    have h3 := le_abs_self t
    refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
    rw [div_le_div_iff₀ (by linarith) (by linarith [(abs_lt.1 ht).1])]
    linarith
  obtain ⟨r1, r2⟩ := r D d2
  obtain ⟨r3, r4⟩ := r F f2
  obtain ⟨p, hp⟩ : ∃ p, p = √(2 * (1 - |D|) / (1 + |D|)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = √(2 * (1 - |F|) / (1 + |F|)) := ⟨_, rfl⟩
  have p0 : 0 ≤ p := hp ▸ Real.sqrt_nonneg _
  have q0 : 0 ≤ q := hq ▸ Real.sqrt_nonneg _
  have p2 : p ^ 2 = 2 * ((1 - |D|) / (1 + |D|)) := by
    rw [hp, Real.sq_sqrt (by rw [mul_div_assoc]; linarith), mul_div_assoc]
  have q2 : q ^ 2 = 2 * ((1 - |F|) / (1 + |F|)) := by
    rw [hq, Real.sq_sqrt (by rw [mul_div_assoc]; linarith), mul_div_assoc]
  have pq : p * q ≤ 2 * a := by
    refine le_of_sq_le_sq ?_ (by linarith)
    have k1 : (1 - D) / (1 + D) * ((1 - F) / (1 + F)) ≤ a ^ 2 := by
      rw [div_mul_div_comm, div_le_iff₀ (mul_pos (by linarith) (by linarith)), ← hX2, ← hY2, ← mul_pow]
      exact pow_le_pow_left₀ _hX h 2
    have k2 := mul_le_mul r2 r4 r3 (r1.trans r2)
    rw [mul_pow, p2, q2]; linarith
  have b1 := pn_ge |D|
  have b2 := pn_ge |F|
  rw [← hp] at b1
  rw [← hq] at b2
  have c1 := pn_nonneg |D|
  have c2 := pn_nonneg |F|
  by_cases hp1 : 1 ≤ p
  · nlinarith
  by_cases hq1 : 1 ≤ q
  · nlinarith
  push Not at hp1 hq1
  nlinarith [mul_nonneg (sub_nonneg.2 hp1.le) (sub_nonneg.2 hq1.le)]

/-! ### Symmetries of `act` -/

variable {R : Matrix (Fin 3) (Fin 3) ℝ}

theorem rowImb_perm (e f : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    rowImb (R.submatrix e f) i j = rowImb R (e i) (f j) := by
  unfold rowImb; simp only [submatrix_apply]
  rcases perm_two f j with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4]
  rw [abs_sub_comm]

theorem colImb_perm (e f : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    colImb (R.submatrix e f) i j = colImb R (e i) (f j) := by
  unfold colImb; simp only [submatrix_apply]
  rcases perm_two e i with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4]
  rw [abs_sub_comm]

theorem act_perm (e f : Equiv.Perm (Fin 3)) (i j : Fin 3) : act (R.submatrix e f) i j = act R (e i) (f j) := by
  unfold act; rw [rowImb_perm, colImb_perm, submatrix_apply]

theorem act_transpose (i j : Fin 3) : act Rᵀ i j = act R j i := by
  unfold act
  rw [show rowImb Rᵀ i j = colImb R j i from rfl, show colImb Rᵀ i j = rowImb R j i from rfl, transpose_apply]
  congr 1; ring

theorem act_nonneg (i j : Fin 3) : 0 ≤ act R i j := le_max_left _ _

/-- An entry with a positive contribution. -/
theorem act_pos {i j : Fin 3} (h : 0 < act R i j) :
    act R i j = 1 - 2 * |R i j| - pn (rowImb R i j) - pn (colImb R i j) ∧ |R i j| < 1 / 2 := by
  have h1 : act R i j = gg |R i j| - pn (rowImb R i j) - pn (colImb R i j) := by
    rcases max_choice 0 (gg |R i j| - pn (rowImb R i j) - pn (colImb R i j)) with h' | h'
    · unfold act at h; rw [h'] at h; exact absurd h (lt_irrefl _)
    · exact h'
  have h2 := pn_nonneg (rowImb R i j)
  have h3 := pn_nonneg (colImb R i j)
  have h4 : 0 < gg |R i j| := by linarith
  have h5 : gg |R i j| = 1 - 2 * |R i j| := by
    rcases max_choice 0 (1 - 2 * |R i j|) with h' | h'
    · unfold gg at h4; rw [h'] at h4; exact absurd h4 (lt_irrefl _)
    · exact h'
  rw [h5] at h1 h4
  exact ⟨h1, by linarith⟩

theorem sq_lt_one {a : ℝ} (h : |a| < 1 / 2) : a ^ 2 < 1 := by
  rw [← sq_abs]; nlinarith [abs_nonneg a]

/-! ### Two active entries are not in one line; a zero -/

theorem line_scalar {a q r : ℝ} (h1 : a ^ 2 + q + r = 1) (hq : 0 ≤ q) (hqa : q ≤ a ^ 2) (ha : |a| < 1 / 2)
    (h : pn (|q - r| / (1 - a ^ 2)) < 1 - 2 * |a|) : False := by
  have ha2 : a ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  have hr : 1 / 2 < r := by linarith
  have e0 : |q - r| / (1 - a ^ 2) = (r - q) / (q + r) := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; congr 1; linarith
  rw [e0, pn_ratio hq (by linarith)] at h
  have h2 : 2 * |a| < √2 * √(q / r) := by have := le_max_right 0 (1 - √2 * √(q / r)); linarith
  have h3 := pow_lt_pow_left₀ h2 (by positivity) two_ne_zero
  rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)] at h3
  have h4 : q / r ≤ 2 * q := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

theorem line_row' (h : Orth R) {i j l : Fin 3} (hjl : j ≠ l) (h1 : 0 < act R i j) (h2 : 0 < act R i l) : False := by
  have key : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Orth S → S 0 1 ^ 2 ≤ S 0 0 ^ 2 → 0 < act S 0 0 → False := by
    intro S hS h2 h3
    have hr := row_sq hS 0 0
    simp only [zero_add] at hr
    obtain ⟨k1, k2⟩ := act_pos h3
    refine line_scalar hr (sq_nonneg _) h2 k2 ?_
    have := pn_nonneg (colImb S 0 0)
    have e : |S 0 1 ^ 2 - S 0 2 ^ 2| / (1 - S 0 0 ^ 2) = rowImb S 0 0 := by unfold rowImb; simp only [zero_add]
    rw [e]; linarith
  rcases le_total (R i l ^ 2) (R i j ^ 2) with h3 | h3
  · obtain ⟨f, f0, f1⟩ := perm_pair j l hjl
    exact key (R.submatrix (Equiv.swap 0 i) f) (orth_perm h _ _) (by simpa [f0, f1] using h3)
      (by rw [act_perm, f0, Equiv.swap_apply_left]; exact h1)
  · obtain ⟨f, f0, f1⟩ := perm_pair l j hjl.symm
    exact key (R.submatrix (Equiv.swap 0 i) f) (orth_perm h _ _) (by simpa [f0, f1] using h3)
      (by rw [act_perm, f0, Equiv.swap_apply_left]; exact h2)

theorem line_col' (h : Orth R) {i k j : Fin 3} (hik : i ≠ k) (h1 : 0 < act R i j) (h2 : 0 < act R k j) : False :=
  line_row' (orth_transpose h) hik (by rwa [act_transpose]) (by rwa [act_transpose])

theorem zero_row' (h : Orth R) {i j l : Fin 3} (h0 : R i l = 0) (h1 : 0 < act R i j) : R i j = 0 := by
  by_contra hne
  have hjl : j ≠ l := by rintro rfl; exact hne h0
  obtain ⟨f, f0, f1⟩ := perm_pair j l hjl
  set S := R.submatrix (Equiv.swap 0 i) f with hS
  have hSo : Orth S := orth_perm h _ _
  have e1 : S 0 1 = 0 := by simp [hS, f1, h0]
  have hL : 0 < act S 0 0 := by rw [act_perm, f0, Equiv.swap_apply_left]; exact h1
  obtain ⟨k1, k2⟩ := act_pos hL
  have hlt := sq_lt_one k2
  have hr := row_sq hSo 0 0
  simp only [zero_add] at hr
  rw [e1] at hr
  have h3 : rowImb S 0 0 = 1 := by
    unfold rowImb; simp only [zero_add]
    rw [e1, show S 0 2 ^ 2 = 1 - S 0 0 ^ 2 by linarith, zero_pow two_ne_zero, zero_sub, abs_neg,
      abs_of_pos (by linarith), div_self (by linarith)]
  rw [h3, pn_one] at k1
  linarith [abs_nonneg (S 0 0), pn_nonneg (colImb S 0 0)]

theorem zero_col' (h : Orth R) {i k j : Fin 3} (h0 : R k j = 0) (h1 : 0 < act R i j) : R i j = 0 :=
  zero_row' (orth_transpose h) (i := j) (j := i) (l := k) h0 (by rwa [act_transpose])

/-! ### The data at one entry -/

/-- The sum of the fourth powers in terms of `a = |R 0 0|`, the signed imbalances `D`, `F`, and `c = ± X Y D F`. -/
noncomputable def GG (a D F c : ℝ) : ℝ :=
  (a ^ 2) ^ 2 + (1 - a ^ 2) ^ 2 * (1 + (D ^ 2 + F ^ 2) / 2) + (1 + (a ^ 2) ^ 2) * ((1 + D ^ 2) * (1 + F ^ 2)) / 4
    + 3 / 2 * a ^ 2 * ((1 - D ^ 2) * (1 - F ^ 2)) + a * (1 + a ^ 2) * c

/-- What the entry `0 0` says about the whole matrix. -/
structure Data (R : Matrix (Fin 3) (Fin 3) ℝ) (D F X Y ε : ℝ) : Prop where
  sign : ε = 1 ∨ ε = -1
  X0 : 0 ≤ X
  Y0 : 0 ≤ Y
  X2 : X ^ 2 = (1 - D) * (1 - F)
  Y2 : Y ^ 2 = (1 + D) * (1 + F)
  D1 : |D| ≤ 1
  F1 : |F| ≤ 1
  row : |D| = rowImb R 0 0
  col : |F| = colImb R 0 0
  quart : quart R = GG |R 0 0| D F (ε * (X * Y) * (D * F))
  one : X + ε * |R 0 0| * Y ≤ 2 * |R 1 1|
  two : Y + ε * |R 0 0| * X ≤ 2 * |R 2 2|

theorem exists_data (hR : Orth R) (hn : R 0 0 ^ 2 < 1) : ∃ D F X Y ε, Data R D F X Y ε := by
  obtain ⟨σ, hσ, hA⟩ := cofactors hR
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have r0 := row_sq hR 0 0
  have k0 := col_sq hR 0 0
  rw [adjugate_fin_three] at hA
  have o11 := congrFun (congrFun hA 1) 1
  have o12 := congrFun (congrFun hA 1) 2
  have o21 := congrFun (congrFun hA 2) 1
  have o22 := congrFun (congrFun hA 2) 2
  have hrow : rowImb R 0 0 = |R 0 1 ^ 2 - R 0 2 ^ 2| / (1 - R 0 0 ^ 2) := by unfold rowImb; simp only [zero_add]
  have hcol : colImb R 0 0 = |R 1 0 ^ 2 - R 2 0 ^ 2| / (1 - R 0 0 ^ 2) := by unfold colImb; simp only [zero_add]
  simp [Matrix.smul_apply] at r0 k0 o11 o12 o21 o22
  have hQ : quart R = R 0 0 ^ 4 + R 0 1 ^ 4 + R 0 2 ^ 4 + (R 1 0 ^ 4 + R 1 1 ^ 4 + R 1 2 ^ 4)
      + (R 2 0 ^ 4 + R 2 1 ^ 4 + R 2 2 ^ 4) := by
    unfold TurnsHarmonic.quart; simp only [Fin.sum_univ_three]
  have hn0 : 0 < 1 - R 0 0 ^ 2 := by linarith
  suffices H : ∃ D F X Y ε, (ε = 1 ∨ ε = -1) ∧ 0 ≤ X ∧ 0 ≤ Y ∧ X ^ 2 = (1 - D) * (1 - F) ∧
      Y ^ 2 = (1 + D) * (1 + F) ∧ |D| ≤ 1 ∧ |F| ≤ 1 ∧ |D| = |R 0 1 ^ 2 - R 0 2 ^ 2| / (1 - R 0 0 ^ 2) ∧
      |F| = |R 1 0 ^ 2 - R 2 0 ^ 2| / (1 - R 0 0 ^ 2) ∧
      R 0 0 ^ 4 + R 0 1 ^ 4 + R 0 2 ^ 4 + (R 1 0 ^ 4 + R 1 1 ^ 4 + R 1 2 ^ 4)
        + (R 2 0 ^ 4 + R 2 1 ^ 4 + R 2 2 ^ 4) = GG |R 0 0| D F (ε * (X * Y) * (D * F)) ∧
      X + ε * |R 0 0| * Y ≤ 2 * |R 1 1| ∧ Y + ε * |R 0 0| * X ≤ 2 * |R 2 2| by
    obtain ⟨D, F, X, Y, ε, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := H
    exact ⟨D, F, X, Y, ε, h1, h2, h3, h4, h5, h6, h7, h8.trans hrow.symm, h9.trans hcol.symm, hQ.trans h10, h11, h12⟩
  clear hQ hA hR hrow hcol
  generalize R 0 0 = a at *
  generalize R 0 1 = v1 at *
  generalize R 0 2 = v2 at *
  generalize R 1 0 = w1 at *
  generalize R 2 0 = w2 at *
  generalize R 1 1 = m11 at *
  generalize R 1 2 = m12 at *
  generalize R 2 1 = m21 at *
  generalize R 2 2 = m22 at *
  have e11 : (1 - a ^ 2) * m11 = -(a * v1 * w1) - σ * (v2 * w2) := by
    linear_combination (-m11) * hσ2 - σ * o11 - a * o22
  have e22 : (1 - a ^ 2) * m22 = -(a * v2 * w2) - σ * (v1 * w1) := by
    linear_combination (-m22) * hσ2 - σ * o22 - a * o11
  have e12 : (1 - a ^ 2) * m12 = -(a * v2 * w1) + σ * (v1 * w2) := by
    linear_combination (-m12) * hσ2 - σ * o21 + a * o12
  have e21 : (1 - a ^ 2) * m21 = -(a * v1 * w2) + σ * (v2 * w1) := by
    linear_combination (-m21) * hσ2 - σ * o12 + a * o21
  clear o11 o12 o21 o22
  obtain ⟨n, hnd⟩ : ∃ n, n = 1 - a ^ 2 := ⟨_, rfl⟩
  rw [← hnd] at hn0 e11 e12 e21 e22 ⊢
  obtain ⟨D, hD⟩ : ∃ D, D = (v1 ^ 2 - v2 ^ 2) / n := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = (w1 ^ 2 - w2 ^ 2) / n := ⟨_, rfl⟩
  have hD' : v1 ^ 2 - v2 ^ 2 = D * n := by rw [hD]; field_simp
  have hF' : w1 ^ 2 - w2 ^ 2 = F * n := by rw [hF]; field_simp
  have a1 : v1 ^ 2 = n * (1 + D) / 2 := by linarith
  have a2 : v2 ^ 2 = n * (1 - D) / 2 := by linarith
  have b1 : w1 ^ 2 = n * (1 + F) / 2 := by linarith
  have b2 : w2 ^ 2 = n * (1 - F) / 2 := by linarith
  have pos : ∀ {t s : ℝ}, t ^ 2 = n * s / 2 → 0 ≤ s := by
    intro t s h
    have h2 : 0 ≤ (n / 2) * s := by have := sq_nonneg t; rw [h] at this; linarith
    exact nonneg_of_mul_nonneg_right h2 (by positivity)
  have D1 : |D| ≤ 1 := abs_le.2 ⟨by linarith [pos a1], by linarith [pos a2]⟩
  have F1 : |F| ≤ 1 := abs_le.2 ⟨by linarith [pos b1], by linarith [pos b2]⟩
  obtain ⟨p, hp⟩ : ∃ p, p = v1 * w1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = σ * (v2 * w2) := ⟨_, rfl⟩
  have aq : |q| = |v2 * w2| := by rw [hq, abs_mul, hσa, one_mul]
  have X2 : (2 * |q| / n) ^ 2 = (1 - D) * (1 - F) := by
    rw [aq, div_pow, mul_pow, sq_abs, mul_pow, a2, b2]; field_simp
  have Y2 : (2 * |p| / n) ^ 2 = (1 + D) * (1 + F) := by
    rw [hp, div_pow, mul_pow, sq_abs, mul_pow, a1, b1]; field_simp
  -- the sign
  obtain ⟨ε, he, hee⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ a * p * q = ε * (|a| * |p| * |q|) := by
    rw [← abs_mul, ← abs_mul]
    rcases abs_choice (a * p * q) with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  have he2 : ε ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  have m1 : |a * p + q| = n * |m11| := by
    rw [show n * |m11| = |n * m11| by rw [abs_mul, abs_of_pos hn0], e11, hp, hq, ← abs_neg]; congr 1; ring
  have m2 : |a * q + p| = n * |m22| := by
    have : σ * (n * m22) = -(a * q + p) := by rw [e22, hp, hq]; linear_combination (-(v1 * w1)) * hσ2
    have h2 := congrArg abs this
    rw [abs_mul, hσa, one_mul, abs_neg, abs_mul, abs_of_pos hn0] at h2
    exact h2.symm
  have low : ∀ s t : ℝ, a * s * t = ε * (|a| * |s| * |t|) → |t| + ε * |a| * |s| ≤ |a * s + t| := by
    intro s t h
    refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
    rw [sq_abs]
    have : (|t| + ε * |a| * |s|) ^ 2 = |t| ^ 2 + ε ^ 2 * (|a| ^ 2 * |s| ^ 2) + 2 * (ε * (|a| * |s| * |t|)) := by ring
    rw [this, ← h, he2, sq_abs, sq_abs, sq_abs]
    exact le_of_eq (by ring)
  have l1 := low p q hee
  have l2 := low q p (by rw [show a * q * p = a * p * q by ring, hee]; ring)
  rw [m1] at l1
  rw [m2] at l2
  refine ⟨D, F, 2 * |q| / n, 2 * |p| / n, ε, he, by positivity, by positivity, X2, Y2, D1, F1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hD, abs_div, abs_of_pos hn0]
  · rw [hF, abs_div, abs_of_pos hn0]
  · have key : n ^ 4 * (m11 ^ 4 + m12 ^ 4 + m21 ^ 4 + m22 ^ 4) =
        n ^ 4 * ((1 + a ^ 4) * (1 + D ^ 2) * (1 + F ^ 2) / 4 + 3 / 2 * a ^ 2 * ((1 - D ^ 2) * (1 - F ^ 2))
          + (1 + a ^ 2) * (4 * (a * p * q) / n ^ 2) * D * F) := by
      have h1 : n ^ 4 * (m11 ^ 4 + m12 ^ 4 + m21 ^ 4 + m22 ^ 4) =
          (n * m11) ^ 4 + (n * m12) ^ 4 + (n * m21) ^ 4 + (n * m22) ^ 4 := by ring
      have s4 : σ ^ 4 = 1 := by rw [show σ ^ 4 = (σ ^ 2) ^ 2 by ring, hσ2]; norm_num
      have s3 : σ ^ 3 = σ := by rw [show σ ^ 3 = σ ^ 2 * σ by ring, hσ2]; ring
      have h2 : (n * m11) ^ 4 + (n * m12) ^ 4 + (n * m21) ^ 4 + (n * m22) ^ 4 =
          (a ^ 4 + σ ^ 4) * ((v1 ^ 2) ^ 2 + (v2 ^ 2) ^ 2) * ((w1 ^ 2) ^ 2 + (w2 ^ 2) ^ 2)
            + 24 * a ^ 2 * σ ^ 2 * (v1 ^ 2 * v2 ^ 2 * (w1 ^ 2 * w2 ^ 2))
            + a * (a ^ 2 * σ + σ ^ 3) * (4 * (v1 * v2 * w1 * w2)) * (v1 ^ 2 - v2 ^ 2) * (w1 ^ 2 - w2 ^ 2) := by
        rw [e11, e12, e21, e22]; ring
      rw [h1, h2, s4, s3, hσ2, hD', hF', a1, a2, b1, b2, hp, hq]; field_simp; ring
    have key' := mul_left_cancel₀ (by positivity : n ^ 4 ≠ 0) key
    have u1 : v1 ^ 4 + v2 ^ 4 = n ^ 2 * (1 + D ^ 2) / 2 := by
      rw [show v1 ^ 4 + v2 ^ 4 = (v1 ^ 2) ^ 2 + (v2 ^ 2) ^ 2 by ring, a1, a2]; ring
    have u2 : w1 ^ 4 + w2 ^ 4 = n ^ 2 * (1 + F ^ 2) / 2 := by
      rw [show w1 ^ 4 + w2 ^ 4 = (w1 ^ 2) ^ 2 + (w2 ^ 2) ^ 2 by ring, b1, b2]; ring
    have e1 : a ^ 4 + v1 ^ 4 + v2 ^ 4 + (w1 ^ 4 + m11 ^ 4 + m12 ^ 4) + (w2 ^ 4 + m21 ^ 4 + m22 ^ 4) =
        a ^ 4 + ((v1 ^ 4 + v2 ^ 4) + (w1 ^ 4 + w2 ^ 4)) + (m11 ^ 4 + m12 ^ 4 + m21 ^ 4 + m22 ^ 4) := by ring
    rw [e1, key', u1, u2, hee, GG, sq_abs, ← hnd]
    field_simp
    ring
  · rw [show 2 * |q| / n + ε * |a| * (2 * |p| / n) = 2 * (|q| + ε * |a| * |p|) / n by ring, div_le_iff₀ hn0]
    linarith
  · rw [show 2 * |p| / n + ε * |a| * (2 * |q| / n) = 2 * (|p| + ε * |a| * |q|) / n by ring, div_le_iff₀ hn0]
    linarith

/-- **A zero.** If an entry is 0, only entries 0 contribute. -/
theorem zero_all (hR : Orth R) {k l : Fin 3} (h0 : R k l = 0) {i j : Fin 3} (h : 0 < act R i j) : R i j = 0 := by
  by_cases hik : i = k
  · subst hik; exact zero_row' hR h0 h
  by_cases hjl : j = l
  · subst hjl; exact zero_col' hR h0 h
  obtain ⟨e, e0, e1⟩ := perm_pair i k hik
  obtain ⟨f, f0, f1⟩ := perm_pair j l hjl
  exfalso
  have hS : 0 < act (R.submatrix e f) 0 0 := by rwa [act_perm, e0, f0]
  obtain ⟨k1, k2⟩ := act_pos hS
  obtain ⟨D, F, X, Y, ε, d⟩ := exists_data (orth_perm hR e f) (sq_lt_one k2)
  have e11 : (R.submatrix e f) 1 1 = 0 := by simp [e1, f1, h0]
  have h1 := d.one
  rw [e11, abs_zero, mul_zero] at h1
  have h2 : X ≤ |(R.submatrix e f) 0 0| * Y := by
    have := mul_nonneg (abs_nonneg ((R.submatrix e f) 0 0)) d.Y0
    rcases d.sign with h | h <;> rw [h] at h1 <;> linarith
  have := zero_opposite (abs_nonneg _) d.X0 d.Y0 d.D1 d.F1 d.X2 d.Y2 h2
  rw [d.row, d.col] at this
  linarith

end TangentTurns
