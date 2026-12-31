import ExceptionalTurn.Statement
import Turns.Matrix

/-! # Section 1: the normal form of a matrix with an active entry, and the exceptional term of the determinant -/

open scoped ENNReal
open Matrix

namespace ExceptionalTurn

open Turns

variable {R : Mat}

/-! ### The ratio -/

theorem ratio_nonneg (a b : ℝ) : 0 ≤ ratio a b := by unfold ratio; positivity

theorem ratio_comm (a b : ℝ) : ratio a b = ratio b a := by unfold ratio; rw [min_comm, max_comm]

theorem ratio_abs (a b : ℝ) : ratio |a| |b| = ratio a b := by unfold ratio; rw [abs_abs, abs_abs]

theorem ratio_le_one (a b : ℝ) : ratio a b ≤ 1 :=
  div_le_one_of_le₀ (min_le_max) (le_max_of_le_left (abs_nonneg _))

theorem ratio_le {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : ratio a b ≤ |b| / |a| := by
  have h1 := abs_pos.2 ha; have h2 := abs_pos.2 hb
  unfold ratio
  exact div_le_div₀ h2.le (min_le_right _ _) h1 (le_max_left _ _)

theorem ratio_of_le {a b : ℝ} (h : |b| ≤ |a|) : ratio a b = |b| / |a| := by
  unfold ratio; rw [min_eq_right h, max_eq_left h]

theorem ratio_pos_iff {a b : ℝ} : 0 < ratio a b ↔ a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · intro h
    constructor <;> rintro rfl <;> simp [ratio] at h
  · rintro ⟨h1, h2⟩
    have h1 := abs_pos.2 h1; have h2 := abs_pos.2 h2
    unfold ratio; exact div_pos (lt_min h1 h2) (lt_max_of_lt_left h1)

/-! ### Active entries in real numbers -/

theorem rowR_nonneg (i j : Fin 3) : 0 ≤ rowR R i j := ratio_nonneg _ _
theorem colR_nonneg (i j : Fin 3) : 0 ≤ colR R i j := ratio_nonneg _ _
theorem rowR_le (i j : Fin 3) : rowR R i j ≤ 1 := ratio_le_one _ _
theorem colR_le (i j : Fin 3) : colR R i j ≤ 1 := ratio_le_one _ _

theorem active_iff {i j : Fin 3} : Active R i j ↔ 0 < |R i j| ∧ |R i j| < rowR R i j * colR R i j := by
  unfold Active Y
  rw [abs_pos]
  refine and_congr_right fun h => ?_
  have hs := abs_pos.2 h
  rcases (mul_nonneg (rowR_nonneg (R := R) i j) (colR_nonneg (R := R) i j)).eq_or_lt with h0 | h0
  · rw [← h0, ENNReal.ofReal_zero, ENNReal.div_zero (by simpa using h)]
    simp
  · rw [← ENNReal.ofReal_div_of_pos h0, ENNReal.ofReal_lt_one, div_lt_one h0]

theorem Y_of_pos {i j : Fin 3} (h0 : 0 < rowR R i j * colR R i j) :
    Y R i j = ENNReal.ofReal (|R i j| / (rowR R i j * colR R i j)) := (ENNReal.ofReal_div_of_pos h0).symm

theorem Active.pos {i j : Fin 3} (h : Active R i j) : 0 < rowR R i j * colR R i j :=
  (active_iff.1 h).1.trans (active_iff.1 h).2

theorem Active.toReal {i j : Fin 3} (h : Active R i j) : (Y R i j).toReal = |R i j| / (rowR R i j * colR R i j) := by
  rw [Y_of_pos h.pos, ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) h.pos.le)]

theorem Active.y_pos {i j : Fin 3} (h : Active R i j) : 0 < (Y R i j).toReal := by
  rw [h.toReal]; exact div_pos (active_iff.1 h).1 h.pos

theorem Active.y_lt {i j : Fin 3} (h : Active R i j) : (Y R i j).toReal < 1 := by
  rw [h.toReal, div_lt_one h.pos]; exact (active_iff.1 h).2

theorem Active.row_pos {i j : Fin 3} (h : Active R i j) : 0 < rowR R i j :=
  pos_of_mul_pos_left h.pos (colR_nonneg _ _)

theorem Active.col_pos {i j : Fin 3} (h : Active R i j) : 0 < colR R i j :=
  pos_of_mul_pos_right h.pos (rowR_nonneg _ _)

/-! ### Symmetries -/

theorem rowR_perm (e f : Equiv.Perm (Fin 3)) (i j : Fin 3) : rowR (R.submatrix e f) i j = rowR R (e i) (f j) := by
  unfold rowR; simp only [submatrix_apply]
  rcases perm_two f j with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4]
  exact ratio_comm _ _

theorem colR_perm (e f : Equiv.Perm (Fin 3)) (i j : Fin 3) : colR (R.submatrix e f) i j = colR R (e i) (f j) := by
  unfold colR; simp only [submatrix_apply]
  rcases perm_two e i with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4]
  exact ratio_comm _ _

theorem Y_perm (e f : Equiv.Perm (Fin 3)) (i j : Fin 3) : Y (R.submatrix e f) i j = Y R (e i) (f j) := by
  unfold Y; rw [rowR_perm, colR_perm]; rfl

theorem active_perm (e f : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    Active (R.submatrix e f) i j ↔ Active R (e i) (f j) := by
  unfold Active; rw [Y_perm]; rfl

theorem rowR_transpose (i j : Fin 3) : rowR Rᵀ i j = colR R j i := rfl
theorem colR_transpose (i j : Fin 3) : colR Rᵀ i j = rowR R j i := rfl

theorem Y_transpose (i j : Fin 3) : Y Rᵀ i j = Y R j i := by
  unfold Y; rw [rowR_transpose, colR_transpose, mul_comm]; rfl

theorem active_transpose (i j : Fin 3) : Active Rᵀ i j ↔ Active R j i := by
  unfold Active; rw [Y_transpose]; rfl

/-- `R` with changed signs of rows and columns. -/
def sgn (α β : Fin 3 → ℝ) (R : Mat) : Mat := fun k l => α k * β l * R k l

/-- `±1`. -/
def Sg (α : Fin 3 → ℝ) : Prop := ∀ i, α i = 1 ∨ α i = -1

theorem abs_sgn {α β : Fin 3 → ℝ} (hα : Sg α) (hβ : Sg β) (i j : Fin 3) : |sgn α β R i j| = |R i j| := by
  unfold sgn; rw [abs_mul, abs_mul]
  rcases hα i with h | h <;> rcases hβ j with h' | h' <;> simp [h, h']

theorem ratio_congr {a b a' b' : ℝ} (h1 : |a| = |a'|) (h2 : |b| = |b'|) : ratio a b = ratio a' b' := by
  unfold ratio; rw [h1, h2]

theorem rowR_congr {S : Mat} (h : ∀ i j, |S i j| = |R i j|) (i j : Fin 3) : rowR S i j = rowR R i j :=
  ratio_congr (h _ _) (h _ _)

theorem colR_congr {S : Mat} (h : ∀ i j, |S i j| = |R i j|) (i j : Fin 3) : colR S i j = colR R i j :=
  ratio_congr (h _ _) (h _ _)

/-- `Y` depends on the moduli only. -/
theorem Y_congr {S : Mat} (h : ∀ i j, |S i j| = |R i j|) (i j : Fin 3) : Y S i j = Y R i j := by
  unfold Y; rw [h, rowR_congr h, colR_congr h]

theorem active_congr {S : Mat} (h : ∀ i j, |S i j| = |R i j|) (i j : Fin 3) : Active S i j ↔ Active R i j := by
  unfold Active; rw [Y_congr h, ← abs_pos, h, abs_pos]

theorem orth_sgn (h : Orth R) {α β : Fin 3 → ℝ} (hα : Sg α) (hβ : Sg β) : Orth (sgn α β R) := by
  have e : sgn α β R = diagonal α * R * diagonal β := by
    ext i j; rw [mul_diagonal, diagonal_mul, sgn]; ring
  have d : ∀ γ : Fin 3 → ℝ, Sg γ → diagonal γ ∈ orthogonalGroup (Fin 3) ℝ := by
    intro γ hγ
    rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i; rcases hγ i with h | h <;> simp [h]
  rw [e]; exact mul_mem (mul_mem (d _ hα) h) (d _ hβ)

/-! ### The normal form -/

/-- **The matrix of section 1.**  `k = 1/(ab)` in the text; `b`, `d` are the larger entries of the first row and column. -/
structure NF (S : Mat) (s t u b d k ε : ℝ) : Prop where
  s0 : 0 < s
  t0 : 0 < t
  u0 : 0 < u
  t1 : t ≤ 1
  u1 : u ≤ 1
  lt : s < t * u
  b0 : 0 < b
  d0 : 0 < d
  k0 : 0 < k
  ep : ε = 1 ∨ ε = -1
  bb : b ^ 2 * (1 + t ^ 2) = 1 - s ^ 2
  dd : d ^ 2 * (1 + u ^ 2) = 1 - s ^ 2
  kk : k * (1 - s ^ 2) = b * d
  det : S.det = -ε
  e00 : S 0 0 = s
  e01 : S 0 1 = b
  e02 : S 0 2 = t * b
  e10 : S 1 0 = d
  e20 : S 2 0 = u * d
  e11 : S 1 1 = k * (ε * t * u - s)
  e12 : S 1 2 = -(k * (s * t + ε * u))
  e21 : S 2 1 = -(k * (s * u + ε * t))
  e22 : S 2 2 = k * (ε - s * t * u)

theorem order (v : Fin 3 → ℝ) (i : Fin 3) : ∃ e : Equiv.Perm (Fin 3), e 0 = i ∧ |v (e 2)| ≤ |v (e 1)| ∧
    ratio (v (i + 1)) (v (i + 2)) = |v (e 2)| / |v (e 1)| := by
  have h : ∀ i : Fin 3, (∃ e : Equiv.Perm (Fin 3), e 0 = i ∧ e 1 = i + 1 ∧ e 2 = i + 2) ∧
      ∃ e : Equiv.Perm (Fin 3), e 0 = i ∧ e 1 = i + 2 ∧ e 2 = i + 1 := by decide
  rcases le_total |v (i + 2)| |v (i + 1)| with h1 | h1
  · obtain ⟨e, h2, h3, h4⟩ := (h i).1
    exact ⟨e, h2, by rwa [h3, h4], by rw [h3, h4, ratio_of_le h1]⟩
  · obtain ⟨e, h2, h3, h4⟩ := (h i).2
    exact ⟨e, h2, by rwa [h3, h4], by rw [h3, h4, ratio_comm, ratio_of_le h1]⟩

open Classical in
/-- The sign of a number (1 for 0). -/
noncomputable def sg (a : ℝ) : ℝ := if 0 ≤ a then 1 else -1

theorem sg_or (a : ℝ) : sg a = 1 ∨ sg a = -1 := by unfold sg; split_ifs <;> simp

theorem sg_mul (a : ℝ) : sg a * a = |a| := by
  unfold sg; split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.1 h)]; ring

theorem cofactors' (h : Orth R) : (R.det = 1 ∨ R.det = -1) ∧ R.adjugate = R.det • Rᵀ := by
  have h' := (mem_orthogonalGroup_iff _ _).1 h
  refine ⟨?_, ?_⟩
  · have := congrArg det h'
    rw [det_mul, det_transpose, det_one] at this
    exact mul_self_eq_one_iff.1 this
  · calc R.adjugate = R.adjugate * (R * Rᵀ) := by rw [h', mul_one]
      _ = _ := by rw [← mul_assoc, adjugate_mul, smul_mul, one_mul]

/-- A matrix with the first row and column in order, positive. -/
theorem nf_of (S : Mat) (h : Orth S) {s t u b d : ℝ} (s0 : 0 < s) (t0 : 0 < t) (u0 : 0 < u) (t1 : t ≤ 1) (u1 : u ≤ 1)
    (lt : s < t * u) (b0 : 0 < b) (d0 : 0 < d) (e00 : S 0 0 = s) (e01 : S 0 1 = b) (e02 : S 0 2 = t * b)
    (e10 : S 1 0 = d) (e20 : S 2 0 = u * d) : NF S s t u b d (b * d / (1 - s ^ 2)) (-S.det) := by
  obtain ⟨hσ, hA⟩ := cofactors' h
  have r := row_sq h 0 0
  have c := col_sq h 0 0
  simp only [zero_add, e00, e01, e02, e10, e20] at r c
  have hs : s < 1 := lt.trans_le (mul_le_one₀ t1 u0.le u1)
  have hN : 0 < 1 - s ^ 2 := by nlinarith
  rw [adjugate_fin_three] at hA
  have h11 := congrFun (congrFun hA 1) 1
  have h22 := congrFun (congrFun hA 2) 2
  have h12 := congrFun (congrFun hA 1) 2
  have h21 := congrFun (congrFun hA 2) 1
  simp [Matrix.smul_apply] at h11 h22 h12 h21
  rw [e00, e02, e20] at h11
  rw [e00, e01, e10] at h22
  rw [e00, e02, e10] at h12
  rw [e00, e01, e20] at h21
  have hσ2 : S.det * S.det = 1 := by rcases hσ with e | e <;> rw [e] <;> norm_num
  obtain ⟨σ, hs'⟩ : ∃ σ, σ = S.det := ⟨_, rfl⟩
  rw [← hs'] at hσ h11 h22 h12 h21 hσ2 ⊢
  refine ⟨s0, t0, u0, t1, u1, lt, b0, d0, by positivity, ?_, by linarith, by linarith, by field_simp, by rw [hs', neg_neg], e00, e01,
    e02, e10, e20, ?_, ?_, ?_, ?_⟩
  · rcases hσ with e | e <;> rw [e] <;> norm_num
  · field_simp
    linear_combination (-(S 1 1)) * hσ2 - σ * h11 - s * h22
  · field_simp
    linear_combination (-(S 1 2)) * hσ2 - σ * h21 + s * h12
  · field_simp
    linear_combination (-(S 2 1)) * hσ2 - σ * h12 + s * h21
  · field_simp
    linear_combination (-(S 2 2)) * hσ2 - σ * h22 - s * h11

/-- **The normal form.**  Permutations and signs of rows and columns bring an active entry into the form `NF`. -/
theorem normal (hR : Orth R) {i j : Fin 3} (hA : Active R i j) : ∃ (e f : Equiv.Perm (Fin 3)) (α β : Fin 3 → ℝ),
    Sg α ∧ Sg β ∧ e 0 = i ∧ f 0 = j ∧
    ∃ b d k ε, NF (sgn α β (R.submatrix e f)) |R i j| (rowR R i j) (colR R i j) b d k ε := by
  obtain ⟨f, f0, f1, f2⟩ := order (fun l => R i l) j
  obtain ⟨e, e0, e1, e2⟩ := order (fun l => R l j) i
  have hs := (active_iff.1 hA)
  have ht := hA.row_pos
  have hu := hA.col_pos
  have ne := ratio_pos_iff.1 ht
  have ne' := ratio_pos_iff.1 hu
  have hd : 0 < |R (e 1) j| := by
    by_contra h0
    have h1 : |R (e 1) j| = 0 := le_antisymm (not_lt.1 h0) (abs_nonneg _)
    unfold colR at hu; rw [e2, h1, div_zero] at hu; exact lt_irrefl _ hu
  have hb : 0 < |R i (f 1)| := by
    by_contra h0
    have h1 : |R i (f 1)| = 0 := le_antisymm (not_lt.1 h0) (abs_nonneg _)
    unfold rowR at ht; rw [f2, h1, div_zero] at ht; exact lt_irrefl _ ht
  let β : Fin 3 → ℝ := fun l => sg (R i (f l))
  let α : Fin 3 → ℝ := fun l => if l = 0 then 1 else sg (R i j) * sg (R (e l) j)
  have hβ : Sg β := fun l => sg_or _
  have hα : Sg α := by
    intro l; dsimp only [α]; split_ifs
    · exact Or.inl rfl
    · rcases sg_or (R i j) with h | h <;> rcases sg_or (R (e l) j) with h' | h' <;> simp [h, h']
  have row : ∀ l, sgn α β (R.submatrix e f) 0 l = |R i (f l)| := by
    intro l; simp only [sgn, α, β, submatrix_apply, e0, if_true, one_mul]; exact sg_mul _
  have col : ∀ l, l ≠ 0 → sgn α β (R.submatrix e f) l 0 = |R (e l) j| := by
    intro l hl; simp only [sgn, α, β, submatrix_apply, f0, ite_eq_right hl]
    rw [← sg_mul (R (e l) j)]
    have : sg (R i j) * sg (R i j) = 1 := by rcases sg_or (R i j) with h | h <;> rw [h] <;> norm_num
    linear_combination (sg (R (e l) j) * R (e l) j) * this
  refine ⟨e, f, α, β, hα, hβ, e0, f0, _, _, _, _, nf_of _ (orth_sgn (orth_perm hR e f) hα hβ) hs.1 ht hu (rowR_le _ _)
    (colR_le _ _) hs.2 hb hd (by rw [row, f0]) (row 1) ?_ (col 1 (by decide)) ?_⟩
  · rw [row, rowR, f2]; field_simp
  · rw [col 2 (by decide), colR, e2]; field_simp

/-! ### The exceptional term -/

/-- The term of the permutation `π` in the determinant has the sign opposite to the determinant. -/
def Exc (R : Mat) (π : Equiv.Perm (Fin 3)) : Prop :=
  R.det * ((Equiv.Perm.sign π : ℤ) * ∏ i, R i (π i)) < 0

theorem exc_perm (e f π : Equiv.Perm (Fin 3)) :
    Exc (R.submatrix e f) π ↔ Exc R (e.symm.trans (π.trans f)) := by
  have h1 : (R.submatrix e f).det = (Equiv.Perm.sign e : ℤ) * (Equiv.Perm.sign f : ℤ) * R.det := by
    have : R.submatrix e f = (R.submatrix id f).submatrix e id := by ext; rfl
    rw [this, det_permute, det_permute']; push_cast; ring
  have h2 : ∏ i, R.submatrix e f i (π i) = ∏ i, R i ((e.symm.trans (π.trans f)) i) := by
    rw [← Equiv.prod_comp e (fun i => R i ((e.symm.trans (π.trans f)) i))]; simp
  have h3 : ((Equiv.Perm.sign (e.symm.trans (π.trans f)) : ℤ) : ℝ) =
      (Equiv.Perm.sign e : ℤ) * (Equiv.Perm.sign f : ℤ) * (Equiv.Perm.sign π : ℤ) := by
    rw [Equiv.Perm.sign_trans, Equiv.Perm.sign_trans, Equiv.Perm.sign_symm]; push_cast; ring
  unfold Exc; rw [h1, h2, h3]
  rw [show ∀ a b c d p : ℝ, a * b * c * (d * p) = c * (a * b * d * p) by intros; ring]

theorem exc_sgn {α β : Fin 3 → ℝ} (hα : Sg α) (hβ : Sg β) (π : Equiv.Perm (Fin 3)) : Exc (sgn α β R) π ↔ Exc R π := by
  have e : sgn α β R = diagonal α * R * diagonal β := by
    ext i j; rw [mul_diagonal, diagonal_mul, sgn]; ring
  have h2 : ∏ i, sgn α β R i (π i) = (∏ i, α i) * (∏ i, β i) * ∏ i, R i (π i) := by
    unfold sgn; rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Equiv.prod_comp π β]
  have sq : ∀ γ : Fin 3 → ℝ, Sg γ → (∏ i, γ i) * ∏ i, γ i = 1 := by
    intro γ hγ
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by rcases hγ i with h | h <;> rw [h] <;> norm_num
  unfold Exc
  rw [h2, e, det_mul, det_mul, det_diagonal, det_diagonal]
  have : ∀ p : ℝ, (∏ i, α i) * R.det * (∏ i, β i) * (p * ((∏ i, α i) * (∏ i, β i) * ∏ i, R i (π i))) =
      R.det * (p * ∏ i, R i (π i)) := by
    intro p
    linear_combination (R.det * p * ∏ i, R i (π i)) * ((∏ i, β i) * (∏ i, β i)) * sq α hα +
      (R.det * p * ∏ i, R i (π i)) * sq β hβ
  rw [this]

theorem perms : ∀ π : Equiv.Perm (Fin 3),
    (π 0 = 0 ∧ π 1 = 1 ∧ π 2 = 2 ∧ Equiv.Perm.sign π = 1) ∨ (π 0 = 0 ∧ π 1 = 2 ∧ π 2 = 1 ∧ Equiv.Perm.sign π = -1) ∨
    (π 0 = 1 ∧ π 1 = 0 ∧ π 2 = 2 ∧ Equiv.Perm.sign π = -1) ∨ (π 0 = 2 ∧ π 1 = 1 ∧ π 2 = 0 ∧ Equiv.Perm.sign π = -1) ∨
    (π 0 = 1 ∧ π 1 = 2 ∧ π 2 = 0 ∧ Equiv.Perm.sign π = 1) ∨ (π 0 = 2 ∧ π 1 = 0 ∧ π 2 = 1 ∧ Equiv.Perm.sign π = 1) := by
  decide

/-- The signs of the lower block. -/
theorem NF.signs {S : Mat} {s t u b d k ε : ℝ} (h : NF S s t u b d k ε) :
    0 < ε * S 1 1 ∧ ε * S 1 2 < 0 ∧ ε * S 2 1 < 0 ∧ 0 < ε * S 2 2 := by
  obtain ⟨s0, t0, u0, t1, u1, lt, b0, d0, k0, ep, -, -, -, -, -, -, -, -, -, e11, e12, e21, e22⟩ := h
  have h1 : s * t < u := by nlinarith
  have h2 : s * u < t := by nlinarith
  have h3 : s * t * u < 1 := by nlinarith [mul_pos t0 u0]
  have h4 : 0 < s * t := by positivity
  have h5 : 0 < s * u := by positivity
  have h6 : 0 < s * t * u := by positivity
  rw [e11, e12, e21, e22]
  rcases ep with rfl | rfl
  · refine ⟨?_, ?_, ?_, ?_⟩
    · have := mul_pos k0 (show 0 < t * u - s by linarith); linarith
    · have := mul_pos k0 (show 0 < s * t + u by linarith); linarith
    · have := mul_pos k0 (show 0 < s * u + t by linarith); linarith
    · have := mul_pos k0 (show 0 < 1 - s * t * u by linarith); linarith
  · refine ⟨?_, ?_, ?_, ?_⟩
    · have := mul_pos k0 (show 0 < t * u + s by nlinarith); linarith
    · have := mul_pos k0 (show 0 < u - s * t by linarith); linarith
    · have := mul_pos k0 (show 0 < t - s * u by linarith); linarith
    · have := mul_pos k0 (show 0 < 1 + s * t * u by linarith); linarith

/-- The exceptional permutation of the normal form: the identity for `ε = 1`, the exchange of 1 and 2 for `ε = -1`. -/
theorem NF.exc {S : Mat} {s t u b d k ε : ℝ} (h : NF S s t u b d k ε) (π : Equiv.Perm (Fin 3)) :
    Exc S π ↔ π = if ε = 1 then 1 else Equiv.swap 1 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h.signs
  obtain ⟨s0, t0, u0, t1, u1, lt, b0, d0, k0, ep, -, -, -, det, e00, e01, e02, e10, e20, -, -, -, -⟩ := h
  have f02 : 0 < S 0 2 := by rw [e02]; positivity
  have f20 : 0 < S 2 0 := by rw [e20]; positivity
  rw [← e00] at s0; rw [← e01] at b0; rw [← e10] at d0
  clear e00 e01 e02 e10 e20
  unfold Exc
  rw [det, Fin.prod_univ_three]
  have ex : ∀ ρ : Equiv.Perm (Fin 3), π = ρ ↔ π 0 = ρ 0 ∧ π 1 = ρ 1 ∧ π 2 = ρ 2 := by
    intro ρ
    refine ⟨by rintro rfl; exact ⟨rfl, rfl, rfl⟩, fun ⟨a, b, c⟩ => Equiv.ext fun i => ?_⟩
    fin_cases i <;> assumption
  rw [ex]
  rcases ep with rfl | rfl
  · simp only [one_mul] at h1 h2 h3 h4
    rcases perms π with ⟨p0, p1, p2, p3⟩ | ⟨p0, p1, p2, p3⟩ | ⟨p0, p1, p2, p3⟩ | ⟨p0, p1, p2, p3⟩ |
      ⟨p0, p1, p2, p3⟩ | ⟨p0, p1, p2, p3⟩ <;> rw [p0, p1, p2, p3] <;> simp <;>
      [skip; skip; skip; skip; skip; skip]
    · positivity
    · exact (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg s0 h2) h3).le
    · positivity
    · positivity
    · exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg b0 h2) f20).le
    · exact (mul_neg_of_pos_of_neg (mul_pos f02 d0) h3).le
  · have g1 : S 1 1 < 0 := by linarith
    have g2 : 0 < S 1 2 := by linarith
    have g3 : 0 < S 2 1 := by linarith
    have g4 : S 2 2 < 0 := by linarith
    have n1 : ¬((-1 : ℝ) = 1) := by norm_num
    have q : (Equiv.swap (1 : Fin 3) 2) 0 = 0 ∧ (Equiv.swap (1 : Fin 3) 2) 1 = 2 ∧ (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
    rw [ite_eq_right n1, q.1, q.2.1, q.2.2]
    rcases perms π with ⟨p0, p1, p2, p3⟩ | ⟨p0, p1, p2, p3⟩ | ⟨p0, p1, p2, p3⟩ | ⟨p0, p1, p2, p3⟩ |
      ⟨p0, p1, p2, p3⟩ | ⟨p0, p1, p2, p3⟩ <;> rw [p0, p1, p2, p3] <;> simp <;>
      [skip; skip; skip; skip; skip; skip]
    · exact (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg s0 g1) g4).le
    · positivity
    · exact (mul_neg_of_pos_of_neg (mul_pos b0 d0) g4).le
    · exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg f02 g1) f20).le
    · positivity
    · positivity

theorem NF.ne_zero {S : Mat} {s t u b d k ε : ℝ} (h : NF S s t u b d k ε) (i j : Fin 3) : S i j ≠ 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h.signs
  have s0 := h.s0; have b0 := h.b0; have d0 := h.d0; have t0 := h.t0; have u0 := h.u0
  fin_cases i <;> fin_cases j <;> simp
  · rw [h.e00]; exact s0.ne'
  · rw [h.e01]; exact b0.ne'
  · rw [h.e02]; positivity
  · rw [h.e10]; exact d0.ne'
  · rintro h; rw [h, mul_zero] at h1; exact lt_irrefl _ h1
  · rintro h; rw [h, mul_zero] at h2; exact lt_irrefl _ h2
  · rw [h.e20]; positivity
  · rintro h; rw [h, mul_zero] at h3; exact lt_irrefl _ h3
  · rintro h; rw [h, mul_zero] at h4; exact lt_irrefl _ h4

/-- **Part 1 for one active entry**: no zero, and exactly one exceptional term; it contains the entry. -/
theorem exc_of_active (hR : Orth R) {i j : Fin 3} (hA : Active R i j) :
    (∀ k l, R k l ≠ 0) ∧ ∃ π : Equiv.Perm (Fin 3), π i = j ∧ ∀ ρ, Exc R ρ ↔ ρ = π := by
  obtain ⟨e, f, α, β, hα, hβ, e0, f0, b, d, k, ε, h⟩ := normal hR hA
  constructor
  · intro p q h0
    have := h.ne_zero (e.symm p) (f.symm q)
    rw [← abs_pos, abs_sgn hα hβ, abs_pos] at this
    exact this (by simpa using h0)
  · set π₀ : Equiv.Perm (Fin 3) := if ε = 1 then 1 else Equiv.swap 1 2 with hπ
    have p0 : π₀ 0 = 0 := by rw [hπ]; split_ifs <;> decide
    refine ⟨e.symm.trans (π₀.trans f), by simp [← e0, p0, f0], fun ρ => ?_⟩
    have := h.exc (e.trans (ρ.trans f.symm))
    rw [exc_sgn hα hβ, exc_perm] at this
    have e1 : e.symm.trans ((e.trans (ρ.trans f.symm)).trans f) = ρ := by ext; simp
    rw [e1] at this
    rw [this, ← hπ]
    constructor
    · intro h; rw [← h]; ext; simp
    · intro h; rw [h]; ext; simp

theorem partOne : PartOne := by
  intro R hR
  refine ⟨fun ⟨i, j, h⟩ => (exc_of_active hR h).1, ?_⟩
  by_cases h : ∃ i j, Active R i j
  · obtain ⟨i, j, h⟩ := h
    obtain ⟨-, π, -, h2⟩ := exc_of_active hR h
    refine ⟨π, fun k l hk => ?_⟩
    obtain ⟨-, ρ, h3, h4⟩ := exc_of_active hR hk
    rw [← h3, (h2 ρ).1 ((h4 ρ).2 rfl)]
  · exact ⟨1, fun i j h' => absurd ⟨i, j, h'⟩ h⟩

end ExceptionalTurn
