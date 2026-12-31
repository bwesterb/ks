import FourTests.Cert

/-! Section 5: signs, the trace argument, and the scalar test (6). -/

open Matrix

namespace FourTests

/-- Two unit vectors within 45 degrees of a third have a positive product. -/
theorem near_pos {x y p : Fin 3 → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hp : p ⬝ᵥ p = 1) (h1 : c < x ⬝ᵥ p) (h2 : c < y ⬝ᵥ p) : 0 < x ⬝ᵥ y := by
  have k := cauchy (x - (x ⬝ᵥ p) • p) (y - (y ⬝ᵥ p) • p)
  have e1 : (x - (x ⬝ᵥ p) • p) ⬝ᵥ (y - (y ⬝ᵥ p) • p) = x ⬝ᵥ y - (x ⬝ᵥ p) * (y ⬝ᵥ p) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hp, dotProduct_comm p y]; ring
  have e2 : (x - (x ⬝ᵥ p) • p) ⬝ᵥ (x - (x ⬝ᵥ p) • p) = 1 - (x ⬝ᵥ p) ^ 2 := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hp, hx, dotProduct_comm p x]; ring
  have e3 : (y - (y ⬝ᵥ p) • p) ⬝ᵥ (y - (y ⬝ᵥ p) • p) = 1 - (y ⬝ᵥ p) ^ 2 := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hp, hy, dotProduct_comm p y]; ring
  rw [e1, e2, e3] at k
  generalize x ⬝ᵥ p = a at *; generalize y ⬝ᵥ p = b at *
  have hc := c_pos; have c2 := c_sq
  have a2 : 1 / 2 < a ^ 2 := by rw [← c2]; exact pow_lt_pow_left₀ h1 hc.le two_ne_zero
  have b2 : 1 / 2 < b ^ 2 := by rw [← c2]; exact pow_lt_pow_left₀ h2 hc.le two_ne_zero
  have ab : 0 < a * b := mul_pos (hc.trans h1) (hc.trans h2)
  by_contra hn; push Not at hn
  nlinarith [mul_nonneg ab.le (neg_nonneg.2 hn), sq_nonneg (x ⬝ᵥ y), mul_pos (sub_pos.2 a2) (sub_pos.2 b2)]

theorem col_unit {P : M3} (h : Pᵀ * P = 1) (i : Fin 3) : P.col i ⬝ᵥ P.col i = 1 := by
  have := congrFun (congrFun h i) i
  simpa [Matrix.mul_apply, dotProduct, Matrix.col] using this

/-- A rotation has trace at least `-1`. -/
theorem trace_ge {M : M3} (h : M ∈ SO3) : -1 ≤ M 0 0 + M 1 1 + M 2 2 := by
  obtain ⟨q, hq, rfl⟩ := exists_quat h
  unfold len at hq; simp [rot]; nlinarith [sq_nonneg (q 3)]

/-- **The trace argument**: an orthonormal triple within 45 degrees of a positive one is positive. -/
theorem det_pos_one {B P : M3} (hB : B ∈ SO3) (hP : Pᵀ * P = 1) (h : ∀ i, c < B i ⬝ᵥ P.col i) : P ∈ SO3 := by
  refine ⟨hP, ?_⟩
  have d2 : P.det * P.det = 1 := by have := congrArg Matrix.det hP; rwa [det_mul, det_transpose, det_one] at this
  rcases mul_self_eq_one_iff.1 d2 with e | e
  · exact e
  exfalso
  have hm : B * -P ∈ SO3 := mul_mem hB ⟨by simp [hP], by rw [det_neg, e]; norm_num⟩
  have t := trace_ge hm
  have m : ∀ i, (B * -P) i i = -(B i ⬝ᵥ P.col i) := fun i => by simp [Matrix.mul_apply, dotProduct, Matrix.col]
  rw [m, m, m] at t
  have := h 0; have := h 1; have := h 2; have := half_lt_c
  linarith

theorem unoriented : Unoriented := by
  intro ι T b hT hb hB hs
  constructor
  · rintro ⟨P, hP, hp⟩
    let s : Fin 3 → ℝ := fun i => if 0 < (T (b i)).score P then 1 else -1
    have ss : ∀ i, s i * s i = 1 := fun i => by simp only [s]; split_ifs <;> norm_num
    let R : M3 := Matrix.of fun k i => P k i * s i
    have col : ∀ i, R.col i = s i • P.col i := fun i => by funext k; simp [R, Matrix.col, mul_comm]
    have sc : ∀ j, (T j).score R = s (T j).label * (T j).score P := fun j => by unfold Test.score; rw [col, dotProduct_smul, smul_eq_mul]
    have hR : Rᵀ * R = 1 := by
      ext i j
      have h1 := congrFun (congrFun hP i) j
      have e : (Rᵀ * R) i j = s i * s j * (Pᵀ * P) i j := by simp [Matrix.mul_apply, R, Fin.sum_univ_three]; ring
      rw [e, h1]
      by_cases hij : i = j
      · subst hij; simp [ss]
      · simp [hij]
    have base : ∀ i, c < (T (b i)).score R := fun i => by
      have h1 := (hT (b i)).2.trans_lt (hp (b i))
      rw [sc, hb]
      simp only [s]; split_ifs with h
      · rw [abs_of_pos h] at h1; linarith
      · rw [abs_of_nonpos (not_lt.1 h)] at h1; linarith
    have sab : ∀ i, |s i| = 1 := fun i => by simp only [s]; split_ifs <;> simp
    have hR' : R ∈ SO3 := det_pos_one hB hR (fun i => by have := base i; unfold Test.score at this; rw [hb] at this; exact this)
    refine ⟨R, hR', fun j => ?_⟩
    have h1 : (T j).t < |(T j).score R| := by rw [sc, abs_mul, sab, one_mul]; exact hp j
    rcases le_or_gt 0 ((T j).score R) with h | h
    · rwa [abs_of_nonneg h] at h1
    exfalso
    rw [abs_of_neg h] at h1
    have h2 := base (T j).label
    unfold Test.score at h1 h2; rw [hb] at h2
    have := near_pos (x := -(T j).x) (by simpa using (hT j).1) (hT (b (T j).label)).1 (col_unit hR (T j).label) (by rw [neg_dotProduct]; exact (hT j).2.trans_lt h1) h2
    rw [neg_dotProduct] at this
    linarith [hs j]
  · rintro ⟨R, hR, hp⟩
    exact ⟨R, hR.1, fun j => (hp j).trans_le (le_abs_self _)⟩

/-- **The signs are forced**: two tests of one label that a frame passes have a positive product. -/
theorem same_label {ι : Type} {T : ι → Test} (hT : ∀ j, (T j).x ⬝ᵥ (T j).x = 1 ∧ c ≤ (T j).t) {R : M3} (hR : R ∈ SO3) (hp : Passes T R) {j k : ι}
    (h : (T j).label = (T k).label) : 0 < (T j).x ⬝ᵥ (T k).x := by
  have h1 := (hT j).2.trans_lt (hp j); have h2 := (hT k).2.trans_lt (hp k)
  unfold Test.score at h1 h2; rw [← h] at h2
  exact near_pos (hT j).1 (hT k).1 (col_unit hR.1 _) h1 h2

/-! ### The scalar test -/

/-- The characteristic polynomial of the quaternion matrix. -/
theorem quartic (S : M3) (y : ℝ) : (y • (1 : M4) + quatForm S).det =
    (y ^ 2 - ∑ i, ∑ k, S k i ^ 2) ^ 2 - 4 * ((S.adjugate 0 0 ^ 2 + S.adjugate 0 1 ^ 2 + S.adjugate 0 2 ^ 2) + (S.adjugate 1 0 ^ 2 + S.adjugate 1 1 ^ 2 + S.adjugate 1 2 ^ 2) +
      (S.adjugate 2 0 ^ 2 + S.adjugate 2 1 ^ 2 + S.adjugate 2 2 ^ 2)) + 8 * y * S.det := by
  rw [Matrix.det_fin_three, Matrix.adjugate_fin_three]
  simp [quatForm, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Matrix.one_apply]
  ring

/-- Four numbers with the first power sum `4r` and second power sum `4r² + 12`, `r² = 9/2`: if one is negative the others are positive. -/
theorem prod_neg {v : Fin 4 → ℝ} {r : ℝ} (hr : 0 < r) (r2 : r ^ 2 = 9 / 2) (e1 : v 0 + v 1 + v 2 + v 3 = 4 * r) (e2 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 30)
    (h : ∃ i, v i < 0) : v 0 * v 1 * v 2 * v 3 < 0 := by
  have two : ∀ a b x y : ℝ, a + b + x + y = 4 * r → a ^ 2 + b ^ 2 + x ^ 2 + y ^ 2 = 30 → a < 0 → 0 < b := fun a b x y h1 h2 ha => by
    by_contra hb; push Not at hb
    have : 4 * r ≤ x + y := by linarith
    have : (4 * r) ^ 2 ≤ (x + y) ^ 2 := pow_le_pow_left₀ (by linarith) this 2
    nlinarith [sq_nonneg (x - y), sq_nonneg a, sq_nonneg b]
  obtain ⟨i, hi⟩ := h
  fin_cases i <;> simp at hi
  · have a := two _ (v 1) (v 2) (v 3) e1 e2 hi
    have b := two _ (v 2) (v 1) (v 3) (by linarith) (by linarith) hi
    have d := two _ (v 3) (v 1) (v 2) (by linarith) (by linarith) hi
    have := mul_neg_of_neg_of_pos hi (mul_pos (mul_pos a b) d); linarith
  · have a := two _ (v 0) (v 2) (v 3) (by linarith) (by linarith) hi
    have b := two _ (v 2) (v 0) (v 3) (by linarith) (by linarith) hi
    have d := two _ (v 3) (v 0) (v 2) (by linarith) (by linarith) hi
    have := mul_neg_of_neg_of_pos hi (mul_pos (mul_pos a b) d); linarith
  · have a := two _ (v 0) (v 1) (v 3) (by linarith) (by linarith) hi
    have b := two _ (v 1) (v 0) (v 3) (by linarith) (by linarith) hi
    have d := two _ (v 3) (v 0) (v 1) (by linarith) (by linarith) hi
    have := mul_neg_of_neg_of_pos hi (mul_pos (mul_pos a b) d); linarith
  · have a := two _ (v 0) (v 1) (v 2) (by linarith) (by linarith) hi
    have b := two _ (v 1) (v 0) (v 2) (by linarith) (by linarith) hi
    have d := two _ (v 2) (v 0) (v 1) (by linarith) (by linarith) hi
    have := mul_neg_of_neg_of_pos hi (mul_pos (mul_pos a b) d); linarith

theorem scalarTest : ScalarTest := by
  intro a b d ha hb hd ⟨R, hR, h0, h1, h2⟩
  obtain ⟨S, hS⟩ : ∃ S : M3, S = (Matrix.of ![a, b, d])ᵀ := ⟨_, rfl⟩
  have dS : S.det = (Matrix.of ![a, b, d]).det := by rw [hS, det_transpose]
  have c2 := c_sq
  -- the quaternion of `R` has a large value
  obtain ⟨q, hq, rfl⟩ := exists_quat hR
  have big : 3 * c < q ⬝ᵥ (quatForm S *ᵥ q) := by
    rw [quatForm_apply]
    have : ip S (rot q) = a ⬝ᵥ (rot q).col 0 + b ⬝ᵥ (rot q).col 1 + d ⬝ᵥ (rot q).col 2 := by
      rw [hS]; simp only [ip, Fin.sum_univ_three, dotProduct, Matrix.col, Matrix.transpose_apply, Matrix.of_apply]; rfl
    rw [this]; linarith
  set M : M4 := (3 * c) • 1 - quatForm S with hM
  have herm : M.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hM, Matrix.transpose_sub, quatForm_symm]; simp
  have npsd : ¬ M.PosSemidef := fun h => by
    have := h.dotProduct_mulVec_nonneg q
    rw [star_trivial, hM, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul] at this
    have e : q ⬝ᵥ q = 1 := by rw [dot_self, hq]
    rw [e, smul_eq_mul, mul_one] at this; linarith
  obtain ⟨v, hv⟩ : ∃ v, v = herm.eigenvalues := ⟨_, rfl⟩
  have neg : ∃ i, v i < 0 := by
    by_contra hn; push Not at hn
    exact npsd (herm.posSemidef_iff_eigenvalues_nonneg.2 (fun i => by rw [← hv]; exact hn i))
  have cp : ∀ y : ℝ, (y • (1 : M4) - M).det = (y - v 0) * (y - v 1) * (y - v 2) * (y - v 3) := fun y => by
    have := congrArg (Polynomial.eval y) herm.charpoly_eq
    rw [Matrix.eval_charpoly, Polynomial.eval_prod, Fin.prod_univ_four, ← hv] at this
    simpa [Matrix.smul_one_eq_diagonal, Matrix.scalar_apply] using this
  -- the polynomial in terms of the data
  set L := (a ⬝ᵥ b) ^ 2 + (b ⬝ᵥ d) ^ 2 + (d ⬝ᵥ a) ^ 2 with hL
  have ex : ∀ y : ℝ, (y • (1 : M4) + quatForm S).det = (y ^ 2 - 3) ^ 2 - 4 * (3 - L) + 8 * y * S.det := fun y => by
    rw [quartic]
    have s3 : ∑ i, ∑ k, S k i ^ 2 = 3 := by
      have : ∑ i, ∑ k, S k i ^ 2 = a ⬝ᵥ a + b ⬝ᵥ b + d ⬝ᵥ d := by rw [hS]; simp [Fin.sum_univ_three, dotProduct]; ring
      rw [this, ha, hb, hd]; norm_num
    have adj : ((S.adjugate 0 0 ^ 2 + S.adjugate 0 1 ^ 2 + S.adjugate 0 2 ^ 2) + (S.adjugate 1 0 ^ 2 + S.adjugate 1 1 ^ 2 + S.adjugate 1 2 ^ 2) +
      (S.adjugate 2 0 ^ 2 + S.adjugate 2 1 ^ 2 + S.adjugate 2 2 ^ 2)) = (b ⬝ᵥ b) * (d ⬝ᵥ d) + (a ⬝ᵥ a) * (d ⬝ᵥ d) + (a ⬝ᵥ a) * (b ⬝ᵥ b) - L := by
      rw [hL, hS, Matrix.adjugate_fin_three]; simp [dotProduct, Fin.sum_univ_three]; ring
    rw [s3, adj, ha, hb, hd]; ring
  have P : ∀ y : ℝ, (y - v 0) * (y - v 1) * (y - v 2) * (y - v 3) = ((y - 3 * c) ^ 2 - 3) ^ 2 - 4 * (3 - L) + 8 * (y - 3 * c) * S.det := fun y => by
    rw [← cp, ← ex, hM]; congr 1; rw [sub_smul]; abel
  have p0 := P 0; have p1 := P 1; have p2 := P (-1); have p3 := P 2; have p4 := P (-2)
  have e1 : v 0 + v 1 + v 2 + v 3 = 4 * (3 * c) := by linarith
  have e2' : v 0 * v 1 + v 0 * v 2 + v 0 * v 3 + v 1 * v 2 + v 1 * v 3 + v 2 * v 3 = 6 * (3 * c) ^ 2 - 6 := by linarith
  have r2 : (3 * c) ^ 2 = 9 / 2 := by rw [mul_pow, c2]; norm_num
  have e2 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 30 := by
    have : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = (v 0 + v 1 + v 2 + v 3) ^ 2 - 2 * (v 0 * v 1 + v 0 * v 2 + v 0 * v 3 + v 1 * v 2 + v 1 * v 3 + v 2 * v 3) := by ring
    rw [this, e1, e2', mul_pow, r2]; norm_num
  have fin := prod_neg (mul_pos (by norm_num) c_pos) r2 e1 e2 neg
  have e3 : v 0 * v 1 * v 2 * v 3 = ((3 * c) ^ 2 - 3) ^ 2 - 4 * (3 - L) - 24 * c * S.det := by linarith
  rw [e3, r2] at fin
  have c' : 24 * c = 12 * √2 := by
    unfold c; have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num); field_simp; linarith
  rw [← dS, ← c']; linarith

end FourTests
