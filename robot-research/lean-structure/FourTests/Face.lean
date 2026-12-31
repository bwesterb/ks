import FourTests.Quat

/-! The lemma of section 1: a positive combination of tests with all scores above `c` exposes a single frame. -/

open Matrix

namespace FourTests

theorem c_pos : 0 < c := by unfold c; positivity
theorem c_sq : c ^ 2 = 1 / 2 := by unfold c; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
theorem half_lt_c : 1 / 2 < c := by nlinarith [c_sq, c_pos]
theorem c_lt_one : c < 1 := by nlinarith [c_sq, c_pos]

/-- The matrix inner product `tr (Sᵀ W)`. -/
def ip (S W : M3) : ℝ := ∑ i, ∑ k, S k i * W k i

theorem ip_comb (S U V : M3) (a b : ℝ) : ip S (a • U + b • V) = a * ip S U + b * ip S V := by
  simp [ip, Fin.sum_univ_three]; ring

theorem ip_smul (S U : M3) (a : ℝ) : ip S (a • U) = a * ip S U := by
  simp [ip, Fin.sum_univ_three]; ring

theorem ip_left (P S W : M3) : ip (Pᵀ * S) W = ip S (P * W) := by
  simp [ip, Fin.sum_univ_three, Matrix.mul_apply]; ring

theorem ip_right (P S W : M3) : ip (S * P) W = ip S (W * Pᵀ) := by
  simp [ip, Fin.sum_univ_three, Matrix.mul_apply]; ring

/-- The averages at which a linear form reaches its bound keep every convex property of such frames. -/
theorem face {S : M3} {a : ℝ} {A : Set M3} (hA : Convex ℝ A) (h : ∀ R ∈ SO3, ip S R ≤ a ∧ (ip S R = a → R ∈ A)) :
    ∀ U ∈ Averages, ip S U ≤ a ∧ (ip S U = a → U ∈ A) := by
  have : Convex ℝ {U : M3 | ip S U ≤ a ∧ (ip S U = a → U ∈ A)} := by
    rintro U ⟨hU, hU'⟩ V ⟨hV, hV'⟩ s t hs ht hst
    have h1 := mul_le_mul_of_nonneg_left hU hs; have h2 := mul_le_mul_of_nonneg_left hV ht
    have h3 : s * a + t * a = a := by rw [← add_mul, hst, one_mul]
    refine ⟨by rw [ip_comb]; linarith, fun e => ?_⟩
    rw [ip_comb] at e
    rcases hs.eq_or_lt with rfl | hs'
    · obtain rfl : t = 1 := by linarith
      simp at e ⊢; exact hV' e
    rcases ht.eq_or_lt with rfl | ht'
    · obtain rfl : s = 1 := by linarith
      simp at e ⊢; exact hU' e
    have e1 : s * ip S U = s * a := by linarith
    have e2 : t * ip S V = t * a := by linarith
    exact hA (hU' (mul_left_cancel₀ hs'.ne' e1)) (hV' (mul_left_cancel₀ ht'.ne' e2)) hs ht hst
  exact averages_ind this h

/-- The quadratic form of a matrix. -/
def qf (S : M3) (x y z : ℝ) : ℝ := S 0 0 * x ^ 2 + S 1 1 * y ^ 2 + S 2 2 * z ^ 2 + (S 0 1 + S 1 0) * (x * y) + (S 0 2 + S 2 0) * (x * z) + (S 1 2 + S 2 1) * (y * z)

theorem ip_one (S : M3) : ip S 1 = S 0 0 + S 1 1 + S 2 2 := by simp [ip, Fin.sum_univ_three]

theorem ip_rot (S : M3) (q : Fin 4 → ℝ) : ip S (rot q) = ip S 1 * len q + 2 * (qf S (q 0) (q 1) (q 2) - ip S 1 * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)) +
    2 * q 3 * ((S 2 1 - S 1 2) * q 0 + (S 0 2 - S 2 0) * q 1 + (S 1 0 - S 0 1) * q 2) := by
  rw [ip_one]; simp [ip, Fin.sum_univ_three, rot, len, qf]; ring

theorem ip_rot_le {S : M3} {a : ℝ} (h : ∀ R ∈ SO3, ip S R ≤ a) (q : Fin 4 → ℝ) : ip S (rot q) ≤ a * len q := by
  by_cases hq : q = 0
  · subst hq; simp [ip, rot, len, Fin.sum_univ_three]
  · have := h _ (rot_div hq)
    rwa [ip_smul, inv_mul_le_iff₀ (len_pos hq), mul_comm] at this

/-- **First and second order at a best frame** (moved to the identity). -/
theorem crit {S : M3} (h : ∀ R ∈ SO3, ip S R ≤ ip S 1) :
    (S 2 1 = S 1 2 ∧ S 0 2 = S 2 0 ∧ S 1 0 = S 0 1) ∧ ∀ x y z, qf S x y z ≤ ip S 1 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  have key : ∀ x y z w : ℝ, (qf S x y z - ip S 1 * (x ^ 2 + y ^ 2 + z ^ 2)) + w * ((S 2 1 - S 1 2) * x + (S 0 2 - S 2 0) * y + (S 1 0 - S 0 1) * z) ≤ 0 := by
    intro x y z w
    have := ip_rot_le h ![x, y, z, w]
    rw [ip_rot] at this; simp at this; linarith
  refine ⟨?_, fun x y z => by have := key x y z 0; linarith⟩
  set u := S 2 1 - S 1 2 with hu; set v := S 0 2 - S 2 0 with hv; set r := S 1 0 - S 0 1 with hr
  have h0 : u ^ 2 + v ^ 2 + r ^ 2 = 0 := by
    by_contra hne
    have := key u v r ((1 - (qf S u v r - ip S 1 * (u ^ 2 + v ^ 2 + r ^ 2))) / (u ^ 2 + v ^ 2 + r ^ 2))
    rw [show u * u + v * v + r * r = u ^ 2 + v ^ 2 + r ^ 2 by ring, div_mul_cancel₀ _ hne] at this
    linarith
  have a1 : u = 0 := by apply pow_eq_zero_iff two_ne_zero |>.1; nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg r]
  have a2 : v = 0 := by apply pow_eq_zero_iff two_ne_zero |>.1; nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg r]
  have a3 : r = 0 := by apply pow_eq_zero_iff two_ne_zero |>.1; nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg r]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- If the identity is the only best direction, it is the only best average. -/
theorem nondegenerate {S : M3} (h : ∀ R ∈ SO3, ip S R ≤ ip S 1) (hs : ∀ x y z, (x ^ 2 + y ^ 2 + z ^ 2 ≠ 0) → qf S x y z < ip S 1 * (x ^ 2 + y ^ 2 + z ^ 2)) :
    ∀ U ∈ Averages, ip S U = ip S 1 → U = 1 := by
  obtain ⟨⟨c1, c2, c3⟩, -⟩ := crit h
  have := face (S := S) (a := ip S 1) (A := {1}) (convex_singleton 1) ?_
  · exact fun U hU e => (this U hU).2 e
  intro R hR
  refine ⟨h R hR, fun e => ?_⟩
  obtain ⟨q, hq, rfl⟩ := exists_quat hR
  rw [ip_rot, hq, c1, c2, c3] at e
  have h0 : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 0 := by
    by_contra hne; have := hs _ _ _ hne; linarith
  have a0 : q 0 = 0 := by apply pow_eq_zero_iff two_ne_zero |>.1; nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2)]
  have a1 : q 1 = 0 := by apply pow_eq_zero_iff two_ne_zero |>.1; nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2)]
  have a2 : q 2 = 0 := by apply pow_eq_zero_iff two_ne_zero |>.1; nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2)]
  have a3 : q 3 ^ 2 = 1 := by unfold len at hq; linarith
  show rot q = 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot, a0, a1, a2, a3]

/-- `√(b² + (a² - b²) l)` lies above its chord. -/
theorem chord {a b l p N K : ℝ} (hb : 0 ≤ b) (hp : 0 < p) (hl : 0 ≤ l) (hlp : l ≤ p) (hN : 0 ≤ N) (hK : 0 ≤ K)
    (eN : N ^ 2 = a ^ 2 * l + b ^ 2 * (1 - l)) (eK : K ^ 2 = a ^ 2 * p + b ^ 2 * (1 - p)) : (p - l) * b + l * K ≤ p * N := by
  apply le_of_sq_le_sq _ (by positivity)
  have : p ^ 2 * N ^ 2 - ((p - l) * b + l * K) ^ 2 = (p - l) * l * (b - K) ^ 2 + (p ^ 2 * N ^ 2 - (p * (p - l) * b ^ 2 + p * l * K ^ 2)) := by ring
  have e2 : p ^ 2 * N ^ 2 - (p * (p - l) * b ^ 2 + p * l * K ^ 2) = 0 := by rw [eN, eK]; ring
  have := mul_nonneg (mul_nonneg (by linarith : 0 ≤ p - l) hl) (sq_nonneg (b - K))
  nlinarith

/-- The last display of section 1: one column within 45 degrees of the singular vector. -/
theorem arith_one {a b l₂ l₃ N₂ N₃ A₁ A₂ A₃ : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (h2 : 0 ≤ l₂) (h3 : 0 ≤ l₃) (hp : l₂ + l₃ < 1 / 2) (n2 : 0 ≤ N₂) (n3 : 0 ≤ N₃)
    (e2 : N₂ ^ 2 = a ^ 2 * l₂ + b ^ 2 * (1 - l₂)) (e3 : N₃ ^ 2 = a ^ 2 * l₃ + b ^ 2 * (1 - l₃))
    (s : A₁ + A₂ + A₃ = a) (k : a * (1 - l₂ - l₃) - b * (l₂ + l₃) ≤ A₁) (u : c * N₂ + c * N₃ < A₂ + A₃) : False := by
  have hc := half_lt_c; have c2 := c_sq
  rcases (add_nonneg h2 h3).eq_or_lt with hp0 | hp0
  · have : l₂ = 0 := by linarith
    have : l₃ = 0 := by linarith
    subst_vars; nlinarith [mul_nonneg c_pos.le n2, mul_nonneg c_pos.le n3]
  set p := l₂ + l₃ with hpdef
  set K := √(a ^ 2 * p + b ^ 2 * (1 - p)) with hKdef
  have eK : K ^ 2 = a ^ 2 * p + b ^ 2 * (1 - p) := Real.sq_sqrt (add_nonneg (mul_nonneg (sq_nonneg a) hp0.le) (mul_nonneg (sq_nonneg b) (by linarith)))
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have c2' := chord hb hp0 h2 (by linarith) n2 hK e2 eK
  have c3' := chord hb hp0 h3 (by linarith) n3 hK e3 eK
  have sumN : b + K ≤ N₂ + N₃ := by
    have : p * (b + K) ≤ p * (N₂ + N₃) := by
      have : (p - l₂) * b + l₂ * K + ((p - l₃) * b + l₃ * K) = p * (b + K) := by rw [hpdef]; ring
      linarith
    exact le_of_mul_le_mul_left this hp0
  have ha : 0 ≤ a := hb.trans hba
  have hcK : a * p ≤ c * K := by
    apply le_of_sq_le_sq _ (mul_nonneg c_pos.le hK)
    rw [mul_pow, mul_pow, c2, eK]
    have h1 : 0 ≤ a ^ 2 * (p * (1 / 2 - p)) := mul_nonneg (sq_nonneg a) (mul_nonneg hp0.le (by linarith))
    have h2 : 0 ≤ b ^ 2 * (1 - p) := mul_nonneg (sq_nonneg b) (by linarith)
    nlinarith
  have hcb : b * p ≤ c * b := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left sumN c_pos.le]

/-- **The arithmetic of section 1.** -/
theorem arith {a b : ℝ} {l N A : Fin 3 → ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (ha : 0 < a) (hl : ∀ i, 0 ≤ l i) (hs : l 0 + l 1 + l 2 = 1) (hN : ∀ i, 0 ≤ N i)
    (eN : ∀ i, N i ^ 2 = a ^ 2 * l i + b ^ 2 * (1 - l i)) (hA : ∀ i, c * N i ≤ A i) (sA : A 0 + A 1 + A 2 = a) (lo : ∀ i, a * l i - b * (1 - l i) ≤ A i)
    {i j : Fin 3} (hij : i ≠ j) (hi : c * N i < A i) (hj : c * N j < A j) : False := by
  have hc := c_pos
  by_cases big : ∀ i, l i ≤ 1 / 2
  · have : ∀ i, a * l i ≤ c * N i := fun i => by
      apply le_of_sq_le_sq _ (mul_nonneg hc.le (hN i))
      rw [mul_pow, mul_pow, c_sq, eN]
      have h1 : 0 ≤ a ^ 2 * (l i * (1 / 2 - l i)) := mul_nonneg (sq_nonneg a) (mul_nonneg (hl i) (by linarith [big i]))
      have h2 : 0 ≤ b ^ 2 * (1 - l i) := mul_nonneg (sq_nonneg b) (by linarith [big i])
      nlinarith
    have t : a * l 0 + a * l 1 + a * l 2 = a := by rw [← mul_add, ← mul_add, hs, mul_one]
    have k0 := this 0; have k1 := this 1; have k2 := this 2; have a0 := hA 0; have a1 := hA 1; have a2 := hA 2
    fin_cases i <;> simp at hi <;> linarith
  · push Not at big
    obtain ⟨m, hm⟩ := big
    have a0 := hA 0; have a1 := hA 1; have a2 := hA 2; have l0 := lo 0; have l1 := lo 1; have l2 := lo 2
    have st : ∃ r, r ≠ m ∧ c * N r < A r := by
      by_cases e : i = m
      · exact ⟨j, fun h => hij (e.trans h.symm), hj⟩
      · exact ⟨i, e, hi⟩
    obtain ⟨r, hr, hr'⟩ := st
    fin_cases m
    · refine arith_one hb hba (hl 1) (hl 2) (by simp at hm; linarith) (hN 1) (hN 2) (eN 1) (eN 2) (A₁ := A 0) (A₂ := A 1) (A₃ := A 2) sA ?_ ?_
      · have : 1 - l 1 - l 2 = l 0 := by linarith
        rw [this]; have : l 1 + l 2 = 1 - l 0 := by linarith
        rw [this]; exact l0
      · fin_cases r <;> simp at hr hr' <;> linarith
    · refine arith_one hb hba (hl 0) (hl 2) (by simp at hm; linarith) (hN 0) (hN 2) (eN 0) (eN 2) (A₁ := A 1) (A₂ := A 0) (A₃ := A 2) (by linarith) ?_ ?_
      · have : 1 - l 0 - l 2 = l 1 := by linarith
        rw [this]; have : l 0 + l 2 = 1 - l 1 := by linarith
        rw [this]; exact l1
      · fin_cases r <;> simp at hr hr' <;> linarith
    · refine arith_one hb hba (hl 0) (hl 1) (by simp at hm; linarith) (hN 0) (hN 1) (eN 0) (eN 1) (A₁ := A 2) (A₂ := A 0) (A₃ := A 1) (by linarith) ?_ ?_
      · have : 1 - l 0 - l 1 = l 2 := by linarith
        rw [this]; have : l 0 + l 1 = 1 - l 2 := by linarith
        rw [this]; exact l2
      · fin_cases r <;> simp at hr hr' <;> linarith

end FourTests
