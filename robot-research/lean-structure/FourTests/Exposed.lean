import FourTests.Face

/-! The lemma of section 1, second part: the geometry. -/

open Matrix

namespace FourTests

/-- Score mass of column `i`: `sᵢ · W eᵢ`. -/
def mass (S W : M3) (i : Fin 3) : ℝ := ∑ k, S k i * W k i

theorem ip_eq_mass (S W : M3) : ip S W = mass S W 0 + mass S W 1 + mass S W 2 := by simp [ip, mass, Fin.sum_univ_three]

theorem mass_mul {P : M3} (hP : P ∈ SO3) (X Y : M3) (i : Fin 3) : mass (P * X) (P * Y) i = mass X Y i := by
  have O : ∀ i j, ∑ k, P k i * P k j = (1 : M3) i j := fun i j => by rw [← hP.1]; rfl
  have o00 := O 0 0; have o01 := O 0 1; have o02 := O 0 2; have o11 := O 1 1; have o12 := O 1 2; have o22 := O 2 2
  simp [Fin.sum_univ_three] at o00 o01 o02 o11 o12 o22
  simp only [mass, Matrix.mul_apply, Fin.sum_univ_three]
  linear_combination (X 0 i * Y 0 i) * o00 + (X 1 i * Y 1 i) * o11 + (X 2 i * Y 2 i) * o22 + (X 0 i * Y 1 i + X 1 i * Y 0 i) * o01 +
    (X 0 i * Y 2 i + X 2 i * Y 0 i) * o02 + (X 1 i * Y 2 i + X 2 i * Y 1 i) * o12

theorem linear_zero {t d : ℝ} (h : ∀ e : ℝ, t * e ≤ d * e ^ 2) : t = 0 := by
  by_contra ht
  have hd : 0 < |d| + 1 := by positivity
  have := h (t / (|d| + 1))
  have e1 : t * (t / (|d| + 1)) = t ^ 2 * (|d| + 1) / (|d| + 1) ^ 2 := by field_simp
  have e2 : d * (t / (|d| + 1)) ^ 2 = t ^ 2 * d / (|d| + 1) ^ 2 := by field_simp
  rw [e1, e2, div_le_div_iff_of_pos_right (by positivity)] at this
  have ht2 : 0 < t ^ 2 := by positivity
  have := le_of_mul_le_mul_left this ht2
  linarith [le_abs_self d]

theorem planar_le {p q b a : ℝ} (hb : 0 ≤ b) (e : b ^ 2 = p ^ 2 + q ^ 2) (h : ∀ y z : ℝ, p * (y ^ 2 - z ^ 2) + 2 * q * (y * z) ≤ a * (y ^ 2 + z ^ 2)) : b ≤ a := by
  by_cases h0 : q ^ 2 + (b - p) ^ 2 = 0
  · have : b - p = 0 := by apply pow_eq_zero_iff two_ne_zero |>.1; nlinarith [sq_nonneg q, sq_nonneg (b - p)]
    have := h 1 0; linarith
  · have hp : 0 < q ^ 2 + (b - p) ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have := h q (b - p)
    have e' : p * (q ^ 2 - (b - p) ^ 2) + 2 * q * (q * (b - p)) = b * (q ^ 2 + (b - p) ^ 2) := by linear_combination (p - b) * e
    rw [e'] at this
    exact le_of_mul_le_mul_right this hp

theorem planar_cs {p q b u v y z : ℝ} (hb : 0 ≤ b) (e : b ^ 2 = p ^ 2 + q ^ 2) (h : u ^ 2 + v ^ 2 ≤ y ^ 2 + z ^ 2) :
    -(b * (y ^ 2 + z ^ 2)) ≤ (p * y + q * z) * u + (q * y - p * z) * v := by
  apply neg_le_of_abs_le
  apply abs_le_of_sq_le_sq _ (by positivity)
  have : (b * (y ^ 2 + z ^ 2)) ^ 2 - ((p * y + q * z) * u + (q * y - p * z) * v) ^ 2 =
      b ^ 2 * (y ^ 2 + z ^ 2) * (y ^ 2 + z ^ 2 - (u ^ 2 + v ^ 2)) + ((p * y + q * z) * v - (q * y - p * z) * u) ^ 2 := by
    linear_combination (y ^ 2 + z ^ 2) * (u ^ 2 + v ^ 2) * e
  have := mul_nonneg (mul_nonneg (sq_nonneg b) (by positivity : 0 ≤ y ^ 2 + z ^ 2)) (sub_nonneg.2 h)
  nlinarith [sq_nonneg ((p * y + q * z) * v - (q * y - p * z) * u)]

set_option maxHeartbeats 1000000 in
/-- The degenerate case is impossible. -/
theorem degenerate {S W : M3} (h : ∀ R ∈ SO3, ip S R ≤ ip S 1) (hW : W ∈ Averages) (e : ip S W = ip S 1)
    (hA : ∀ i, c * √(mass S S i) ≤ mass S W i) {i j : Fin 3} (hij : i ≠ j) (hi : c * √(mass S S i) < mass S W i) (hj : c * √(mass S S j) < mass S W j)
    {x y z : ℝ} (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1) (hq : qf S x y z = ip S 1) : False := by
  obtain ⟨Q, hQ, hc⟩ := exists_col 0 (y := ![x, y, z]) (by simp [dotProduct, Fin.sum_univ_three]; linarith)
  have q0 : Q 0 0 = x := congrFun hc 0
  have q1 : Q 1 0 = y := congrFun hc 1
  have q2 : Q 2 0 = z := congrFun hc 2
  have hQ' := transpose_mem hQ
  have hQQ : Q * Qᵀ = 1 := by simpa using hQ'.1
  obtain ⟨S', hS'⟩ : ∃ S', S' = Qᵀ * (S * Q) := ⟨_, rfl⟩
  obtain ⟨W', hW'⟩ : ∃ W', W' = Qᵀ * (W * Q) := ⟨_, rfl⟩
  have eS : S = Q * (S' * Qᵀ) := by
    rw [hS']; simp only [← Matrix.mul_assoc]; rw [hQQ, Matrix.one_mul, Matrix.mul_assoc, hQQ, Matrix.mul_one]
  have eW : W = Q * (W' * Qᵀ) := by
    rw [hW']; simp only [← Matrix.mul_assoc]; rw [hQQ, Matrix.one_mul, Matrix.mul_assoc, hQQ, Matrix.mul_one]
  have ipS : ∀ U, ip S' U = ip S (Q * (U * Qᵀ)) := fun U => by rw [hS', ip_left, ip_right, Matrix.mul_assoc]
  have ip1 : ip S' 1 = ip S 1 := by rw [ipS, Matrix.one_mul, hQQ]
  have h' : ∀ R ∈ SO3, ip S' R ≤ ip S' 1 := fun R hR => by rw [ip1, ipS]; exact h _ (mul_mem hQ (mul_mem hR hQ'))
  have hWa : W' ∈ Averages := by rw [hW']; exact mul_average hQ' (average_mul hQ hW)
  have eW' : ip S' W' = ip S' 1 := by rw [ip1, ipS, ← eW, e]
  have s00 : S' 0 0 = ip S' 1 := by
    rw [ip1, ← hq, hS']; simp [Matrix.mul_apply, Fin.sum_univ_three, q0, q1, q2, qf]; ring
  obtain ⟨⟨c1, c2, c3⟩, hqf⟩ := crit h'
  have tr := ip_one S'
  set a := ip S' 1 with ha
  have s01 : S' 0 1 = 0 := by
    apply linear_zero (d := (a - S' 1 1) / 2); intro r
    have := hqf 1 r 0; simp [qf, c3, s00] at this; linarith
  have s02 : S' 0 2 = 0 := by
    apply linear_zero (d := (a - S' 2 2) / 2); intro r
    have := hqf 1 0 r; simp [qf, ← c2, s00] at this; linarith
  have s22 : S' 2 2 = - S' 1 1 := by linarith
  have s10 : S' 1 0 = 0 := by rw [c3, s01]
  have s20 : S' 2 0 = 0 := by rw [← c2, s02]
  set p := S' 1 1 with hp
  set q := S' 1 2 with hq'
  obtain ⟨b, hb, eb⟩ : ∃ b : ℝ, 0 ≤ b ∧ b ^ 2 = p ^ 2 + q ^ 2 := ⟨√(p ^ 2 + q ^ 2), Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  have hba : b ≤ a := planar_le hb eb (fun y z => by have := hqf 0 y z; simp [qf, s22, c1, ← hp, ← hq'] at this; linarith)
  -- the columns
  have O : ∀ i j, ∑ k, Q i k * Q j k = (1 : M3) i j := fun i j => by rw [← hQQ]; rfl
  have O' : ∀ i j, ∑ k, Q k i * Q k j = (1 : M3) i j := fun i j => by rw [← hQ.1]; rfl
  have row : ∀ i, Q i 0 ^ 2 + (Q i 1 ^ 2 + Q i 2 ^ 2) = 1 := fun i => by have := O i i; simp [Fin.sum_univ_three] at this; linarith
  have col : Q 0 0 ^ 2 + Q 1 0 ^ 2 + Q 2 0 ^ 2 = 1 := by have := O' 0 0; simp [Fin.sum_univ_three] at this; linarith
  have mS : ∀ i, mass S S i = a ^ 2 * Q i 0 ^ 2 + b ^ 2 * (1 - Q i 0 ^ 2) := fun i => by
    rw [eS, mass_mul hQ]
    simp only [mass, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, s00, s01, s02, s10, s20, c1, s22, ← hp, ← hq']
    rw [eb]; linear_combination (p ^ 2 + q ^ 2) * row i
  have mnn : ∀ i, 0 ≤ mass S S i := fun i => by unfold mass; exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have ssum : mass S W 0 + mass S W 1 + mass S W 2 = a := by rw [← ip_eq_mass, e, ← ip1]
  have hcp := c_pos
  have mWn : ∀ i, 0 ≤ mass S W i := fun i => (mul_nonneg hcp.le (Real.sqrt_nonneg _)).trans (hA i)
  have hapos : 0 < a := by
    have : 0 < mass S W i := (mul_nonneg hcp.le (Real.sqrt_nonneg _)).trans_lt hi
    have m0 := mWn 0; have m1 := mWn 1; have m2 := mWn 2
    fin_cases i <;> simp at this <;> linarith
  rcases hba.eq_or_lt with hbe | hlt
  · have : ∀ i, √(mass S S i) = b := fun i => by rw [mS, ← hbe, show b ^ 2 * Q i 0 ^ 2 + b ^ 2 * (1 - Q i 0 ^ 2) = b ^ 2 by ring, Real.sqrt_sq hb]
    have h0 := hA 0; have h1 := hA 1; have h2 := hA 2
    rw [this] at h0 h1 h2
    nlinarith [half_lt_c]
  -- the average fixes the axis
  have fix := (face (S := S') (a := a) (A := {U | U 0 0 = 1 ∧ U 0 1 = 0 ∧ U 0 2 = 0 ∧ U 1 0 = 0 ∧ U 2 0 = 0}) ?_ ?_ W' hWa).2 eW'
  · obtain ⟨w00, w01, w02, w10, w20⟩ := fix
    refine arith (l := fun i => Q i 0 ^ 2) (N := fun i => √(mass S S i)) (A := mass S W) hb hba hapos (fun i => sq_nonneg _) col (fun i => Real.sqrt_nonneg _)
      (fun i => (Real.sq_sqrt (mnn i)).trans (mS i)) hA ssum (fun i => ?_) hij hi hj
    have hcon := contraction hWa ![0, Q i 1, Q i 2]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, w01, w02] at hcon
    have := planar_cs (p := p) (q := q) (u := W' 1 1 * Q i 1 + W' 1 2 * Q i 2) (v := W' 2 1 * Q i 1 + W' 2 2 * Q i 2) (y := Q i 1) (z := Q i 2) hb eb (by nlinarith)
    have key : mass S W i = a * Q i 0 ^ 2 + ((p * Q i 1 + q * Q i 2) * (W' 1 1 * Q i 1 + W' 1 2 * Q i 2) + (q * Q i 1 - p * Q i 2) * (W' 2 1 * Q i 1 + W' 2 2 * Q i 2)) := by
      conv_lhs => rw [eS, eW]
      rw [mass_mul hQ]
      simp only [mass, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, s00, s01, s02, s10, s20, c1, s22, ← hp, ← hq', w00, w01, w02, w10, w20]
      ring
    have r := row i
    show a * Q i 0 ^ 2 - b * (1 - Q i 0 ^ 2) ≤ mass S W i
    rw [key, show 1 - Q i 0 ^ 2 = Q i 1 ^ 2 + Q i 2 ^ 2 by linarith]; linarith
  · rintro U ⟨u1, u2, u3, u4, u5⟩ V ⟨v1, v2, v3, v4, v5⟩ s t hs ht hst
    simp [u1, u2, u3, u4, u5, v1, v2, v3, v4, v5, hst]
  · intro R hR
    refine ⟨h' R hR, fun eR => ?_⟩
    obtain ⟨r, hr, rfl⟩ := exists_quat hR
    rw [ip_rot, hr, ← ha, c1, c2, c3] at eR
    simp only [qf, s00, s01, s10, s02, s20, s22, c1, ← hp, ← hq'] at eR
    have k := planar_cs (p := -p) (q := -q) (u := r 1) (v := r 2) (y := r 1) (z := r 2) hb (by rw [eb]; ring) le_rfl
    have hz : r 1 ^ 2 + r 2 ^ 2 = 0 := by
      by_contra hne
      have : 0 < r 1 ^ 2 + r 2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hne)
      have := mul_lt_mul_of_pos_right hlt this
      nlinarith
    have r1 : r 1 = 0 := by apply pow_eq_zero_iff two_ne_zero |>.1; nlinarith [sq_nonneg (r 1), sq_nonneg (r 2)]
    have r2 : r 2 = 0 := by apply pow_eq_zero_iff two_ne_zero |>.1; nlinarith [sq_nonneg (r 1), sq_nonneg (r 2)]
    unfold len at hr
    simp [rot, r1, r2] at hr ⊢; linarith

/-- **Uniqueness at the identity.** -/
theorem exposed_one {S W : M3} (h : ∀ R ∈ SO3, ip S R ≤ ip S 1) (hW : W ∈ Averages) (e : ip S W = ip S 1)
    (hA : ∀ i, c * √(mass S S i) ≤ mass S W i) {i j : Fin 3} (hij : i ≠ j) (hi : c * √(mass S S i) < mass S W i) (hj : c * √(mass S S j) < mass S W j) :
    ∀ U ∈ Averages, ip S U = ip S 1 → U = 1 := by
  apply nondegenerate h
  intro x y z hn
  refine lt_of_le_of_ne ((crit h).2 x y z) fun heq => ?_
  have hp : 0 < x ^ 2 + y ^ 2 + z ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hn)
  set r := √(x ^ 2 + y ^ 2 + z ^ 2) with hr
  have r2 : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt hp.le
  have hr0 : r ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  refine degenerate h hW e hA hij hi hj (x := x / r) (y := y / r) (z := z / r) ?_ ?_
  · field_simp; linarith
  · have : qf S (x / r) (y / r) (z / r) = qf S x y z / r ^ 2 := by unfold qf; field_simp
    rw [this, heq, ← r2]; field_simp

end FourTests
