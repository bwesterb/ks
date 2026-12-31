import SevenApart.Statement

/-!
# The bound for two linked causes (027e, section 2)

`xb`, `n`, `o` is an orthonormal base (the forced triple of `xb`), `n` is also orthogonal to `xa`; `u ⟂ xa`, `w ⟂ xb`, `u ⟂ w`.
If `1 - (v·xa)² ≤ F` and `(v·o)² ≤ K`, then `(v·u)² + (v·w)² ≤ (2√(3F + K) + √K)² / 9`.
-/

open Real
open scoped InnerProductSpace
open TriangleRules

namespace SevenApart

/-- The bound `H(F, K)` of the text, multiplied out. -/
noncomputable def HH (F K : ℝ) : ℝ := (12 * F + 5 * K + 4 * √(K * (3 * F + K))) / 9

theorem HH_eq {F K : ℝ} (hF : 0 ≤ F) (hK : 0 ≤ K) : HH F K = ((2 * √(3 * F + K) + √K) / 3) ^ 2 := by
  have h1 := sq_sqrt (show 0 ≤ 3 * F + K by positivity)
  have h2 := sq_sqrt hK
  unfold HH; rw [sqrt_mul hK]
  linear_combination (-4 / 9) * h1 - (1 / 9) * h2

/-- Bessel for two orthogonal unit vectors. -/
theorem bessel_two {a b v : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : ⟪a, b⟫_ℝ = 0) : ⟪v, a⟫_ℝ ^ 2 + ⟪v, b⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 := by
  have e : ‖v - ⟪v, a⟫_ℝ • a - ⟪v, b⟫_ℝ • b‖ ^ 2 = ‖v‖ ^ 2 - ⟪v, a⟫_ℝ ^ 2 - ⟪v, b⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have aa : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
    have bb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, aa, bb, h, real_inner_comm a b,
      real_inner_comm v a, real_inner_comm v b]
    ring
  nlinarith [sq_nonneg ‖v - ⟪v, a⟫_ℝ • a - ⟪v, b⟫_ℝ • b‖]

/-- Three orthonormal vectors are a base. -/
theorem expand {a b c : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) (hac : ⟪a, c⟫_ℝ = 0)
    (hbc : ⟪b, c⟫_ℝ = 0) (v : E) : v = ⟪v, a⟫_ℝ • a + ⟪v, b⟫_ℝ • b + ⟪v, c⟫_ℝ • c := by
  have on : Orthonormal ℝ ![a, b, c] := by
    refine ⟨fun i => by fin_cases i <;> assumption, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | assumption
      | (rwa [real_inner_comm])
  let B : OrthonormalBasis (Fin 3) ℝ E := OrthonormalBasis.mk on (by
    rw [on.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [E])])
  have h := B.sum_repr v
  simp only [B, OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_mk, Fin.sum_univ_three] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  rw [real_inner_comm v a, real_inner_comm v b, real_inner_comm v c] at h
  exact h.symm

/-- The inequality for numbers behind the bound: `p = v·u`, `r = v·w`, `m = w·n`, `l = u·n`, `ω = |w·o|`. -/
theorem norm_part {s t m l ω : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s ^ 2 + t ^ 2 = 1) (hω : 0 ≤ ω) (hm : m ^ 2 + ω ^ 2 = 1)
    (hl : l ^ 2 ≤ ω ^ 2) : s ^ 2 + 2 * (s * t) * (m * l) + t ^ 2 * m ^ 2 ≤ 4 / 3 - 3 * (t * ω - 1 / 3) ^ 2 := by
  have h1 : |l| ≤ ω := abs_le_of_sq_le_sq hl hω
  have t1 : t ≤ 1 := by nlinarith [sq_nonneg s]
  have w1 : ω ≤ 1 := by nlinarith [sq_nonneg m]
  have q1 : t * ω ≤ 1 := by nlinarith
  have h2 : s * |m| ≤ 1 - t * ω := by
    refine (sq_le_sq₀ (by positivity) (by linarith)).1 ?_
    rw [mul_pow, sq_abs, show s ^ 2 = 1 - t ^ 2 by linarith, show m ^ 2 = 1 - ω ^ 2 by linarith]
    nlinarith [sq_nonneg (t - ω)]
  have h3 : (s * t) * (m * l) ≤ (1 - t * ω) * (t * ω) := by
    calc (s * t) * (m * l) ≤ |(s * t) * (m * l)| := le_abs_self _
      _ = (s * |m|) * (t * |l|) := by rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]; ring
      _ ≤ (1 - t * ω) * (t * ω) := mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 ht) (by positivity) (by linarith)
  nlinarith

/-- Cauchy-Schwarz: `X² ≤ F(4/3 - 3y²)` gives `(X + y√K)² ≤ (F + K/3)·4/3`. -/
theorem cs_part {F K κ X y : ℝ} (F0 : 0 ≤ F) (hκ : κ ^ 2 = K) (hy : 0 ≤ 4 / 3 - 3 * y ^ 2)
    (hX : X ^ 2 ≤ F * (4 / 3 - 3 * y ^ 2)) :
    (X + y * κ) ^ 2 ≤ (3 * F + K) * (4 / 9) := by
  have K0 : 0 ≤ K := hκ ▸ sq_nonneg κ
  rcases F0.eq_or_lt with h | hF
  · have X0 : X = 0 := by
      have : X ^ 2 ≤ 0 := by rw [← h] at hX; linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
    rw [X0, zero_add, mul_pow, hκ, ← h]; nlinarith
  · have c1 := sq_nonneg (κ * X - 3 * F * y)
    have c2 := mul_le_mul_of_nonneg_left hX (show 0 ≤ 3 * F + K by positivity)
    have : 3 * F * (X + y * κ) ^ 2 ≤ 3 * F * ((3 * F + K) * (4 / 9)) := by
      subst hκ; linarith
    exact le_of_mul_le_mul_left this (by positivity)

/-- **Two linked causes.** -/
theorem linked {v xa xb n o u w : E} {F K : ℝ} (hxa : ‖xa‖ = 1) (hxb : ‖xb‖ = 1) (hn : ‖n‖ = 1) (ho : ‖o‖ = 1)
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (b1 : ⟪xb, n⟫_ℝ = 0) (b2 : ⟪xb, o⟫_ℝ = 0) (b3 : ⟪n, o⟫_ℝ = 0) (na : ⟪n, xa⟫_ℝ = 0)
    (ua : ⟪u, xa⟫_ℝ = 0) (wb : ⟪w, xb⟫_ℝ = 0) (uw : ⟪u, w⟫_ℝ = 0) (hF : ‖v‖ ^ 2 - ⟪v, xa⟫_ℝ ^ 2 ≤ F) (hK : ⟪v, o⟫_ℝ ^ 2 ≤ K) :
    ⟪v, u⟫_ℝ ^ 2 + ⟪v, w⟫_ℝ ^ 2 ≤ HH F K := by
  have F0 : 0 ≤ F := by
    have := abs_real_inner_le_norm v xa
    rw [hxa, mul_one] at this
    have := pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [sq_abs] at this; linarith
  have K0 : 0 ≤ K := (sq_nonneg _).trans hK
  have sq1 : ∀ {a : E}, ‖a‖ = 1 → ⟪a, a⟫_ℝ = 1 := fun h => by rw [real_inner_self_eq_norm_sq, h]; norm_num
  -- w in the base xb, n, o
  have ew := expand hxb hn ho b1 b2 b3 w
  rw [wb, zero_smul, zero_add] at ew
  set m := ⟪w, n⟫_ℝ with hm
  set ω' := ⟪w, o⟫_ℝ with hω'
  have hmo : m ^ 2 + ω' ^ 2 = 1 := by
    have := sq1 hw
    nth_rw 2 [ew] at this
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at this
    linarith
  have hl : ⟪u, n⟫_ℝ ^ 2 ≤ |ω'| ^ 2 := by
    have := bessel_two (v := n) hu hw uw
    rw [hn, real_inner_comm u n, real_inner_comm w n] at this
    rw [sq_abs]; linarith
  rw [HH_eq F0 K0]
  set p := ⟪v, u⟫_ℝ with hp
  set r := ⟪v, w⟫_ℝ with hr
  by_cases R0 : p ^ 2 + r ^ 2 = 0
  · rw [R0]; positivity
  have Rp : 0 < p ^ 2 + r ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm R0)
  set R := √(p ^ 2 + r ^ 2) with hR
  have R1 : 0 < R := sqrt_pos.2 Rp
  have R2 : R ^ 2 = p ^ 2 + r ^ 2 := sq_sqrt Rp.le
  -- signs, so that both products count positively
  obtain ⟨ε, he, hε⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ ε * p = |p| := by
    rcases abs_cases p with ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨1, by norm_num, by rw [h]; ring⟩
    · exact ⟨-1, by norm_num, by rw [h]; ring⟩
  obtain ⟨η, hη2, hη⟩ : ∃ η : ℝ, η ^ 2 = 1 ∧ η * r = |r| := by
    rcases abs_cases r with ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨1, by norm_num, by rw [h]; ring⟩
    · exact ⟨-1, by norm_num, by rw [h]; ring⟩
  set s := |p| / R
  set t := |r| / R
  have s0 : 0 ≤ s := by positivity
  have t0 : 0 ≤ t := by positivity
  have hst : s ^ 2 + t ^ 2 = 1 := by simp only [s, t, div_pow, sq_abs]; rw [← add_div, R2, div_self R0]
  have hRs : R = s * |p| + t * |r| := by
    simp only [s, t]; field_simp; rw [sq_abs, sq_abs]; exact R2
  -- the vector z
  let z : E := (s * ε) • u + (t * η * m) • n
  have zz : ‖z‖ ^ 2 = s ^ 2 + 2 * (s * t) * ((η * m) * (ε * ⟪u, n⟫_ℝ)) + t ^ 2 * (η * m) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [z, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, sq1 hu, sq1 hn, real_inner_comm u n]
    linear_combination s ^ 2 * he
  have zb := norm_part (m := η * m) (l := ε * ⟪u, n⟫_ℝ) s0 t0 hst (abs_nonneg ω') (by rw [mul_pow, hη2, one_mul, sq_abs]; exact hmo)
    (by rw [mul_pow, he, one_mul]; exact hl)
  rw [← zz] at zb
  have za : ⟪z, xa⟫_ℝ = 0 := by
    simp only [z, inner_add_left, real_inner_smul_left, ua, na]; ring
  -- v·z is at most √F ‖z‖
  have vz : ⟪v, z⟫_ℝ ^ 2 ≤ F * ‖z‖ ^ 2 := by
    let A : E := v - ⟪v, xa⟫_ℝ • xa
    have h1 : ⟪v, z⟫_ℝ = ⟪A, z⟫_ℝ := by
      simp only [A, inner_sub_left, real_inner_smul_left, real_inner_comm z xa, za]; ring
    have h2 : ‖A‖ ^ 2 = ‖v‖ ^ 2 - ⟪v, xa⟫_ℝ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [A, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, sq1 hxa, real_inner_comm v xa]
      ring
    rw [h1]
    calc ⟪A, z⟫_ℝ ^ 2 = |⟪A, z⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖A‖ * ‖z‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ = ‖A‖ ^ 2 * ‖z‖ ^ 2 := by ring
      _ ≤ F * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right (by rw [h2]; exact hF) (sq_nonneg _)
  have vr : r = m * ⟪v, n⟫_ℝ + ω' * ⟪v, o⟫_ℝ := by
    rw [hr]; nth_rw 1 [ew]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have e1 : R = ⟪v, z⟫_ℝ + t * η * ω' * ⟪v, o⟫_ℝ := by
    rw [hRs, ← hε, ← hη]
    simp only [z, inner_add_right, real_inner_smul_right, ← hp]
    rw [vr]; ring
  set q := t * |ω'|
  have e2 : t * η * ω' * ⟪v, o⟫_ℝ ≤ q * √K := by
    calc t * η * ω' * ⟪v, o⟫_ℝ ≤ |t * η * ω' * ⟪v, o⟫_ℝ| := le_abs_self _
      _ = q * |⟪v, o⟫_ℝ| := by
        have : |η| = 1 := by rw [← sqrt_sq_eq_abs, hη2, sqrt_one]
        rw [abs_mul, abs_mul, abs_mul, this, abs_of_nonneg t0]; ring
      _ ≤ q * √K := mul_le_mul_of_nonneg_left (abs_le_sqrt hK) (by positivity)
  have key : R ≤ (2 * √(3 * F + K) + √K) / 3 := by
    have hk := sq_sqrt K0
    have h3 := sq_sqrt (show 0 ≤ 3 * F + K by positivity)
    have : ⟪v, z⟫_ℝ + (q - 1 / 3) * √K ≤ 2 * √(3 * F + K) / 3 := by
      refine le_trans (le_abs_self _) (abs_le_of_sq_le_sq ?_ (by positivity))
      -- Cauchy-Schwarz: (X + Y)² ≤ (F + K/3)(4/3) with X² ≤ F(4/3 - 3y²), Y = y√K
      have hX : ⟪v, z⟫_ℝ ^ 2 ≤ F * (4 / 3 - 3 * (q - 1 / 3) ^ 2) := vz.trans (mul_le_mul_of_nonneg_left zb F0)
      set X := ⟪v, z⟫_ℝ
      set y := q - 1 / 3
      have y2 : 0 ≤ 4 / 3 - 3 * y ^ 2 := (sq_nonneg _).trans zb
      have goal := cs_part F0 hk y2 hX
      calc _ ≤ _ := goal
        _ = _ := by rw [div_pow, mul_pow, h3]; ring
    linarith
  rw [← R2]
  exact pow_le_pow_left₀ R1.le key 2

end SevenApart
