import ConicBlockers.Ineq

/-! # Type 18 (064o, sections 3 to 6): one parameter of the other sign -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice

namespace ConicBlockers

variable {e a b s x y z : ℝ}

/-- Section 3: the test at `-s`. -/
theorem Co.low (h : Co e (-s) a b x y z) (s0 : 0 < s) (a0 : 0 < a) (ab : a < b) {m : ℝ} (hm : m * (1 + s ^ 2) = 1 + e ^ 2 + s ^ 2) (bm : b < m * s) (hx : x < -(1 / s) ∨ b < x) : False := by
  obtain ⟨⟨e0, e4⟩, -⟩ := id h
  have b0 : 0 < b := a0.trans ab
  have S0 : 0 < 1 + s ^ 2 := by positivity
  have m1 : 1 < m := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (1 + s ^ 2) < _ * (1 + s ^ 2)) S0.le; rw [hm]; have : 0 < e ^ 2 := by positivity
    linarith
  have m0 : 0 < m := by linarith
  have is : 0 < 1 / s := by positivity
  -- the entries of the two blockers
  have ent : ∀ i, 0 < i → i ≤ b → -s < (1 + i * -s) / (i - -s) ∧ -b < (1 + i * -s) / (i - -s) ∧ (1 + i * -s) / (i - -s) ≤ 1 / s := fun i i0 ib => by
    have d0 : 0 < i - -s := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [lt_div_iff₀ d0]; have : 0 < s * s := by positivity
      linarith
    · rw [lt_div_iff₀ d0]; have := mul_le_mul_of_nonneg_right ib d0.le; have : 0 < i * i := by positivity
      linarith
    · rw [div_le_div_iff₀ d0 s0]; have : 0 < i * s * s := by positivity
      linarith
  obtain ⟨a1, a2, a3⟩ := ent a a0 ab.le
  obtain ⟨b1, b2, b3⟩ := ent b b0 le_rfl
  obtain ⟨n, hn⟩ : ∃ n, n = max 0 (max (-((1 + a * -s) / (a - -s))) (-((1 + b * -s) / (b - -s)))) := ⟨_, rfl⟩
  have n0 : 0 ≤ n := by rw [hn]; exact le_max_left _ _
  have n1 : -((1 + a * -s) / (a - -s)) ≤ n := by rw [hn]; exact (le_max_left _ _).trans (le_max_right _ _)
  have n2 : -((1 + b * -s) / (b - -s)) ≤ n := by rw [hn]; exact (le_max_right _ _).trans (le_max_right _ _)
  have ns : n < s := by rw [hn]; exact max_lt s0 (max_lt (by linarith) (by linarith))
  have nb : n < b := by rw [hn]; exact max_lt b0 (max_lt (by linarith) (by linarith))
  have e1 : -(1 / -s) = 1 / s := by rw [one_div_neg_eq_neg_one_div, neg_neg]
  have hm' : m * (1 + (-s) ^ 2) = 1 + e ^ 2 + (-s) ^ 2 := by rw [neg_sq]; exact hm
  have bs : b * (1 / s) < m := by rw [mul_one_div, div_lt_iff₀ s0]; exact bm
  have ns1 : n * (1 / s) < 1 := by rw [mul_one_div, div_lt_one s0]; exact ns
  rcases hx with hx | hx
  · have x0 : x < 0 := by linarith
    obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = -x := ⟨_, rfl⟩
    have xξ : x = -ξ := by rw [hξ]; ring
    have ξ0 : 0 < ξ := by linarith
    have sξ : 1 / ξ < s := by rw [div_lt_iff₀ ξ0]; rw [xξ] at hx; have := mul_lt_mul_of_pos_left (by linarith : 1 / s < ξ) s0; rw [mul_one_div_cancel s0.ne'] at this; exact this
    have iξ : 0 < 1 / ξ := by positivity
    have f1 : 1 / x = -(1 / ξ) := by rw [xξ, one_div_neg_eq_neg_one_div]
    have f2 : m / x = -(m * (1 / ξ)) := by rw [xξ]; field_simp
    have mξ : 0 < m * (1 / ξ) := by positivity
    refine h.drop hm' (1 / s) (max n (1 / ξ)) 0 (max b (m * (1 / ξ))) is.le le_rfl (b0.le.trans (le_max_left _ _)) (by rw [e1]; linarith [le_max_left n (1 / ξ)]) (by rw [e1]) (by linarith [le_max_left n (1 / ξ)]) a3 (by linarith [le_max_left b (m * (1 / ξ))]) (by linarith) (by linarith [le_max_left n (1 / ξ)]) b3 (by linarith [le_max_left b (m * (1 / ξ))]) (by linarith)
      (by rw [f1]; linarith [le_max_right n (1 / ξ)]) (by rw [f1]; linarith) (by rw [f2]; linarith [le_max_right b (m * (1 / ξ))]) (by rw [f2]; linarith) ?_ (by rw [mul_zero]; exact m0) (by rw [mul_zero]; exact m0) ?_
    · have k : 1 / ξ * (1 / s) < 1 := by have := mul_lt_mul_of_pos_right sξ is; rw [mul_one_div_cancel s0.ne'] at this; exact this
      exact max_lt' ns1 k
    · have k : 1 / ξ * (1 / s) < 1 := by have := mul_lt_mul_of_pos_right sξ is; rw [mul_one_div_cancel s0.ne'] at this; exact this
      refine max_lt' bs ?_; have := mul_lt_mul_of_pos_left k m0; linarith
  · have x0 : 0 < x := b0.trans hx
    have ix : 0 < 1 / x := by positivity
    have f2 : m / x = m * (1 / x) := by field_simp
    have mx : 0 < m * (1 / x) := by positivity
    have bx : b * (1 / x) < 1 := by rw [mul_one_div, div_lt_one x0]; exact hx
    have nx : n * (1 / x) < 1 := by have := mul_lt_mul_of_pos_right nb ix; linarith
    refine h.drop hm' (max (1 / s) (1 / x)) n (m * (1 / x)) b (is.le.trans (le_max_left _ _)) mx.le b0.le (by rw [e1]; linarith) (by rw [e1]; exact le_max_left _ _) (by linarith) (a3.trans (le_max_left _ _)) (by linarith) (by linarith) (by linarith) (b3.trans (le_max_left _ _)) le_rfl (by linarith)
      (by linarith) (le_max_right _ _) (by rw [f2]; linarith) (by rw [f2]) (by rw [mul_comm]; exact max_lt' (by linarith) (by linarith)) (by have := mul_lt_mul_of_pos_left bx m0; linarith) (by have := mul_lt_mul_of_pos_left nx m0; linarith) (by rw [mul_comm]; exact max_lt' (by linarith) (by linarith))

/-- Section 3: the exchanged test. -/
theorem Co.low' (h : Co e (-s) a b x y z) (s0 : 0 < s) (a0 : 0 < a) (ab : a < b) {m : ℝ} (hm : m * (1 + s ^ 2) = 1 + e ^ 2 + s ^ 2) (am : m * s < (1 + e ^ 2) * a) (h1 : -((1 + e ^ 2) / s) < x) (h2 : x < a) : False := by
  obtain ⟨⟨e0, e4⟩, -, ⟨x0, -, -⟩, -⟩ := id h
  have l0 : 0 < 1 + e ^ 2 := by positivity
  obtain ⟨L, L0, hL⟩ : ∃ L : ℝ, 0 < L ∧ L ^ 2 = 1 + e ^ 2 := ⟨√(1 + e ^ 2), Real.sqrt_pos.2 l0, Real.sq_sqrt l0.le⟩
  have b0 : 0 < b := a0.trans ab
  have h' := (h.exch L0 hL).swap12
  rw [div_neg] at h'
  have m0 : 0 < m := by
    refine pos_of_mul_pos_left (?_ : 0 < _ * (1 + s ^ 2)) (by positivity); rw [hm]; positivity
  refine h'.low (div_pos L0 s0) (div_pos L0 b0) (div_lt_div_of_pos_left L0 a0 ab) (m := (1 + e ^ 2) / m) ?_ ?_ ?_
  · rw [div_mul_eq_mul_div, div_eq_iff m0.ne', div_pow, hL]; field_simp; linear_combination (-1 : ℝ) * hm
  · rw [div_mul_div_comm, div_lt_div_iff₀ a0 (by positivity)]; have := mul_lt_mul_of_pos_left am L0; linarith
  · rcases lt_or_gt_of_ne x0 with c | c
    · left
      obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = -x := ⟨_, rfl⟩
      have xξ : x = -ξ := by rw [hξ]; ring
      have ξ0 : 0 < ξ := by linarith
      rw [xξ] at h1 ⊢
      have i1 : ξ < (1 + e ^ 2) / s := by linarith
      rw [lt_div_iff₀ s0] at i1
      rw [div_neg, one_div_div]; refine neg_lt_neg ?_
      rw [div_lt_div_iff₀ L0 ξ0]; rw [← hL] at i1; linarith
    · right; exact div_lt_div_of_pos_left L0 c h2

/-- Section 3: for `b ≥ W`, `a > W / l` the root `x` lies in the range of the exchanged test. -/
theorem core (e0 : 0 < e) (s0 : 0 < s) (a0 : 0 < a) (ab : a < b) (T : Tri e (-s) x a b) {m : ℝ} (hm : m * (1 + s ^ 2) = 1 + e ^ 2 + s ^ 2) (bm : m * s ≤ b) (am : m * s ≤ (1 + e ^ 2) * a) : -((1 + e ^ 2) / s) < x ∧ x < a := by
  obtain ⟨n, hn⟩ : ∃ n, n = m - 1 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = 1 + e ^ 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = s ^ 2 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = a / s := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = b / s := ⟨_, rfl⟩
  have eX : a = X * s := by rw [hX]; field_simp
  have eB : b = B * s := by rw [hB]; field_simp
  have b0 : 0 < b := a0.trans ab
  have r0 : 0 < r := by rw [hr]; positivity
  have X0 : 0 < X := by rw [hX]; positivity
  have B0 : 0 < B := by rw [hB]; positivity
  rw [← hl, ← hr] at hm; rw [← hl] at am ⊢
  have ne : n * (1 + r) = e ^ 2 := by rw [hn]; linarith
  have n0 : 0 < n := by refine pos_of_mul_pos_left (?_ : 0 < n * (1 + r)) (by linarith); rw [ne]; positivity
  have m0 : 0 < m := by linarith
  have l0 : 0 < l := by rw [hl]; positivity
  have hm1 : m = n + 1 := by rw [hn]; ring
  have hl1 : l = m + n * r := by rw [hn]; linarith
  have hX1 : m ≤ l * X := by refine le_of_mul_le_mul_right (?_ : _ * s ≤ _ * s) s0; rw [eX] at am; linarith
  have hB1 : m ≤ B := by refine le_of_mul_le_mul_right (?_ : _ * s ≤ _ * s) s0; rw [eB] at bm; linarith
  have k1 := gap_const r0 n0 hm1 hl1 hX1 hB1
  have k2 := gap_linear r0 n0 hm1 hl1 hX1 hB1 k1
  obtain ⟨C, hC⟩ : ∃ C, C = n * (1 + r) * (1 + r * (X * B)) + (1 + r * X ^ 2) * (1 + r * B ^ 2) := ⟨_, rfl⟩
  rw [← hC] at k1 k2
  obtain ⟨Y, hY⟩ : ∃ Y, Y = n * r * (1 + X) * (1 + B) := ⟨_, rfl⟩
  rw [← hY] at k1 k2
  have Y0 : 0 < Y := by rw [hY]; positivity
  have CY : Y ≤ C := by
    have : 0 < Y * (r * (X + B)) := by positivity
    refine le_of_mul_le_mul_left (?_ : 2 * l * _ ≤ 2 * l * _) (by positivity); linarith
  -- 064o (3) at `-s`
  have D : Y * ((a - x) * (b - x)) = C * (m + x ^ 2) := by
    unfold Tri at T
    refine mul_right_cancel₀ (by positivity : (1 + r) ≠ 0) ?_
    have e1 : e ^ 2 * ((a + s) * (b + s)) = Y * (1 + r) := by rw [← ne, hY, eX, eB, hr]; ring
    have e2 : e ^ 2 * (1 + a * b) + (1 + a ^ 2) * (1 + b ^ 2) = C := by rw [← ne, hC, eX, eB, hr]; ring
    have e3 : 1 + e ^ 2 + (-s) ^ 2 + (1 + (-s) ^ 2) * x ^ 2 = (m + x ^ 2) * (1 + r) := by rw [neg_sq, ← hr, ← hl]; linear_combination (-1 : ℝ) * hm
    rw [e2, e3] at T; linear_combination T - (a - x) * (b - x) * e1
  have pos : 0 < (a - x) * (b - x) := by
    refine pos_of_mul_pos_right (?_ : 0 < Y * _) Y0.le; rw [D]; have : 0 < C := by linarith
    positivity
  have xa : x < a := by
    by_contra c; push Not at c
    have ax : a < x := lt_of_le_of_ne c (fun h => by rw [h, sub_self, zero_mul] at pos; exact lt_irrefl _ pos)
    have bx : b < x := by
      by_contra c'; push Not at c'
      have : 0 ≤ (x - a) * (b - x) := mul_nonneg (by linarith) (by linarith)
      linarith
    have i1 : (a - x) * (b - x) ≤ x ^ 2 := by
      have i2 : 0 < a * (x - b) := mul_pos a0 (by linarith)
      have : 0 < b * x := mul_pos b0 (by linarith)
      linarith
    have i2 := mul_le_mul_of_nonneg_left i1 Y0.le
    have i3 := mul_le_mul_of_nonneg_right CY (by positivity : 0 ≤ m + x ^ 2)
    have := mul_pos Y0 m0; linarith
  refine ⟨?_, xa⟩
  by_contra c; push Not at c
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = -x - l / s := ⟨_, rfl⟩
  have τ0 : 0 ≤ τ := by rw [hτ]; linarith
  have xs : x * s = -(l + τ * s) := by rw [hτ]; field_simp; ring
  have E : r * (C * (m + x ^ 2) - Y * ((a - x) * (b - x))) = (C * (m * r + l ^ 2) - Y * ((r * X + l) * (r * B + l))) + τ * s * (2 * l * (C - Y) - Y * (r * (X + B))) + (τ * s) ^ 2 * (C - Y) := by
    have e1 : r * (C * (m + x ^ 2) - Y * ((a - x) * (b - x))) = C * (m * r + (x * s) ^ 2) - Y * ((a * s - x * s) * (b * s - x * s)) := by rw [hr]; ring
    rw [e1, xs, eX, eB, hr]; ring
  rw [D, sub_self, mul_zero] at E
  have j1 : 0 ≤ τ * s * (2 * l * (C - Y) - Y * (r * (X + B))) := mul_nonneg (by positivity) (by linarith)
  have j2 : 0 ≤ (τ * s) ^ 2 * (C - Y) := mul_nonneg (by positivity) (by linarith)
  linarith

/-- Section 3: the range that remains. -/
theorem Co.reduce (rest : ∀ {e a b s x y z m : ℝ}, Co e (-s) a b x y z → 0 < s → 0 < a → a < b → m * (1 + s ^ 2) = 1 + e ^ 2 + s ^ 2 → (1 + e ^ 2) * a ≤ m * s → m * s ≤ b → (s ^ 2) ^ 2 ≤ 1 + e ^ 2 → False)
    (h : Co e (-s) a b x y z) (s0 : 0 < s) (a0 : 0 < a) (ab : a < b) : False := by
  obtain ⟨⟨e0, e4⟩, -, ⟨x0, -, -⟩, -, -, ⟨T, -, -⟩, -⟩ := id h
  have l0 : 0 < 1 + e ^ 2 := by positivity
  have S0 : 0 < 1 + s ^ 2 := by positivity
  have b0 : 0 < b := a0.trans ab
  obtain ⟨L, L0, hL⟩ : ∃ L : ℝ, 0 < L ∧ L ^ 2 = 1 + e ^ 2 := ⟨√(1 + e ^ 2), Real.sqrt_pos.2 l0, Real.sq_sqrt l0.le⟩
  obtain ⟨m, hm⟩ : ∃ m, m * (1 + s ^ 2) = 1 + e ^ 2 + s ^ 2 := ⟨(1 + e ^ 2 + s ^ 2) / (1 + s ^ 2), by field_simp⟩
  have m0 : 0 < m := by
    refine pos_of_mul_pos_left (?_ : 0 < _ * (1 + s ^ 2)) S0.le; rw [hm]; positivity
  have h' := (h.exch L0 hL).swap12
  rw [div_neg] at h'
  have hm' : (1 + e ^ 2) / m * (1 + (L / s) ^ 2) = 1 + e ^ 2 + (L / s) ^ 2 := by
    rw [div_mul_eq_mul_div, div_eq_iff m0.ne', div_pow, hL]; field_simp; linear_combination (-1 : ℝ) * hm
  have W1 : ∀ {u}, 0 < u → ((1 + e ^ 2) / m * (L / s) ≤ L / u ↔ (1 + e ^ 2) * u ≤ m * s) := fun {u} u0 => by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) u0]
    constructor <;> intro k
    · refine le_of_mul_le_mul_left (?_ : L * _ ≤ L * _) L0; linarith
    · have := mul_le_mul_of_nonneg_left k L0.le; linarith
  have W2 : ∀ {u}, 0 < u → ((1 + e ^ 2) * (L / u) ≤ (1 + e ^ 2) / m * (L / s) ↔ m * s ≤ u) := fun {u} u0 => by
    rw [div_mul_div_comm, mul_div_assoc', div_le_div_iff₀ u0 (by positivity)]
    constructor <;> intro k
    · refine le_of_mul_le_mul_left (?_ : (1 + e ^ 2) * L * _ ≤ (1 + e ^ 2) * L * _) (by positivity); linarith
    · have := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ (1 + e ^ 2) * L); linarith
  have W2' : ∀ {u}, 0 < u → u ≤ m * s → (1 + e ^ 2) / m * (L / s) ≤ (1 + e ^ 2) * (L / u) := fun {u} u0 k => by
    rw [div_mul_div_comm, mul_div_assoc', div_le_div_iff₀ (by positivity) u0]
    have := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ (1 + e ^ 2) * L); linarith
  rcases le_or_gt ((1 + e ^ 2) * a) (m * s) with ca | ca
  · rcases le_or_gt (m * s) b with cb | cb
    · rcases le_total ((s ^ 2) ^ 2) (1 + e ^ 2) with c | c
      · exact rest h s0 a0 ab hm ca cb c
      · refine rest h' (div_pos L0 s0) (div_pos L0 b0) (div_lt_div_of_pos_left L0 a0 ab) hm' ((W2 b0).2 cb) ((W1 a0).2 ca) ?_
        rw [div_pow, hL, div_pow, div_le_iff₀ (by positivity)]; have := mul_le_mul_of_nonneg_left c l0.le; linarith
    · -- `b < W`, `a ≤ W / l`: the exchanged situation is that of `core`
      obtain ⟨-, -, -, -, -, ⟨T', -, -⟩, -⟩ := id h'
      obtain ⟨j1, j2⟩ := core e0 (div_pos L0 s0) (div_pos L0 b0) (div_lt_div_of_pos_left L0 a0 ab) T' hm' ((W1 a0).2 ca) (W2' b0 cb.le)
      refine h'.low' (div_pos L0 s0) (div_pos L0 b0) (div_lt_div_of_pos_left L0 a0 ab) hm' ?_ j1 j2
      rw [div_mul_div_comm, mul_div_assoc', div_lt_div_iff₀ (by positivity) b0]
      have := mul_lt_mul_of_pos_left cb (by positivity : 0 < (1 + e ^ 2) * L); linarith
  · rcases le_or_gt (m * s) b with cb | cb
    · obtain ⟨j1, j2⟩ := core e0 s0 a0 ab T hm cb ca.le
      exact h.low' s0 a0 ab hm ca j1 j2
    · -- both tests are available
      have pos : 0 < (a - x) * (b - x) := by
        unfold Tri at T
        have i1 : 0 < (e ^ 2 * (1 + a * b) + (1 + a ^ 2) * (1 + b ^ 2)) * (1 + e ^ 2 + (-s) ^ 2 + (1 + (-s) ^ 2) * x ^ 2) := by positivity
        rw [← T] at i1
        have i2 : 0 < e ^ 2 * ((a + s) * (b + s)) * ((a - x) * (b - x)) := by linarith
        exact pos_of_mul_pos_right i2 (by positivity)
      by_cases c1 : x < -(1 / s)
      · exact h.low s0 a0 ab hm cb (Or.inl c1)
      by_cases c2 : b < x
      · exact h.low s0 a0 ab hm cb (Or.inr c2)
      push Not at c1 c2
      refine h.low' s0 a0 ab hm ca ?_ ?_
      · refine lt_of_lt_of_le (neg_lt_neg (div_lt_div_of_pos_right ?_ s0)) c1
        have : 0 < e ^ 2 := by positivity
        linarith
      · by_contra c; push Not at c
        have : 0 ≤ (x - a) * (b - x) := mul_nonneg (by linarith) (by linarith)
        linarith

end ConicBlockers
