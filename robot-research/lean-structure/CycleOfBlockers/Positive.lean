import CycleOfBlockers.Low

/-! # Type 12 with `T > 0` (064zv, 064zx) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice

namespace CycleOfBlockers

variable {b u a T n l : ℝ}

/-- 064zx, section 3: what simultaneous failure costs. -/
theorem cost {P K x z : ℝ} (P0 : 0 < P) (K0 : 0 < K) (PK : P + K = 1) (x0 : 0 < x) (z0 : 0 < z) (h4 : 3 / 4 + P * x + P * z ^ 2 ≤ K * x * (z - 1)) (h5 : 1 < z → K * (z - 1) * (3 / 4 + P * x) ≤ 5 / 4 * P + P * x) : 1 < z ∧ z < x ∧ 1 < K * x := by
  have m0 : 0 < P * x := by positivity
  have Kx0 : 0 < K * x := by positivity
  have z1 : 1 < z := by
    have : 0 < K * x * (z - 1) := by have : 0 < P * z ^ 2 := (by positivity); linarith
    linarith [pos_of_mul_pos_right this Kx0.le]
  have h5 := h5 z1
  have eK : K = 1 - P := by linarith
  have hz : z * P < K * x := by
    refine lt_of_mul_lt_mul_right (?_ : _ * z < _ * z) z0.le; linarith
  have Kx1 : 1 < K * x := by
    -- `K² x² > 4 P (3/4 + x)`
    by_contra c; push Not at c
    have i1 := mul_le_mul_of_nonneg_right c (by linarith : 0 ≤ z - 1)
    have i2 : K * x = x - P * x := by rw [eK]; ring
    -- `3/4 + P x + P z² ≤ z - 1`, `x ≤ 1 + P x`
    have i3 : 0 ≤ P * (z - 1) ^ 2 := by positivity
    have i4 : 3 / 4 + P * x + P * z ^ 2 ≤ z - 1 := by linarith
    have i5 := mul_le_mul_of_nonneg_left i4 K0.le
    have i6 : K * (P * x) + P * (K * z ^ 2) + 3 / 4 * K ≤ K * (z - 1) := by linarith
    have i7 : 0 < K * (z - 1) := mul_pos K0 (by linarith)
    have i8 : K * (z - 1) * (3 / 4) ≤ 5 / 4 * P + P * x := by have := mul_pos i7 m0; linarith
    -- use `z P < K x ≤ 1`
    have i9 : z * P < 1 := by linarith
    nlinarith
  refine ⟨z1, ?_, Kx1⟩
  rcases le_or_gt x (5 / 2) with c | c
  · exfalso
    have i1 : 3 / 4 < x * (z - 1) := by
      have : K * x * (z - 1) = x * (z - 1) - P * x * (z - 1) := by rw [eK]; ring
      have : 0 < P * x * (z - 1) := mul_pos m0 (by linarith)
      have : 0 < P * z ^ 2 := by positivity
      linarith
    have i2 : 13 / 10 < z := by
      have := mul_le_mul_of_nonneg_right c (by linarith : 0 ≤ z - 1); linarith
    have i3 : 3 / 5 * x < z ^ 2 := by have := mul_lt_mul_of_pos_left i2 z0; linarith
    have i4 : 3 / 4 + 8 / 5 * (P * x) < K * x * (z - 1) := by have := mul_lt_mul_of_pos_left i3 P0; linarith
    have i5 := mul_lt_mul_of_pos_right i4 (by linarith : 0 < 3 / 4 + P * x)
    have i6 := mul_le_mul_of_nonneg_right h5 x0.le
    have i7 : P * x * x ≤ 5 / 2 * (P * x) := by have := mul_le_mul_of_nonneg_left c m0.le; linarith
    have i8 := sq_nonneg (P * x - 9 / 16)
    linarith
  rcases le_or_gt K (1 / 2) with k | k
  · have : 1 / 2 * z ≤ P * z := mul_le_mul_of_nonneg_right (by linarith) z0.le
    have : K * x ≤ 1 / 2 * x := mul_le_mul_of_nonneg_right k x0.le
    linarith
  have i0 : 0 < 3 / 4 + P * x := by linarith
  have i1 : K * (z - 1) < 1 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (3 / 4 + P * x) < _ * (3 / 4 + P * x)) i0.le; linarith
  rcases le_or_gt x 3 with c' | c'
  · have i2 : 2 / 3 < K := by
      by_contra k'; push Not at k'
      have j1 : 0 ≤ (K * x - 2 * P * z) ^ 2 := sq_nonneg _
      -- `4 P (3/4 + x) ≤ K² x²`
      have j0 : K * x = x - P * x := by rw [eK]; ring
      have j2 : 3 / 4 + x + P * z ^ 2 ≤ K * x * z := by linarith
      have j3 := mul_le_mul_of_nonneg_left j2 P0.le
      have j4 : 4 * P * (3 / 4 + x) ≤ K ^ 2 * x ^ 2 := by linarith
      have j5 : K ^ 2 * x ^ 2 ≤ (2 / 3) ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ K0.le k' 2) (by positivity)
      have j6 : 4 / 3 * (3 / 4 + x) ≤ 4 * P * (3 / 4 + x) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have j7 : x * x ≤ 3 * x := mul_le_mul_of_nonneg_right c' x0.le
      linarith
    have : 2 / 3 * (z - 1) ≤ K * (z - 1) := mul_le_mul_of_nonneg_right i2.le (by linarith)
    linarith
  · have : 1 / 2 * (z - 1) ≤ K * (z - 1) := mul_le_mul_of_nonneg_right k.le (by linarith)
    linarith

/-- The axis of `C` for `T > 0`. -/
theorem axisC {u T a : ℝ} (ht : T * (1 + a ^ 2) = a - u) (u0 : 0 < u) (T0 : 0 < T) : u < a ∧ u + T < a ∧ ∃ H, H * (1 + a ^ 2) = 1 + u * a ∧ 0 < H ∧ H < 1 ∧ u + T = a * H := by
  have A0 : 0 < 1 + a ^ 2 := by positivity
  have ua : u < a := by have := mul_pos T0 A0; linarith
  have a0 : 0 < a := by linarith
  have hH : (1 + u * a) / (1 + a ^ 2) * (1 + a ^ 2) = 1 + u * a := by field_simp
  have H1 : (1 + u * a) / (1 + a ^ 2) < 1 := by rw [div_lt_one A0]; have := mul_lt_mul_of_pos_right ua a0; linarith
  have e : u + T = a * ((1 + u * a) / (1 + a ^ 2)) := by rw [mul_div_assoc', eq_div_iff A0.ne']; linarith
  exact ⟨ua, by rw [e]; have := mul_lt_mul_of_pos_left H1 a0; linarith, _, hH, by positivity, H1, e⟩

/-- **`A, D`** with nonnegative entries except `-n`, `1 < l u`, `0 < q`. -/
theorem Cy.adPos (h : Cy b u a T n l) {q V : ℝ} (hq : q = 1 - b ^ 2 * (n * T)) (hV : V = 1 + b ^ 2 * n ^ 2) (u0 : 0 < u) (a0 : 0 < a) (q0 : 0 < q) (l0 : 0 < l) (lu : 1 < l * u) {ν : ℝ} (ν0 : 0 ≤ ν) (nν : n ≤ ν) (νn : -n ≤ 0 ∨ ν = 0)
    (c1 : ν * (1 / u) < V) (c2 : ν * (q / u) < V) (c3 : ν * (1 / a) < V) (c4 : ν * (l + u) < V * (l * u - 1)) (c5 : ν * (q * l + u) < V * (l * u - 1)) : False := by
  have d0 : 0 < l * u - 1 := by linarith
  have V0 : 0 < V := by rw [hV]; positivity
  have r0 : 0 < (l + u) / (l * u - 1) := by positivity
  have r1 : 0 < (q * l + u) / (l * u - 1) := by positivity
  have iu : 0 < 1 / u := by positivity
  have ia : 0 < 1 / a := by positivity
  have qu : 0 < q / u := by positivity
  have k4 : ν * ((l + u) / (l * u - 1)) < V := by rw [mul_div_assoc', div_lt_iff₀ d0]; exact c4
  have k5 : ν * ((q * l + u) / (l * u - 1)) < V := by rw [mul_div_assoc', div_lt_iff₀ d0]; exact c5
  obtain ⟨M, hM⟩ : ∃ M, M = max (1 / u) (max (1 / a) ((l + u) / (l * u - 1))) := ⟨_, rfl⟩
  obtain ⟨M', hM'⟩ : ∃ M', M' = max (-n) (max (q / u) (max (1 / a) ((q * l + u) / (l * u - 1)))) := ⟨_, rfl⟩
  have m1 : 1 / u ≤ M := by rw [hM]; exact le_max_left _ _
  have m2 : 1 / a ≤ M := by rw [hM]; exact (le_max_left _ _).trans (le_max_right _ _)
  have m3 : (l + u) / (l * u - 1) ≤ M := by rw [hM]; exact (le_max_right _ _).trans (le_max_right _ _)
  have m4 : -n ≤ M' := by rw [hM']; exact le_max_left _ _
  have m5 : q / u ≤ M' := by rw [hM']; exact (le_max_left _ _).trans (le_max_right _ _)
  have m6 : 1 / a ≤ M' := by rw [hM']; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have m7 : (q * l + u) / (l * u - 1) ≤ M' := by rw [hM']; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have nn : ν * -n < V := by
    rcases νn with h | h
    · have := mul_nonneg ν0 (by linarith : 0 ≤ n); linarith
    · rw [h, zero_mul]; exact V0
  exact h.ad hq hV d0.ne' M 0 M' ν (iu.le.trans m1) (qu.le.trans m5) le_rfl (by linarith) m4 (by linarith) m1 (by linarith) m5 (by linarith) m3 (by linarith) m7 (by linarith) m2 (by linarith) m6
    (by rw [zero_mul]; exact one_pos) (by rw [mul_comm, hM']; exact max_lt' (by linarith) (max_lt' (by linarith) (max_lt' (by linarith) (by linarith)))) (by rw [zero_mul]; exact V0) (by rw [mul_comm, hM]; exact max_lt' (by linarith) (max_lt' (by linarith) (by linarith)))

/-- **The interval test** for `n < 0 < T`, `l < 0` (064zv §2). -/
theorem Cy.inner' (h : Cy b u a T n l) {m q V : ℝ} (hm : m = -n) (hq : q = 1 + b ^ 2 * (m * T)) (hV : V = 1 + b ^ 2 * m ^ 2) (u0 : 0 < u) (m0 : 0 < m) (mT : m < T) (v0 : 0 < b ^ 2 * T - u) (l0 : l < 0) (r0 : 0 ≤ l + u) (r1 : 0 ≤ q * l + u) (T4 : 4 * (T * (u + T)) ≤ 1) : False := by
  obtain ⟨hb, a0, ht, hn, -, Y', y, F, t₀, q', ax, k, y0, y1, y2, y3, y4, ⟨κ, κ0, fA⟩, -⟩ := h
  have T0 : 0 < T := m0.trans mT
  obtain ⟨ua, ga, -⟩ := axisC ht u0 T0
  have a1 : 0 < a := by linarith
  have V1 : 1 ≤ V := by rw [hV]; have : 0 ≤ b ^ 2 * m ^ 2 := by positivity
                        linarith
  have q1 : 1 ≤ q := by rw [hq]; have : 0 ≤ b ^ 2 * (m * T) := by positivity
                        linarith
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 1 + T * (b ^ 2 * T - 1 * u) := ⟨_, rfl⟩
  have Y1 : 1 ≤ Y := by rw [hY]; have := mul_pos T0 v0; linarith
  have Y0 : 0 < Y := by linarith
  have lu0 : 1 < 1 - l * u := by have := mul_pos (neg_pos.2 l0) u0; linarith
  have d0 : 0 < 1 - l * u := by linarith
  have g0 : 0 < u + T := by linarith
  have R0 : 0 ≤ (l + u) / (1 - l * u) := div_nonneg r0 d0.le
  have R1 : 0 ≤ (q * l + u) / (1 - l * u) := div_nonneg r1 d0.le
  have R2 : (l + u) / (1 - l * u) ≤ u + T := by rw [div_le_iff₀ d0]; have := mul_le_mul_of_nonneg_left lu0.le g0.le; linarith
  have R3 : (q * l + u) / (1 - l * u) ≤ (l + u) / (1 - l * u) := div_le_div_of_nonneg_right (by have := mul_le_mul_of_nonneg_right q1 (neg_nonneg.2 l0.le); linarith) d0.le
  have G0 : 0 < (u + 1 * T) / Y := by rw [one_mul]; positivity
  have G1 : (u + 1 * T) / Y ≤ u + T := by rw [one_mul, div_le_iff₀ Y0]; have := mul_le_mul_of_nonneg_left Y1 g0.le; linarith
  have X0 : 0 < ((T - m) * ((u + 1 * T) / Y) + m * u) / T := div_pos (add_pos (mul_pos (by linarith) G0) (mul_pos m0 u0)) T0
  have X1 : ((T - m) * ((u + 1 * T) / Y) + m * u) / T ≤ u + T := by
    rw [div_le_iff₀ T0]; have := mul_le_mul_of_nonneg_left G1 (by linarith : 0 ≤ T - m); have := mul_pos m0 T0; linarith
  have ia : 0 < 1 / a := by positivity
  have ga1 : (u + T) * (1 / a) < 1 := by rw [mul_one_div, div_lt_one a1]; exact ga
  have gm : (u + T) * m < 1 := by have := mul_lt_mul_of_pos_left mT g0; linarith
  let y' : Y' → E := fun v => !₂[y v 0, y v 1, -y v 2]
  have es : Same y y' (fun _ => 1) := ⟨fun _ => one_ne_zero, fun v w => by rw [inner_eq, inner_eq]; simp [y']⟩
  refine dac (k.same es) (b := b) (u := u) (a := a) (t := T) (m := m) (l := l) (ε := 1) (q := q) (V := V) (Y := Y) hb a0 (Or.inl rfl) ?_ ?_ ?_ ?_ ?_ ⟨κ, κ0, ?_⟩ hq hV hY u0 m0 mT Y0 d0
    (A := u + T) (B := u + T) (C := m) (D := 1 / a) g0.le m0.le ia.le (by linarith) (by linarith) (by linarith) (by linarith) R2 (by linarith) G1 (by linarith) X1 (by linarith) (by linarith) (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (by linarith) ga1
  · simp [y', y0]
  · simp [y', y1]
  · simp [y', y2]
  · simp [y', y3, hm]
  · simp only [y', y4]; exact v3 (by simp) (by simp) (by simp)
  · simp only [y', fA, smv]; exact v3 (by simp) (by simp) (by simp)

set_option maxHeartbeats 1000000 in
/-- **`n < 0 < T`** (064zv). -/
theorem Cy.back (h : Cy b u a T n l) (u0 : 0 < u) (T0 : 0 < T) (n0 : n < 0) (Δn : 1 + u * (u - b ^ 2 * T) ≠ 0) : False := by
  obtain ⟨hb, -, ht, hn, ⟨-, -, -, l0⟩, -⟩ := id h
  have four := BothInteriors.four ht
  obtain ⟨ua, ga, H, hH, H0, H1, -⟩ := axisC ht u0 T0
  obtain ⟨R, hR⟩ : ∃ R, R = b ^ 2 := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; positivity
  have R1 : 0 < 1 + R := by linarith
  have a0 : 0 < a := by linarith
  obtain ⟨m, hm⟩ : ∃ m, m = -n := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; linarith
  have nm : n = -m := by rw [hm]; ring
  obtain ⟨v, hv⟩ : ∃ v, v = R * T - u := ⟨_, rfl⟩
  have hm' : (1 + R) * m = v := by rw [hm, hv, hR]; linarith
  have v0 : 0 < v := by rw [← hm']; positivity
  obtain ⟨g, hg⟩ : ∃ g, g = u + T := ⟨_, rfl⟩
  have g0 : 0 < g := by linarith
  have mg : (1 + R) * (T - m) = g := by rw [hg]; linarith
  have mT : m < T := by have := pos_of_mul_pos_right (by rw [mg]; exact g0) R1.le; linarith
  obtain ⟨q, hq⟩ : ∃ q, q = 1 + R * (m * T) := ⟨_, rfl⟩
  have q1 : 1 < q := by rw [hq]; have : 0 < R * (m * T) := by positivity
                        linarith
  obtain ⟨V, hV⟩ : ∃ V, V = 1 + R * m ^ 2 := ⟨_, rfl⟩
  have V1 : 1 < V := by rw [hV]; have : 0 < R * m ^ 2 := by positivity
                        linarith
  have q' : q = 1 - b ^ 2 * (n * T) := by rw [hq, hR, nm]; ring
  have V' : V = 1 + b ^ 2 * n ^ 2 := by rw [hV, hR, nm]; ring
  rcases lt_or_gt_of_ne l0 with l1 | l1
  · obtain ⟨p, hp⟩ : ∃ p, p = -l := ⟨_, rfl⟩
    have lp : l = -p := by rw [hp]; ring
    subst lp
    have p0 : 0 < p := by linarith
    have D0 : 0 < 1 + p * u := by positivity
    have e1 : (-p + u) / (-p * u - 1) = (p - u) / (1 + p * u) := by rw [← neg_div_neg_eq]; congr 1 <;> ring
    have e2 : (q * -p + u) / (-p * u - 1) = (q * p - u) / (1 + p * u) := by rw [← neg_div_neg_eq]; congr 1 <;> ring
    have s1 : (p - u) / (1 + p * u) ≤ 1 / u := by rw [div_le_div_iff₀ D0 u0]; have := sq_nonneg u; linarith
    have s2 : (q * p - u) / (1 + p * u) ≤ q / u := by rw [div_le_div_iff₀ D0 u0]; have := sq_nonneg u; linarith
    have s3 : (p - u) / (1 + p * u) ≤ (q * p - u) / (1 + p * u) := div_le_div_of_nonneg_right (by have := mul_lt_mul_of_pos_right q1 p0; linarith) D0.le
    have ia : 1 / a ≤ 1 / u := one_div_le_one_div_of_le u0 ua.le
    have ia0 : 0 < 1 / a := by positivity
    have iu0 : 0 < 1 / u := by positivity
    have qu : 1 / u ≤ q / u := div_le_div_of_nonneg_right q1.le u0.le
    have mq : m ≤ q / u := by
      rw [le_div_iff₀ u0, hq]; have : m * u < m * (R * T) := mul_lt_mul_of_pos_left (by linarith) m0; linarith
    by_cases c : q * (u - p) < V * u * (1 + p * u)
    · obtain ⟨ν, hν⟩ : ∃ ν, ν = max 0 (-((p - u) / (1 + p * u))) := ⟨_, rfl⟩
      have ν0 : 0 ≤ ν := by rw [hν]; exact le_max_left _ _
      have ν1 : -((p - u) / (1 + p * u)) ≤ ν := by rw [hν]; exact le_max_right _ _
      have er : -((p - u) / (1 + p * u)) = (u - p) / (1 + p * u) := by rw [← neg_div]; congr 1; ring
      have k1 : ν * (1 / u) < 1 := by
        rw [hν, er]; refine max_lt' (by linarith) ?_; rw [div_mul_div_comm, div_lt_one (by positivity)]; have : 0 < p * u * u := by positivity
        linarith
      have k2 : ν * (q / u) < V := by
        rw [hν, er]; refine max_lt' (by linarith) ?_; rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]; linarith
      exact h.ad q' V' (by have : 0 < p * u := by positivity
                           intro e; linarith) (1 / u) ν (q / u) ν iu0.le (by linarith) ν0 (by linarith) (by linarith) (by linarith) le_rfl (by linarith) le_rfl (by rw [e1]; linarith) (by rw [e1]; exact s1) (by rw [e2]; linarith) (by rw [e2]; exact s2) (by linarith) ia (by linarith) (by linarith)
        k1 k2 k2 (by linarith)
    · push Not at c
      have i1 : 0 < V * u * (p * u) := by positivity
      have i2 : V * u < q * (u - p) := by
        have : 0 < V * u * (p * u) := by have : 0 < V := by linarith
                                         positivity
        linarith
      have up : p < u := by
        have : 0 < q * (u - p) := by have : 0 < V * u := by have : 0 < V := by linarith
                                                            positivity
                                     linarith
        linarith [pos_of_mul_pos_right this (by linarith : 0 ≤ q)]
      have i3 : q - V ≤ 1 := by
        have e4 : q - V = m * (R * (T - m)) := by rw [hq, hV]; ring
        have e5 : R * (T - m) ≤ g := by rw [← mg]; linarith
        have := mul_le_mul_of_nonneg_left e5 m0.le
        have := mul_lt_mul_of_pos_right mT g0
        rw [← hg] at four; rw [e4]; linarith
      have i4 := mul_le_mul_of_nonneg_right i3 u0.le
      exact h.inner' (q := q) (V := V) hm (by rw [hq, hR]) (by rw [hV, hR]) u0 m0 mT (by rw [← hR, ← hv]; exact v0) (by linarith) (by linarith) (by linarith) four
  rcases lt_or_ge 1 (l * u) with c | c
  · exact h.adPos q' V' u0 a0 (by linarith) l1 c (ν := 0) le_rfl n0.le (Or.inr rfl) (by rw [zero_mul]; linarith) (by rw [zero_mul]; linarith) (by rw [zero_mul]; linarith) (by rw [zero_mul]; exact mul_pos (by linarith) (by linarith)) (by rw [zero_mul]; exact mul_pos (by linarith) (by linarith))
  obtain ⟨L, hL⟩ : ∃ L, L = 1 + u ^ 2 := ⟨_, rfl⟩
  have L0 : 0 < L := by rw [hL]; positivity
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = L + R * T ^ 2 := ⟨_, rfl⟩
  have Z0 : 0 < Z := by rw [hZ]; positivity
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = 1 - u * v := ⟨_, rfl⟩
  have Δ' : Δ = 1 + u * (u - b ^ 2 * T) := by rw [hΔ, hv, hR]; ring
  rw [← Δ'] at Δn
  rcases lt_or_gt_of_ne Δn with c' | c'
  · -- `A, B, C`
    have x1 : 1 < u * v := by linarith
    have wv : u - b ^ 2 * T = -v := by rw [hv, hR]; ring
    have gl : l * g = l * u + l * T := by rw [hg]; ring
    have lT : 0 < l * T := by positivity
    obtain ⟨U, hU⟩ : ∃ U, U = L + R * (m * T) := ⟨_, rfl⟩
    have U0 : 0 < U := by rw [hU]; positivity
    obtain ⟨J, hJ⟩ : ∃ J, J = 1 + m * v := ⟨_, rfl⟩
    have J1 : 1 < J := by rw [hJ]; have : 0 < m * v := by positivity
                          linarith
    have ZJ : (1 + R) * (Z - J) = R * g ^ 2 := by
      have eu : u = R * T - (1 + R) * m := by rw [hm', hv]; ring
      rw [hZ, hJ, hL, hg, ← hm', eu]; ring
    have JZ : J < Z := by
      have : 0 < (1 + R) * (Z - J) := by rw [ZJ]; positivity
      linarith [pos_of_mul_pos_right this R1.le]
    have k0 : 0 < u * v * Z + J * (l * g - 1) := by
      have := mul_lt_mul_of_pos_right x1 Z0; have : 0 < J * (l * g) := by positivity
      linarith
    have lu0 : 0 ≤ 1 - l * u := by linarith
    have vl : 0 < v * l := by positivity
    have eu : u = R * T - (1 + R) * m := by rw [hm', hv]; ring
    have e2 : (1 - -v * l) * (-1 * (U + u * (T + n))) + (l + u) * (v * Z - -1 * g) = u * v * Z + J * (l * g - 1) := by
      rw [nm, hU, hZ, hJ, hL, hg, ← hm', eu]; ring
    have e5 : (1 - l * u) * (-1 * (U + u * (T + n))) + (l + u) * (v * Z - -1 * g) = u * v * Z + (1 + R) * (T * U * l) + J * (l * u - 1) := by
      rw [nm, hU, hZ, hJ, hL, hg, ← hm', eu]; ring
    have uT : 0 < u * (T + n) := mul_pos u0 (by linarith)
    have c1 : 0 < v * (l + u) - -1 * (l * u - 1) := by
      have : 0 < l * u := by positivity
      linarith
    refine h.abc (σ := -1) (W := v) (N := m) (Z := Z) (U := U) (Or.inr rfl) (by rw [wv]; ring) (by rw [hm]; ring) (by rw [hZ, hL, hR]) (by rw [hU, hL, hR, nm]; ring) u0 v0 m0 (by linarith) (by linarith) c1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have : 0 < (1 + b ^ 2) * (u ^ 2 + (u - n) * l) := mul_pos (by positivity) (by have : 0 < (u - n) * l := mul_pos (by linarith) l1
                                                                                    positivity)
      linarith
    · have : 0 < m * (u ^ 2 + R * T ^ 2) := by positivity
      rw [hZ, hL]; linarith
    · have : 0 < m * Z * u := by positivity
      have : 0 < T * U * l := by positivity
      linarith
    · rw [wv, ← hg, e2]; exact k0
    · rw [wv]; have := mul_nonneg lu0 (by linarith : 0 ≤ 1 - -v * l); have : 0 < (1 + b ^ 2) * (l + u) ^ 2 := by positivity
      linarith
    · rw [wv, ← hg]; have := mul_pos U0 (by linarith : 0 < 1 - -v * l); rw [← e2] at k0; linarith
    · rw [← hg, e5]
      have : 0 < (1 + R) * (T * U * l) := by positivity
      have := mul_lt_mul_of_pos_right x1 Z0; have : 0 < J * (l * u) := by positivity
      linarith
    · rw [wv, ← hR, ← hL]
      -- concave in `l`
      have e6 : Z * ((1 - l * u) * (1 - -v * l) + (1 + R) * (l + u) ^ 2) - l * L * ((1 + R) * (l + u) - -v * (1 - -v * l)) = (1 + R) * Z * L + R * (l * g - 1) * (Z + T * Δ * l) := by
        rw [hZ, hΔ, hg, hL, hv]; ring
      have e7 : u * ((1 + R) * Z * L + R * (l * g - 1) * (Z + T * Δ * l)) = (1 - l * u) * (u * ((1 + R) * Z * L - R * Z)) + l * u * (u * (1 + R) * Z * L + R * T * (Z + T * (Δ / u))) + R * g * T * -Δ * l * (1 - l * u) := by
        field_simp; rw [hg]; ring
      have i1 : 0 < u * ((1 + R) * Z * L - R * Z) := by
        refine mul_pos u0 ?_
        have : Z * 1 < Z * L := mul_lt_mul_of_pos_left (by rw [hL]; have : 0 < u ^ 2 := by positivity
                                                           linarith) Z0
        have := mul_lt_mul_of_pos_left this R0; have : 0 < Z * L := by positivity
        linarith
      have i2 : 0 < Z + T * (Δ / u) := by
        have : Z + T * (Δ / u) = 1 + u ^ 2 + T * u + T * (1 / u) := by rw [hZ, hL, hΔ, hv]; field_simp; ring
        rw [this]; positivity
      have i3 : 0 < l * u * (u * (1 + R) * Z * L + R * T * (Z + T * (Δ / u))) := by positivity
      have i4 : 0 ≤ R * g * T * -Δ * l * (1 - l * u) := by have : 0 < -Δ := by linarith
                                                           positivity
      have i5 := mul_nonneg lu0 i1.le
      rw [e6]; refine pos_of_mul_pos_right (?_ : 0 < u * _) u0.le
      rw [e7]; linarith
  · -- `C, E`
    obtain ⟨U, hU⟩ : ∃ U, U = u ^ 2 + q := ⟨_, rfl⟩
    have U0 : 0 < U := by rw [hU]; positivity
    have x1 : 0 < T / l := by positivity
    have x2 : 0 < Z / Δ := by positivity
    have x3 : 0 < (Z + L * (u + T) / l) / Δ := by positivity
    have e1 : -(u * n * Z) / U = u * m * Z / U := by rw [nm]; congr 1; ring
    have x4 : 0 < u * m * Z / U := by positivity
    have e2 : (-(u * n * Z) + L * (n + T) / l) / U = (u * m * Z + L * (T - m) / l) / U := by rw [nm]; congr 2 <;> ring
    have x5 : 0 < (u * m * Z + L * (T - m) / l) / U := by have : 0 < T - m := by linarith
                                                          positivity
    have x6 : 0 < Z + L / l ^ 2 := by positivity
    exact h.ce (Z := Z) q' hL (by rw [hZ, hR]) hU Δ' hH U0.ne' c'.ne' (Z / Δ + u * m * Z / U + H) 0 (T / l + (Z + L * (u + T) / l) / Δ + (u * m * Z + L * (T - m) / l) / U + H) 0 (by linarith) (by linarith) le_rfl
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by rw [e1]; linarith) (by rw [e1]; linarith) (by rw [e2]; linarith) (by rw [e2]; linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by rw [zero_mul, zero_mul]; exact Z0) (by rw [zero_mul, zero_mul]; exact x6) (by rw [zero_mul, zero_mul]; exact x6) (by rw [zero_mul, zero_mul]; exact x6)

end CycleOfBlockers
