import PathTwoInteriors.PosFour

/-! # Type 14 does not occur (064zy1, 064zy3, 064zy) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice CycleOfBlockers UnequalIntervals

namespace PathTwoInteriors

variable {b R u a T n t M L Z w g X Δ J q j V W e : ℝ}

set_option maxHeartbeats 1000000 in
/-- **Drop `B, C, D`** (064zy2 §1); `N = W + R M t^2` is the square of `D`. -/
theorem Pa.bcd (h : Pa b u a T n t) (hR : R = b ^ 2) (m : Co R u a T n t M L Z w g X Δ J q j V W e) (u0 : 0 < u) (T0 : 0 < T) (un : u < n) (Δ0 : 0 < Δ) {N : ℝ} (hN : N = W + R * M * t ^ 2) (k : M * t * (1 + n * u) < (M * n - u) * N) : False := by
  obtain ⟨ua, H0, H1, ug, X1, uT, ΔX, XL, Ma⟩ := m.posT u0 T0
  obtain ⟨M1, L1, Z1, V1, W1, VW, A0⟩ := m.pos
  have R0 := m.R0
  have M0 : 0 < M := by linarith
  have L0 : 0 < L := by linarith
  have Z0 : 0 < Z := by linarith
  have W0 : 0 < W := by linarith
  have a0 : 0 < a := by linarith
  have n0 : 0 < n := by linarith
  have g0 : 0 < g := by linarith
  have hM : M = 1 + b ^ 2 := by rw [m.hM, hR]
  have wu : w < u := by rw [m.hw]; have := mul_pos R0 T0; linarith
  have uw : 0 < 1 + u * w := by rw [← m.hΔ]; exact Δ0
  have nM : n < M * n := lt_mul_of_one_lt_left n0 M1
  have G0 : 0 < M * n - w := by linarith
  have J0 : 0 < J := by rw [m.hJ]; positivity
  have t0 : 0 < t := pos_of_mul_pos_left (by rw [m.ht]; positivity) Δ0.le
  have N0 : 0 < N := by rw [hN]; positivity
  have nt : n < t := by
    have h1 : (t - n) * Δ = T * J := by
      rw [m.hJ]; have h1 := m.ht; have h2 := m.hΔ; rw [m.hX, m.hg] at h1; rw [m.hw] at h2; have h3 := m.hM; linear_combination h1 - n * h2 - (T * n * u) * h3
    have := pos_of_mul_pos_left (a := t - n) (by rw [h1]; positivity) Δ0.le; linarith
  obtain ⟨c, hc⟩ : ∃ c, c * J = M * n - w := ⟨_, div_mul_cancel₀ _ J0.ne'⟩
  have c0 : 0 < c := pos_of_mul_pos_left (by rw [hc]; exact G0) J0.le
  have pA := m.proj hR Δ0.ne' hc
  obtain ⟨H, hH⟩ : ∃ H, H = b ^ 2 * t + n := ⟨_, rfl⟩
  have Hp : 0 < H := by rw [hH]; positivity
  obtain ⟨P, hP⟩ : ∃ P, P = n * N - t := ⟨_, rfl⟩
  have HN : M * (t * H) ≤ N + M * n * t := by rw [hH, hN, ← hR]; linarith
  have uP : u * (N + M * n * t) < M * P := by rw [hP]; linarith
  have P0 : 0 < P := pos_of_mul_pos_right (lt_trans (by positivity) uP) M0.le
  obtain ⟨hb, -, -, -, -, Y, y, F, t₀, q', ax, k', y0, y1, y2, y3, y4, -, -, fC⟩ := h
  rw [← hH] at y3 pA
  have DD : b * (t - n) * (b * (t - n)) + H * H + 1 * 1 = N := by rw [hH, hN, m.hW, hM, hR]; ring
  have pE : pj (!₂[b * (t - n), H, 1] : E) !₂[1, 0, b * n] = !₂[N - b * t * (b * (t - n)), -(b * t * H), b * P] := by
    rw [UnequalIntervals.pj3, DD, hP]; exact v3 (by ring) (by ring) (by ring)
  have c2 : 0 < c * L + Z * u := by positivity
  obtain ⟨r, hr⟩ : ∃ r, r = (J / Δ) ^ 2 * c := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  rw [← hr] at pA
  obtain ⟨p1, hp1⟩ : ∃ p, p * (c * L + Z * u) = Z - c * L * u := ⟨_, div_mul_cancel₀ _ c2.ne'⟩
  obtain ⟨p2, hp2⟩ : ∃ p, p * (c * L + Z * u) = Z - c * L * w := ⟨_, div_mul_cancel₀ _ c2.ne'⟩
  obtain ⟨p3, hp3⟩ : ∃ p, p * P = N + M * n * t := ⟨_, div_mul_cancel₀ _ P0.ne'⟩
  obtain ⟨p4, hp4⟩ : ∃ p, p * P = t * H := ⟨_, div_mul_cancel₀ _ P0.ne'⟩
  obtain ⟨nn, hnn⟩ := rec1 n0.ne'
  obtain ⟨aa, haa⟩ := rec1 a0.ne'
  have nn0 := rpos hnn n0
  have aa0 := rpos haa a0
  have p30 : 0 < p3 := pos_of_mul_pos_left (by rw [hp3]; positivity) P0.le
  have p40 : 0 < p4 := pos_of_mul_pos_left (by rw [hp4]; positivity) P0.le
  -- products with `u`
  have q1 : p1 * u < 1 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (c * L + Z * u) < _ * (c * L + Z * u)) c2.le
    have : p1 * u * (c * L + Z * u) = u * (Z - c * L * u) := by rw [← hp1]; ring
    have : 0 < c * L * (1 + u ^ 2) := by positivity
    linarith
  have q2 : p2 * u < M := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (c * L + Z * u) < _ * (c * L + Z * u)) c2.le
    have : p2 * u * (c * L + Z * u) = u * (Z - c * L * w) := by rw [← hp2]; ring
    have i1 : 0 < c * L * (1 + u * w) := by positivity
    have i2 := mul_lt_mul_of_pos_right M1 c2
    linarith
  have q3 : p3 * u < M := by
    refine lt_of_mul_lt_mul_right (?_ : _ * P < _ * P) P0.le
    have : p3 * u * P = u * (N + M * n * t) := by rw [← hp3]; ring
    linarith
  have q4 : p4 * u < 1 := by
    refine lt_of_mul_lt_mul_left (?_ : M * _ < M * _) M0.le
    have : M * p4 ≤ p3 := by refine le_of_mul_le_mul_right (?_ : _ * P ≤ _ * P) P0; rw [hp3, mul_assoc, hp4]; exact HN
    have := mul_le_mul_of_nonneg_right this u0.le; linarith
  have q5 : nn * u < 1 := by have := mul_lt_mul_of_pos_left un nn0; linarith
  have q6 : M * aa * u < M := by have := mul_lt_mul_of_pos_left ua (by positivity : 0 < M * aa); have e : M * aa * a = M := by rw [mul_assoc, haa, mul_one]
                                 linarith
  obtain ⟨A, hA⟩ : ∃ A, A = max 0 (max p1 p4) := ⟨_, rfl⟩
  have A1 : 0 ≤ A := by rw [hA]; exact le_max_left _ _
  have A2 : p1 ≤ A := by rw [hA]; exact (le_max_left _ _).trans (le_max_right _ _)
  have A3 : p4 ≤ A := by rw [hA]; exact (le_max_right _ _).trans (le_max_right _ _)
  have Au : 1 * (A * u) < 1 := by rw [hA]; exact mxl (by rw [zero_mul, mul_zero]; exact one_pos) (mxl (by linarith) (by linarith))
  obtain ⟨B, hB⟩ : ∃ B, B = max nn (max (M * aa) (max (-w) (max p2 p3))) := ⟨_, rfl⟩
  have B1 : nn ≤ B := by rw [hB]; exact le_max_left _ _
  have B2 : M * aa ≤ B := by rw [hB]; exact (le_max_left _ _).trans (le_max_right _ _)
  have B3 : -w ≤ B := by rw [hB]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have B4 : p2 ≤ B := by rw [hB]; exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have B5 : p3 ≤ B := by rw [hB]; exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have Bu : 1 * (B * u) < M := by rw [hB]; exact mxl (by linarith) (mxl (by linarith) (mxl (by linarith) (mxl (by linarith) (by linarith))))
  have gd : (1 / H) • (!₂[b * (t - n), H, 1] : E) = (b * (t - n) / H) • !₂[1, 0, 0] + (1 / H) • !₂[0, 0, 1] + !₂[0, 1, 0] := by
    ext i; fin_cases i
    · simp; ring
    · simp; field_simp
    · simp
  have H2 : 0 < (1 / H) ^ 2 := by positivity
  have one1 : ⟪(!₂[0, 0, 1] : E), !₂[0, 0, 1]⟫_ℝ = 1 := by rw [ip3]; ring
  have one2 : ⟪(!₂[0, 1, 0] : E), !₂[0, 1, 0]⟫_ℝ = 1 := by rw [ip3]; ring
  have one3 : ⟪(!₂[1, 0, 0] : E), !₂[1, 0, 0]⟫_ℝ = 1 := by rw [ip3]; ring
  have bb : 1 + b * b = M := by rw [hM]; ring
  have hw : w = u - b ^ 2 * T := by rw [m.hw, hR]
  refine tri k' (m := 1) (n := 2) (o := 3) (p₁ := 0) (p₂ := 4) (by decide) (by decide) (by decide) (j := 2) (by decide) (by decide) (e₁ := !₂[1, 0, 0]) (e₂ := !₂[0, 0, 1]) (e₃ := !₂[0, 1, 0]) (nz (Or.inl one_ne_zero)) (nz (Or.inr (Or.inr one_ne_zero))) (nz (Or.inr (Or.inl one_ne_zero))) (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring)
    (γ₁ := 1) (γ₂ := 1) (γ₃ := H) (s := b) (t := b * (t - n) / H) (h := 1 / H) (σ := b) (a := A) (b := B) (c := u) (d := u) one_ne_zero one_ne_zero Hp.ne' (by rw [y1, one_smul]) ?_ gd ?_ (by rw [one2, one3]) hb.le (div_nonneg (mul_nonneg hb.le (by linarith)) Hp.le) (by positivity) ?_ A1 u0.le u0.le ?_ ?_ ?_ ?_ ?_ !₂[b, -1, a] fC ?_ (Or.inr ⟨?_, ?_, ?_⟩) ?_ ?_ ?_ ?_ ?_
  · rw [y2]; ext i; fin_cases i <;> simp
  · rw [smul_smul, mul_one_div_cancel Hp.ne', one_smul]; exact y3
  · rw [mul_div_assoc', div_lt_one Hp, hH]; have : 0 < b ^ 2 * n := by positivity
    linarith
  · rw [bb]
    have e5 : 1 - b * (b * (t - n) / H) = M * n / H := by rw [mul_div_assoc', eq_div_iff Hp.ne', sub_mul, one_mul, div_mul_cancel₀ _ Hp.ne', hH, hM]; ring
    rw [e5]; have := mul_le_mul_of_nonneg_right B1 (by positivity : 0 ≤ M * n / H)
    have e6 : nn * (M * n / H) = 1 / H * M := by linear_combination (M / H) * hnn
    linarith
  · rw [one1, one2]; linarith
  · rw [one1, one2, bb]; linarith
  · rw [one1, one2, bb]; linarith
  · rw [one1, one2, bb]; linarith
  · rw [ip3]; intro h; apply a0.ne'; linarith
  · rw [ip3, ip3]; ring
  · rw [ip3, ip3, ip3]; have i1 := mul_le_mul_of_nonneg_right B2 (by positivity : 0 ≤ a ^ 2)
    have i2 : M * aa * a ^ 2 = (1 + b * b) * a := by rw [bb]; linear_combination (M * a) * haa
    linarith
  · rw [ip3, ip3, ip3]; have : 0 < u * a ^ 2 := by positivity
    have : 0 < (1 + b * b) * a := by positivity
    linarith
  · rw [y0]
    refine mkIn (κ := 1) (α := b * T) (β := 1) (γ := u) one_ne_zero one_pos (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring) (by linarith) (by linarith) ?_ ?_
    · linarith
    · have : 0 < b * (b * T) := by positivity
      linarith
  · rw [y4]
    have bn : 0 < b * n := by positivity
    refine mkIn (κ := 1) (α := 1) (β := b * n) (γ := 0) one_ne_zero bn (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring) (by have := mul_nonneg A1 bn.le; linarith) (by positivity) ?_ ?_
    · have := mul_le_mul_of_nonneg_right B1 bn.le; have : nn * (b * n) = b := by linear_combination b * hnn
      linarith
    · have : 0 < u * (b * n) := by positivity
      linarith
  · rw [y0, pjs, pA]
    have i1 : 0 < u * (c * L) := by positivity
    have i2 : 0 < u * (Z * u) := by positivity
    refine mkIn (κ := (1 / H) ^ 2 * r) (α := c * L * (b * T)) (β := c * L + Z * u) (γ := c * L * u - Z) (mul_pos H2 r0).ne' c2 (by rw [smv, smv, ip3]; ring) (by rw [smv, smv, ip3]; ring) (by rw [smv, smv, ip3]; ring) ?_ ?_ ?_ ?_
    · have := mul_le_mul_of_nonneg_right A2 c2.le; linarith
    · linarith
    · have := mul_le_mul_of_nonneg_right B4 c2.le; rw [hp2, hw] at this; linarith
    · have : 0 < b * (c * L * (b * T)) := by positivity
      linarith
  · rw [y4, pjs, pE]
    have bP : 0 < b * P := by positivity
    have i1 : 0 < b * t * H := by positivity
    have i2 : 0 < b * (N + M * n * t) := by positivity
    have i3 : -(b * t * H) - b * (N - b * t * (b * (t - n))) = -(b * (N + M * n * t)) := by rw [hH, hM]; ring
    refine mkIn (κ := (1 / H) ^ 2) (α := N - b * t * (b * (t - n))) (β := b * P) (γ := -(b * t * H)) H2.ne' bP (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) ?_ ?_ ?_ ?_
    · have := mul_le_mul_of_nonneg_right A3 bP.le; have : p4 * (b * P) = b * t * H := by linear_combination b * hp4
      linarith
    · have : 0 < u * (b * P) := by positivity
      linarith
    · rw [i3]; have := mul_le_mul_of_nonneg_right B5 bP.le; have : p3 * (b * P) = b * (N + M * n * t) := by linear_combination b * hp3
      linarith
    · rw [i3]; have : 0 < u * (b * P) := by positivity
      linarith
  · rw [y0, y4, pjs, pjs, pA, pE]; simp only [smv, ip3]
    have l1 : 0 < c * L * (b * T) + (c * L + Z * u) * (b * n) := by positivity
    have l2 := mul_pos (mul_pos (mul_pos (mul_pos H2 r0) c2) (mul_pos H2 (mul_pos hb P0))) (mul_pos (mul_pos H2 r0) l1)
    refine lt_of_lt_of_eq l2 ?_; ring

/-- 064zy3 §2: the inequality for `B, C, D`. -/
theorem Co.far (m : Co R u a T n t M L Z w g X Δ J q j V W e) (u0 : 0 < u) (T0 : 0 < T) (un : u < n) (Δ0 : 0 < Δ) (S0 : X ≤ M * n * T) : M * t * (1 + n * u) < (M * n - u) * (W + R * M * t ^ 2) := by
  obtain ⟨ua, H0, H1, ug, X1, uT, ΔX, XL, Ma⟩ := m.posT u0 T0
  obtain ⟨M1, L1, Z1, V1, W1, VW, A0⟩ := m.pos
  have R0 := m.R0
  have M0 : 0 < M := by linarith
  have n0 : 0 < n := by linarith
  have nM : n < M * n := lt_mul_of_one_lt_left n0 M1
  have wu : w < u := by rw [m.hw]; have := mul_pos R0 T0; linarith
  have hJ : J = Δ + u * (M * n - w) := by rw [m.hJ, m.hΔ]; ring
  have h1 : (t - n) * Δ = T * J := by
    rw [m.hJ]; have h1 := m.ht; have h2 := m.hΔ; rw [m.hX, m.hg] at h1; rw [m.hw] at h2; have h3 := m.hM; linear_combination h1 - n * h2 - (T * n * u) * h3
  have nt : n + T < t := by
    have : 0 < (t - n - T) * Δ := by
      have : (t - n - T) * Δ = T * (u * (M * n - w)) := by rw [hJ] at h1; linear_combination h1
      rw [this]; have : 0 < M * n - w := by linarith
      positivity
    have := pos_of_mul_pos_left this Δ0.le; linarith
  have t0 : 0 < t := by linarith
  have k0 : 0 < M * n - u := by linarith
  have kT : L ≤ (M * n - u) * T := by have : X - u * T = L := by rw [m.hX, m.hg, m.hL]; ring
                                      linarith
  rcases le_or_gt 1 R with r | r
  · have i1 : 1 + n * u < (M * n - u) * t := by
      refine lt_of_mul_lt_mul_right (?_ : _ * T < _ * T) T0.le
      have l1 := mul_lt_mul_of_pos_right nt (by linarith : 0 < (M * n - u) * T)
      have l2 := mul_le_mul_of_nonneg_left kT (by linarith : 0 ≤ n + T)
      have l3 := mul_le_mul_of_nonneg_left L1 (by linarith : 0 ≤ n + T)
      have l4 := mul_lt_mul_of_pos_left uT n0
      linarith
    have i2 := mul_lt_mul_of_pos_left i1 (by positivity : 0 < M * t)
    have i3 := mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ M * t * ((M * n - u) * t))
    have i4 : 0 < (M * n - u) * W := mul_pos k0 (by linarith)
    linarith
  · have M2 : M < 2 := by rw [m.hM]; linarith
    have Δ3 : 3 / 4 < Δ := by
      have : Δ = L - R * (u * T) := by rw [m.hΔ, m.hL, m.hw]; ring
      have := mul_lt_mul_of_pos_right r (by positivity : 0 < u * T); linarith
    have gT : T ^ 2 + u * T ≤ 1 / 4 := by have := m.gT; rw [m.hg] at this; linarith
    have Tn : T < 2 * n * T ^ 2 := by
      have l1 := mul_le_mul_of_nonneg_right S0 T0.le
      have l2 := mul_lt_mul_of_pos_right X1 T0
      have l3 := mul_lt_mul_of_pos_right M2 (by positivity : 0 < n * T ^ 2)
      linarith
    have TJ : T * J < n / 2 := by
      have l1 := mul_lt_mul_of_pos_right M2 (by positivity : 0 < n * (u * T))
      have l2 := mul_le_mul_of_nonneg_left gT n0.le
      rw [m.hJ]; linarith
    have t5 : t < 5 / 3 * n := by
      have : t - n < 2 / 3 * n := by
        refine lt_of_mul_lt_mul_right (?_ : _ * Δ < _ * Δ) Δ0.le
        have := mul_lt_mul_of_pos_left Δ3 (by positivity : 0 < 2 / 3 * n); rw [h1]; linarith
      linarith
    have i1 : t * (1 + n * u) < (M * n - u) * n ^ 2 := by
      refine lt_of_mul_lt_mul_right (?_ : _ * T < _ * T) T0.le
      have l1 := mul_lt_mul_of_pos_right t5 (by positivity : 0 < (1 + n * u) * T)
      have l2 := mul_le_mul_of_nonneg_right kT (by positivity : 0 ≤ n ^ 2)
      have l3 := mul_le_mul_of_nonneg_right L1 (by positivity : 0 ≤ n ^ 2)
      have l4 := mul_lt_mul_of_pos_left Tn (by positivity : 0 < 5 / 3 * n)
      have l5 := mul_le_mul_of_nonneg_left gT (by positivity : 0 ≤ 10 / 3 * n ^ 2)
      have l6 : 0 < n ^ 2 * (u * T) := by positivity
      have l7 : 0 < n ^ 2 := by positivity
      linarith
    have i2 := mul_lt_mul_of_pos_left i1 M0
    have i3 : 0 < (M * n - u) * (R * M * t ^ 2) := by positivity
    have i4 : (M * n - u) * W = (M * n - u) + M * ((M * n - u) * n ^ 2) := by rw [m.hW]; ring
    linarith

/-- `n > 0`, `Δ < 0`: `C, D` (064zy1 §3). -/
theorem Pa.posD (h : Pa b u a T n t) (hR : R = b ^ 2) (m : Co R u a T n t M L Z w g X Δ J q j V W e) (u0 : 0 < u) (T0 : 0 < T) (n0 : 0 < n) (Δ0 : Δ < 0) : False := by
  obtain ⟨ua, H0, H1, ug, X1, uT, ΔX, XL, Ma⟩ := m.posT u0 T0
  obtain ⟨M1, L1, Z1, V1, W1, VW, A0⟩ := m.pos
  have R0 := m.R0
  have M0 : 0 < M := by linarith
  have W0 : 0 < W := by linarith
  have g0 : 0 < g := by linarith
  have a0 : 0 < a := by linarith
  have X0 : 0 < X := by linarith
  have w0 : w < 0 := by
    by_contra c; push Not at c; have := mul_nonneg u0.le c; have := m.hΔ; linarith
  have tp : 0 < t * Δ := by rw [m.ht]; positivity
  have t0 : t < 0 := by by_contra c; push Not at c; have := mul_nonneg c (neg_pos.2 Δ0).le; linarith
  have Mn := mul_pos M0 n0
  have G0 : w - M * n < 0 := by linarith
  obtain ⟨y, hy⟩ := rec1 G0.ne
  obtain ⟨z, hz⟩ := rec1 (by positivity : M * (1 + a * n) ≠ 0)
  obtain ⟨σ, hσ'⟩ := rec1 (by have : 0 < -t := by linarith
                              positivity : R * M * -t ≠ 0)
  have σ0 : 0 < σ := rpos hσ' (by have : 0 < -t := by linarith
                                  positivity)
  have y0 := rneg hy G0
  have y1 : 0 < -y := by linarith
  have z0 := rpos hz (by positivity)
  have B0 : 0 < R * M * W * σ ^ 2 := by positivity
  have s1 : M * n * σ * (R * X) < -Δ := by
    have l1 : M * n * σ * (R * (-t * -Δ)) = n * -Δ := by linear_combination (n * -Δ) * hσ'
    have l2 : -t * -Δ = n * X + T := by rw [← m.ht]; ring
    rw [l2] at l1
    refine lt_of_mul_lt_mul_left (?_ : n * _ < n * _) n0.le
    have : 0 < M * n * σ * (R * T) := by positivity
    linarith
  have s2 : M * n * σ < 1 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (R * X) < _ * (R * X)) (by positivity)
    have l1 : -Δ = R * (u * T) - L := by rw [m.hΔ, m.hL, m.hw]; ring
    have l2 := mul_lt_mul_of_pos_left (by linarith : u * T < X) R0
    linarith
  have s3 : M * n * σ * (R * g) < -w := by
    refine lt_of_mul_lt_mul_right (?_ : _ * X < _ * X) X0.le
    have l1 := mul_lt_mul_of_pos_right s1 g0
    have l2 : w * X - g * Δ = -(M * T) := by rw [m.hX, m.hΔ, m.hw, m.hg, m.hM]; ring
    have := mul_pos M0 T0; linarith
  have hW := m.hW
  have α1 : 1 + M * (n * (n + W * y)) = W * (w * y) := by linear_combination (-W) * hy - hW
  have α2 : 0 < W * (w * y) := mul_pos W0 (mul_pos_of_neg_of_neg w0 y0)
  have β1 : 1 + M * (n * (n + W * y + R * g * W * σ * y)) = W * (-y) * (-w - M * n * σ * (R * g)) := by linear_combination α1
  have β2 : 0 < W * (-y) * (-w - M * n * σ * (R * g)) := mul_pos (by positivity) (by linarith)
  have Wy : 0 < W * -y := by positivity
  have gs : 0 < R * g * W * σ * -y := by positivity
  have fα : 0 < W * (-y - a * z) := by
    refine mul_pos W0 ?_
    have l1 : (-y - a * z) * ((M * n - w) * (M * (1 + a * n))) = M + a * w := by linear_combination (M * (1 + a * n)) * hy - (a * (M * n - w)) * hz
    exact pos_of_mul_pos_left (by rw [l1]; exact Ma) (mul_nonneg (by linarith) (by positivity))
  have f0 : 0 < a * W * z := by positivity
  obtain ⟨α, hα⟩ : ∃ α, α = n + W * y := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = n + W * y + R * g * W * σ * y := ⟨_, rfl⟩
  have βα : β ≤ α := by rw [hα, hβ]; linarith
  have Ws : 0 < W * σ := by positivity
  have sW : σ ≤ W * σ := by have := mul_lt_mul_of_pos_right W1 σ0; linarith
  have j1 := le_max_left 0 (-α); have j2 := le_max_right 0 (-α); have j3 := le_max_left (-β) (max σ (W * σ - n)); have j4 := le_max_right (-β) (max σ (W * σ - n)); have j5 := le_max_left σ (W * σ - n); have j6 := le_max_right σ (W * σ - n)
  have p3 : M * ((W * σ - n) * n) < 1 + R * M * W * σ ^ 2 := by
    have l1 : W * (M * n * σ) < W * 1 := mul_lt_mul_of_pos_left s2 W0
    linarith
  have c22 : M * (max (-β) (max σ (W * σ - n)) * n) < 1 + R * M * W * σ ^ 2 := mxl (by rw [hβ]; linarith) (mxl (by linarith) p3)
  have c11 : M * (max 0 (-α) * n) < 1 := mxl (by rw [zero_mul, mul_zero]; exact one_pos) (by rw [hα]; linarith)
  have αn : α < n := by rw [hα]; linarith
  refine h.cd' hR m (by linarith) hy hz n (max 0 (-α)) n (max (-β) (max σ (W * σ - n))) n0.le n0.le j1 ⟨⟨by linarith, le_rfl⟩, by linarith, by linarith⟩ ?_ ⟨by linarith, by linarith⟩ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ c11 (by linarith) c22 c22
  rw [← hβ, ← hα]; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- `n > 0`, `Δ > 0` (064zy1 §3, 064zy3). -/
theorem Pa.posE (h : Pa b u a T n t) (hR : R = b ^ 2) (m : Co R u a T n t M L Z w g X Δ J q j V W e) (u0 : 0 < u) (T0 : 0 < T) (n0 : 0 < n) (Δ0 : 0 < Δ) (e0 : e ≠ 0) : False := by
  obtain ⟨ua, H0, H1, ug, X1, uT, ΔX, XL, Ma⟩ := m.posT u0 T0
  obtain ⟨M1, L1, Z1, V1, W1, VW, A0⟩ := m.pos
  have R0 := m.R0
  have M0 : 0 < M := by linarith
  have L0 : 0 < L := by linarith
  have W0 : 0 < W := by linarith
  have g0 : 0 < g := by linarith
  have a0 : 0 < a := by linarith
  have X0 : 0 < X := by linarith
  have V0 : 0 < V := by linarith
  have t0 : 0 < t := pos_of_mul_pos_left (by rw [m.ht]; positivity) Δ0.le
  have Mn := mul_pos M0 n0
  rcases lt_or_gt_of_ne e0 with e1 | e1
  · -- `C, D` is nonnegative
    have w0 : w < 0 := by by_contra c; push Not at c; have := mul_nonneg n0.le c; have := m.he; linarith
    have G0 : w - M * n < 0 := by linarith
    obtain ⟨y, hy⟩ := rec1 G0.ne
    obtain ⟨z, hz⟩ := rec1 (by positivity : M * (1 + a * n) ≠ 0)
    obtain ⟨s, hs⟩ := rec1 (by positivity : R * M * t ≠ 0)
    have s0 := rpos hs (by positivity)
    have y0 := rneg hy G0
    have y1 : 0 < -y := by linarith
    have α0 : 0 < n + W * y := by
      have : n + W * y = e * y := by rw [m.hW, m.he]; linear_combination (-n) * hy
      rw [this]; exact mul_pos_of_neg_of_neg e1 y0
    have fα : 0 < W * (-y - a * z) := by
      refine mul_pos W0 ?_
      have l1 : (-y - a * z) * ((M * n - w) * (M * (1 + a * n))) = M + a * w := by linear_combination (M * (1 + a * n)) * hy - (a * (M * n - w)) * hz
      exact pos_of_mul_pos_left (by rw [l1]; exact Ma) (mul_nonneg (by linarith) (by positivity))
    have f0 : 0 < a * W * z := by have := rpos hz (by positivity); positivity
    have gs : 0 < R * g * W * s * -y := by positivity
    have Ws : 0 < W * s := by positivity
    have Wy : 0 < W * -y := by positivity
    have B0 : 0 < 1 + R * M * W * (-s) ^ 2 := by positivity
    exact h.cd' hR m (σ := -s) (by linarith) hy hz n 0 (n + W * s + s + R * g * W * s * -y) 0 n0.le (by linarith) le_rfl ⟨⟨by linarith, le_rfl⟩, by linarith, by linarith⟩ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      (by rw [zero_mul, mul_zero]; exact one_pos) (by rw [zero_mul, mul_zero]; exact B0) (by rw [zero_mul, mul_zero]; exact B0) (by rw [zero_mul, mul_zero]; exact B0)
  · have j0 : 0 < j := by rw [m.hj]; positivity
    by_cases c : n < u * V
    · obtain ⟨x, hx⟩ : ∃ x, x * j = Δ := ⟨Δ / j, div_mul_cancel₀ _ j0.ne'⟩
      have x0 : 0 < x := pos_of_mul_pos_left (by rw [hx]; exact Δ0) j0.le
      have ΔL : Δ < L := by rw [m.hΔ, m.hL, m.hw]; have : 0 < u * (R * T) := by positivity
                            linarith
      have xn : M * n * x < 1 := by
        refine lt_of_mul_lt_mul_right (?_ : _ * j < _ * j) j0.le
        have l1 := mul_lt_mul_of_pos_left ΔL Mn
        have l2 : M * n * x * j = M * n * Δ := by rw [mul_assoc, hx]
        have : 0 < R * T := by positivity
        rw [l2, m.hj]; linarith
      have iu : 0 < 1 / u := by positivity
      have ia : 0 < 1 / a := by positivity
      have iua : 1 / a < 1 / u := one_div_lt_one_div_of_lt u0 ua
      have k1 := le_max_left (1 / u) x; have k2 := le_max_right (1 / u) x
      have a1 : (1 - R * (n * T)) / u ≤ 1 / u := div_le_div_of_nonneg_right (by have : 0 < R * (n * T) := (by positivity); linarith) u0.le
      have a2 : -n ≤ (1 - R * (n * T)) / u := by
        rw [le_div_iff₀ u0]; have := m.he; rw [m.hw] at this; linarith
      have a3 : -n + W * x ≤ x := by rw [m.hW]; have := mul_lt_mul_of_pos_left xn n0; linarith
      have Wx : 0 < W * x := by positivity
      have nu : n * (1 / u) < V := by rw [mul_one_div, div_lt_iff₀ u0]; linarith
      have nx : n * x < V := by have := lt_mul_of_one_lt_left (by positivity : 0 < n * x) M1; linarith
      have c22 : 1 * (n * max (1 / u) x) < V := mxr (by linarith) (by linarith)
      exact h.be' hR m u0.ne' Δ0.ne' j0.ne' hx (max (1 / u) x) 0 (max (1 / u) x) n (by linarith) (by linarith) le_rfl ⟨⟨by linarith, k1⟩, a2, by linarith⟩ ⟨le_rfl, by linarith⟩ ⟨⟨by linarith, k2⟩, by linarith, by linarith⟩ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ (by rw [zero_mul]; exact one_pos) (by rw [zero_mul]; exact V0) (by linarith) (by linarith)
    · push Not at c
      have un : u < n := lt_of_lt_of_le (by have := mul_lt_mul_of_pos_left V1 u0; linarith) c
      rcases lt_or_ge (M * n * T) X with s | s
      · exact h.cda hR m u0 T0 un Δ0 e1 (by linarith)
      · exact h.bcd hR m u0 T0 un Δ0 rfl (m.far u0 T0 un Δ0 s)

/-- `n < 0 < Δ`, `J < 0` (064zy1 §1). -/
theorem Pa.posF (h : Pa b u a T n t) (hR : R = b ^ 2) (m : Co R u a T n t M L Z w g X Δ J q j V W e) (u0 : 0 < u) (T0 : 0 < T) (n0 : n < 0) (Δ0 : 0 < Δ) (J0 : J < 0) : False := by
  obtain ⟨ua, H0, H1, ug, X1, uT, ΔX, XL, Ma⟩ := m.posT u0 T0
  obtain ⟨M1, L1, Z1, V1, W1, VW, A0⟩ := m.pos
  have R0 := m.R0
  have M0 : 0 < M := by linarith
  have L0 : 0 < L := by linarith
  have W0 : 0 < W := by linarith
  have V0 : 0 < V := by linarith
  have a0 : 0 < a := by linarith
  have p0 : 0 < -n := by linarith
  have Y0 : 0 < -J := by linarith
  have uj : u * -j = Δ + L * -J := by rw [m.hj, m.hJ, m.hΔ, m.hL, m.hw]; ring
  have jn : 0 < -j := pos_of_mul_pos_right (by rw [uj]; positivity) u0.le
  obtain ⟨l, hl⟩ : ∃ l, l * -j = Δ := ⟨Δ / -j, div_mul_cancel₀ _ jn.ne'⟩
  have l0 : 0 < l := pos_of_mul_pos_left (by rw [hl]; exact Δ0) jn.le
  have lu : l < u := by refine lt_of_mul_lt_mul_right (?_ : _ * -j < _ * -j) jn.le; rw [hl, uj]; have := mul_pos L0 Y0; linarith
  have ln : M * -n * l < 1 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * -j < _ * -j) jn.le
    have l1 : M * -n * l * -j = M * -n * Δ := by rw [mul_assoc, hl]
    have l2 : -j - M * -n * Δ = R * T * -J := by rw [m.hj, m.hJ, m.hΔ, m.hL, m.hw]; ring
    have : 0 < R * T * -J := by positivity
    rw [l1]; linarith
  by_cases c : l * ((1 - R * (n * T)) / u) < V
  · have iu : 0 < 1 / u := by positivity
    have ia : 0 < 1 / a := by positivity
    have iua : 1 / a < 1 / u := one_div_lt_one_div_of_lt u0 ua
    have RnT : 0 < R * (-n * T) := by positivity
    have a1 : 1 / u ≤ (1 - R * (n * T)) / u := div_le_div_of_nonneg_right (by linarith) u0.le
    have Wl : W * l = l + -n * (M * -n * l) := by rw [m.hW]; ring
    have l2 := mul_lt_mul_of_pos_left ln p0
    have Wl0 : 0 < W * l := by positivity
    have k1 := le_max_left (-n) ((1 - R * (n * T)) / u); have k2 := le_max_right (-n) ((1 - R * (n * T)) / u)
    have nl : l * -n < V := by have := lt_mul_of_one_lt_left (by positivity : 0 < l * -n) M1; linarith
    have c22 : 1 * (l * max (-n) ((1 - R * (n * T)) / u)) < V := mxr (by linarith) (by linarith)
    have c11 : l * (1 / u) < 1 := by rw [mul_one_div, div_lt_one u0]; exact lu
    exact h.be' hR m (x := -l) u0.ne' Δ0.ne' (by linarith : j < 0).ne (by linarith) (1 / u) l (max (-n) ((1 - R * (n * T)) / u)) l iu.le (by linarith) l0.le ⟨⟨by linarith, le_rfl⟩, by linarith, k2⟩ ⟨by linarith, k1⟩ ⟨⟨le_rfl, by linarith⟩, by linarith, by linarith⟩ ⟨⟨by linarith, iua.le⟩, by linarith, by linarith⟩ c11 (by linarith) (by linarith) (by linarith)
  · push Not at c
    have c1 : V * (Δ + L * -J) ≤ Δ * (1 - R * (n * T)) := by
      have l1 := mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ u * -j)
      have l2 : l * ((1 - R * (n * T)) / u) * (u * -j) = Δ * (1 - R * (n * T)) := by rw [← hl]; field_simp
      rw [l2, uj] at l1; exact l1
    have c2 : L * V * -J ≤ Δ * (R * -n * (T + n)) := by have := m.hV; rw [this] at c1 ⊢; linarith
    have Tx : 0 < T + n := by
      have : 0 < Δ * (R * -n * (T + n)) := lt_of_lt_of_le (by positivity) c2
      exact pos_of_mul_pos_right (pos_of_mul_pos_right this Δ0.le) (by positivity)
    have Mg : M * (T + n) < g := by
      refine lt_of_mul_lt_mul_left (?_ : u * _ < u * _) u0.le
      have l1 := m.id1.1; have l2 := m.hJ; have l3 := m.hX; linarith
    have gT := m.gT
    have k0 : M * (-n * T * -J) * L < Δ * (1 / 4) := by
      refine lt_of_mul_lt_mul_right (?_ : _ * V < _ * V) V0.le
      have l1 := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ M * (-n * T))
      have l2 := mul_lt_mul_of_pos_left Mg (by positivity : 0 < Δ * T * (R * n ^ 2 + 1))
      have l3 := mul_le_mul_of_nonneg_left gT (by positivity : 0 ≤ Δ * (R * n ^ 2 + 1))
      have l4 : 0 < Δ * T * (M * (T + n)) := by positivity
      rw [m.hV] at l1 ⊢; linarith
    have X3 : M * (-n * T * -J) ≤ M * (-n * T * -J) * L := le_mul_of_one_le_right (by positivity) L1
    refine h.bed hR m u0 T0 n0 Δ0 J0 (by linarith) ?_
    have q1 : 1 < M * (-n * u) := by have := m.hJ; linarith
    have q2 : R * (u * T) < L := by have : Δ = L - R * (u * T) := by rw [m.hΔ, m.hL, m.hw]; ring
                                    linarith
    have q3 := mul_lt_mul_of_pos_left q1 (by positivity : 0 < R * T ^ 2 * -J)
    have q4 := mul_lt_mul_of_pos_right q2 (by positivity : 0 < M * (-n * T * -J))
    have q5 := mul_le_mul_of_nonneg_right L1 Δ0.le
    linarith

/-- **064zy1, 064zy3**: `T > 0` does not occur. -/
theorem Pa.posAll (h : Pa b u a T n t) (hR : R = b ^ 2) (m : Co R u a T n t M L Z w g X Δ J q j V W e) (u0 : 0 < u) (T0 : 0 < T) (Δ0 : Δ ≠ 0) (J0 : J ≠ 0) (e0 : e ≠ 0) : False := by
  rcases lt_or_gt_of_ne Δ0 with Δ1 | Δ1
  · rcases lt_or_gt_of_ne m.n0 with n1 | n1
    · rcases lt_or_ge j 0 with c | c
      · exact h.beZero hR m u0 T0 n1 (mul_pos_of_neg_of_neg Δ1 c)
      · rcases lt_or_gt_of_ne m.t0 with t1 | t1
        · exact h.posB hR m u0 T0 n1 Δ1 t1
        · exact h.ebd hR m u0 T0 n1 Δ1 t1 c (h.posC hR m u0 T0 n1 Δ1 t1 c)
    · exact h.posD hR m u0 T0 n1 Δ1
  · rcases lt_or_gt_of_ne m.n0 with n1 | n1
    · rcases lt_or_gt_of_ne J0 with J1 | J1
      · exact h.posF hR m u0 T0 n1 Δ1 J1
      · exact h.posA hR m u0 T0 n1 Δ1 J1
    · exact h.posE hR m u0 T0 n1 Δ1 e0

end PathTwoInteriors
