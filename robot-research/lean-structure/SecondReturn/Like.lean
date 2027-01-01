import SecondReturn.Large

/-! # Type 9 (064zn): `u < 0`, `z < 0` (reflected), and the theorem -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes

namespace SecondReturn

variable {b u a t m z M : ℝ}

/-- Reflection in the plane of `A, B`. -/
theorem Nin.mirror (h : Nin b u a t m z M) : Nin b (-u) (-a) (-t) (-m) (-z) (-M) := by
  obtain ⟨hb, a0, ⟨n1, n2, n3, n4⟩, ht, hm, hz, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, ⟨κ, κ0, fA⟩, ⟨κ', κ0', fB⟩, κ'', κ0'', fC⟩ := h
  let y' : Y → E := fun v => !₂[y v 0, y v 1, -y v 2]
  have s : Same y y' (fun _ => 1) := ⟨fun _ => one_ne_zero, fun v w => by rw [inner_eq, inner_eq]; simp [y']⟩
  obtain ⟨w, k', w5, w3⟩ := FirstTypes.rescale (k.same s) (fun n => if n = 2 then -1 else 1) (fun n => by split_ifs <;> norm_num)
  refine ⟨hb, neg_ne_zero.2 a0, ⟨neg_ne_zero.2 n1, neg_ne_zero.2 n2, neg_ne_zero.2 n3, neg_ne_zero.2 n4⟩, by linear_combination (-1 : ℝ) * ht, by linear_combination hm, by rw [hz]; ring, Y, w, F, t₀, q, ax, k', ?_, ?_, ?_, ?_, ?_, ⟨-κ, neg_ne_zero.2 κ0, ?_⟩, ⟨κ', κ0', ?_⟩, ⟨κ'', κ0'', ?_⟩⟩
  · rw [w5]; simp [y', y0]
  · rw [w5]; simp [y', y1]
  · rw [w5]; simp only [ite_true, y', y2, smv]; exact v3 (by simp) (by simp) (by simp)
  · rw [w5]; simp [y', y3]
  · rw [w5]; simp [y', y4]
  · rw [w3]; simp only [y', fA, smv]; exact v3 (by simp) (by simp) (by simp)
  · rw [w3]; simp only [y', fB, smv]; exact v3 (by simp) (by simp) (by simp)
  · rw [w3]; simp only [y', fC, smv]; exact v3 (by simp) (by simp) (by simp)

set_option maxHeartbeats 1000000 in
/-- `u > 0`, `z > 0`, `t = -s < 0`: the stars B, E; A, D; or B, E, D with every slope of one sign. -/
theorem Nin.left {s μ : ℝ} (h : Nin b u a (-s) m z (-μ)) (u0 : 0 < u) (s0 : 0 < s) (z0 : 0 < z) : False := by
  have hb := h.1
  have m00 := h.2.2.1.2.1
  have ht := h.2.2.2.1
  have hm := h.2.2.2.2.1
  have hz := h.2.2.2.2.2.1
  obtain ⟨k, hk⟩ : ∃ k, k = b ^ 2 := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [hk]; positivity
  have uu : 0 < u ^ 2 := by positivity
  have L : k * μ * s = 1 + u ^ 2 := by rw [hk]; linear_combination hm
  have μ0 : 0 < μ := by
    by_contra n; have := mul_nonneg (mul_nonneg k0.le (neg_nonneg.2 (not_lt.1 n))) s0.le; linarith
  have zu : z < u := by linarith
  have A0 : 0 < 1 + a ^ 2 := by positivity
  have ht' : s * (1 + a ^ 2) = a - u := by linear_combination (-1 : ℝ) * ht
  have au : u < a := by have := mul_pos s0 A0; linarith
  have a0 : 0 < a := u0.trans au
  have i4 : 4 * (s * (s + u)) ≤ 1 := by
    have e : 4 * s * (s * (1 + a ^ 2)) = 4 * s * (a - u) := by rw [ht']
    have := sq_nonneg (2 * s * a - 1); linarith
  obtain ⟨H, hH⟩ : ∃ H, H = 1 + k := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = k * s - u := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = k * μ + u := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = H + k * z ^ 2 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 1 + k * m ^ 2 := ⟨_, rfl⟩
  have H0 : 0 < H := by rw [hH]; linarith
  have g0 : 0 < g := by rw [hg]; positivity
  have uz0 := mul_pos u0 z0
  have jμ : j * μ = 1 + u * z := by rw [hj, hz]; linear_combination L
  have j0 : 0 < j := pos_of_mul_pos_left (by rw [jμ]; linarith) μ0.le
  have jg : j * g = H + k * z * (s + u) := by rw [hj, hg, hH, hz]; linear_combination (k + 1) * L
  have gs : g * s = 1 + u ^ 2 + u * s := by rw [hg]; linear_combination L
  have kzz : 0 < k * z ^ 2 := by positivity
  have UH : H < U := by rw [hU]; linarith
  have U0 : 0 < U := by linarith
  have ag : a ≤ g := by
    refine le_of_mul_le_mul_right (?_ : _ * s ≤ _ * s) s0
    refine le_of_mul_le_mul_right (?_ : _ * (1 + a ^ 2) ≤ _ * (1 + a ^ 2)) A0
    have e : g * s * (1 + a ^ 2) - a * s * (1 + a ^ 2) = (1 + u * a) ^ 2 := by rw [gs]; linear_combination (u - a) * ht'
    have := sq_nonneg (1 + u * a); linarith
  have Jn : b ^ 2 * -s + u = -j := by rw [hj, hk]; ring
  have gJ : (1 + b ^ 2 + b ^ 2 * z * (u - -s)) / (b ^ 2 * -s + u) = -g := by rw [Jn, ← hk, ← hH, div_eq_iff (neg_ne_zero.2 j0.ne')]; linear_combination (-1 : ℝ) * jg
  have ij : 0 < 1 / j := by positivity
  have iJ : 1 / (b ^ 2 * -s + u) = -(1 / j) := by rw [Jn, div_neg]
  have aH : 0 < a / H := by positivity
  have Hb : 1 + b ^ 2 = H := by rw [hH, hk]
  have Ub : 1 + b ^ 2 + b ^ 2 * z ^ 2 = U := by rw [hU, hH, hk]
  have ajH : -a / H = -(a / H) := neg_div _ _
  have JJ : b ^ 2 * -s + u ≠ 0 := by rw [Jn]; exact neg_ne_zero.2 j0.ne'
  rcases lt_or_gt_of_ne m00 with m0 | m0
  · have mH := mul_pos (neg_pos.2 m0) H0
    have n0 : 0 ≤ max (1 / j) (max (-m) (a / H)) := ij.le.trans (le_max_left _ _)
    refine h.be JJ 0 (max (1 / j) (max (-m) (a / H))) 0 (max g (z - m * H)) le_rfl le_rfl n0 ?_ (by linarith) (by rw [iJ]; exact neg_le_neg (le_max_left _ _)) (by rw [iJ]; linarith) (by rw [gJ]; exact neg_le_neg (le_max_left _ _)) (by rw [gJ]; linarith)
      ?_ m0.le ?_ (by rw [Hb]; linarith) (by rw [Hb, ajH]; exact neg_le_neg ((le_max_right _ _).trans (le_max_right _ _))) (by rw [Hb, ajH]; linarith) (by have := le_max_left g (z - m * H); linarith) (by linarith) (by rw [mul_zero, zero_mul]; exact one_pos) (by rw [mul_zero, Ub]; exact U0) (by rw [mul_zero, zero_mul, Ub]; exact U0) (by rw [mul_zero, zero_mul, Ub]; exact U0)
    · have := le_max_right g (z - m * H); linarith
    · have := (le_max_left (-m) (a / H)).trans (le_max_right (1 / j) _); linarith
    · rw [Hb]; have := le_max_right g (z - m * H); linarith
  have mH := mul_pos m0 H0
  by_cases c : g * m * H < U
  · exfalso
    have mj : m * H < j := by
      refine lt_of_mul_lt_mul_right (?_ : _ * g < _ * g) g0.le
      have := mul_lt_mul_of_pos_left zu (mul_pos k0 z0); have : 0 < k * z * s := by positivity
      rw [jg]; rw [hU] at c; linarith
    have am : a * m < 1 := by
      have i1 : a * U < g * H := by
        refine lt_of_mul_lt_mul_right (?_ : _ * s < _ * s) s0.le
        refine lt_of_mul_lt_mul_right (?_ : _ * (1 + a ^ 2) < _ * (1 + a ^ 2)) A0.le
        have e : g * H * s * (1 + a ^ 2) - a * U * s * (1 + a ^ 2) = H * (1 + u * a) ^ 2 - k * z ^ 2 * (a * (a - u)) := by rw [hU]; linear_combination H * (1 + a ^ 2) * gs + (H * (u - a) - k * z ^ 2 * a) * ht'
        have j1 : z ^ 2 ≤ u ^ 2 := by have := mul_lt_mul_of_pos_left zu z0; have := mul_lt_mul_of_pos_right zu u0; linarith
        have j2 := mul_le_mul_of_nonneg_left j1 (by positivity : 0 ≤ k * a ^ 2)
        have j3 : 0 < k * z ^ 2 * (a * u) := by positivity
        have j4 : 0 < 1 + 2 * (u * a) + u ^ 2 * a ^ 2 := by positivity
        have j5 : 0 < k * (1 + 2 * (u * a)) := by positivity
        have j6 : H * (1 + u * a) ^ 2 = (1 + 2 * (u * a) + u ^ 2 * a ^ 2) + k * (1 + 2 * (u * a)) + k * a ^ 2 * u ^ 2 := by rw [hH]; ring
        linarith
      refine lt_of_mul_lt_mul_right (?_ : _ * (g * H) < _ * (g * H)) (mul_pos g0 H0).le
      have := mul_lt_mul_of_pos_left c a0; linarith
    have l0 : 0 ≤ max (m * H - z) 0 := le_max_right _ _
    have zg : z < g := by rw [hg]; have := mul_pos k0 μ0; linarith
    refine h.be JJ m (max (1 / j) (a / H)) (max (m * H - z) 0) g m0.le l0 (ij.le.trans (le_max_left _ _)) (by linarith) (by linarith) (by rw [iJ]; exact neg_le_neg (le_max_left _ _)) (by rw [iJ]; linarith) (by rw [gJ]) (by rw [gJ]; linarith)
      (by have := ij.le.trans (le_max_left (1 / j) (a / H)); linarith) le_rfl (by rw [Hb]; linarith) (by rw [Hb]; exact le_max_left _ _) (by rw [Hb, ajH]; exact neg_le_neg (le_max_right _ _)) (by rw [Hb, ajH]; linarith) (by linarith) (by linarith) ?_ ?_ ?_ ?_
    · rw [Hb, mul_assoc]; refine max_lt' ?_ ?_
      · rw [one_div_mul_eq_div, div_lt_one j0]; exact mj
      · have : a / H * (m * H) = a * m := by field_simp
        rw [this]; exact am
    · rw [Ub]; refine lt_max' ?_ (by rw [mul_zero]; exact U0)
      have := mul_pos g0 z0; linarith
    · rw [Ub, Hb]
      have i1 : max (m * H - z) 0 ≤ m * H := max_le (by linarith) mH.le
      have i2 := mul_le_mul_of_nonneg_left i1 (ij.le.trans (le_max_left (1 / j) (a / H)))
      have i3 : max (1 / j) (a / H) * (m * H) < 1 := by
        refine max_lt' (by rw [one_div_mul_eq_div, div_lt_one j0]; exact mj) ?_
        have : a / H * (m * H) = a * m := by field_simp
        rw [this]; exact am
      have := mul_lt_mul_of_pos_right (i2.trans_lt i3) H0; linarith
    · rw [Ub, Hb]; exact c
  have c := not_lt.1 c
  have ksm : 0 < k * m * s := by positivity
  by_cases d : z * (1 + k * m * s) < u * S
  · have S0 : 1 < S := by rw [hS]; have : 0 < k * m ^ 2 := by positivity
                          linarith
    have iu : 0 < 1 / u := by positivity
    have ia : 1 / a < 1 / u := one_div_lt_one_div_of_lt u0 au
    have ia0 : 0 < 1 / a := by positivity
    have e : (1 - b ^ 2 * m * -s) / u = (1 + k * m * s) / u := by rw [hk]; congr 1; ring
    have q1 : 1 / u ≤ (1 + k * m * s) / u := div_le_div_of_nonneg_right (by linarith) u0.le
    have q2 : m ≤ (1 + k * m * s) / u := by
      rw [le_div_iff₀ u0]; have := mul_pos m0 j0; rw [hj] at this; linarith
    have q0 := iu.trans_le q1
    have zS : z * ((1 + k * m * s) / u) < S := by rw [mul_div_assoc', div_lt_iff₀ u0]; linarith
    have zi : z * (1 / u) < 1 := by rw [mul_one_div, div_lt_one u0]; exact zu
    refine (h.ad u0.ne' (1 / u) z ((1 + k * m * s) / u) z iu.le q0.le z0.le (by linarith) q2 (by linarith) le_rfl (by rw [e]; linarith) (by rw [e]) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ia.le (by linarith) (by linarith) zi ?_ ?_ ?_).elim
    all_goals rw [← hk, ← hS]
    · exact zS
    · exact zS
    · linarith
  have d := not_lt.1 d
  -- the last region
  have su : s * u ≤ 1 / 4 := by have := mul_pos s0 s0; linarith
  have Lp : 0 < 1 + u ^ 2 := by linarith
  have q16 : 16 * (u * μ) ^ 2 ≤ (1 + u ^ 2) * z ^ 2 := by
    have i1 : 4 * (k * u * μ) ≤ (z * k * s) ^ 2 := by
      have d' : u * k * m ^ 2 + μ ≤ z * k * s * m := by rw [hS] at d; rw [hz] at d ⊢; linarith
      have := mul_le_mul_of_nonneg_left d' (by positivity : 0 ≤ 4 * (u * k))
      have := sq_nonneg (2 * (u * k) * m - z * k * s); linarith
    have i2 := mul_le_mul_of_nonneg_right i1 (by positivity : 0 ≤ μ * (μ * s))
    have e1 : 4 * (k * u * μ) * (μ * (μ * s)) = 4 * (u * μ ^ 2) * (1 + u ^ 2) := by rw [← L]; ring
    have e2 : (z * k * s) ^ 2 * (μ * (μ * s)) = (s * z ^ 2) * (1 + u ^ 2) * (1 + u ^ 2) := by rw [← L]; ring
    rw [e1, e2] at i2
    have i3 := le_of_mul_le_mul_right i2 Lp
    have i4 := mul_le_mul_of_nonneg_left i3 (by positivity : 0 ≤ 4 * u)
    have i5 := mul_le_mul_of_nonneg_right su (by positivity : 0 ≤ 4 * (z ^ 2 * (1 + u ^ 2)))
    linarith
  have km : 0 < k * m := mul_pos k0 m0
  have kmμ : 4 * U ≤ 5 * (k * m * μ * H) := by
    refine le_of_mul_le_mul_right (?_ : _ * (1 + u ^ 2) ≤ _ * (1 + u ^ 2)) Lp
    have i1 := mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ k * μ * s)
    rw [L] at i1
    have e : g * m * H * (k * μ * s) = m * H * (k * μ) * (1 + u ^ 2 + u * s) := by rw [← gs]; ring
    have i2 := mul_le_mul_of_nonneg_left (by linarith : 1 + u ^ 2 + u * s ≤ 5 / 4 * (1 + u ^ 2)) (by positivity : 0 ≤ m * H * (k * μ))
    rw [L] at e; rw [e] at i1; linarith
  have P0 : 0 < k * m * (1 + m * j) - u := by
    have i0 : 0 < k * m * (m * j) := by positivity
    have i1 : u * μ ≤ k * m * μ := by
      refine le_of_mul_le_mul_right (?_ : _ * H ≤ _ * H) H0
      rcases le_or_gt (5 * (u * μ)) 4 with r | r
      · have := mul_le_mul_of_nonneg_right r H0.le; linarith
      · have uμ : u * μ < u ^ 2 := by have := mul_pos u0 z0; rw [hz] at this; linarith
        have i2 : 16 * μ ^ 2 ≤ 9 / 4 * z ^ 2 := by
          refine le_of_mul_le_mul_right (?_ : _ * u ^ 2 ≤ _ * u ^ 2) uu
          have := mul_le_mul_of_nonneg_right (by linarith : 1 + u ^ 2 ≤ 9 / 4 * u ^ 2) (sq_nonneg z); linarith
        have i3 : 8 * μ ≤ 3 * z := by
          by_contra n; have n := not_le.1 n
          have := mul_lt_mul_of_pos_left n z0; have := mul_lt_mul_of_pos_left n μ0; linarith
        have i4' : u * μ ≤ 33 / 64 * z ^ 2 := by
          have j1 := mul_le_mul_of_nonneg_left i3 z0.le; have j2 := mul_le_mul_of_nonneg_left i3 μ0.le
          rw [show u = z + μ by linarith]; linarith
        have k7 : 36 / 5 ≤ k := by
          -- `k μ s = 1 + u²`, `μ ≤ u`, `s u ≤ 1/4`
          have j1 := mul_le_mul_of_nonneg_left su (mul_pos k0 μ0).le
          have j2 := mul_lt_mul_of_pos_left (by linarith : μ < u) k0
          have j3 : k * μ * s * u < k * (1 / 4) * u := by have := mul_le_mul_of_nonneg_right j1 zero_le_one; linarith
          rw [L] at j3
          have j4 := lt_of_mul_lt_mul_right j3 u0.le
          linarith
        have i5 : H ≤ 41 / 36 * k := by rw [hH]; linarith
        have i6 := mul_le_mul_of_nonneg_right i4' H0.le
        have i7 := mul_le_mul_of_nonneg_left i5 (by positivity : 0 ≤ z ^ 2)
        rw [hU] at kmμ; have := mul_pos k0 (by positivity : 0 < z ^ 2); linarith
    have i2 := le_of_mul_le_mul_right i1 μ0
    linarith
  have zm : z < H * m := by
    have i1 : z * g < U := by
      rw [hU, hg, hH]
      rcases le_or_gt (2 * μ) z with r | r
      · have k8 : 8 ≤ k := by
          refine le_of_mul_le_mul_right (?_ : _ * (μ * s) ≤ _ * (μ * s)) (mul_pos μ0 s0)
          have := mul_le_mul_of_nonneg_left (by linarith : 2 * μ ≤ u) s0.le; linarith
        have j1 := mul_le_mul_of_nonneg_left r (mul_pos k0 z0).le
        have j2 := mul_le_mul_of_nonneg_left r z0.le
        have j3 := mul_le_mul_of_nonneg_right k8 (by positivity : 0 ≤ z ^ 2)
        rw [show u = z + μ by linarith]; have : 0 < z ^ 2 := by positivity
        linarith
      · have j0 : 4 * (u * μ ^ 2) ≤ s * z ^ 2 * (1 + u ^ 2) := by
          have i1 : 4 * (k * u * μ) ≤ (z * k * s) ^ 2 := by
            have d' : u * k * m ^ 2 + μ ≤ z * k * s * m := by rw [hS] at d; rw [hz] at d ⊢; linarith
            have := mul_le_mul_of_nonneg_left d' (by positivity : 0 ≤ 4 * (u * k))
            have := sq_nonneg (2 * (u * k) * m - z * k * s); linarith
          have i2 := mul_le_mul_of_nonneg_right i1 (by positivity : 0 ≤ μ * (μ * s))
          have e1 : 4 * (k * u * μ) * (μ * (μ * s)) = 4 * (u * μ ^ 2) * (1 + u ^ 2) := by rw [← L]; ring
          have e2 : (z * k * s) ^ 2 * (μ * (μ * s)) = (s * z ^ 2) * (1 + u ^ 2) * (1 + u ^ 2) := by rw [← L]; ring
          rw [e1, e2] at i2; exact le_of_mul_le_mul_right i2 Lp
        have j1 : z ^ 2 ≤ 4 * μ ^ 2 := by
          have := mul_lt_mul_of_pos_left r z0; have := mul_lt_mul_of_pos_left r μ0; linarith
        have j2 : u ≤ s * (1 + u ^ 2) := by
          refine le_of_mul_le_mul_left (?_ : 4 * μ ^ 2 * _ ≤ 4 * μ ^ 2 * _) (by positivity)
          have := mul_le_mul_of_nonneg_left j1 (by positivity : 0 ≤ s * (1 + u ^ 2)); linarith
        have j3 : 3 / 4 * u ≤ s := by have := mul_le_mul_of_nonneg_right su u0.le; linarith
        have j4 : u ^ 2 ≤ 1 / 3 := by have := mul_le_mul_of_nonneg_right j3 u0.le; linarith
        have j5 : z * μ < u ^ 2 := by have := mul_lt_mul_of_pos_left zu μ0; have := mul_lt_mul_of_pos_right (by linarith : μ < u) u0; linarith
        have j6 : z * u < u ^ 2 := by have := mul_lt_mul_of_pos_right zu u0; linarith
        have j7 := mul_lt_mul_of_pos_left (by linarith : z * μ < 1) k0
        linarith
    refine lt_of_mul_lt_mul_right (?_ : _ * g < _ * g) g0.le; linarith
  obtain ⟨P, hP⟩ : ∃ P, P = k * m * (1 + m * j) - u := ⟨_, rfl⟩
  rw [← hP] at P0
  have HD : 0 < H * (H * m - z) := mul_pos H0 (sub_pos.2 zm)
  have HP : 0 < H * P := mul_pos H0 P0
  have Q : 0 < 1 + k * m * s := by linarith
  have N0 : 0 < (1 + k * m * s) * (H + k * m * z) + k * z * u * (1 + k * m ^ 2) := by positivity
  have gH : 0 < g / H := by positivity
  have eQ : k * m * -s - 1 = -(1 + k * m * s) := by ring
  rw [← hk] at Hb
  subst hk
  have a1 : 0 < 1 / (b ^ 2 * m) := by positivity
  have a5 : 0 < (1 + b ^ 2 * m * s) / P := by positivity
  have hJ' : -j = b ^ 2 * -s + u := Jn.symm
  refine h.bed H (-j) (-g) P hH hJ' (by rw [hg]; ring) (by rw [hP]; ring) z0 m0 (neg_ne_zero.2 j0.ne') zm (mul_pos P0 (by linarith))
    (max (max (1 / j) (a / H)) (max (1 / (b ^ 2 * m)) ((1 + b ^ 2 * m * s) / P))) (max (max (z / H) (g / H)) (max ((H + b ^ 2 * m * z) / (H * (b ^ 2 * m))) (max (((1 + b ^ 2 * m * s) * (H + b ^ 2 * m * z) + b ^ 2 * z * u * (1 + b ^ 2 * m ^ 2)) / (H * P)) (U / (H * (H * m - z)))))) 0 0
    (ij.le.trans ((le_max_left _ _).trans (le_max_left _ _))) le_rfl le_rfl ((le_max_left _ _).trans (le_max_left _ _)) ?_ ?_ ?_ ?_ ?_ ?_ ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_right _ _)) ?_ ?_ ?_ ?_ ?_
    (by rw [mul_zero, zero_mul]; exact one_pos) (by rw [mul_zero, zero_mul]; linarith) (by rw [mul_zero, zero_mul]; linarith) (by rw [mul_zero, zero_mul]; linarith)
  · rw [div_neg]; exact neg_le_neg ((le_max_left _ _).trans (le_max_left _ _))
  · rw [div_neg]; linarith
  · rw [neg_div]; exact neg_le_neg ((le_max_right _ _).trans (le_max_left _ _))
  · rw [neg_div]; linarith
  · rw [ajH]; exact neg_le_neg ((le_max_right _ _).trans (le_max_left _ _))
  · rw [ajH]; linarith
  · rw [eQ, neg_div]; exact neg_le_neg ((le_max_right _ _).trans (le_max_right _ _))
  · rw [eQ, neg_div]; linarith
  · have e : (b ^ 2 * m * -s - 1) * (H + b ^ 2 * m * z) - b ^ 2 * z * u * (1 + b ^ 2 * m ^ 2) = -((1 + b ^ 2 * m * s) * (H + b ^ 2 * m * z) + b ^ 2 * z * u * (1 + b ^ 2 * m ^ 2)) := by ring
    rw [e, neg_div]; exact neg_le_neg ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · have e : (b ^ 2 * m * -s - 1) * (H + b ^ 2 * m * z) - b ^ 2 * z * u * (1 + b ^ 2 * m ^ 2) = -((1 + b ^ 2 * m * s) * (H + b ^ 2 * m * z) + b ^ 2 * z * u * (1 + b ^ 2 * m ^ 2)) := by ring
    rw [e, neg_div]; have := div_pos N0 HP; linarith
  · rw [← hU, ← div_le_iff₀ HD]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem Nin.right (h : Nin b u a t m z M) (u0 : u ≠ 0) (uz : 1 + u * z ≠ 0) (t0 : 0 < t) : False := by
  have m0 := h.2.2.1.2.1
  have z0 := h.2.2.1.2.2.1
  rcases lt_or_gt_of_ne u0 with s | s
  · rcases lt_or_gt_of_ne z0 with r | r
    · exact h.mirror.left (neg_pos.2 s) t0 (neg_pos.2 r)
    · exact h.cross s t0 r uz
  · rcases lt_or_gt_of_ne h.ut with r | r
    · rcases lt_or_gt_of_ne m0 with q | q
      · have h' : Nin b u a t (- -m) z M := by rw [neg_neg]; exact h
        exact h'.far_neg s r (neg_pos.2 q)
      · exact h.far_pos s r q
    · rcases lt_or_gt_of_ne m0 with q | q
      · have h' : Nin b u a t (- -m) z M := by rw [neg_neg]; exact h
        exact h'.near_neg t0 r (neg_pos.2 q)
      · exact h.near_pos t0 r q

theorem Nin.false (h : Nin b u a t m z M) (u0 : u ≠ 0) (uz : 1 + u * z ≠ 0) : False := by
  rcases lt_or_gt_of_ne h.2.2.1.1 with s | s
  · exact h.mirror.right (neg_ne_zero.2 u0) (by rw [neg_mul_neg]; exact uz) (neg_pos.2 s)
  · exact h.right u0 uz s

/-- **Type 9 of 064q is impossible** (064zn, 064zn1, 064zzj, 064zzl): `R(A,B,D)`, `R(B,A,E)`, `R(C,A,E)`. -/
theorem type_nine {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ single z ax)
    (rA : R x (z 0) (z 1) (z 3)) (rB : R x (z 1) (z 0) (z 4)) (rC : R x (z 2) (z 0) (z 4)) : False := by
  obtain ⟨y, b, p, q, d, e, f, a, same, k', hb, hd, a0, eq, y0, y1, y2, y3, y4, fA, fB, fC⟩ := front k rA
  have rB' := (same _ _ _).2 rB
  have rC' := (same _ _ _).2 rC
  unfold R at rB' rC'
  rw [y0, y1, y4, ip3, ip3, ip3, ip3] at rB'
  rw [y0, y2, y4, ip3, ip3, ip3, ip3] at rC'
  have eb : e = b := by refine mul_left_cancel₀ hb.ne' ?_; linarith
  rw [eb] at rC' y4
  have pq : p ^ 2 + q ^ 2 = b * p + q * f := by linarith
  have q0 : q ≠ 0 := by
    rintro rfl
    have : p * (p - b) = 0 := by linarith
    rcases mul_eq_zero.1 this with r | r
    · rw [r] at y2; exact k'.sys.rays.not_parallel (z 0) (z 2) (k'.inj _ _ (by decide)) 1 (by rw [y0, y2, one_smul])
    · rw [sub_eq_zero.1 r] at y2; exact k'.sys.rays.not_parallel (z 1) (z 2) (k'.inj _ _ (by decide)) 1 (by rw [y1, y2, one_smul])
  have f0 : f ≠ 0 := by
    rintro rfl; exact k'.sys.rays.not_parallel (z 1) (z 4) (k'.inj _ _ (by decide)) 1 (by rw [y1, y4, one_smul])
  by_cases p0 : p = 0
  · -- the word `R(A,B,C)`: type 0
    have k2 := k.perm (pat' := single) (σ := ![0, 1, 2, 4, 3]) (τ := ![0, 1, 2]) (by decide) (by decide) (by decide) (by decide)
    refine type_zero k2 ?_ rB rC
    change R x (z 0) (z 1) (z 2)
    rw [← same]; unfold R; rw [y0, y1, y2, ip3, ip3, ip3, ip3, p0]; ring
  by_cases pb : p = b
  · -- the word `R(B,A,C)`: type 3 with A and B exchanged
    have k2 := k.perm (pat' := single) (σ := ![1, 0, 2, 3, 4]) (τ := ![1, 0, 2]) (by decide) (by decide) (by decide) (by decide)
    refine SecondInterior.type_three k2 ?_ rA rC
    change R x (z 1) (z 0) (z 2)
    rw [← same]; unfold R; rw [y0, y1, y2, ip3, ip3, ip3, ip3, pb]; ring
  obtain ⟨w, k2, w5, w3⟩ := FirstTypes.rescale k' (fun n => if n = 2 then 1 / q else 1) (fun n => by split_ifs; exacts [one_div_ne_zero q0, one_ne_zero])
  have hm : b ^ 2 * ((-(f / b) - p / q) * (-1 / (b * q))) = 1 + (p / q) ^ 2 := by field_simp; linarith
  have h : Nin b (p / q) a (-1 / (b * q)) (-(d / b)) (-(f / b)) (-(f / b) - p / q) := by
    refine ⟨hb, a0, ⟨div_ne_zero (by norm_num) (mul_ne_zero hb.ne' q0), neg_ne_zero.2 (div_ne_zero hd.ne' hb.ne'), neg_ne_zero.2 (div_ne_zero f0 hb.ne'), fun n => ?_⟩, by field_simp; linarith, hm, by ring, V, w, F, t₀, z, ax, k2, ?_, ?_, ?_, ?_, ?_, by rw [w3]; exact fA, by rw [w3]; exact fB, by rw [w3]; exact fC⟩
    · rw [n, zero_mul, mul_zero] at hm; have := sq_nonneg (p / q); linarith
    · rw [w5]; simp [y0]
    · rw [w5]; simp [y1]
    · rw [w5]; simp only [ite_true, y2, smv]; exact v3 (by field_simp) (by field_simp) (by field_simp)
    · rw [w5, y3]; simp only [show ¬(3 : Fin 5) = 2 by decide, ite_false, one_smul]; exact v3 rfl rfl (by field_simp)
    · rw [w5, y4]; simp only [show ¬(4 : Fin 5) = 2 by decide, ite_false, one_smul]; exact v3 rfl rfl (by field_simp)
  refine h.false (div_ne_zero p0 q0) fun n => ?_
  have i1 : b * q = p * f := by field_simp at n; linarith
  have i2 : (p - b) * (p ^ 2 + q ^ 2) = 0 := by linear_combination p * pq - q * i1
  rcases mul_eq_zero.1 i2 with r | r
  · exact pb (sub_eq_zero.1 r)
  · have := pow_pos (abs_pos.2 q0) 2; rw [sq_abs] at this; have := sq_nonneg p; linarith

end SecondReturn
