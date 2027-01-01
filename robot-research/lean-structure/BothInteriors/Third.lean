import BothInteriors.Meeting
import SamePairTwice.Like

/-! # Type 10: dropping A, D, E (064zr, section 3; 064zr1), and the end of 064zr -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice

namespace BothInteriors

variable {b u a t m z : ℝ}

/-- **Drop D, A, E**, axis of `A`, `t = -T`. -/
theorem Ten.dae {n T : ℝ} (h : Ten b u a (-T) (-n) z) (T0 : 0 < T) (w0 : 0 < u - b ^ 2 * T) (n0 : 0 < n) (nu : n < u) (a1 : u < a) (nzz : b ^ 2 * (n * z) < 1) (nT : b ^ 2 * (n * T) < 1) (nK : n * (1 + b ^ 2) < b ^ 2 * z) (zg : n * (u + T) < u * z) (un : u < z + n) : False := by
  obtain ⟨hb, a0, -, ht, hm, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, fA, -, -⟩ := h
  have b2 : 0 < b ^ 2 := by positivity
  have u0 : 0 < u := n0.trans nu
  have a0 : 0 < a := u0.trans a1
  have z0 : 0 < z := by
    refine pos_of_mul_pos_right (?_ : 0 < b ^ 2 * z) b2.le; exact (by positivity : 0 < n * (1 + b ^ 2)).trans nK
  have nz' : n < z := by
    refine lt_of_mul_lt_mul_left (?_ : b ^ 2 * n < b ^ 2 * z) b2.le; linarith
  obtain ⟨V, hV⟩ : ∃ V, V = 1 + b ^ 2 * n ^ 2 := ⟨_, rfl⟩
  have V1 : 1 < V := by rw [hV]; have : 0 < b ^ 2 * n ^ 2 := by positivity
                        linarith
  have V0 : 0 < V := by linarith
  have s0 : 0 < n + z := by linarith
  have H0 : 0 < 1 + b ^ 2 := by positivity
  obtain ⟨U, hU⟩ : ∃ U, U = 1 + b ^ 2 + b ^ 2 * z ^ 2 := ⟨_, rfl⟩
  have U0 : 0 < U := by rw [hU]; positivity
  obtain ⟨p, hp⟩ : ∃ p, p = u - b ^ 2 * T + b ^ 2 * z + b ^ 2 * (u * z ^ 2) := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; positivity
  obtain ⟨r, hr⟩ : ∃ r, r = 1 + b ^ 2 + b ^ 2 * (z * (u + T)) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; have : 0 < u + T := by linarith
                        positivity
  obtain ⟨w, hw⟩ : ∃ w, w = U * T - (u + T - z) := ⟨_, rfl⟩
  have rn : n * r < p := by
    have := mul_lt_mul_of_pos_left zg (mul_pos b2 z0); rw [hr, hp]; linarith
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = V / (n + z) := ⟨_, rfl⟩
  have γ0 : 0 < γ := by rw [hγ]; positivity
  have gE : (!₂[γ, γ * b, -(γ * (b * z))] : E) = γ • !₂[1, b, -(b * z)] := by rw [smv]; exact v3 (by ring) (by ring) (by ring)
  have pB : pj (!₂[γ, γ * b, -(γ * (b * z))] : E) (y (q 1)) = (γ ^ 2 * (b * z)) • !₂[b * z, b ^ 2 * z, 1 + b ^ 2] := by
    rw [gE, UnequalIntervals.pjs, y1, pj3, smv, smv]; exact v3 (by ring) (by ring) (by ring)
  have pC : pj (!₂[γ, γ * b, -(γ * (b * z))] : E) (y (q 2)) = (γ ^ 2) • !₂[b * w, p, r] := by
    rw [gE, UnequalIntervals.pjs, y2, pj3, smv, smv, hw, hp, hr, hU]; exact v3 (by ring) (by ring) (by ring)
  have two : ∀ p : Fin 5, p ≠ 3 → p ≠ 0 → p ≠ 4 → p = 1 ∨ p = 2 := by decide
  obtain ⟨β, hβ⟩ : ∃ β, β = max (1 / n * (n / u)) (max (1 / z) (max ((1 + b ^ 2) / (b ^ 2 * z)) (r / p))) := ⟨_, rfl⟩
  have β1 : 1 / u ≤ β := by rw [hβ]; refine le_trans (le_of_eq (by field_simp)) (le_max_left _ _)
  have β2 : 1 / z ≤ β := by rw [hβ]; exact (le_max_left _ _).trans (le_max_right _ _)
  have β3 : (1 + b ^ 2) / (b ^ 2 * z) ≤ β := by rw [hβ]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have β4 : r / p ≤ β := by rw [hβ]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have β0 : 0 < β := (by positivity : 0 < 1 / u).trans_le β1
  have βn : β * n < 1 := by
    rw [hβ]; refine max_lt' ?_ (max_lt' ?_ (max_lt' ?_ ?_))
    · have : 1 / n * (n / u) * n = n / u := by field_simp
      rw [this, div_lt_one u0]; exact nu
    · rw [one_div_mul_eq_div, div_lt_one z0]; exact nz'
    · rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; linarith
    · rw [div_mul_eq_mul_div, div_lt_one p0]; linarith
  have Vβ : ∀ s, s ≤ β → -(V * β) ≤ -(V * s) := fun s hs => neg_le_neg (mul_le_mul_of_nonneg_left hs V0.le)
  have Vβ0 : 0 ≤ V * β := by positivity
  -- the bound in the plane of D
  obtain ⟨α, hα⟩ : ∃ α, α = max β ((r - b ^ 2 * (n * w)) / p) := ⟨_, rfl⟩
  have α1 : β ≤ α := by rw [hα]; exact le_max_left _ _
  have α2 : (r - b ^ 2 * (n * w)) / p ≤ α := by rw [hα]; exact le_max_right _ _
  have α0 : 0 < α := β0.trans_le α1
  have αn : α * n < V := by
    rw [hα]; refine max_lt' (by linarith) ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ p0]
    have i1 : -w ≤ p := by
      have : 0 < b ^ 2 * z + b ^ 2 * (u * z ^ 2) + z + T * (b ^ 2 * z ^ 2) := by positivity
      rw [hw, hp, hU]; linarith
    have i2 := mul_le_mul_of_nonneg_left i1 (by positivity : 0 ≤ b ^ 2 * n ^ 2)
    rw [hV]; linarith
  have wp : b ^ 2 * w ≤ p := by
    have e : p - b ^ 2 * w = (u - b ^ 2 * T) * U := by rw [hp, hw, hU]; ring
    have := mul_pos w0 U0; linarith
  have inn : ∀ p', p' ≠ 3 → p' ≠ 0 → p' ≠ 4 → UnequalIntervals.InF !₂[1, 0, b * n] !₂[0, b, 0] !₂[b ^ 2 * n, 0, -b] (n * b ^ 2) α (V * β) n 0 (y (q p')) ∧ UnequalIntervals.InF !₂[1, 0, b * n] !₂[0, b, 0] !₂[b ^ 2 * n, 0, -b] (n * b ^ 2) α (V * β) n 0 (pj !₂[γ, γ * b, -(γ * (b * z))] (y (q p'))) := fun p' h1 h2 h3 => by
    rcases two p' h1 h2 h3 with rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [y1]
        exact inF' (b ^ 2) 1 n (1 / b ^ 2) n 0 b2.ne' one_ne_zero (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; field_simp; ring) (by ring) (by field_simp; ring) (by linarith) le_rfl (by linarith) le_rfl
      · rw [pB]
        refine inF' (γ ^ 2 * (b * z) * b) (b ^ 2 * z) (b ^ 2 * (n * z) - (1 + b ^ 2)) (z + n * (1 + b ^ 2)) (n - (1 + b ^ 2) / (b ^ 2 * z)) (-(V * ((1 + b ^ 2) / (b ^ 2 * z)))) (by positivity) (by positivity) (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by field_simp) (by rw [hV]; field_simp; ring)
          (by linarith) (by have : 0 < (1 + b ^ 2) / (b ^ 2 * z) := by positivity
                            linarith) (Vβ _ β3) (neg_nonpos.2 (by positivity))
    · refine ⟨?_, ?_⟩
      · rw [y2]
        have i1 : 0 < (1 - b ^ 2 * (n * T)) / u := div_pos (by linarith) u0
        have i2 : (1 - b ^ 2 * (n * T)) / u ≤ 1 / u := div_le_div_of_nonneg_right (by have : 0 < b ^ 2 * (n * T) := by positivity
                                                                                      linarith) u0.le
        exact inF' b u (b ^ 2 * (n * T) - 1) (T + n) (-((1 - b ^ 2 * (n * T)) / u)) (-(V * (1 / u))) hb.ne' u0.ne' (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring) (by field_simp; ring) (by rw [hV]; field_simp; ring)
          (by linarith) (by linarith) (Vβ _ β1) (neg_nonpos.2 (by positivity))
      · rw [pC]
        refine inF' (γ ^ 2 * b) p (b ^ 2 * (n * w) - r) (w + n * r) (-((r - b ^ 2 * (n * w)) / p)) (-(V * (r / p))) (by positivity) p0.ne' (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by field_simp; ring) (by rw [hV]; field_simp; ring)
          (neg_le_neg α2) ?_ (Vβ _ β4) (neg_nonpos.2 (by positivity))
        rw [← neg_div, div_le_iff₀ p0]; have := mul_le_mul_of_nonneg_left wp n0.le; linarith
  have sgn : ∀ p' s, p' ≠ 3 → p' ≠ 0 → p' ≠ 4 → s ≠ 3 → s ≠ 0 → s ≠ 4 → p' < s → 0 < ⟪pj !₂[γ, γ * b, -(γ * (b * z))] (y (q p')), !₂[0, b, 0]⟫_ℝ * ⟪pj !₂[γ, γ * b, -(γ * (b * z))] (y (q s)), !₂[0, b, 0]⟫_ℝ * ⟪pj !₂[γ, γ * b, -(γ * (b * z))] (y (q p')), y (q s)⟫_ℝ := fun p' s h1 h2 h3 r1 r2 r3 pr => by
    rcases two p' h1 h2 h3 with rfl | rfl <;> rcases two s r1 r2 r3 with rfl | rfl
    · exact (lt_irrefl _ pr).elim
    · rw [pB, pC, y2]; simp only [smv, ip3]
      have i3 : 0 < (γ ^ 2 * (b * z)) ^ 2 * γ ^ 2 * b ^ 2 * (b ^ 2 * z) * p * (b ^ 2 * (z * T) + b ^ 2 * (z * u) + (1 + b ^ 2)) := by positivity
      refine lt_of_lt_of_eq i3 (by ring)
    · exact absurd pr (by decide)
    · exact (lt_irrefl _ pr).elim
  have E2 : ⟪(!₂[0, b, 0] : E), !₂[0, b, 0]⟫_ℝ = b ^ 2 := by rw [ip3]; ring
  have E1 : ⟪(!₂[1, 0, b * n] : E), !₂[1, 0, b * n]⟫_ℝ = V := by rw [ip3, hV]; ring
  have E3 : ⟪(!₂[b ^ 2 * n, 0, -b] : E), !₂[b ^ 2 * n, 0, -b]⟫_ℝ = b ^ 2 * V := by rw [ip3, hV]; ring
  have s1 : 1 + n * (n * b ^ 2) = V := by rw [hV]; ring
  have q0 : 0 < 1 - b ^ 2 * (n * z) := by linarith [nzz]
  have h1T : 1 - n * ((1 - b ^ 2 * (n * z)) / (n + z)) = z * V / (n + z) := by rw [hV]; field_simp; ring
  have zV : 0 < z * V / (n + z) := by positivity
  have gg : (!₂[γ, γ * b, -(γ * (b * z))] : E) = ((1 - b ^ 2 * (n * z)) / (n + z)) • !₂[1, 0, b * n] + γ • !₂[0, b, 0] + !₂[b ^ 2 * n, 0, -b] := by
    rw [smv, smv, ad3, ad3, hγ, hV]; exact v3 (by field_simp; ring) (by ring) (by field_simp; ring)
  have hA : y (q 0) = (1 / V) • (!₂[1, 0, b * n] + n • !₂[b ^ 2 * n, 0, -b]) := by
    rw [y0, smv, ad3, smv]; refine v3 ?_ ?_ ?_
    · field_simp; rw [hV]; ring
    · ring
    · ring
  have hE : y (q 4) = (1 / γ) • !₂[γ, γ * b, -(γ * (b * z))] := by rw [y4, smv]; exact v3 (by field_simp) (by field_simp) (by field_simp)
  have VV : 0 < V * (b ^ 2 * V) := by positivity
  refine UnequalIntervals.unequal k (m := 3) (n := 0) (o := 4) (by decide) (by decide) (by decide) (j := 0) (by decide) (nz (Or.inl one_ne_zero)) (nz (Or.inr (Or.inl hb.ne'))) (nz (Or.inr (Or.inr (neg_ne_zero.2 hb.ne')))) (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring)
    one_ne_zero (one_div_ne_zero V0.ne') (one_div_ne_zero γ0.ne') (by rw [y3, one_smul]; exact v3 rfl rfl (by ring)) hA gg hE (by rw [E1, E3]; ring) n0.le (div_nonneg q0.le s0.le) γ0.le (by linarith) α0.le n0.le le_rfl ?_ ?_ ?_ ?_ ?_
    !₂[0, a, 1] fA ?_ (Or.inr ⟨by rw [ip3, ip3]; ring, ?_, ?_⟩) inn sgn
  · rw [s1, h1T, hγ]
    have e : V / (n + z) * V = V * (1 / z) * (z * V / (n + z)) := by field_simp
    rw [e]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left β2 V0.le) zV.le
  · rw [E2, E3]; have := mul_lt_mul_of_pos_right αn b2; linarith
  · rw [mul_zero, zero_mul, s1, E3]; exact VV
  · rw [E2, E3, s1]
    have i1 := mul_lt_mul_of_pos_right βn (mul_pos V0 b2); have i2 := mul_lt_mul_of_pos_right V1 (mul_pos V0 b2); linarith
  · rw [mul_zero, zero_mul, s1, E3]; exact VV
  · rw [ip3]; have := mul_ne_zero a0.ne' hb.ne'; intro e; apply this; linarith
  · rw [ip3, ip3, ip3]
    have i1 : a ≤ β * a ^ 2 := by
      have j1 := mul_le_mul_of_nonneg_right β1 (sq_nonneg a)
      refine le_trans ?_ j1; rw [one_div_mul_eq_div, le_div_iff₀ u0]; have := mul_le_mul_of_nonneg_left a1.le a0.le; linarith
    have := mul_le_mul_of_nonneg_left i1 (mul_pos V0 b2).le
    have e : (0 * (b ^ 2 * n) + a * 0 + 1 * -b - n * b ^ 2 * (0 * 1 + a * 0 + 1 * (b * n))) * (0 * 0 + a * b + 1 * 0) = -(V * b ^ 2 * a) := by rw [hV]; ring
    rw [e]; linarith
  · rw [ip3, ip3, ip3]
    have e : (0 * (b ^ 2 * n) + a * 0 + 1 * -b - n * b ^ 2 * (0 * 1 + a * 0 + 1 * (b * n))) * (0 * 0 + a * b + 1 * 0) = -(V * b ^ 2 * a) := by rw [hV]; ring
    rw [e, zero_mul]; have : 0 < V * b ^ 2 * a := by positivity
    linarith

/-- `u² < ...`: the axes give `4 T (u + T) ≤ 1`. -/
theorem four {T : ℝ} (ht : T * (1 + a ^ 2) = a - u) : 4 * (T * (u + T)) ≤ 1 := by
  have : 4 * T * (T * (1 + a ^ 2)) = 4 * T * (a - u) := by rw [ht]
  have := sq_nonneg (2 * T * a - 1); linarith

/-- The stars A, D when `0 < Q ≤ 1/u` and `a > u`. -/
theorem Ten.ad_short {n : ℝ} (h : Ten b u a t (-n) z) (u0 : 0 < u) (au : u < a) (n0 : 0 < n) (t0 : t ≤ 0) (nT : 0 ≤ 1 + b ^ 2 * (n * t)) (zu : z < u) (n1 : max n (n + z) < u * (1 + b ^ 2 * n ^ 2)) (nd : n * -z < 1 + b ^ 2 * n ^ 2) : False := by
  have b2 : 0 < b ^ 2 := by have := h.1; positivity
  obtain ⟨V, hV⟩ : ∃ V, V = 1 + b ^ 2 * n ^ 2 := ⟨_, rfl⟩
  have hv : 1 + b ^ 2 * (-n) ^ 2 = V := by rw [hV]; ring
  have V1 : 1 < V := by rw [hV]; have : 0 < b ^ 2 * n ^ 2 := by positivity
                        linarith
  rw [← hV] at n1 nd
  have iu : 0 < 1 / u := by positivity
  have ia : 1 / a < 1 / u := one_div_lt_one_div_of_lt u0 au
  have ia0 : 0 < 1 / a := one_div_pos.2 (u0.trans au)
  have Q0 : 0 ≤ (1 - b ^ 2 * -n * t) / u := div_nonneg (by linarith) u0.le
  have Q1 : (1 - b ^ 2 * -n * t) / u ≤ 1 / u := div_le_div_of_nonneg_right (by have := mul_nonneg (mul_pos b2 n0).le (neg_nonneg.2 t0); linarith) u0.le
  have l1 := le_max_left (1 / u) (-z)
  have l2 := le_max_right (1 / u) (-z)
  have l0 := iu.trans_le l1
  have m1 := le_max_left n (n + z)
  have m2 := le_max_right n (n + z)
  have nu : max n (n + z) * (1 / u) < V := by rw [mul_one_div, div_lt_iff₀ u0]; linarith
  have key : max n (n + z) * max (1 / u) (-z) < V := by
    refine lt_max' nu ?_
    rcases le_or_gt 0 z with s | s
    · have := mul_nonneg (n0.le.trans m1) s; linarith
    · rw [max_eq_left (by linarith)]; exact nd
  have k1 : max 0 z * max (1 / u) (-z) < 1 := by
    rcases le_or_gt 0 z with s | s
    · rw [max_eq_right s, max_eq_left (by linarith), mul_one_div, div_lt_one u0]; exact zu
    · rw [max_eq_left s.le, zero_mul]; exact one_pos
  have k0 := le_max_left 0 z
  have k2 := le_max_right 0 z
  refine h.ad u0.ne' (max (1 / u) (-z)) (max 0 z) (max (1 / u) (-z)) (max n (n + z)) l0.le l0.le k0 (by linarith) (by linarith) (by linarith) l1 (by linarith) (by linarith) (by linarith) l2 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) k1 ?_ ?_ ?_ <;> rw [hv]
  · exact key
  · linarith
  · exact key

/-- Between the thresholds, `0 < z < g` (064zr, section 3). -/
theorem Ten.middle {n T : ℝ} (h : Ten b u a (-T) (-n) z) (u0 : 0 < u) (T0 : 0 < T) (w0 : 0 < u - b ^ 2 * T) (n0 : 0 < n) (z0 : 0 < z) (zg : z < u + T) (P0 : 0 < n * (u ^ 2 + b ^ 2 * T ^ 2) - T) : False := by
  have b2 : 0 < b ^ 2 := by have := h.1; positivity
  have ht := h.2.2.2.1
  have hm := h.2.2.2.2.1
  have g0 : 0 < u + T := by linarith
  have ht' : T * (1 + a ^ 2) = a - u := by linear_combination (-1 : ℝ) * ht
  have Tg := four ht'
  have au : u < a := by have := mul_pos T0 (by positivity : 0 < 1 + a ^ 2); linarith
  have uT : 4 * (T * u) < 1 := by have := mul_pos T0 T0; linarith
  by_cases W : 0 < n ^ 2 * (1 + u * (u - b ^ 2 * T)) + (n - u) * T
  · exact h.cd_middle u0 T0 w0 n0 z0 Tg P0 W
  have W := not_lt.1 W
  have W1 : 0 < n ^ 2 * (u * (u - b ^ 2 * T)) := by positivity
  have nu : n < u := by
    refine sub_pos.1 (pos_of_mul_pos_left (?_ : 0 < (u - n) * T) T0.le); have := pow_pos n0 2; linarith
  have un0 : 0 < u - n := sub_pos.2 nu
  have ng : 1 < b ^ 2 * (n * (u + T)) := by
    have i := mul_pos (mul_pos b2 P0) (sub_pos.2 zg)
    have Z0 : 0 < 1 + u ^ 2 + b ^ 2 * T ^ 2 := by positivity
    refine lt_of_mul_lt_mul_right (?_ : _ * (1 + u ^ 2 + b ^ 2 * T ^ 2) < _ * (1 + u ^ 2 + b ^ 2 * T ^ 2)) Z0.le
    linarith
  have ng' : b ^ 2 * (n * (u + T)) < 1 + u * (u - b ^ 2 * T) := by have := mul_pos b2 (mul_pos z0 P0); linarith
  have nT : b ^ 2 * (n * T) < 1 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (u + T) < _ * (u + T)) g0.le
    have i1 := mul_lt_mul_of_pos_right ng' T0
    have i2 := mul_lt_mul_of_pos_right (by linarith : T * u < 1) u0
    have : 0 < b ^ 2 * (u * T ^ 2) := by positivity
    linarith
  have nz : b ^ 2 * (n * z) < 1 := by
    have Z0 : 0 < 1 + u ^ 2 + b ^ 2 * T ^ 2 := by positivity
    have i := mul_pos (mul_pos b2 (by linarith : 0 < n + T)) (sub_pos.2 zg)
    refine lt_of_mul_lt_mul_right (?_ : _ * (1 + u ^ 2 + b ^ 2 * T ^ 2) < _ * (1 + u ^ 2 + b ^ 2 * T ^ 2)) Z0.le
    linarith
  have unn : 0 < u * (b ^ 2 * n ^ 2) := by positivity
  by_cases c : n + z < u * (1 + b ^ 2 * n ^ 2)
  · refine h.ad_short u0 au n0 (by linarith) (by linarith) ?_ (max_lt (by linarith) c) (by have := mul_pos n0 z0; have : 0 < b ^ 2 * n ^ 2 := by positivity
                                                                                           linarith)
    by_contra d; have d := not_lt.1 d
    have i1 := mul_le_mul_of_nonneg_left d (mul_pos b2 n0).le
    have i2 := mul_lt_mul_of_pos_left (by linarith : b ^ 2 * n * u < 1) n0
    linarith
  have c := not_lt.1 c
  have n2 : n ^ 2 ≤ (u - n) * T := by linarith
  -- `z > u - n T / g`
  have z1 : n * u < (z + n - u) * (u + T) := by
    have i1 := mul_le_mul_of_nonneg_right c g0.le
    have i2 := mul_lt_mul_of_pos_right ng (mul_pos u0 n0)
    linarith
  have nn : n < (u - n) * (u * (u + T)) := by
    refine lt_of_mul_lt_mul_right (?_ : _ * n < _ * n) n0.le
    have i1 : T < u * (n * (u + T)) := by
      refine lt_of_mul_lt_mul_left (?_ : b ^ 2 * _ < b ^ 2 * _) b2.le
      have := mul_lt_mul_of_pos_left ng u0; linarith
    have := mul_lt_mul_of_pos_left i1 un0; linarith
  have j1 := mul_lt_mul_of_pos_right nn T0
  have j2 := mul_le_mul_of_nonneg_left Tg (mul_pos un0 u0).le
  have j3 := mul_le_mul_of_nonneg_left Tg un0.le
  refine h.dae T0 w0 n0 nu au nz nT ?_ ?_ (by linarith)
  · -- `n H < R z`
    have i1 : n ^ 2 * (u + T) < z - n := by
      refine lt_of_mul_lt_mul_right (?_ : _ * (u + T) < _ * (u + T)) g0.le
      have k1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right n2 g0.le) g0.le
      have k2 := mul_le_mul_of_nonneg_right j3 g0.le
      have k3 : (u - n) * (u * T) * (u + T) * 4 ≤ (u - n) * (u + T) := by
        have := mul_le_mul_of_nonneg_right uT.le (mul_pos un0 g0).le; linarith
      have k4 := mul_pos un0 g0
      linarith
    have i2 := mul_lt_mul_of_pos_left i1 b2
    have i3 := mul_lt_mul_of_pos_left ng n0
    linarith
  · refine lt_of_mul_lt_mul_right (?_ : _ * (u + T) < _ * (u + T)) g0.le
    have k1 := mul_lt_mul_of_pos_left z1 u0
    have k2 := mul_lt_mul_of_pos_right nn (by positivity : 0 < T * (2 * u + T))
    have k3 := mul_le_mul_of_nonneg_left (by have := mul_pos T0 T0; linarith : T * (2 * u + T) ≤ 1 / 2) (mul_pos (mul_pos un0 u0) g0).le
    have k4 := mul_pos (mul_pos un0 u0) g0
    linarith

/-- `z < 0` above the last threshold (064zr, section 4). -/
theorem Ten.high {n T d : ℝ} (h : Ten b u a (-T) (-n) (-d)) (u0 : 0 < u) (T0 : 0 < T) (w0 : 0 < u - b ^ 2 * T) (n0 : 0 < n) (d0 : 0 < d) (P0 : 0 < n * (u ^ 2 + b ^ 2 * T ^ 2) - T) : False := by
  have hb := h.1
  have b2 : 0 < b ^ 2 := by positivity
  have ht := h.2.2.2.1
  have hm := h.2.2.2.2.1
  have g0 : 0 < u + T := by linarith
  have ht' : T * (1 + a ^ 2) = a - u := by linear_combination (-1 : ℝ) * ht
  have Tg := four ht'
  have au : u < a := by have := mul_pos T0 (by positivity : 0 < 1 + a ^ 2); linarith
  have uT : 4 * (T * u) < 1 := by have := mul_pos T0 T0; linarith
  have ng : 1 + u * (u - b ^ 2 * T) < b ^ 2 * (n * (u + T)) := by have := mul_pos b2 (mul_pos d0 P0); linarith
  have uw := mul_pos u0 w0
  have H0 : 0 < 1 + b ^ 2 := by positivity
  have nn2 : 0 < b ^ 2 * n ^ 2 := by positivity
  have b2T : b ^ 2 * T * T < u * T := by have := mul_lt_mul_of_pos_right (by linarith : b ^ 2 * T < u) T0; linarith
  have short : n * (1 + b ^ 2) ≤ u → False := fun nu => by
    have nT : b ^ 2 * (n * T) < 1 := by
      have := mul_le_mul_of_nonneg_right nu T0.le; have := mul_pos n0 T0; linarith
    have nb := mul_pos n0 b2
    refine h.ad_short u0 au n0 (by linarith) (by linarith) (by linarith) (by rw [max_eq_left (by linarith)]; have := mul_pos u0 nn2; linarith) ?_
    rw [neg_neg]
    -- `d Y < g`, `n g < Y`
    have W0 : 0 < u ^ 2 + b ^ 2 * T ^ 2 := by positivity
    have i1 : d * (u ^ 2 + b ^ 2 * T ^ 2) < u + T := by
      refine lt_of_mul_lt_mul_left (?_ : (b ^ 2 * (n * (u ^ 2 + b ^ 2 * T ^ 2) - T)) * _ < (b ^ 2 * (n * (u ^ 2 + b ^ 2 * T ^ 2) - T)) * _) (mul_pos b2 P0).le
      have e : (b ^ 2 * (n * (u ^ 2 + b ^ 2 * T ^ 2) - T)) * (u + T - d * (u ^ 2 + b ^ 2 * T ^ 2)) = u * (u - b ^ 2 * T) * (1 + (u ^ 2 + b ^ 2 * T ^ 2)) := by linear_combination (-(u ^ 2 + b ^ 2 * T ^ 2)) * hm
      have : 0 < u * (u - b ^ 2 * T) * (1 + (u ^ 2 + b ^ 2 * T ^ 2)) := by positivity
      linarith
    have i2 : n * (u + T) ≤ u ^ 2 + b ^ 2 * T ^ 2 := by
      -- `n g H ≤ u g`, `H < u g H - ...`
      have j1 := mul_le_mul_of_nonneg_right nu g0.le
      have j2 : 1 + b ^ 2 ≤ b ^ 2 * (u * (u + T)) := by
        have k1 := mul_lt_mul_of_pos_right ng H0
        have k2 := mul_le_mul_of_nonneg_left j1 b2.le
        have : 0 < u * (u - b ^ 2 * T) * (1 + b ^ 2) := by positivity
        linarith
      refine le_of_mul_le_mul_right (?_ : _ * (1 + b ^ 2) ≤ _ * (1 + b ^ 2)) H0
      have : 0 < b ^ 2 * T ^ 2 * (1 + b ^ 2) := by positivity
      have j3 := mul_lt_mul_of_pos_left uT b2
      linarith
    refine lt_of_mul_lt_mul_right (?_ : _ * (u ^ 2 + b ^ 2 * T ^ 2) < _ * (u ^ 2 + b ^ 2 * T ^ 2)) W0.le
    have i3 := mul_lt_mul_of_pos_left i1 n0
    have : 0 < b ^ 2 * n ^ 2 * (u ^ 2 + b ^ 2 * T ^ 2) := by positivity
    linarith
  by_cases s1 : n * (1 + b ^ 2) ≤ u
  · exact short s1
  have s1 := not_le.1 s1
  by_cases s2 : 1 < n * d * (1 + b ^ 2)
  · have id : 0 < 1 / d := by positivity
    have im : 0 < 1 / n := by positivity
    have iz : -1 / -d = 1 / d := by rw [neg_div_neg_eq]
    have imn : 1 / -n = -(1 / n) := by rw [div_neg]
    refine h.ab (max u (1 / d)) 0 (b ^ 2 * -T + u) (1 / n) (u0.le.trans (le_max_left _ _)) (by linarith) le_rfl im.le (by linarith) (le_max_left _ _) (by linarith) le_rfl (by rw [imn]) (by rw [imn]; linarith) (by rw [iz]; linarith) (by rw [iz]; exact le_max_right _ _) (by rw [zero_mul]; exact one_pos) ?_ (by rw [zero_mul]; exact H0) ?_
    · rw [one_div_mul_eq_div, div_lt_iff₀ n0]; have := mul_pos b2 T0; linarith
    · refine lt_max' ?_ ?_
      · rw [one_div_mul_eq_div, div_lt_iff₀ n0]; linarith
      · rw [div_mul_div_comm, one_mul, div_lt_iff₀ (mul_pos n0 d0)]; linarith
  have s2 := not_lt.1 s2
  -- `n g - X ≤ (n Y - T) / (n H)`
  have s3 : n * (1 + b ^ 2) * (b ^ 2 * (n * (u + T)) - (1 + u * (u - b ^ 2 * T))) ≤ b ^ 2 * (n * (u ^ 2 + b ^ 2 * T ^ 2) - T) := by
    have e : b ^ 2 * (n * (u + T)) - (1 + u * (u - b ^ 2 * T)) = b ^ 2 * (d * (n * (u ^ 2 + b ^ 2 * T ^ 2) - T)) := by linear_combination (-1 : ℝ) * hm
    have := mul_le_mul_of_nonneg_right s2 (mul_pos b2 P0).le
    rw [e]; linarith
  have nT : b ^ 2 * (n * T) < 1 := by
    by_contra c; have c := not_lt.1 c
    have i1 : 1 + b ^ 2 ≤ n * (1 + b ^ 2) * (b ^ 2 * T) := by have := mul_le_mul_of_nonneg_right c H0.le; linarith
    have i2 : n * (1 + b ^ 2) * (b ^ 2 * (n * u) - u * (u - b ^ 2 * T)) ≤ b ^ 2 * n * (u ^ 2 + b ^ 2 * T ^ 2) := by
      have := mul_le_mul_of_nonneg_left c (mul_pos n0 H0).le; have := mul_pos b2 T0; linarith
    have i3 : (1 + b ^ 2) * (b ^ 2 * (n * u) - u * (u - b ^ 2 * T)) ≤ b ^ 2 * (u ^ 2 + b ^ 2 * T ^ 2) := by
      refine le_of_mul_le_mul_left (?_ : n * _ ≤ n * _) n0; linarith
    have i4 := mul_le_mul_of_nonneg_right i3 T0.le
    have i5 := mul_le_mul_of_nonneg_left c (mul_pos u0 H0).le
    have i6 : b ^ 2 * (b ^ 2 * T ^ 2) * T ≤ b ^ 2 * (u * T) * T := by
      have := mul_le_mul_of_nonneg_left b2T.le (mul_pos b2 T0).le; linarith
    have i7 := mul_lt_mul_of_pos_left uT u0
    have i8 := mul_lt_mul_of_pos_left i7 b2
    have : 0 < b ^ 2 * u * T * T * b ^ 2 := by positivity
    have := mul_pos b2 u0
    linarith
  by_cases s4 : n < u * (1 + b ^ 2 * n ^ 2)
  · refine h.ad_short u0 au n0 (by linarith) (by linarith) (by linarith) (by rw [max_eq_left (by linarith)]; exact s4) ?_
    rw [neg_neg]; have := mul_pos (mul_pos n0 d0) b2; linarith
  have s4 := not_lt.1 s4
  have un : u ≤ n := by have := mul_pos u0 nn2; linarith
  have n1 : 1 < n := by
    by_contra c; have c := not_lt.1 c
    have i1 := mul_lt_mul_of_pos_left ng n0
    have i2 : n * (b ^ 2 * (n * T)) ≤ n * (b ^ 2 * (1 * T)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c T0.le) b2.le) n0.le
    have i3 := mul_pos n0 w0
    have i4 := mul_pos n0 uw
    have i5 : n * (n * (b ^ 2 * T)) ≤ 1 * (n * (b ^ 2 * T)) := mul_le_mul_of_nonneg_right c (by positivity)
    have i6 : n * u ≤ 1 * u := mul_le_mul_of_nonneg_right c u0.le
    linarith
  obtain ⟨y, hy⟩ : ∃ y, y = b ^ 2 * n ^ 2 := ⟨_, rfl⟩
  rw [← hy] at s4 nn2
  have y1 : 1 < y := by
    by_contra c; have c := not_lt.1 c
    have i1 := mul_lt_mul_of_pos_left ng n0
    have e : n * (b ^ 2 * (n * (u + T))) = y * u + y * T := by rw [hy]; ring
    have i4 := mul_pos n0 uw
    have T1 : 2 * T ≤ 1 := by
      by_contra d; have d := not_le.1 d; have := mul_lt_mul_of_pos_left d T0; have := mul_pos T0 u0; linarith
    have i5 := mul_le_mul_of_nonneg_right c T0.le
    have i6 := mul_le_mul_of_nonneg_right c u0.le
    have i7 := mul_le_mul_of_nonneg_left T1 nn2.le
    linarith
  have un2 : 2 * u < n := by have := mul_lt_mul_of_pos_left y1 u0; linarith
  have nd : d * (n ^ 2 + y) ≤ n := by rw [hy]; have := mul_le_mul_of_nonneg_left s2 n0.le; linarith
  have dn2 : 2 * d < n := by
    by_contra c; have c := not_lt.1 c
    have i1 := mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ n ^ 2 + y)
    have i2 := mul_lt_mul_of_pos_left n1 n0
    have i3 := mul_lt_mul_of_pos_left i2 n0
    have := mul_pos n0 nn2
    have := mul_lt_mul_of_pos_left y1 n0
    linarith
  have dL : d * (1 + u ^ 2) < n := by
    have i1 : 1 + u ^ 2 < n ^ 2 + y := by
      have := mul_lt_mul_of_pos_left un2 n0; have := mul_lt_mul_of_pos_left un2 u0; have := pow_pos n0 2; linarith
    have := mul_lt_mul_of_pos_left i1 d0; linarith
  refine h.cd_high u0 (u0.trans au) T0 w0 n0 d0 nT ng (by linarith) un ?_
  have i1 := mul_lt_mul_of_pos_left dL n0
  have i2 := mul_pos (by linarith : 0 < n - u - d) T0
  have i3 : 0 < n ^ 2 * (u * (u - b ^ 2 * T)) := by positivity
  linarith

/-- **One of the two meeting blockers is not obtuse** (064zr): `t < 0`, `u > 0`, `u + b² t > 0`. -/
theorem Ten.one_obtuse (h : Ten b u a t m z) (u0 : 0 < u) (t0 : t < 0) (w0 : 0 < b ^ 2 * t + u) : False := by
  obtain ⟨p, p0, hp⟩ := square_root b
  have hb := h.1
  have b2 : 0 < b ^ 2 := by positivity
  have ht := h.2.2.2.1
  have hm := h.2.2.2.2.1
  have W0 : 0 < u ^ 2 + b ^ 2 * t ^ 2 := by positivity
  have g0 : 0 < u - t := by linarith
  have a0 : 0 < a := by have := mul_neg_of_neg_of_pos t0 (by positivity : 0 < 1 + a ^ 2); linarith
  have hT : t = -(-t) := by ring
  have w1 : 0 < u - b ^ 2 * -t := by linarith
  have key : b ^ 2 * ((-m * (u ^ 2 + b ^ 2 * (-t) ^ 2) - -t) * (z * (u ^ 2 + b ^ 2 * t ^ 2) + (u - t))) = u * (b ^ 2 * t + u) * (1 + (u ^ 2 + b ^ 2 * t ^ 2)) := by linear_combination (-(u ^ 2 + b ^ 2 * t ^ 2)) * hm
  have rhs : 0 < u * (b ^ 2 * t + u) * (1 + (u ^ 2 + b ^ 2 * t ^ 2)) := by positivity
  rcases lt_or_gt_of_ne h.2.2.1.2.1 with m0 | m0
  · have h' : Ten b u a (- -t) (- -m) z := by rw [neg_neg, neg_neg]; exact h
    have h2 : Ten b u a t (- -m) z := by rw [neg_neg]; exact h
    have n0 := neg_pos.2 m0
    rcases lt_or_gt_of_ne h.2.2.1.2.2 with z0 | z0
    · rcases lt_trichotomy (-m * (u ^ 2 + b ^ 2 * (-t) ^ 2) - -t) 0 with P | P | P
      · have hs := h2.swap p0 hp
        have e : -(- -m / p) = -m / p := by rw [neg_neg, ← neg_div]
        rw [e] at hs
        refine hs.cd_low (mul_pos p0 w0) (mul_lt_mul_of_pos_left ?_ p0) (mul_neg_of_pos_of_neg p0 z0) (div_pos n0 p0) ?_
        · have := mul_neg_of_pos_of_neg b2 t0; linarith
        · have e1 : (p * (b ^ 2 * t + u)) ^ 2 + b ^ 2 * (p * (u - t)) ^ 2 = u ^ 2 + b ^ 2 * t ^ 2 := by linear_combination (u ^ 2 + b ^ 2 * t ^ 2) * hp
          have e2 : p * (u - t) - p * (b ^ 2 * t + u) = -t / p := by field_simp; linear_combination (-t) * hp
          rw [e1, e2, div_mul_eq_mul_div]; exact div_lt_div_of_pos_right (by linarith) p0
      · rw [P, zero_mul, mul_zero] at key; linarith
      · have h3 : Ten b u a (- -t) (- -m) (- -z) := by rw [neg_neg z]; exact h'
        exact h3.high u0 (neg_pos.2 t0) w1 n0 (neg_pos.2 z0) P
    · have q0 : 0 < z * (u ^ 2 + b ^ 2 * t ^ 2) + (u - t) := by positivity
      have P : 0 < -m * (u ^ 2 + b ^ 2 * (-t) ^ 2) - -t := by
        rw [← key] at rhs; exact pos_of_mul_pos_left (pos_of_mul_pos_right rhs b2.le) q0.le
      rcases lt_or_gt_of_ne h.zg with zg | zg
      · exact h'.middle u0 (neg_pos.2 t0) w1 n0 z0 (by linarith) P
      · exact h2.ce_four w0 g0 zg n0 a0
  · have z0 : z < 0 := by
      have P : 0 < -(-m * (u ^ 2 + b ^ 2 * (-t) ^ 2) - -t) := by have := mul_pos m0 W0; linarith
      have q : 0 < -(z * (u ^ 2 + b ^ 2 * t ^ 2) + (u - t)) := by
        rw [← key, ← neg_mul_neg] at rhs
        by_contra c
        have := mul_nonneg b2.le (mul_nonneg P.le (by linarith : 0 ≤ z * (u ^ 2 + b ^ 2 * t ^ 2) + (u - t))); linarith
      by_contra c; have := mul_nonneg (not_lt.1 c) W0.le; linarith
    have im : 0 < 1 / m := by positivity
    have iz : 0 < -1 / z := div_pos_of_neg_of_neg (by norm_num) z0
    exact h.ab (max u (-1 / z)) 0 (max (b ^ 2 * t + u) (1 / m)) 0 (u0.le.trans (le_max_left _ _)) (im.le.trans (le_max_right _ _)) le_rfl le_rfl (by linarith) (le_max_left _ _) (by linarith) (le_max_left _ _) (by linarith) (le_max_right _ _) (by linarith) (le_max_right _ _) (by rw [zero_mul]; exact one_pos) (by rw [zero_mul]; positivity) (by rw [zero_mul]; positivity) (by rw [zero_mul]; positivity)

end BothInteriors
