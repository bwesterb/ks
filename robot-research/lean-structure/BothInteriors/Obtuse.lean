import BothInteriors.Tests

/-! # Type 10: the blockers with negative product (064zp) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes

namespace BothInteriors

variable {b u a t m z : ℝ}

theorem square_root (b : ℝ) : ∃ p : ℝ, 0 < p ∧ p ^ 2 * (1 + b ^ 2) = 1 := by
  have H0 : 0 < 1 + b ^ 2 := by positivity
  refine ⟨Real.sqrt (1 / (1 + b ^ 2)), Real.sqrt_pos.2 (by positivity), ?_⟩
  rw [Real.sq_sqrt (by positivity)]; field_simp

/-- **The C, D test** of 064zp, section 4. -/
theorem Ten.cd_four {n : ℝ} (h : Ten b u a t (-n) z) (u0 : 0 < u) (t0 : 0 < t) (nt : t < n) (z0 : 0 < z) (q : b ^ 2 * (a * n) ≤ 1 + a ^ 2) : False := by
  have hb := h.1
  have ht := h.2.2.2.1
  have hm := h.2.2.2.2.1
  have b2 : 0 < b ^ 2 := by positivity
  have n0 : 0 < n := t0.trans nt
  have s0 : 0 < n - t := sub_pos.2 nt
  obtain ⟨Q, hQ'⟩ : ∃ Q, Q = (1 + b ^ 2 * (n * t)) / u := ⟨_, rfl⟩
  have hQ : u * Q = 1 + b ^ 2 * (n * t) := by rw [hQ']; field_simp
  have Q0 : 0 < Q := by rw [hQ']; positivity
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1 + u ^ 2 + b ^ 2 * t ^ 2 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = 1 + b ^ 2 * n ^ 2 := ⟨_, rfl⟩
  have Z0 : 0 < Z := by rw [hZ]; positivity
  have V0 : 0 < V := by rw [hV]; positivity
  have S0 : 0 < V + Q ^ 2 := by positivity
  have nQ : 0 < n + Q := by linarith
  have B0 : 0 < Q + u - b ^ 2 * (n - t) := by
    refine (mul_pos_iff_of_pos_left u0).1 ?_
    have : 0 < b ^ 2 * (z * (n * u ^ 2 + t + b ^ 2 * (n * t ^ 2))) := by positivity
    linarith
  have D0 : 0 < n * (1 + a ^ 2) + a - u := by
    have := mul_lt_mul_of_pos_right nt (by positivity : 0 < 1 + a ^ 2); linarith
  have D1 : 0 < n * (1 + a ^ 2) + Q + a := by linarith
  have SD : 0 < (V + Q ^ 2) / (n * (1 + a ^ 2) + Q + a) := div_pos S0 D1
  have SB : 0 < (V + Q ^ 2) / (n + Q) := div_pos S0 nQ
  have SE : 0 < (V + Q ^ 2) / (n + Q + z) := div_pos S0 (by linarith)
  have SEB : (V + Q ^ 2) / (n + Q + z) ≤ (V + Q ^ 2) / (n + Q) := div_le_div_of_nonneg_left S0.le nQ (by linarith)
  have F0 : (V + Q ^ 2) / (n * (1 + a ^ 2) + Q + a) ≤ Q := by
    rw [div_le_iff₀ D1]
    refine le_of_mul_le_mul_left (?_ : u * _ ≤ u * _) u0
    have i1 := mul_nonneg s0.le (sub_nonneg.2 q)
    have e : u * (Q * (n * (1 + a ^ 2) + Q + a)) - u * (V + Q ^ 2) = (n - t) * (1 + a ^ 2 - b ^ 2 * (a * n)) := by
      rw [hV]; linear_combination (n * (1 + a ^ 2) + a) * hQ + (b ^ 2 * n ^ 2 + 1) * ht
    linarith
  have RA0 : 0 ≤ (Q + u) * (n - t) / (Z * n) := by positivity
  have RA : (Q + u) * (n - t) / (Z * n) ≤ Q := by
    rw [div_le_iff₀ (mul_pos Z0 n0)]
    have i1 : 0 < b ^ 2 * (n * t) * (u * n) := by positivity
    have i2 : 0 < t * Q + t * u + b ^ 2 * t ^ 2 * (n * Q) := by positivity
    have e : Q * (Z * n) - (Q + u) * (n - t) = t * Q + t * u + b ^ 2 * t ^ 2 * (n * Q) + b ^ 2 * (n * t) * (u * n) := by rw [hZ]; linear_combination (u * n) * hQ
    linarith
  have RB0 : 0 ≤ (Q + u - b ^ 2 * (n - t)) * (n - t) / (Z * (n + Q)) := by positivity
  have RB : (Q + u - b ^ 2 * (n - t)) * (n - t) / (Z * (n + Q)) ≤ Q := by
    refine le_trans ?_ RA
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (by have := mul_pos b2 s0; linarith) s0.le) (by positivity) (mul_le_mul_of_nonneg_left (by linarith) Z0.le)
  have key : max 0 ((V + Q ^ 2) / (n + Q) - Q) * Q < V := by
    refine max_lt' (by rw [zero_mul]; exact V0) ?_
    have e : ((V + Q ^ 2) / (n + Q) - Q) * Q = V - n * (V + Q ^ 2) / (n + Q) := by field_simp; ring
    rw [e]; have : 0 < n * (V + Q ^ 2) / (n + Q) := by positivity
    linarith
  have m1 := le_max_left 0 ((V + Q ^ 2) / (n + Q) - Q)
  have m2 := le_max_right 0 ((V + Q ^ 2) / (n + Q) - Q)
  refine h.cd u0.ne' hQ hZ hV nQ.ne' (by linarith) D1.ne' rfl Q 0 Q (max 0 ((V + Q ^ 2) / (n + Q) - Q)) Q0.le Q0.le le_rfl (by linarith) RA (by linarith) le_rfl (by linarith) RB (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ?_ key (by rw [zero_mul]; exact V0) key
  rw [zero_mul, zero_mul]; positivity

/-- The same after the exchange: the stars C, E. -/
theorem Ten.ce_four {n : ℝ} (h : Ten b u a t (-n) z) (J0 : 0 < b ^ 2 * t + u) (g0 : 0 < u - t) (gz : u - t < z) (n0 : 0 < n) (a0 : 0 < a) : False := by
  obtain ⟨p, p0, hp⟩ := square_root b
  have h' := h.swap p0 hp
  rw [neg_div, neg_neg] at h'
  refine h'.cd_four (mul_pos p0 J0) (mul_pos p0 g0) (mul_lt_mul_of_pos_left gz p0) (div_pos n0 p0) ?_
  have hb := h.1
  have i1 : 0 < b ^ 2 * (1 / (p * a) * (p * z)) := by have := g0.trans gz; positivity
  have := sq_nonneg (-(1 / (p * a))); linarith

/-- `0 < t < u`, `D` and `E` both with negative parameter: the stars A, D. -/
theorem Ten.both_neg {n d : ℝ} (h : Ten b u a t (-n) (-d)) (t0 : 0 < t) (ut : t < u) (n0 : 0 < n) (d0 : 0 < d) : False := by
  have hb := h.1
  have a00 := h.2.1
  have ht := h.2.2.2.1
  have hm := h.2.2.2.2.1
  have b2 : 0 < b ^ 2 := by positivity
  have u0 : 0 < u := t0.trans ut
  have g0 : 0 < u - t := sub_pos.2 ut
  have W0 : 0 < u ^ 2 + b ^ 2 * t ^ 2 := by positivity
  -- `n g > X`
  have ng : 1 + u ^ 2 + b ^ 2 * (t * u) < b ^ 2 * (n * (u - t)) := by
    have : 0 < b ^ 2 * (d * (t + n * (u ^ 2 + b ^ 2 * t ^ 2))) := by positivity
    linarith
  have du : d * u < 1 := by
    have i1 : d * (u ^ 2 + b ^ 2 * t ^ 2) < u - t := by
      refine lt_of_mul_lt_mul_left (?_ : b ^ 2 * n * _ < b ^ 2 * n * _) (by positivity)
      have : 0 < b ^ 2 * (t * d) + 1 + u ^ 2 + b ^ 2 * (t * u) := by positivity
      linarith
    refine lt_of_mul_lt_mul_right (?_ : _ * u < _ * u) u0.le
    have : 0 < d * (b ^ 2 * t ^ 2) := by positivity
    linarith
  obtain ⟨V, hV⟩ : ∃ V, V = 1 + b ^ 2 * n ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ'⟩ : ∃ Q, Q = (1 - b ^ 2 * -n * t) / u := ⟨_, rfl⟩
  have hQ : Q * u = 1 + b ^ 2 * (n * t) := by rw [hQ']; field_simp; ring
  have bnt : 0 < b ^ 2 * (n * t) := by positivity
  have iu : 0 < 1 / u := by positivity
  have uQ : 1 / u ≤ Q := by rw [div_le_iff₀ u0]; linarith
  have Q0 : 0 < Q := iu.trans_le uQ
  have V1 : 1 < V := by rw [hV]; have : 0 < b ^ 2 * n ^ 2 := by positivity
                        linarith
  have nQ : n * Q < V := by
    refine lt_of_mul_lt_mul_right (?_ : _ * u < _ * u) u0.le
    have e : n * Q * u = n * (1 + b ^ 2 * (n * t)) := by rw [← hQ]; ring
    have i1 := mul_lt_mul_of_pos_left ng n0
    have : 0 < n * (u ^ 2 + b ^ 2 * (t * u)) := by positivity
    rw [e, hV]; linarith
  have nu : n * (1 / u) < V := (mul_le_mul_of_nonneg_left uQ n0.le).trans_lt nQ
  have diu : d ≤ 1 / u := by rw [le_div_iff₀ u0]; exact du.le
  have hv : 1 + b ^ 2 * (-n) ^ 2 = V := by rw [hV]; ring
  by_cases a0 : 0 < a
  · have au : a < u := by have := mul_pos t0 (by positivity : 0 < 1 + a ^ 2); linarith
    have iau : 1 / u < 1 / a := one_div_lt_one_div_of_lt a0 au
    have ia : 0 < 1 / a := by positivity
    have na : n * (1 / a) < V := by
      rw [mul_one_div, div_lt_iff₀ a0]
      have i1 : 1 < b ^ 2 * (n * a) := by
        have A0 : 0 < 1 + a ^ 2 := by positivity
        have e : (u - t) * (1 + a ^ 2) = a + u * a ^ 2 := by linear_combination (-1 : ℝ) * ht
        have i2 := mul_lt_mul_of_pos_right ng A0
        have e2 : b ^ 2 * (n * (u - t)) * (1 + a ^ 2) = b ^ 2 * (n * a) * (1 + u * a) := by linear_combination b ^ 2 * n * e
        rw [e2] at i2
        refine lt_of_mul_lt_mul_right (?_ : _ * (1 + u * a) < _ * (1 + u * a)) (by positivity)
        refine lt_trans ?_ i2
        have := mul_lt_mul_of_pos_left au u0
        have : 0 < u ^ 2 * a ^ 2 + b ^ 2 * (t * u) * (1 + a ^ 2) + a ^ 2 := by positivity
        linarith
      have := mul_lt_mul_of_pos_left i1 n0; rw [hV]; linarith
    refine h.ad u0.ne' (1 / a) 0 (max Q (1 / a)) n ia.le (Q0.le.trans (le_max_left _ _)) le_rfl le_rfl (by have := le_max_right Q (1 / a); linarith) (by linarith) iau.le (by rw [← hQ']; linarith) (by rw [← hQ']; exact le_max_left _ _) (by linarith) (by linarith) (by linarith) (by have := le_max_right Q (1 / a); linarith) (by linarith) le_rfl (by linarith) (le_max_right _ _) (by rw [zero_mul]; exact one_pos) ?_ ?_ ?_ <;> rw [hv]
    · exact lt_max' nQ na
    · rw [zero_mul]; linarith
    · exact na
  · have a0 : a < 0 := lt_of_le_of_ne (not_lt.1 a0) a00
    obtain ⟨α, hα⟩ : ∃ α, α = -a := ⟨_, rfl⟩
    have α0 : 0 < α := by rw [hα]; linarith
    have ht' : t * (1 + α ^ 2) = u + α := by rw [hα]; linear_combination ht
    have uα : 1 < u * α := by
      have := mul_lt_mul_of_pos_right ut (by positivity : 0 < 1 + α ^ 2)
      refine lt_of_mul_lt_mul_right (?_ : _ * α < _ * α) α0.le; linarith
    have iα : 1 / a = -(1 / α) := by rw [hα, div_neg, neg_neg]
    have iα0 : 0 < 1 / α := by positivity
    have iαu : 1 / α * (1 / u) < 1 := by rw [div_mul_div_comm, one_mul, div_lt_one (mul_pos α0 u0)]; linarith
    have qα : 1 / α * Q < V := by
      rw [one_div_mul_eq_div, div_lt_iff₀ α0]
      refine lt_of_mul_lt_mul_right (?_ : _ * u < _ * u) u0.le
      have i1 : t ≤ n * (u * α) := by
        refine le_of_mul_le_mul_left (?_ : b ^ 2 * (u - t) * _ ≤ b ^ 2 * (u - t) * _) (by positivity)
        have j1 := mul_lt_mul_of_pos_right ng (mul_pos u0 α0)
        have j2 := mul_lt_mul_of_pos_left uα (by positivity : 0 < b ^ 2 * (t * u))
        have : 0 < (1 + u ^ 2) * (u * α) + b ^ 2 * (t * t) := by positivity
        linarith
      have i2 := mul_le_mul_of_nonneg_left i1 (mul_pos b2 n0).le
      rw [hQ, hV]; linarith
    refine h.ad u0.ne' (1 / u) (1 / α) Q (max n (1 / α)) iu.le Q0.le iα0.le (neg_le_neg (le_max_left _ _)) (by linarith) (by linarith) le_rfl (by rw [← hQ']; have := le_max_right n (1 / α); linarith) (by rw [← hQ']) (by linarith) (by linarith) (by have := le_max_left n (1 / α); linarith) (by linarith) (by rw [iα]) (by rw [iα]; linarith) (by rw [iα]; exact neg_le_neg (le_max_right _ _)) (by rw [iα]; linarith) iαu ?_ ?_ ?_ <;> rw [hv]
    · exact max_lt' nQ qα
    · exact qα
    · exact max_lt' nu (by linarith)

/-- The first comparison of 064zp, (2). -/
theorem first_comparison {b u t n z Q V : ℝ} (b2 : 0 < b ^ 2) (hm : 1 + u ^ 2 + b ^ 2 * (t * u) + b ^ 2 * (-n * z * (u ^ 2 + b ^ 2 * t ^ 2)) = b ^ 2 * (t * z + -n * (t - u))) (hQ : Q * u = 1 + b ^ 2 * (n * t)) (hV : V = 1 + b ^ 2 * n ^ 2) :
    (b ^ 2 * t + u) * (((n + z) * Q - V) * u) = (Q * u + u * (n + z)) * (1 - b ^ 2 * (n * (u - t))) := by
  rw [hV]; linear_combination ((n + z) * (b ^ 2 * t + u) - 1 + b ^ 2 * (n * (u - t))) * hQ - hm

theorem Ten.opposite_facts {n : ℝ} (h : Ten b u a t (-n) z) (t0 : 0 < t) (ut : t < u) (n0 : 0 < n) (z0 : 0 < z) (zg : z < u - t) {Q V : ℝ} (hQ : Q * u = 1 + b ^ 2 * (n * t)) (hV : V = 1 + b ^ 2 * n ^ 2) : (n + z) * Q < V := by
  have hb := h.1
  have hm := h.2.2.2.2.1
  have b2 : 0 < b ^ 2 := by positivity
  have u0 : 0 < u := t0.trans ut
  have i1 : 1 < b ^ 2 * (n * (u - t)) := by
    have i := mul_lt_mul_of_pos_left zg (by positivity : 0 < b ^ 2 * (t + n * (u ^ 2 + b ^ 2 * t ^ 2)))
    have Z0 : 0 < 1 + u ^ 2 + b ^ 2 * t ^ 2 := by positivity
    refine lt_of_mul_lt_mul_right (?_ : _ * (1 + u ^ 2 + b ^ 2 * t ^ 2) < _ * (1 + u ^ 2 + b ^ 2 * t ^ 2)) Z0.le
    linarith
  have e := first_comparison b2 hm hQ hV
  have i2 : 0 < Q * u + u * (n + z) := by rw [hQ]; positivity
  have i3 := mul_pos i2 (sub_pos.2 i1)
  by_contra c; have c := sub_nonneg.2 (not_lt.1 c)
  have : 0 ≤ (b ^ 2 * t + u) * (((n + z) * Q - V) * u) := by positivity
  rw [e] at this; linarith

/-- The stars A, D for `a > 0` (064zp, (3)). -/
theorem Ten.ad_pos {n : ℝ} (h : Ten b u a t (-n) z) (t0 : 0 < t) (ut : t < u) (n0 : 0 < n) (z0 : 0 < z) (zg : z < u - t) (a0 : 0 < a) (za : z < a) (nz : n + z < a * (1 + b ^ 2 * n ^ 2)) : False := by
  have u0 : 0 < u := t0.trans ut
  have hb := h.1
  obtain ⟨V, hV⟩ : ∃ V, V = 1 + b ^ 2 * n ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ'⟩ : ∃ Q, Q = (1 - b ^ 2 * -n * t) / u := ⟨_, rfl⟩
  have hQ : Q * u = 1 + b ^ 2 * (n * t) := by rw [hQ']; field_simp; ring
  have key := h.opposite_facts t0 ut n0 z0 zg hQ hV
  have hv : 1 + b ^ 2 * (-n) ^ 2 = V := by rw [hV]; ring
  have Q0 : 0 < Q := by rw [hQ']; have : 0 < b ^ 2 * n * t := by positivity
                        exact div_pos (by linarith) u0
  have au : a < u := by have := mul_pos t0 (by positivity : 0 < 1 + a ^ 2); linarith [h.2.2.2.1]
  have ia : 0 < 1 / a := by positivity
  have iu : 0 < 1 / u := by positivity
  have iau : 1 / u < 1 / a := one_div_lt_one_div_of_lt a0 au
  have na : (n + z) * (1 / a) < V := by rw [mul_one_div, div_lt_iff₀ a0, hV]; linarith
  have l0 : 0 < max Q (1 / a) := Q0.trans_le (le_max_left _ _)
  have k2 : (n + z) * max Q (1 / a) < V := lt_max' key na
  refine h.ad u0.ne' (1 / a) z (max Q (1 / a)) (n + z) ia.le l0.le z0.le (by linarith) (by linarith) (by linarith) iau.le (by rw [← hQ']; linarith) (by rw [← hQ']; exact le_max_left _ _) le_rfl (by linarith) (by linarith) (by linarith) (by linarith) le_rfl (by linarith) (le_max_right _ _) (by rw [mul_one_div, div_lt_one a0]; exact za) ?_ ?_ ?_ <;> rw [hv]
  · exact k2
  · have := mul_pos n0 l0; linarith
  · exact na

/-- The stars A, D for `a < 0`: otherwise `(n + z) |a| < 1`. -/
theorem Ten.ad_neg {n α : ℝ} (h : Ten b u (-α) t (-n) z) (t0 : 0 < t) (ut : t < u) (n0 : 0 < n) (z0 : 0 < z) (zg : z < u - t) (α0 : 0 < α) : (n + z) * α < 1 := by
  by_contra c; have c := not_lt.1 c
  have u0 : 0 < u := t0.trans ut
  have hb := h.1
  have ht := h.2.2.2.1
  obtain ⟨V, hV⟩ : ∃ V, V = 1 + b ^ 2 * n ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ'⟩ : ∃ Q, Q = (1 - b ^ 2 * -n * t) / u := ⟨_, rfl⟩
  have hQ : Q * u = 1 + b ^ 2 * (n * t) := by rw [hQ']; field_simp; ring
  have key := h.opposite_facts t0 ut n0 z0 zg hQ hV
  have hv : 1 + b ^ 2 * (-n) ^ 2 = V := by rw [hV]; ring
  have bnt : 0 < b ^ 2 * (n * t) := by positivity
  have iu : 0 < 1 / u := by positivity
  have uQ : 1 / u ≤ Q := by rw [div_le_iff₀ u0]; linarith
  have Q0 : 0 < Q := iu.trans_le uQ
  have uα : 1 < u * α := by
    have := mul_lt_mul_of_pos_right ut (by positivity : 0 < 1 + α ^ 2)
    refine lt_of_mul_lt_mul_right (?_ : _ * α < _ * α) α0.le; linarith
  have iα : 1 / -α = -(1 / α) := by rw [div_neg]
  have iα0 : 0 < 1 / α := by positivity
  have nα : 1 / α ≤ n + z := by rw [div_le_iff₀ α0]; exact c
  have nz0 : 0 < n + z := by linarith
  have V1 : 1 < V := by rw [hV]; have : 0 < b ^ 2 * n ^ 2 := by positivity
                        linarith
  have i1 : max z (1 / α) ≤ n + z := max_le (by linarith) nα
  have i0 : 0 < max z (1 / α) := z0.trans_le (le_max_left _ _)
  refine h.ad u0.ne' (1 / u) (max z (1 / α)) Q (n + z) iu.le Q0.le (z0.le.trans (le_max_left _ _)) (by linarith) (by linarith) (by linarith) le_rfl (by rw [← hQ']; linarith) (by rw [← hQ']) (neg_le_neg (le_max_left _ _)) (by linarith) (by linarith) (by linarith) (by rw [iα]; exact neg_le_neg (le_max_right _ _)) (by rw [iα]; linarith) (by rw [iα]; linarith) (by rw [iα]; linarith) ?_ ?_ ?_ ?_ <;> (try rw [hv])
  · refine max_lt' (by rw [mul_one_div, div_lt_one u0]; linarith) ?_
    rw [div_mul_div_comm, one_mul, div_lt_one (mul_pos α0 u0)]; linarith
  · exact key
  · exact (mul_le_mul_of_nonneg_right i1 Q0.le).trans_lt key
  · exact (mul_le_mul_of_nonneg_left uQ nz0.le).trans_lt key

/-- **The product of the three blockers is not negative** (064zp): `0 < t < u`. -/
theorem Ten.obtuse (h : Ten b u a t m z) (t0 : 0 < t) (ut : t < u) : False := by
  obtain ⟨p, p0, hp⟩ := square_root b
  have hb := h.1
  have b2 : 0 < b ^ 2 := by positivity
  have u0 : 0 < u := t0.trans ut
  have J0 : 0 < b ^ 2 * t + u := by positivity
  have g0 : 0 < u - t := sub_pos.2 ut
  have gJ : u - t < b ^ 2 * t + u := by have := mul_pos b2 t0; linarith
  have opp : ∀ {u a t n z : ℝ}, Ten b u a t (-n) z → 0 < t → t < u → 0 < n → 0 < z → 0 < a → False := by
    intro u a t n z h t0 ut n0 z0 a0
    have u0 : 0 < u := t0.trans ut
    have J0 : 0 < b ^ 2 * t + u := by positivity
    have g0 : 0 < u - t := sub_pos.2 ut
    have gJ : u - t < b ^ 2 * t + u := by have := mul_pos b2 t0; linarith
    have ht := h.2.2.2.1
    have hm := h.2.2.2.2.1
    rcases lt_or_gt_of_ne h.zg with zg | zg
    swap
    · exact h.ce_four J0 g0 zg n0 a0
    rcases lt_or_gt_of_ne (fun e => h.mt (by rw [e]; ring) : n ≠ t) with nt | nt
    · have h' := h.swap p0 hp
      rw [neg_div, neg_neg] at h'
      have tp : p * (b ^ 2 * t + u) - p * (u - t) = t / p := by field_simp; linear_combination t * hp
      have i := h'.ad_neg (mul_pos p0 g0) (mul_lt_mul_of_pos_left gJ p0) (mul_pos p0 z0) (div_pos n0 p0) (by rw [tp]; exact div_lt_div_of_pos_right nt p0) (by positivity)
      have i2 : z + n * (1 + b ^ 2) < a := by
        have e : (p * z + n / p) * (1 / (p * a)) = (z + n * (1 / p ^ 2)) / a := by field_simp
        have e2 : 1 / p ^ 2 = 1 + b ^ 2 := by field_simp; linarith
        rw [e, e2, div_lt_one a0] at i; exact i
      have nb := mul_pos n0 b2
      refine h.ad_pos t0 ut n0 z0 zg a0 (by linarith) ?_
      have : 0 < a * (b ^ 2 * n ^ 2) := by positivity
      linarith
    · by_cases q : b ^ 2 * (a * n) ≤ 1 + a ^ 2
      · exact h.cd_four u0 t0 nt z0 q
      have q := not_le.1 q
      have za : z < a := by
        have W0 : 0 < u - t + a * (u ^ 2 + b ^ 2 * t ^ 2) := by positivity
        have i1 := mul_lt_mul_of_pos_right q W0
        have i2 : 0 < a ^ 2 * u * (1 + a * u) := by positivity
        have K0 : 0 < b ^ 2 * a * (t + n * (u ^ 2 + b ^ 2 * t ^ 2)) := by positivity
        refine sub_pos.1 ((mul_pos_iff_of_pos_left K0).1 ?_)
        have e : b ^ 2 * a * (t + n * (u ^ 2 + b ^ 2 * t ^ 2)) * (a - z) = b ^ 2 * (a * n) * (u - t + a * (u ^ 2 + b ^ 2 * t ^ 2)) - (1 + a ^ 2) * (u - t + a * (u ^ 2 + b ^ 2 * t ^ 2)) + a ^ 2 * u * (1 + a * u) := by
          linear_combination a * hm + (-1 + a * b ^ 2 * t) * ht
        rw [e]; linarith
      refine h.ad_pos t0 ut n0 z0 zg a0 za ?_
      have : 1 * n < b ^ 2 * (a * n) * n := mul_lt_mul_of_pos_right (by have := sq_nonneg a; linarith) n0
      linarith
  have m00 := h.2.2.1.2.1
  have z00 := h.2.2.1.2.2
  rcases lt_or_gt_of_ne m00 with m0 | m0 <;> rcases lt_or_gt_of_ne z00 with z0 | z0
  · have h' : Ten b u a t (- -m) (- -z) := by rw [neg_neg, neg_neg]; exact h
    exact h'.both_neg t0 ut (neg_pos.2 m0) (neg_pos.2 z0)
  · have h' : Ten b u a t (- -m) z := by rw [neg_neg]; exact h
    rcases lt_or_gt_of_ne h.2.1 with a0 | a0
    · have h2 := h'.swap p0 hp
      rw [neg_div, neg_neg] at h2
      exact opp h2 (mul_pos p0 g0) (mul_lt_mul_of_pos_left gJ p0) (mul_pos p0 z0) (div_pos (neg_pos.2 m0) p0) (neg_pos.2 (one_div_neg.2 (mul_neg_of_pos_of_neg p0 a0)))
    · exact opp h' t0 ut (neg_pos.2 m0) z0 a0
  · have im : 0 < 1 / m := by positivity
    have iz : 0 < -1 / z := div_pos_of_neg_of_neg (by norm_num) z0
    exact h.ab (max u (-1 / z)) 0 (max (b ^ 2 * t + u) (1 / m)) 0 (u0.le.trans (le_max_left _ _)) (im.le.trans (le_max_right _ _)) le_rfl le_rfl (by linarith) (le_max_left _ _) (by linarith) (le_max_left _ _) (by linarith) (le_max_right _ _) (by linarith) (le_max_right _ _) (by rw [zero_mul]; exact one_pos) (by rw [zero_mul]; positivity) (by rw [zero_mul]; positivity) (by rw [zero_mul]; positivity)
  · exact (h.swap p0 hp).both_neg (mul_pos p0 g0) (mul_lt_mul_of_pos_left gJ p0) (mul_pos p0 z0) (div_pos m0 p0)

end BothInteriors
