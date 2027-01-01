import ChainOfThree.Tests

/-! # Type 6: all cases that two stars settle (064z, sections 2, 4, 5) -/

open PairTypes

namespace ChainOfThree

private theorem dc (u v : ℝ) (h : 0 < v) : u / v * v = u := div_mul_cancel₀ _ h.ne'

/-- `y > 0`, `h < 0`. -/
theorem Bch.neg_h {p k a r s t y h : ℝ} (H : Bch p k a r s t y h) (y0 : 0 < y) (h0 : h < 0) : False := by
  have n := H.num
  have p0 := n.p0; have k0 := n.k0; have r0 := n.r0; have s0 := n.s0; have t0 := n.t0; have ak := n.ak; have rs := n.rs; have a0 := n.a0
  have h1 : 0 < -h := by linarith
  have hh := mul_pos h1 h1
  have yh := mul_pos y0 h1
  obtain ⟨α, hα, α0⟩ : ∃ α : ℝ, α * r = 1 ∧ 0 < α := ⟨_, dc _ _ r0, by positivity⟩
  obtain ⟨β, hβ, β0⟩ : ∃ β : ℝ, β * -h = 1 ∧ 0 < β := ⟨_, dc _ _ h1, by positivity⟩
  obtain ⟨γ, hγ, γ0⟩ : ∃ γ : ℝ, γ * t = 1 ∧ 0 < γ := ⟨_, dc _ _ t0, by positivity⟩
  obtain ⟨η, hη, η0⟩ : ∃ η : ℝ, η * r = 1 + a * (k * y) ∧ 0 < η := ⟨_, dc _ _ r0, by positivity⟩
  obtain ⟨ζ, hζ, ζ0⟩ : ∃ ζ : ℝ, ζ * -h = 1 + y ^ 2 + p * (y * -h) ∧ 0 < ζ := ⟨_, dc _ _ h1, by positivity⟩
  have py := mul_pos p0 y0
  have ηp : p * y ≤ η := by
    refine le_of_mul_le_mul_right (?_ : _ * r ≤ _ * r) r0
    have e : a * (k * y) = s * (1 + r ^ 2) * y := by rw [← ak]; ring
    rw [hη, e, ← rs]; have := mul_pos s0 y0; linarith
  have q1 := mul_pos β0 r0; have q2 := mul_pos γ0 r0; have q3 := mul_pos ζ0 r0; have q4 := mul_pos η0 t0; have q5 := mul_pos ζ0 t0
  have q6 := mul_pos α0 hh; have q7 := mul_pos η0 hh; have q8 := mul_pos γ0 hh
  have q9 := mul_pos r0 (mul_pos a0 (mul_pos k0 y0)); have q10 := mul_pos a0 (mul_pos k0 y0)
  have b1 : β * h ^ 2 = -h := by have : β * h ^ 2 = (β * -h) * -h := by ring
                                 rw [this, hβ, one_mul]
  have b2 : ζ * h ^ 2 = (1 + y ^ 2 + p * (y * -h)) * -h := by rw [← hζ]; ring
  have J0 : 0 < 1 + (k * y) ^ 2 := by positivity
  have b3 : 0 < (1 + y ^ 2 + p * (y * -h)) * -h := by positivity
  exact H.bd h0.ne 0 (α + β) 0 (η + γ + ζ) le_rfl le_rfl (by positivity) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by simp) (by simpa using J0) (by simpa using J0) (by simpa using J0)

/-- `0 < y < s`, `h > py`. -/
theorem Bch.small {p k a r s t y h : ℝ} (H : Bch p k a r s t y h) (y0 : 0 < y) (ys : y < s) (e0 : p * y < h) : False := by
  have n := H.num
  have H' := H.toC
  have p0 := n.p0; have k0 := n.k0; have r0 := n.r0; have s0 := n.s0; have a0 := n.a0
  have sT := n.swap.rt
  generalize 1 / (p * t) = T at H' sT
  have b0 : 0 < a * p + r * k := by positivity
  generalize a * p + r * k = b at H' b0
  obtain ⟨e, ke, e1⟩ : ∃ e, k * e = h - p * y ∧ 0 < e := ⟨(h - p * y) / k, by field_simp, div_pos (by linarith) k0⟩
  have sy : 0 < s - y := by linarith
  have Ty : 0 < T - y := by linarith
  have T0 : 0 < T := by linarith
  obtain ⟨g, hg, g0⟩ : ∃ g : ℝ, g * (s - y) = 1 + s * y ∧ 0 < g := ⟨_, dc _ _ sy, by positivity⟩
  obtain ⟨β, hβ, β0⟩ : ∃ β : ℝ, β * k = p * (1 + y ^ 2) + k * (e * y) ∧ 0 < β := ⟨_, dc _ _ k0, by positivity⟩
  obtain ⟨η, hη, η0⟩ : ∃ η : ℝ, η * (s - y) = b * (1 + y ^ 2) ∧ 0 < η := ⟨_, dc _ _ sy, by positivity⟩
  have fg : 1 + T * y ≤ g * (T - y) := by
    refine le_of_mul_le_mul_right (?_ : _ * (s - y) ≤ _ * (s - y)) sy
    have e : g * (T - y) * (s - y) = (1 + s * y) * (T - y) := by rw [← hg]; ring
    have := mul_pos (by linarith : 0 < T - s) (by positivity : 0 < 1 + y ^ 2)
    rw [e]; linarith
  have eg := mul_le_mul_of_nonneg_left fg e1.le
  have q1 := mul_pos y0 sy; have q2 := mul_pos y0 Ty; have q3 := mul_pos β0 sy; have q4 := mul_pos η0 k0; have q5 := mul_pos (mul_pos e1 g0) k0
  have q6 := mul_pos β0 Ty; have q7 := mul_pos η0 Ty
  have q8 : 0 < p * y ^ 2 := by positivity
  have q9 : 0 < k * (e * y) := by positivity
  have q10 : 0 < e * (1 + s * y) := by positivity
  have q11 : 0 < e * (1 + T * y) := by positivity
  have q12 : 0 < b * (1 + y ^ 2) := by positivity
  have q13 : e * g * (s - y) = e * (1 + s * y) := by rw [← hg]; ring
  have q14 := mul_pos s0 y0; have q15 := mul_pos T0 y0
  have K0 : 0 < 1 + y ^ 2 + e ^ 2 := by positivity
  exact H'.ce e ke ys 1 (by norm_num) (by linarith) 0 (y + g) 0 (β + η + e * g) le_rfl le_rfl (by positivity) (by positivity) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by simp) (by simpa using K0) (by simpa using K0) (by simpa using K0)

/-- **The test `C, D`** in the letters of the `B` chart. -/
theorem Bch.cd {p k a r s t y h : ℝ} (H : Bch p k a r s t y h) (y0 : 0 < y) (h0 : 0 ≤ h) : k ^ 2 * (y * (1 + s * y)) ≤ p * r ∨ (1 + s * y) * (1 + (k * y) ^ 2) ≤ (h - p * y) * (r * (1 + y ^ 2) + p * y * (1 + s * y)) := by
  by_contra q; push Not at q
  exact H.toC.cd y0 h0 q.1 q.2

/-- **Section 2, `d > a`**: only equality in (1) is left. -/
theorem Bch.large {p k a r s t y h : ℝ} (H : Bch p k a r s t y h) (y0 : 0 < y) (e0 : p * y < h) (da : s * (1 + r ^ 2) < k ^ 2 * y) :
    (1 + s * y) * (1 + (k * y) ^ 2) = (h - p * y) * (r * (1 + y ^ 2) + p * y * (1 + s * y)) := by
  have n := H.num
  have p0 := n.p0; have k0 := n.k0; have r0 := n.r0; have s0 := n.s0; have t0 := n.t0; have ak := n.ak; have rs := n.rs; have a0 := n.a0; have pk := n.pk; have rt := n.rt
  have h0 : 0 < h := by have := mul_pos p0 y0; linarith
  have k21 : k ^ 2 < 1 := by have := pow_pos p0 2; linarith
  have sy0 := mul_pos s0 y0
  have c := (H.cd y0 h0.le).resolve_left (by
    push Not
    have i1 := mul_lt_mul_of_pos_right da (by positivity : 0 < 1 + s * y)
    have : 0 < s * (1 + r ^ 2) * (s * y) := by positivity
    rw [← rs]; linarith)
  refine le_antisymm c (le_of_not_gt fun q => ?_)
  -- `v₁`, `A = 1 + ad`
  obtain ⟨A, hA⟩ : ∃ A, A = 1 + a * (k * y) := ⟨_, rfl⟩
  have eA : A = 1 + s * y + p * r * y := by rw [hA, show a * (k * y) = a * k * y by ring, ak, ← rs]; ring
  have A1 : 1 < A := by rw [hA]; have : 0 < a * (k * y) := by positivity
                        linarith
  obtain ⟨v, hv⟩ : ∃ v, v = r * (1 + y ^ 2) + p * y * (1 + s * y) := ⟨_, rfl⟩
  have vJ : v = r * (1 + (k * y) ^ 2) + p * y * A := by rw [hv, eA]; linear_combination (-(r * y ^ 2)) * pk
  rw [← hv] at q
  have q' : (1 + y ^ 2) * A < h * v := by
    have : (1 + y ^ 2) * A = (1 + s * y) * (1 + (k * y) ^ 2) + p * y * v := by rw [hv, eA]; linear_combination (-(y ^ 2 * (1 + s * y))) * pk
    linarith
  have sy : s < y := by have := mul_lt_mul_of_pos_right k21 y0; have : 0 < s * r ^ 2 := by positivity
                        linarith
  have hr : 1 < h * r := by
    have i1 : v ≤ r * ((1 + y ^ 2) * A) := by
      have : 0 < p * y * (r ^ 2 + (1 + r ^ 2) * y ^ 2 - s * y) := by
        have := mul_lt_mul_of_pos_right sy y0; have : 0 < r ^ 2 + r ^ 2 * y ^ 2 := by positivity
        exact mul_pos (mul_pos p0 y0) (by linarith)
      have e : r * ((1 + y ^ 2) * A) - v = p * y * (r ^ 2 + (1 + r ^ 2) * y ^ 2 - s * y) := by rw [hv, eA, ← rs]; ring
      linarith
    have i2 := mul_le_mul_of_nonneg_left i1 h0.le
    have G0 : 0 < (1 + y ^ 2) * A := by positivity
    refine lt_of_mul_lt_mul_right (?_ : _ * ((1 + y ^ 2) * A) < _ * ((1 + y ^ 2) * A)) G0.le
    linarith
  have AJ : A ≤ 1 + (k * y) ^ 2 := by
    have : a * k * y ≤ k ^ 2 * y * y := by rw [ak]; exact mul_le_mul_of_nonneg_right da.le y0.le
    rw [hA]; linarith
  obtain ⟨α, hα, α0⟩ : ∃ α : ℝ, α * r = 1 ∧ 0 < α := ⟨_, dc _ _ r0, by positivity⟩
  obtain ⟨x, hx, x0⟩ : ∃ x : ℝ, x * h = 1 ∧ 0 < x := ⟨_, dc _ _ h0, by positivity⟩
  have αx : α * x < 1 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (h * r) < _ * (h * r)) (by positivity)
    have e : α * x * (h * r) = (α * r) * (x * h) := by ring
    rw [e, hα, hx]; linarith
  have J0 : 0 < 1 + (k * y) ^ 2 := by positivity
  obtain ⟨l, hl⟩ : ∃ l, l = max 0 (x * (1 + y ^ 2) - p * y) := ⟨_, rfl⟩
  have l0 : 0 ≤ l := by rw [hl]; exact le_max_left _ _
  have l1 : x * (1 + y ^ 2) - p * y ≤ l := by rw [hl]; exact le_max_right _ _
  have c22 : A * α * l < 1 + (k * y) ^ 2 := by
    rw [hl]; rcases max_choice 0 (x * (1 + y ^ 2) - p * y) with w | w <;> rw [w]
    · rw [mul_zero]; exact J0
    · refine lt_of_mul_lt_mul_right (?_ : _ * (h * r) < _ * (h * r)) (by positivity)
      have e : A * α * (x * (1 + y ^ 2) - p * y) * (h * r) = A * (α * r) * ((x * h) * (1 + y ^ 2) - p * y * h) := by ring
      rw [e, hα, hx]; rw [vJ] at q'; linarith
  have Aα : α ≤ A * α := by have := mul_lt_mul_of_pos_right A1 α0; linarith
  have h2 := pow_pos h0 2
  have pA : p * y ≤ A * α := by
    refine le_of_mul_le_mul_right (?_ : _ * r ≤ _ * r) r0
    rw [show A * α * r = A by rw [mul_assoc, hα, mul_one], eA]; linarith
  have αt : 1 ≤ α * t := by rw [← hα]; exact mul_le_mul_of_nonneg_left rt.le α0.le
  have αt' := mul_le_mul_of_nonneg_right Aα t0.le
  have Ae : A * α * r = A := by rw [mul_assoc, hα, mul_one]
  have xh : x * h ^ 2 = h := by have : x * h ^ 2 = (x * h) * h := by ring
                                rw [this, hx, one_mul]
  have l1h := mul_le_mul_of_nonneg_right l1 h2.le
  have pAh := mul_le_mul_of_nonneg_right pA h2.le
  have e4 : (x * (1 + y ^ 2) - p * y) * h ^ 2 = (1 + y ^ 2 - p * y * h) * h := by linear_combination (1 + y ^ 2) * xh
  have py := mul_pos p0 y0
  have hy2 : 0 < (1 + y ^ 2) * h := by positivity
  have lr := mul_nonneg l0 r0.le
  refine H.bd h0.ne' x α l (A * α) x0.le l0 α0.le hα.ge (by rw [Ae, hA]) (by rw [← hA]; linarith) pA (by linarith) (by have := mul_pos α0 h2; linarith) xh.ge (by linarith) (by linarith) (by linarith) αx c22 ?_ ?_
  · have := mul_le_mul_of_nonneg_right Aα l0; linarith
  · have i1 := mul_lt_mul_of_pos_left αx (by linarith : 0 < A); linarith

/-- **Section 4, `s ≥ 2/3`.** -/
theorem Bch.wide {p k a r s t y h : ℝ} (H : Bch p k a r s t y h) (y0 : 0 < y) (h0 : 0 ≤ h) (e0 : h < p * y) (s2 : 2 / 3 ≤ s) (two : k ^ 2 * (y * (1 + s * y)) ≤ p * r) : False := by
  have n := H.num
  have H' := H.toC
  have p0 := n.p0; have k0 := n.k0; have r0 := n.r0; have s0 := n.s0; have a0 := n.a0; have rs := n.rs; have pk := n.pk; have p3 := n.p3
  have sT := n.swap.rt
  have bk := n.swap.ak
  generalize 1 / (p * t) = T at H' sT
  have b0 : 0 < a * p + r * k := by positivity
  generalize a * p + r * k = b at H' b0 bk
  have p2 : p ^ 2 ≤ 1 / 9 := by have := mul_le_mul p3 p3 (by linarith) zero_le_one; linarith
  have r2 : r ≤ 1 / 2 := by by_contra q; have := mul_lt_mul'' (not_le.1 q) (lt_of_lt_of_le (by norm_num : (0.66:ℝ) < 2 / 3) s2) (by norm_num) (by norm_num); have := mul_le_mul_of_nonneg_left s2 r0.le; linarith
  have rr : r ^ 2 ≤ 1 / 4 := by have := mul_le_mul r2 r2 r0.le (by norm_num); linarith
  have k2 := pow_pos k0 2
  have ky : k ^ 2 * y ≤ r ^ 2 * s := by have : 0 < k ^ 2 * (y * (s * y)) := by positivity
                                        have : p * r = r ^ 2 * s := by rw [← rs]; ring
                                        linarith
  have ksy : s * (k ^ 2 - r ^ 2) ≤ k ^ 2 * (s - y) := by linarith
  have kr : 23 / 36 ≤ k ^ 2 - r ^ 2 := by linarith
  have sy : 0 < s - y := by
    refine (mul_pos_iff_of_pos_left k2).1 ?_; have := mul_pos s0 (by linarith : 0 < k ^ 2 - r ^ 2); linarith
  have ys : y < s := by linarith
  have Ty : 0 < T - y := by linarith
  have T0 : 0 < T := by linarith
  obtain ⟨E, kE, E0⟩ : ∃ E, k * E = p * y - h ∧ 0 < E := ⟨(p * y - h) / k, by field_simp, div_pos (by linarith) k0⟩
  have sy1 : 0 < 1 + s * y := by positivity
  have V0 : 0 < 1 + s ^ 2 := by positivity
  have main : E * b * (1 + s * y) < (s - y) ^ 2 := by
    refine lt_of_mul_lt_mul_left (?_ : k ^ 4 * _ < k ^ 4 * _) (by positivity)
    have i1 : k ^ 2 * (E * b * (1 + s * y)) ≤ p * r * (1 + s ^ 2) * (y * (1 + s * y)) := by
      have e : k ^ 2 * (E * b * (1 + s * y)) = (k * E) * (b * k) * (1 + s * y) := by ring
      rw [e, kE, bk]; have : 0 ≤ h * (r * (1 + s ^ 2)) * (1 + s * y) := by positivity
      linarith
    have i2 := mul_le_mul_of_nonneg_left i1 k2.le
    have i3 := mul_le_mul_of_nonneg_left two (by positivity : 0 ≤ p * r * (1 + s ^ 2))
    have i4 : (s * (k ^ 2 - r ^ 2)) ^ 2 ≤ (k ^ 2 * (s - y)) ^ 2 := pow_le_pow_left₀ (mul_nonneg s0.le (by linarith)) ksy 2
    have i5 : r ^ 2 * (r ^ 2 + p ^ 2) < (k ^ 2 - r ^ 2) ^ 2 := by
      have j1 := mul_le_mul rr (by linarith : r ^ 2 + p ^ 2 ≤ 13 / 36) (by positivity) (by norm_num)
      have j2 := mul_le_mul kr kr (by norm_num) (by linarith); linarith
    have i6 := mul_lt_mul_of_pos_left i5 (pow_pos s0 2)
    have e1 : p * r * (1 + s ^ 2) * (p * r) = s ^ 2 * (r ^ 2 * (r ^ 2 + p ^ 2)) := by rw [← rs]; ring
    rw [e1] at i3; linarith
  obtain ⟨g, hg, g0⟩ : ∃ g : ℝ, g * (s - y) = 1 + s * y ∧ 0 < g := ⟨_, dc _ _ sy, by positivity⟩
  obtain ⟨l, hl, l0⟩ : ∃ l : ℝ, l * (s - y) = b * (1 + y ^ 2) ∧ 0 < l := ⟨_, dc _ _ sy, by positivity⟩
  have fg : 1 + T * y ≤ g * (T - y) := by
    refine le_of_mul_le_mul_right (?_ : _ * (s - y) ≤ _ * (s - y)) sy
    have e : g * (T - y) * (s - y) = (1 + s * y) * (T - y) := by rw [← hg]; ring
    have := mul_pos (by linarith : 0 < T - s) (by positivity : 0 < 1 + y ^ 2)
    rw [e]; linarith
  have eg := mul_le_mul_of_nonneg_left fg E0.le
  have yg : y ≤ g := by refine le_of_mul_le_mul_right (?_ : _ * (s - y) ≤ _ * (s - y)) sy; rw [hg]; have := mul_pos y0 y0; linarith
  have lk : p * (1 + y ^ 2) ≤ l * k := by
    refine le_of_mul_le_mul_right (?_ : _ * (s - y) ≤ _ * (s - y)) sy
    have e : l * k * (s - y) = (b * k) * (1 + y ^ 2) := by linear_combination k * hl
    rw [e, bk]
    have i1 : p * (s - y) ≤ r * (1 + s ^ 2) := by rw [← rs]; have := mul_pos (mul_pos r0 s0) y0; linarith
    have := mul_le_mul_of_nonneg_right i1 (by positivity : 0 ≤ 1 + y ^ 2); linarith
  have c22 : E * g * l < 1 + y ^ 2 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (s - y) ^ 2 < _ * (s - y) ^ 2) (by positivity)
    have e : E * g * l * (s - y) ^ 2 = E * (g * (s - y)) * (l * (s - y)) := by ring
    have := mul_lt_mul_of_pos_right main (by positivity : 0 < 1 + y ^ 2)
    rw [e, hg, hl]; linarith
  have Eg := mul_le_mul_of_nonneg_left yg (mul_pos k0 E0).le
  have G2 : 0 < p * y ^ 2 := by positivity
  have EE := pow_pos E0 2
  have q1 : 0 < E * g * k := by positivity
  have q2 : 0 < p * (1 + y ^ 2) := by positivity
  have q3 : 0 < b * (1 + y ^ 2) := by positivity
  have q4 : 0 < E * (1 + s * y) := by positivity
  have q5 : 0 < E * (1 + T * y) := by positivity
  have q6 := mul_pos l0 Ty
  have q7 : E * g * (s - y) = E * (1 + s * y) := by rw [← hg]; ring
  have q8 : 0 < k * (E * y) := by positivity
  have q9 := mul_pos T0 y0
  exact H'.ce (-E) (by linarith) ys (-1) (by norm_num) (by linarith) 0 g l (E * g) le_rfl l0.le g0.le (by positivity) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by rw [mul_zero]; exact one_pos) (by linarith) (by linarith) (by rw [mul_zero, zero_mul]; positivity)

/-- **Section 5**: `y = -u < 0`, `h < -pu`. -/
theorem Bch.neg_neg {p k a r s t u h : ℝ} (H : Bch p k a r s t (-u) h) (u0 : 0 < u) (e0 : h < -(p * u)) : False := by
  have n := H.num
  have H' := H.toC
  have p0 := n.p0; have k0 := n.k0; have r0 := n.r0; have s0 := n.s0; have t0 := n.t0; have rt := n.rt; have a0 := n.a0; have rs := n.rs; have pk := n.pk; have ak := n.ak
  have pu := mul_pos p0 u0
  rcases le_or_gt 1 (s * u) with su | su
  · have sT := n.swap.rt
    generalize 1 / (p * t) = T at H' sT
    have b0 : 0 < a * p + r * k := by positivity
    generalize a * p + r * k = b at H' b0
    have T0 : 0 < T := by linarith
    have Tu : 1 ≤ T * u := su.trans (mul_le_mul_of_nonneg_right sT.le u0.le)
    obtain ⟨E, kE, E0⟩ : ∃ E, k * E = -(p * u) - h ∧ 0 < E := ⟨(-(p * u) - h) / k, by field_simp, div_pos (by linarith) k0⟩
    have su0 : 0 < s + u := by linarith
    have Tu0 : 0 < T + u := by linarith
    obtain ⟨α, hα, α0⟩ : ∃ α : ℝ, α * (s + u) = s * u - 1 ∧ 0 ≤ α := ⟨_, dc _ _ su0, div_nonneg (by linarith) su0.le⟩
    obtain ⟨β, hβ, β0⟩ : ∃ β : ℝ, β * (T + u) = T * u - 1 ∧ 0 ≤ β := ⟨_, dc _ _ Tu0, div_nonneg (by linarith) Tu0.le⟩
    obtain ⟨γ, hγ, γ0⟩ : ∃ γ : ℝ, γ * k = p * (1 + u ^ 2) + k * (E * u) ∧ 0 < γ := ⟨_, dc _ _ k0, by positivity⟩
    obtain ⟨η, hη, η0⟩ : ∃ η : ℝ, η * (s + u) = b * (1 + u ^ 2) ∧ 0 < η := ⟨_, dc _ _ su0, by positivity⟩
    have q1 := mul_nonneg β0 su0.le; have q2 := mul_nonneg α0 Tu0.le; have q3 := mul_pos u0 su0; have q4 := mul_pos u0 Tu0
    have q5 := mul_pos η0 k0; have q6 := mul_nonneg (mul_nonneg E0.le α0) k0.le; have q7 := mul_nonneg (mul_nonneg E0.le β0) k0.le
    have q8 := mul_pos γ0 su0; have q9 := mul_nonneg (mul_nonneg E0.le β0) su0.le
    have q10 := mul_pos γ0 Tu0; have q11 := mul_nonneg (mul_nonneg E0.le α0) Tu0.le; have q12 := mul_pos η0 Tu0
    have q13 : E * α * (s + u) = E * (s * u - 1) := by rw [← hα]; ring
    have q14 : E * β * (T + u) = E * (T * u - 1) := by rw [← hβ]; ring
    have q15 : 0 < p * (1 + u ^ 2) := by positivity
    have q16 : 0 < k * (E * u) := by positivity
    have q17 : 0 < b * (1 + u ^ 2) := by positivity
    have q18 := mul_nonneg E0.le (by linarith : 0 ≤ s * u - 1)
    have q19 := mul_nonneg E0.le (by linarith : 0 ≤ T * u - 1)
    have q20 : 0 < p * u ^ 2 := by positivity
    have K0 : 0 < 1 + (-u) ^ 2 + (-E) ^ 2 := by positivity
    exact H'.ce (-E) (by linarith) (by linarith) (-1) (by norm_num) (by linarith) (u + α + β) 0 (γ + η + E * α + E * β) 0 (by positivity) (by positivity) le_rfl le_rfl (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by rw [zero_mul]; exact one_pos) (by rw [zero_mul]; exact K0) (by rw [zero_mul, zero_mul]; exact K0) (by rw [zero_mul, zero_mul]; exact K0)
  · have h1 : 0 < -h := by linarith
    have h2 : 0 < h ^ 2 := by have := pow_pos h1 2; linarith
    have pur : p * u < r := by rw [← rs]; have := mul_lt_mul_of_pos_left su r0; linarith
    obtain ⟨α, hα, α0⟩ : ∃ α : ℝ, α * r = 1 ∧ 0 < α := ⟨_, dc _ _ r0, by positivity⟩
    obtain ⟨β, hβ, β0⟩ : ∃ β : ℝ, β * -h = 1 ∧ 0 < β := ⟨_, dc _ _ h1, by positivity⟩
    have c1 : α * (p * u) < 1 := by rw [← hα]; exact mul_lt_mul_of_pos_left pur α0
    have c2 : β * (p * u) < 1 := by rw [← hβ]; exact mul_lt_mul_of_pos_left (by linarith) β0
    have J1 : 1 ≤ 1 + (k * -u) ^ 2 := by have := sq_nonneg (k * -u); linarith
    have eA : a * (k * -u) = -(s * (1 + r ^ 2) * u) := by rw [← ak]; ring
    have A0 : 0 < s * (1 + r ^ 2) * u := by positivity
    obtain ⟨n₁, hn₁⟩ : ∃ n₁, n₁ = max α β := ⟨_, rfl⟩
    obtain ⟨n₂, hn₂⟩ : ∃ n₂, n₂ = max α (β * (1 + u ^ 2) - p * u) := ⟨_, rfl⟩
    have m1 : α ≤ n₁ := by rw [hn₁]; exact le_max_left _ _
    have m2 : β ≤ n₁ := by rw [hn₁]; exact le_max_right _ _
    have m3 : α ≤ n₂ := by rw [hn₂]; exact le_max_left _ _
    have m4 : β * (1 + u ^ 2) - p * u ≤ n₂ := by rw [hn₂]; exact le_max_right _ _
    have n20 : 0 < n₂ := by linarith
    have bh : β * h ^ 2 = -h := by have : β * h ^ 2 = (β * -h) * -h := by ring
                                   rw [this, hβ, one_mul]
    have g1 := mul_le_mul_of_nonneg_right m1 r0.le; have g2 := mul_le_mul_of_nonneg_right m2 h2.le; have g3 := mul_le_mul_of_nonneg_right m3 r0.le; have g4 := mul_le_mul_of_nonneg_right m4 h2.le
    have g5 := mul_le_mul_of_nonneg_right m3 t0.le
    have g6 := mul_le_mul_of_nonneg_left rt.le α0.le
    have g7 := mul_pos pu h2
    have g8 : 0 < (1 + u ^ 2) * -h := by positivity
    have e4 : (β * (1 + u ^ 2) - p * u) * h ^ 2 = -((1 + u ^ 2) * h) - p * u * h ^ 2 := by linear_combination (1 + u ^ 2) * bh
    refine H.bd (by linarith) 0 n₁ (p * u) n₂ le_rfl pu.le (by linarith) (by linarith) (by rw [eA]; linarith) ?_ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by rw [mul_zero]; exact one_pos) ?_ ?_ (by rw [mul_zero]; linarith)
    · have e6 : p * u * r = s * r ^ 2 * u := by rw [← rs]; ring
      rw [eA, e6]; linarith
    · rw [hn₂]; rcases max_choice α (β * (1 + u ^ 2) - p * u) with w | w <;> rw [w]
      · linarith
      · have i1 := mul_lt_mul_of_pos_right c2 (by positivity : 0 < 1 + u ^ 2)
        have e : (k * -u) ^ 2 = u ^ 2 - (p * u) ^ 2 := by linear_combination u ^ 2 * pk
        rw [e]; linarith
    · rw [hn₁]; rcases max_choice α β with w | w <;> rw [w] <;> linarith

/-- **(3)**: failure at `C, E` for `y = -u`, `e > 0`. -/
theorem Bch.three {p k a r s t u h e : ℝ} (H : Bch p k a r s t (-u) h) (u0 : 0 < u) (ke : k * e = h + p * u) (e0 : 0 < e) :
    k * (1 + e ^ 2) ≤ e * (p * u) ∨ s + u + s * e ^ 2 ≤ e * ((a * p + r * k) * u) := by
  by_contra q; push Not at q
  obtain ⟨q1, q2⟩ := q
  have n := H.num
  have H' := H.toC
  have p0 := n.p0; have k0 := n.k0; have r0 := n.r0; have s0 := n.s0; have a0 := n.a0
  have sT := n.swap.rt
  generalize 1 / (p * t) = T at H' sT
  have b0 : 0 < a * p + r * k := by positivity
  generalize a * p + r * k = b at H' b0 q2
  have T0 : 0 < T := by linarith
  have su0 : 0 < s + u := by linarith
  have Tu0 : 0 < T + u := by linarith
  have pk2 : p < 2 * k := by
    have p3 := n.p3; have pk := n.pk
    by_contra w; have := mul_self_le_mul_self (by linarith : 0 ≤ 2 * k) (not_lt.1 w); have := mul_le_mul p3 p3 (by linarith) zero_le_one; linarith
  have G0 : 0 < 1 + u ^ 2 := by positivity
  have eu := mul_pos e0 u0
  have e20 := pow_pos e0 2
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g * (s + u) = 1 - s * u := ⟨_, dc _ _ su0⟩
  obtain ⟨m, hm⟩ : ∃ m, m = max 0 g := ⟨_, rfl⟩
  have m0 : 0 ≤ m := by rw [hm]; exact le_max_left _ _
  have gm : g ≤ m := by rw [hm]; exact le_max_right _ _
  have gm' := mul_le_mul_of_nonneg_right gm su0.le
  have um : m * u < 1 := by
    rw [hm]; rcases max_choice 0 g with w | w <;> rw [w]
    · rw [zero_mul]; exact one_pos
    · refine lt_of_mul_lt_mul_right (?_ : _ * (s + u) < _ * (s + u)) su0.le
      have e : g * u * (s + u) = u * (1 - s * u) := by rw [← hg]; ring
      have : 0 < s * u ^ 2 := by positivity
      rw [e]; linarith
  have fm : 1 - T * u ≤ m * (T + u) := by
    refine le_of_mul_le_mul_right (?_ : _ * (s + u) ≤ _ * (s + u)) su0
    have i1 := mul_le_mul_of_nonneg_right gm' Tu0.le
    rw [hg] at i1
    have := mul_pos (by linarith : 0 < T - s) G0; linarith
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β * k = p * (1 + u ^ 2) - k * (e * u) := ⟨_, dc _ _ k0⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ * (s + u) = b * (1 + u ^ 2) + e * (1 - s * u) := ⟨_, dc _ _ su0⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ * k = p := ⟨_, dc _ _ k0⟩
  obtain ⟨n₂, hn⟩ : ∃ n₂, n₂ = max (max β γ) (max δ (e * m)) := ⟨_, rfl⟩
  have w1 : β ≤ n₂ := by rw [hn]; exact (le_max_left _ _).trans (le_max_left _ _)
  have w2 : γ ≤ n₂ := by rw [hn]; exact (le_max_right _ _).trans (le_max_left _ _)
  have w3 : δ ≤ n₂ := by rw [hn]; exact (le_max_left _ _).trans (le_max_right _ _)
  have w4 : e * m ≤ n₂ := by rw [hn]; exact (le_max_right _ _).trans (le_max_right _ _)
  have n0 : 0 ≤ n₂ := (mul_nonneg e0.le m0).trans w4
  have K2 : 2 * (e * u) ≤ 1 + u ^ 2 + e ^ 2 := by have := sq_nonneg (e - u); linarith
  have e2m : e * m * (e * u) < 1 + u ^ 2 + e ^ 2 := by have := mul_lt_mul_of_pos_left um e20; have := pow_pos u0 2; linarith
  have c22 : n₂ * (e * u) < 1 + u ^ 2 + e ^ 2 := by
    rw [hn]
    rcases max_choice (max β γ) (max δ (e * m)) with v | v <;> rw [v]
    · rcases max_choice β γ with v | v <;> rw [v]
      · refine lt_of_mul_lt_mul_right (?_ : _ * k < _ * k) k0.le
        have i : β * (e * u) * k = (p * (1 + u ^ 2) - k * (e * u)) * (e * u) := by rw [← hβ]; ring
        have := mul_lt_mul_of_pos_right q1 G0
        rw [i]; linarith
      · refine lt_of_mul_lt_mul_right (?_ : _ * (s + u) < _ * (s + u)) su0.le
        have i : γ * (e * u) * (s + u) = (b * (1 + u ^ 2) + e * (1 - s * u)) * (e * u) := by rw [← hγ]; ring
        have := mul_lt_mul_of_pos_right q2 G0
        rw [i]; linarith
    · rcases max_choice δ (e * m) with v | v <;> rw [v]
      · refine lt_of_mul_lt_mul_right (?_ : _ * k < _ * k) k0.le
        have i : δ * (e * u) * k = p * (e * u) := by rw [← hδ]; ring
        have := mul_lt_mul_of_pos_right pk2 eu
        have := mul_le_mul_of_nonneg_left K2 k0.le
        rw [i]; linarith
      · exact e2m
  have g1 := mul_le_mul_of_nonneg_right w1 k0.le; have g2 := mul_le_mul_of_nonneg_right w2 su0.le; have g3 := mul_le_mul_of_nonneg_right w3 k0.le
  rw [hβ] at g1; rw [hγ] at g2; rw [hδ] at g3
  have g4 := mul_le_mul_of_nonneg_right w4 Tu0.le
  have g5 := mul_le_mul_of_nonneg_left fm e0.le
  have pG : 0 < p * (1 + u ^ 2) := by positivity
  have bG : 0 < b * (1 + u ^ 2) := by positivity
  have uu := pow_pos u0 2
  have euk := mul_pos eu k0
  have us := mul_pos eu s0; have uT := mul_pos eu T0
  have eK : 1 + (-u) ^ 2 + e ^ 2 = 1 + u ^ 2 + e ^ 2 := by ring
  have l1 : e * 1 ≤ e * (1 + u ^ 2) := mul_le_mul_of_nonneg_left (by linarith) e0.le
  refine H'.ce e (by linarith) (by linarith) 1 (by norm_num) (by linarith) u m (e * u) n₂ u0.le eu.le m0 n0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) um (by rw [eK]; exact c22) (by rw [eK]; linarith) (by rw [eK]; linarith)

/-- **(4), (5), (6)**: what is left for negative `y = -u`. -/
theorem Bch.left {p k a r s t u h : ℝ} (H : Bch p k a r s t (-u) h) (u0 : 0 < u) (e0 : -(p * u) < h) :
    s * h < r * u ∧ s < (1 + s ^ 2) * u ∧ (1 / 2 < r → s * (1 + s ^ 2) < k ^ 2 * u ∧ h * (r * (1 + (k * u) ^ 2) - p * u) ≤ 1 + u ^ 2) := by
  have n := H.num
  have p0 := n.p0; have k0 := n.k0; have r0 := n.r0; have s0 := n.s0; have t0 := n.t0; have a0 := n.a0; have rs := n.rs; have pk := n.pk; have p3 := n.p3; have ak := n.ak; have rt := n.rt
  have bk := n.swap.ak
  obtain ⟨e, ke, e1⟩ : ∃ e, k * e = h + p * u ∧ 0 < e := ⟨(h + p * u) / k, by field_simp, div_pos (by linarith) k0⟩
  have three := H.three u0 ke e1
  obtain ⟨b, hb⟩ : ∃ b, b = a * p + r * k := ⟨_, rfl⟩
  have b0 : 0 < b := by rw [hb]; positivity
  rw [← hb] at three bk
  have pu := mul_pos p0 u0
  have p2 : p ^ 2 ≤ 1 / 9 := by have := mul_le_mul p3 p3 (by linarith) zero_le_one; linarith
  have k2 : 8 / 9 ≤ k ^ 2 := by linarith
  have k1 : 8 / 9 ≤ k := by have := n.k1; have := mul_lt_mul_of_pos_left this k0; linarith
  have two1 : k * (1 + e ^ 2) ≤ e * (p * u) → 2 * k ≤ p * u := fun q => by
    refine le_of_mul_le_mul_left (?_ : e * _ ≤ e * _) e1; have := mul_nonneg k0.le (sq_nonneg (e - 1)); linarith
  have four : s * h < r * u := by
    rcases three with q | q
    · have i1 : k * e < p * u := by refine lt_of_mul_lt_mul_left (?_ : e * _ < e * _) e1.le; linarith
      have := mul_pos r0 u0; have := mul_neg_of_pos_of_neg s0 (by linarith : h < 0); linarith
    · have i1 : s * e < b * u := by refine lt_of_mul_lt_mul_left (?_ : e * _ < e * _) e1.le; linarith
      have i2 := mul_lt_mul_of_pos_left i1 k0
      have i3 : k * (b * u) = r * (1 + s ^ 2) * u := by rw [← bk]; ring
      have i4 : k * (s * e) = s * h + r * s ^ 2 * u := by rw [show k * (s * e) = s * (k * e) by ring, ke, ← rs]; ring
      rw [i3, i4] at i2; linarith
  have six : 1 / 2 < r → s * (1 + s ^ 2) < k ^ 2 * u ∧ h * (r * (1 + (k * u) ^ 2) - p * u) ≤ 1 + u ^ 2 := fun r2 => by
    have s2 : s < 2 / 3 := by by_contra w; have := mul_lt_mul_of_pos_right r2 s0; linarith
    have ss : s ^ 2 ≤ 4 / 9 := by have := mul_le_mul s2.le s2.le s0.le (by norm_num); linarith
    have su := mul_pos s0 u0
    have uu := pow_pos u0 2
    have kuu := mul_le_mul_of_nonneg_right k2 uu.le
    have Jsu : 0 < 1 + (k * u) ^ 2 - s * u := by
      have := sq_nonneg (s * u - 2); have := mul_le_mul_of_nonneg_right ss uu.le; linarith
    have rJ : r * (1 + (k * u) ^ 2) - p * u = r * (1 + (k * u) ^ 2 - s * u) := by rw [← rs]; ring
    have rJ0 := mul_pos r0 Jsu
    have sixb : h * (r * (1 + (k * u) ^ 2) - p * u) ≤ 1 + u ^ 2 := by
      by_contra q; push Not at q
      have h0 : 0 < h := by rw [rJ] at q; exact (mul_pos_iff_of_pos_right rJ0).1 (by linarith)
      have ku : (k * u) ^ 2 = u ^ 2 - (p * u) ^ 2 := by linear_combination u ^ 2 * pk
      have hr : 1 < h * r := by
        rw [rJ] at q
        refine lt_of_mul_lt_mul_right (?_ : _ * (1 + (k * u) ^ 2 - s * u) < _ * (1 + (k * u) ^ 2 - s * u)) Jsu.le
        have := sq_nonneg (p * u); linarith
      obtain ⟨α, hα, α0⟩ : ∃ α : ℝ, α * r = 1 ∧ 0 < α := ⟨_, dc _ _ r0, by positivity⟩
      obtain ⟨x, hx, x0⟩ : ∃ x : ℝ, x * h = 1 ∧ 0 < x := ⟨_, dc _ _ h0, by positivity⟩
      have αx : α * x < 1 := by
        refine lt_of_mul_lt_mul_right (?_ : _ * (h * r) < _ * (h * r)) (by positivity)
        have e : α * x * (h * r) = (α * r) * (x * h) := by ring
        rw [e, hα, hx]; linarith
      have J1 : 1 ≤ 1 + (k * -u) ^ 2 := by have := sq_nonneg (k * -u); linarith
      have eJ : 1 + (k * -u) ^ 2 = 1 + (k * u) ^ 2 := by ring
      have eA : a * (k * -u) = -(s * (1 + r ^ 2) * u) := by rw [← ak]; ring
      have A0 : 0 < s * (1 + r ^ 2) * u := by positivity
      obtain ⟨l, hl⟩ : ∃ l, l = max (x * (1 + u ^ 2) + p * u) (α * (s * (1 + r ^ 2) * u - 1)) := ⟨_, rfl⟩
      have l1 : x * (1 + u ^ 2) + p * u ≤ l := by rw [hl]; exact le_max_left _ _
      have l2 : α * (s * (1 + r ^ 2) * u - 1) ≤ l := by rw [hl]; exact le_max_right _ _
      have xG : 0 < x * (1 + u ^ 2) := by positivity
      have h2 := pow_pos h0 2
      have xh : x * h ^ 2 = h := by have : x * h ^ 2 = (x * h) * h := by ring
                                    rw [this, hx, one_mul]
      have g1 := mul_le_mul_of_nonneg_right l1 h2.le
      have g2 := mul_le_mul_of_nonneg_right l2 r0.le
      have e1 : α * (s * (1 + r ^ 2) * u - 1) * r = s * (1 + r ^ 2) * u - 1 := by linear_combination (s * (1 + r ^ 2) * u - 1) * hα
      have e2 : (x * (1 + u ^ 2) + p * u) * h ^ 2 = (1 + u ^ 2) * h + p * u * h ^ 2 := by linear_combination (1 + u ^ 2) * xh
      have g3 := mul_le_mul_of_nonneg_left rt.le α0.le
      have g4 := mul_pos α0 h2
      have g5 : 0 < (1 + u ^ 2) * h := by positivity
      have g6 := mul_pos pu h2
      have c22 : α * l < 1 + (k * -u) ^ 2 := by
        rw [hl, eJ]; rcases max_choice (x * (1 + u ^ 2) + p * u) (α * (s * (1 + r ^ 2) * u - 1)) with w | w <;> rw [w]
        · refine lt_of_mul_lt_mul_right (?_ : _ * (h * r) < _ * (h * r)) (by positivity)
          have e : α * (x * (1 + u ^ 2) + p * u) * (h * r) = (α * r) * ((x * h) * (1 + u ^ 2) + p * u * h) := by ring
          rw [e, hα, hx]; linarith
        · refine lt_of_mul_lt_mul_right (?_ : _ * (r * r) < _ * (r * r)) (by positivity)
          have e : α * (α * (s * (1 + r ^ 2) * u - 1)) * (r * r) = (α * r) * (α * r) * (s * (1 + r ^ 2) * u - 1) := by ring
          rw [e, hα]
          have rr : 1 / 4 < r ^ 2 := by have := mul_lt_mul'' r2 r2 (by norm_num) (by norm_num); linarith
          have i1 := mul_nonneg (by positivity : 0 ≤ 1 + r ^ 2) (sq_nonneg (s * u - 2))
          have i2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ss uu.le) (by positivity : 0 ≤ 1 + r ^ 2)
          have i3 := mul_le_mul_of_nonneg_left kuu (sq_nonneg r)
          have i4 := mul_pos (by linarith : 0 < 7 * r ^ 2 - 1) uu
          linarith
      refine H.bd h0.ne' x α l α x0.le (by linarith) α0.le hα.ge (by rw [eA]; linarith) (by rw [eA]; linarith) (by linarith) (by linarith) (by linarith) xh.ge (by linarith) (by linarith) (by linarith) αx c22 c22 (by linarith)
    refine ⟨?_, sixb⟩
    by_contra q; push Not at q
    have u13 : u ≤ 13 / 8 * s := by
      have i1 := mul_le_mul_of_nonneg_left ss s0.le; have i2 := mul_le_mul_of_nonneg_right k2 u0.le; linarith
    have ru : r * u ≤ 13 / 24 := by have := mul_le_mul_of_nonneg_left u13 r0.le; linarith
    rcases three with w | w
    · have i1 := two1 w
      have i2 : p * u = s * (r * u) := by rw [← rs]; ring
      have i3 := mul_le_mul_of_nonneg_left ru s0.le
      rw [i2] at i1; linarith
    · have rh : r * h * (1 - s ^ 2) ≤ 5 / 4 := by
        rw [rJ] at sixb
        refine le_of_mul_le_mul_right (?_ : _ * (1 + (k * u) ^ 2 - s * u) ≤ _ * (1 + (k * u) ^ 2 - s * u)) Jsu
        have i1 := mul_le_mul_of_nonneg_right sixb (by linarith : 0 ≤ 1 - s ^ 2)
        have i2 := sq_nonneg (u / 3 - s)
        have i3 := sq_nonneg (s * u - 7 / 24)
        linarith
      have id : k ^ 2 * (s + u + s * e ^ 2 - e * (b * u)) = s * (k ^ 2 - r ^ 2 * u ^ 2) + u * (k ^ 2 - r * h * (1 - s ^ 2)) + s * h ^ 2 := by
        have e1 : k ^ 2 * (s * e ^ 2) = s * (h + p * u) ^ 2 := by rw [← ke]; ring
        have e2 : k ^ 2 * (e * (b * u)) = (h + p * u) * (r * (1 + s ^ 2)) * u := by rw [← ke, ← bk]; ring
        have e3 : k ^ 2 * (s + u + s * e ^ 2 - e * (b * u)) = k ^ 2 * s + k ^ 2 * u + k ^ 2 * (s * e ^ 2) - k ^ 2 * (e * (b * u)) := by ring
        rw [e3, e1, e2, ← rs]; ring
      have i1 := mul_nonneg (by positivity : 0 ≤ k ^ 2) (by linarith : 0 ≤ e * (b * u) - (s + u + s * e ^ 2))
      have ru2 : r ^ 2 * u ^ 2 ≤ 169 / 576 := by have := mul_le_mul ru ru (by positivity) (by norm_num); linarith
      have i2 := mul_le_mul_of_nonneg_left (by linarith : 8 / 9 - 169 / 576 ≤ k ^ 2 - r ^ 2 * u ^ 2) s0.le
      have i3 := mul_le_mul_of_nonneg_left (by linarith : 8 / 9 - 5 / 4 ≤ k ^ 2 - r * h * (1 - s ^ 2)) u0.le
      have i4 : 0 ≤ s * h ^ 2 := by positivity
      linarith
  refine ⟨four, ?_, six⟩
  rcases lt_or_ge (1 / 2) r with r2 | r2
  · obtain ⟨i, -⟩ := six r2
    have i1 : k ^ 2 * u ≤ 1 * u := mul_le_mul_of_nonneg_right (by have := pow_pos p0 2; linarith) u0.le
    have : 0 < s ^ 2 * u := by positivity
    have : 0 < s * s ^ 2 := by positivity
    linarith
  · by_contra q; push Not at q
    have kbu : k * (b * u) ≤ p := by
      have i3 : k * (b * u) = r * ((1 + s ^ 2) * u) := by rw [show k * (b * u) = b * k * u by ring, bk]; ring
      rw [i3, ← rs]; exact mul_le_mul_of_nonneg_left q r0.le
    rcases three with w | w
    · have i1 := two1 w
      have i2 : 2 * (p * u) ≤ r := by
        have e : 2 * (p * u) = r * (2 * s * u) := by rw [← rs]; ring
        have j1 := mul_nonneg u0.le (sq_nonneg (s - 1))
        have j2 : 2 * s * u ≤ 1 := by
          by_contra v; push Not at v
          have j3 : 2 * s * ((1 + s ^ 2) * u) ≤ 2 * s * s := mul_le_mul_of_nonneg_left q (by linarith)
          have j4 := mul_lt_mul_of_pos_right v (by positivity : 0 < 1 + s ^ 2)
          have j5 : 2 * s * ((1 + s ^ 2) * u) ≤ 2 * s ^ 2 := by linarith
          -- `1 + s² < 2s²`, so `s > 1`; then `p = rs` and `r ≤ 1/2` give nothing, use `p ≤ 1/3`
          have j6 : 1 < s ^ 2 := by linarith
          have j7 : p * u * (1 + s ^ 2) ≤ p * s := by have := mul_le_mul_of_nonneg_left q p0.le; linarith
          have j8 := mul_le_mul_of_nonneg_right i1 (by positivity : 0 ≤ 1 + s ^ 2)
          have j9 := mul_le_mul_of_nonneg_right k1 (by positivity : 0 ≤ 1 + s ^ 2)
          have j10 := mul_le_mul_of_nonneg_right p3 s0.le
          have := sq_nonneg (s - 1); linarith
        rw [e]; have := mul_le_mul_of_nonneg_left j2 r0.le; linarith
      linarith
    · have i1 : 2 * s < b * u := by
        refine lt_of_mul_lt_mul_left (?_ : e * _ < e * _) e1.le; have := mul_nonneg s0.le (sq_nonneg (e - 1)); linarith
      have i2 := mul_lt_mul_of_pos_left i1 k0
      have i3 := mul_le_mul_of_nonneg_right k1 s0.le
      have i4 := mul_le_mul_of_nonneg_right r2 s0.le
      linarith

end ChainOfThree
