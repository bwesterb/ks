import MissThree.Exceptional

/-! # Two common blockers, one exceptional (096b, section 2) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SevenApart SharedRays StarFilling

namespace MissThree

variable {V : Type} {x y : V → E} {F : Finset (Finset V)} {t₀ t₁ : Finset V} {A B C D a b c a' b' c' d' : V}

/-- The slopes of 096b, section 2, without the factors of the three vectors; `M = m² + 1`, `m = -αq/p`. -/
theorem slopes_two {p q α e m : ℝ} (hp : 0 < p) (hq : 0 < q) (hα : 1 < α) (he : 1 < e) (hm : p * m = -(α * q))
    (e1 : (1 + p ^ 2 + q ^ 2) * (1 + α / p ^ 2 + e / q ^ 2) = α * e) :
    p + q * m < 0 ∧ 0 < -1 / p + m * (-e / q) ∧
    (-(-m / p + e / q - (m ^ 2 + 1) / q)) * (-(p * m - q - (m ^ 2 + 1) / q)) < (1 + (m ^ 2 + 1) / q ^ 2) * ((-1 / p + m * (-e / q)) * -(p + q * m)) ∧
    (-(-m / p + e / q - (m ^ 2 + 1) / q)) * (-m / p + e / q) < (1 + (m ^ 2 + 1) / q ^ 2) * (-1 / p + m * (-e / q)) ^ 2 := by
  have em : m = -(α * q) / p := by field_simp; linarith
  have L0 : 0 < 1 + p ^ 2 + q ^ 2 := by positivity
  have t1 : 0 < α / p ^ 2 := by positivity
  have t2 : 0 < e / q ^ 2 := by positivity
  -- what (1) gives
  have f1 : p ^ 2 < α * q ^ 2 := by
    have h : (1 + p ^ 2 + q ^ 2) * (e / q ^ 2) < α * e := by rw [← e1]; apply mul_lt_mul_of_pos_left _ L0; linarith
    have h' : (1 + p ^ 2 + q ^ 2) * e < α * e * q ^ 2 := by rw [← mul_div_assoc, div_lt_iff₀ (by positivity)] at h; exact h
    have : (1 + p ^ 2 + q ^ 2) < α * q ^ 2 := by
      have : (1 + p ^ 2 + q ^ 2) * e < α * q ^ 2 * e := by linarith
      exact lt_of_mul_lt_mul_right this (by linarith)
    linarith [sq_nonneg q]
  have f2 : α * (q ^ 2 / p ^ 2) + e < α * e - 1 := by
    have u1 : p ^ 2 * (e / q ^ 2) + q ^ 2 * (e / q ^ 2) = p ^ 2 * (e / q ^ 2) + e := by field_simp
    have u2 : q ^ 2 * (α / p ^ 2) = α * (q ^ 2 / p ^ 2) := by field_simp
    have u3 : 0 < p ^ 2 * (e / q ^ 2) := by positivity
    have u4 : 0 < p ^ 2 * (α / p ^ 2) := by positivity
    have u5 : 0 < p ^ 2 := by positivity
    have u6 : 0 < q ^ 2 := by positivity
    have u7 : α * e = 1 + p ^ 2 + q ^ 2 + (α / p ^ 2 + p ^ 2 * (α / p ^ 2) + q ^ 2 * (α / p ^ 2)) + (e / q ^ 2 + (p ^ 2 * (e / q ^ 2) + q ^ 2 * (e / q ^ 2))) := by rw [← e1]; ring
    rw [u1, u2] at u7; linarith
  have f3 : p ^ 2 < α * e - 1 := by
    have : (1 + p ^ 2 + q ^ 2) * 1 < α * e := by rw [← e1]; apply mul_lt_mul_of_pos_left _ L0; linarith
    have u6 : 0 < q ^ 2 := by positivity
    linarith
  have K : 0 < α * e - 1 := lt_trans (by positivity) f3
  have DH : -1 / p + m * (-e / q) = (α * e - 1) / p := by rw [em]; field_simp; ring
  have BH : p + q * m = (p ^ 2 - α * q ^ 2) / p := by rw [em]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [BH]; exact div_neg_of_neg_of_pos (by linarith) hp
  · rw [DH]; positivity
  · -- the projection along `C`
    have id : (1 + (m ^ 2 + 1) / q ^ 2) * ((-1 / p + m * (-e / q)) * -(p + q * m)) - (-(-m / p + e / q - (m ^ 2 + 1) / q)) * (-(p * m - q - (m ^ 2 + 1) / q)) =
        (m ^ 2 + 1) * (e * (α ^ 2 / p ^ 2 + 1 / q ^ 2 + 1) - α * (1 + α / p ^ 2 + e / q ^ 2)) := by
      rw [em]; field_simp; ring
    have h : α * (1 + α / p ^ 2 + e / q ^ 2) < e * (α ^ 2 / p ^ 2 + 1 / q ^ 2 + 1) := by
      refine lt_of_mul_lt_mul_left ?_ L0.le
      have h1 : (1 + p ^ 2 + q ^ 2) * (α * (1 + α / p ^ 2 + e / q ^ 2)) = e * α ^ 2 := by linear_combination α * e1
      have h2 : (1 + p ^ 2 + q ^ 2) * (e * (α ^ 2 / p ^ 2 + 1 / q ^ 2 + 1)) = e * (α ^ 2 + ((1 + q ^ 2) * (α ^ 2 / p ^ 2) + (1 + p ^ 2 + q ^ 2) * (1 / q ^ 2 + 1))) := by
        field_simp; ring
      rw [h1, h2]
      apply mul_lt_mul_of_pos_left _ (by linarith)
      have : 0 < (1 + q ^ 2) * (α ^ 2 / p ^ 2) + (1 + p ^ 2 + q ^ 2) * (1 / q ^ 2 + 1) := by positivity
      linarith
    have := mul_pos (by positivity : 0 < m ^ 2 + 1) (sub_pos.2 h)
    linarith
  · -- the two slopes of `D` itself (not in the text)
    rw [DH]
    have t0 : 0 < q ^ 2 / p ^ 2 := by positivity
    have lhs : (-(-m / p + e / q - (m ^ 2 + 1) / q)) * (-m / p + e / q) = (α * (α - 1) * (q ^ 2 / p ^ 2) + 1 - e) * (α * (q ^ 2 / p ^ 2) + e) / q ^ 2 := by
      rw [em]; field_simp; ring
    have rhs : (1 + (m ^ 2 + 1) / q ^ 2) * ((α * e - 1) / p) ^ 2 = (1 + 1 / q ^ 2 + α ^ 2 / p ^ 2) * (α * e - 1) ^ 2 * (q ^ 2 / p ^ 2) / q ^ 2 := by
      rw [em]; field_simp; ring
    rw [lhs, rhs]
    apply div_lt_div_of_pos_right _ (by positivity)
    have a1 : 0 < α * (α - 1) := mul_pos (by linarith) (by linarith)
    have a2 : α * (α - 1) < (1 + 1 / q ^ 2 + α ^ 2 / p ^ 2) * (α * e - 1) := by
      have : α ^ 2 < α ^ 2 / p ^ 2 * (α * e - 1) := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]; exact mul_lt_mul_of_pos_left f3 (by positivity)
      have : 0 < (1 + 1 / q ^ 2) * (α * e - 1) := by positivity
      nlinarith
    have a3 : 0 < α * (q ^ 2 / p ^ 2) + e := by positivity
    calc (α * (α - 1) * (q ^ 2 / p ^ 2) + 1 - e) * (α * (q ^ 2 / p ^ 2) + e)
        ≤ α * (α - 1) * (q ^ 2 / p ^ 2) * (α * (q ^ 2 / p ^ 2) + e) := mul_le_mul_of_nonneg_right (by linarith) a3.le
      _ ≤ α * (α - 1) * (q ^ 2 / p ^ 2) * (α * e - 1) := mul_le_mul_of_nonneg_left f2.le (by positivity)
      _ = α * (α - 1) * ((q ^ 2 / p ^ 2) * (α * e - 1)) := by ring
      _ < (1 + 1 / q ^ 2 + α ^ 2 / p ^ 2) * (α * e - 1) * ((q ^ 2 / p ^ 2) * (α * e - 1)) := mul_lt_mul_of_pos_right a2 (by positivity)
      _ = _ := by ring

set_option maxHeartbeats 2000000 in
/-- **Two common blockers, one exceptional** (096b, section 2). -/
theorem two_exceptional (k : Ctx x F t₀ t₁ A B C D) (f : Bl x t₀ A B C D a b c) (g : Bl x t₁ A B D C a' b' d') (ex : ⟪x a, x a'⟫_ℝ = 0)
    (wB : R x B A C ∨ R x B A D ∨ R x B C D) : False := by
  have q := k.q
  have hx := k.hs.rays
  have o1 := octant_match k f g.ha ex
  have o2 := octant_match k.swap.swapCD g f.ha (isym ex)
  obtain ⟨y, l, p, q', sm, hp, hq, yB, y2, ⟨k₁, n₁, ya⟩, ⟨k₂, n₂, ya'⟩, ⟨k₃, n₃, yA⟩⟩ :=
    frame_coords (e := a) (f := a') (g := A) (B := B) ⟨hx, ex, isym f.Aa, isym g.Aa⟩ f.Ba g.Ba (isym' q.ab)
  have hy := sm.rays hx
  have A1 : k₃ = 1 := by have := y2 A (self_pos hx A).ne'; rw [yA] at this; simpa using this
  subst A1
  have pos4 : ∀ P Q R S : V, 0 < ⟪x P, x R⟫_ℝ * ⟪x P, x S⟫_ℝ * (⟪x Q, x R⟫_ℝ * ⟪x Q, x S⟫_ℝ) →
      0 < ⟪y P, y R⟫_ℝ * ⟪y P, y S⟫_ℝ * (⟪y Q, y R⟫_ℝ * ⟪y Q, y S⟫_ℝ) := by
    intro P Q R S h
    rw [sm.inner, sm.inner, sm.inner, sm.inner]
    have e : l P * l R * ⟪x P, x R⟫_ℝ * (l P * l S * ⟪x P, x S⟫_ℝ) * (l Q * l R * ⟪x Q, x R⟫_ℝ * (l Q * l S * ⟪x Q, x S⟫_ℝ)) =
      (l P * l R * l S * l Q) ^ 2 * (⟪x P, x R⟫_ℝ * ⟪x P, x S⟫_ℝ * (⟪x Q, x R⟫_ℝ * ⟪x Q, x S⟫_ℝ)) := by ring
    rw [e]
    exact mul_pos (sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (sm.ne _) (sm.ne _)) (sm.ne _)) (sm.ne _))) h
  have o1 := pos4 _ _ _ _ o1
  have o2 := pos4 _ _ _ _ o2
  have c1 := second_of n₁ ya (sm.R.2 f.r)
  have d0 := first_of n₂ ya' (sm.R.2 g.r)
  have vc := (sm.zero a c).2 f.ax.eg
  have vC := (sm.zero C c).2 f.Cc
  have vd := (sm.zero a' d').2 g.ax.eg
  have vD := (sm.zero D d').2 g.Cc
  have yC := eta (y C); have yD := eta (y D)
  rw [y2 C (isym' q.ac)] at yC; rw [y2 D (isym' q.ad)] at yD
  rw [yC, yB] at c1; rw [yD, yB] at d0; simp at c1 d0
  rw [ya, inner_eq] at vc; rw [ya', inner_eq] at vd; simp [n₁] at vc; simp [n₂] at vd
  rw [yC, inner_eq] at vC; rw [yD, inner_eq] at vD; simp [vc] at vC; simp [vd] at vD
  rw [yB, yD, ya, inner_eq, inner_eq, inner_eq, inner_eq] at o1
  rw [yB, yC, ya', inner_eq, inner_eq, inner_eq, inner_eq] at o2
  simp [vc] at o1; simp [vd] at o2
  generalize y C 0 = u at *
  generalize y C 1 = v at *
  generalize y D 0 = r at *
  generalize y D 1 = s at *
  generalize y c 1 = z at *
  generalize y c 2 = z' at *
  generalize y d' 0 = w at *
  generalize y d' 2 = w' at *
  -- the two products larger than one
  have e1 : q' * s < -1 := by
    have h1 : z' = -(v * z) := by linarith
    have h2 : q' ^ 2 * (p * k₁ * (q' * z + z') * (r * k₁ * (s * z + z'))) = -(k₁ ^ 2 * z ^ 2 * (q' ^ 2 + 1) * (q' * s + 1)) := by
      have h3 : q' * z' = z := by rw [h1]; linear_combination (-z) * c1
      have h4 : q' * (q' * z + z') = z * (q' ^ 2 + 1) := by linear_combination h3
      have h5 : q' * (s * z + z') = z * (q' * s + 1) := by linear_combination h3
      calc _ = (p * r) * k₁ ^ 2 * (q' * (q' * z + z')) * (q' * (s * z + z')) := by ring
        _ = _ := by rw [h4, h5, show p * r = -1 by linarith]; ring
    have h6 := mul_pos (by positivity : 0 < q' ^ 2) o1
    rw [h2] at h6
    by_contra h7; push Not at h7
    have : 0 ≤ k₁ ^ 2 * z ^ 2 * (q' ^ 2 + 1) * (q' * s + 1) := mul_nonneg (by positivity) (by linarith)
    linarith
  have e2 : p * u < -1 := by
    have h1 : w' = -(r * w) := by linarith
    have h2 : p ^ 2 * (q' * k₂ * (p * w + w') * (v * k₂ * (u * w + w'))) = -(k₂ ^ 2 * w ^ 2 * (p ^ 2 + 1) * (p * u + 1)) := by
      have h3 : p * w' = w := by rw [h1]; linear_combination (-w) * d0
      have h4 : p * (p * w + w') = w * (p ^ 2 + 1) := by linear_combination h3
      have h5 : p * (u * w + w') = w * (p * u + 1) := by linear_combination h3
      calc _ = (q' * v) * k₂ ^ 2 * (p * (p * w + w')) * (p * (u * w + w')) := by ring
        _ = _ := by rw [h4, h5, show q' * v = -1 by linarith]; ring
    have h6 := mul_pos (by positivity : 0 < p ^ 2) o2
    rw [h2] at h6
    by_contra h7; push Not at h7
    have : 0 ≤ k₂ ^ 2 * w ^ 2 * (p ^ 2 + 1) * (p * u + 1) := mul_nonneg (by positivity) (by linarith)
    linarith
  -- the witness at `B`
  have r3 : R y B C D := by
    rcases wB with h | h | h
    · exfalso
      have h := sm.R.2 h
      unfold R at h; rw [yA, yB, yC] at h; simp only [inner_eq] at h; simp at h
      have : 0 < p * p + q' * q' := by positivity
      linarith
    · exfalso
      have h := sm.R.2 h
      unfold R at h; rw [yA, yB, yD] at h; simp only [inner_eq] at h; simp at h
      have : 0 < p * p + q' * q' := by positivity
      linarith
    · exact sm.R.2 h
  obtain ⟨α, hα⟩ : ∃ α, α = -(p * u) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = -(q' * s) := ⟨_, rfl⟩
  have hu : u = -α / p := by rw [hα]; field_simp
  have hs' : s = -e / q' := by rw [he]; field_simp
  have hv : v = -1 / q' := by field_simp; linarith
  have hr : r = -1 / p := by field_simp; linarith
  have main : (1 + p ^ 2 + q' ^ 2) * (1 + α / p ^ 2 + e / q' ^ 2) = α * e := by
    unfold R at r3; rw [yB, yC, yD] at r3; simp only [inner_eq] at r3; simp at r3
    have t1 : p * u + q' * v + 1 = -α := by linarith
    have t2 : p * r + q' * s + 1 = -e := by linarith
    have t3 : u * r + v * s + 1 = 1 + α / p ^ 2 + e / q' ^ 2 := by rw [hu, hr, hv, hs']; field_simp; ring
    rw [t1, t2, t3] at r3; linarith
  obtain ⟨m, hm⟩ : ∃ m, m = q' * u := ⟨_, rfl⟩
  obtain ⟨g1, g2, g3, g4⟩ := slopes_two (m := m) hp hq (by linarith) (by linarith) (by rw [hm, hα]; ring) main
  have m0 : m < 0 := by rw [hm]; exact mul_neg_of_pos_of_neg hq (by nlinarith)
  clear main r3 o1 o2 vc vC vd vD
  refine finish_one k.swapBC f.ha f.hc f.ac g.ha f.Aa f.Cc f.Ba f.Da f.Bc f.Dc (same_filling sm ?_)
  have free : NoRightAngle y {B, D, a'} := sm.noRight.2 (free3 q.bd g.Ba g.Ca)
  have M0 : 0 < m ^ 2 + 1 := by positivity
  have H : ⟪(!₂[1, m, 0] : E), !₂[1, m, 0]⟫_ℝ = m ^ 2 + 1 := by simp only [inner_eq]; simp; ring
  have W1 : ⟪(!₂[m, -1, 0] : E), !₂[m, -1, 0]⟫_ℝ = m ^ 2 + 1 := by simp only [inner_eq]; simp; ring
  have W12 : ⟪(!₂[m, -1, 0] : E), !₂[m, -1, -((m ^ 2 + 1) / q')]⟫_ℝ = m ^ 2 + 1 := by simp only [inner_eq]; simp; ring
  have W2 : ⟪(!₂[m, -1, -((m ^ 2 + 1) / q')] : E), !₂[m, -1, -((m ^ 2 + 1) / q')]⟫_ℝ = (m ^ 2 + 1) * (1 + (m ^ 2 + 1) / q' ^ 2) := by
    simp only [inner_eq]; simp; ring
  have sB : ⟪y B, !₂[1, m, 0]⟫_ℝ = p + q' * m ∧ ⟪y B, !₂[m, -1, 0]⟫_ℝ = p * m - q' ∧ ⟪y B, !₂[m, -1, -((m ^ 2 + 1) / q')]⟫_ℝ = p * m - q' - (m ^ 2 + 1) / q' := by
    rw [yB]; simp only [inner_eq]; simp; exact ⟨by ring, by ring⟩
  have sD : ⟪y D, !₂[1, m, 0]⟫_ℝ = -1 / p + m * (-e / q') ∧ ⟪y D, !₂[m, -1, 0]⟫_ℝ = -m / p + e / q' ∧
      ⟪y D, !₂[m, -1, -((m ^ 2 + 1) / q')]⟫_ℝ = -m / p + e / q' - (m ^ 2 + 1) / q' := by
    rw [yD, hr, hs']; simp only [inner_eq]; simp; exact ⟨by ring, by ring, by ring⟩
  have sG : ⟪y a', !₂[1, m, 0]⟫_ℝ = k₂ * m ∧ ⟪y a', !₂[m, -1, 0]⟫_ℝ = -k₂ ∧ ⟪y a', !₂[m, -1, -((m ^ 2 + 1) / q')]⟫_ℝ = -k₂ := by
    rw [ya']; simp only [inner_eq]; simp
  have e0 : 1 < e := by linarith
  have Mq : 0 < (m ^ 2 + 1) / q' := by positivity
  have D1 : 0 < -m / p + e / q' := by have : 0 < -m / p := div_pos (by linarith) hp; have : 0 < e / q' := by positivity
                                      linarith
  have B1 : p * m - q' < 0 := by nlinarith
  have CC : 0 < 1 + (m ^ 2 + 1) / q' ^ 2 := by positivity
  have T1 : 0 < (p * m - q') / (p + q' * m) := div_pos_of_neg_of_neg B1 g1
  have T12 : (p * m - q') / (p + q' * m) ≤ (p * m - q' - (m ^ 2 + 1) / q') / (p + q' * m) := by
    apply div_le_div_of_nonpos_of_le g1.le; linarith
  have TG : -k₂ / (k₂ * m) = -1 / m := by field_simp
  have TG0 : 0 < -1 / m := div_pos_of_neg_of_neg (by norm_num) m0
  have TG1 : -1 / m ≤ (p * m - q') / (p + q' * m) := by
    rw [← sub_nonneg, div_sub_div _ _ g1.ne m0.ne]
    apply div_nonneg _ (mul_pos_of_neg_of_neg g1 m0).le
    nlinarith [sq_nonneg m]
  have TD : 0 < (-m / p + e / q') / (-1 / p + m * (-e / q')) := div_pos D1 g2
  have test : ∀ L₁ L₂ N₂ : ℝ, (p * m - q') / (p + q' * m) ≤ L₁ → (-m / p + e / q') / (-1 / p + m * (-e / q')) ≤ L₁ →
      (p * m - q' - (m ^ 2 + 1) / q') / (p + q' * m) ≤ L₂ → (-m / p + e / q' - (m ^ 2 + 1) / q') / (-1 / p + m * (-e / q')) ≤ L₂ → 0 ≤ N₂ →
      -N₂ ≤ (-m / p + e / q' - (m ^ 2 + 1) / q') / (-1 / p + m * (-e / q')) → N₂ * L₂ < 1 + (m ^ 2 + 1) / q' ^ 2 → N₂ * L₁ < 1 + (m ^ 2 + 1) / q' ^ 2 →
      ∃ s : Set V, {B, D, a'} ⊆ s ∧ NoRightAngle y s ∧ A ∉ s ∧ C ∉ s ∧ ∀ t, IsBase y t → A ∈ t ∨ C ∈ t → Hits s t := by
    intro L₁ L₂ N₂ b1 b2 b3 b4 b5 b6 k1 k2
    refine fill_gen hy (h := !₂[1, m, 0]) (w₁ := !₂[m, -1, 0]) (w₂ := !₂[m, -1, -((m ^ 2 + 1) / q')])
      (by intro h; simpa using congrArg (fun v : E => v 0) h) (by intro h; simpa using congrArg (fun v : E => v 1) h)
      (by intro h; simpa using congrArg (fun v : E => v 1) h) (by simp only [inner_eq]; simp) (by simp only [inner_eq]; simp)
      (by rw [yA]; simp [inner_eq]) (by rw [yC, hv, hm]; simp only [inner_eq]; simp; field_simp; ring) (by rw [yA]; simp [inner_eq])
      (by rw [yC, hv, hm]; simp only [inner_eq]; simp; field_simp; ring) (by rw [W12]; exact M0.le) free (L₁ := L₁) (N₁ := 0) (L₂ := L₂) (N₂ := N₂)
      (by linarith) (by linarith) ?_ ?_ ?_ ?_ ?_
    · rintro j (rfl | rfl | rfl)
      · rw [sB.1, sB.2.1, sB.2.2]; exact ⟨g1.ne, by linarith, b1, by linarith, b3⟩
      · rw [sD.1, sD.2.1, sD.2.2]; exact ⟨g2.ne', by linarith, b2, b6, b4⟩
      · rw [sG.1, sG.2.1, sG.2.2, TG]; exact ⟨mul_ne_zero n₂ m0.ne, by linarith, by linarith, by linarith, by linarith⟩
    · rw [W1]; simpa using M0
    · rw [W1, W2]; simp; positivity
    · rw [H, W2, mul_comm (m ^ 2 + 1)]; exact mul_lt_mul_of_pos_right k1 M0
    · rw [H, W1, W2, W12]
      have := mul_lt_mul_of_pos_right k2 (mul_pos M0 M0); linarith
  have cmp : ∀ N d n h C : ℝ, 0 < d → h < 0 → (-N) * (-n) < C * (d * -h) → -(N / d) * (n / h) < C := by
    intro N d n h C hd hh key
    have : -(N / d) * (n / h) = (-N) * (-n) / (d * -h) := by field_simp
    rw [this, div_lt_iff₀ (mul_pos hd (by linarith))]; exact key
  rcases le_or_gt 0 ((-m / p + e / q' - (m ^ 2 + 1) / q') / (-1 / p + m * (-e / q'))) with h | h
  · exact test (max _ _) (max _ _) 0 (le_max_left _ _) (le_max_right _ _) (le_max_left _ _) (le_max_right _ _) le_rfl (by linarith) (by simpa using CC) (by simpa using CC)
  · have j1 := cmp _ _ _ _ _ g2 g1 g3
    refine test (max _ _) _ _ (le_max_left _ _) (le_max_right _ _) le_rfl (by linarith) (by linarith) (le_of_eq (neg_neg _)) j1 ?_
    rcases max_choice ((p * m - q') / (p + q' * m)) ((-m / p + e / q') / (-1 / p + m * (-e / q'))) with h' | h' <;> rw [h']
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left T12 (by linarith)) j1
    · have : -((-m / p + e / q' - (m ^ 2 + 1) / q') / (-1 / p + m * (-e / q'))) * ((-m / p + e / q') / (-1 / p + m * (-e / q'))) =
          (-(-m / p + e / q' - (m ^ 2 + 1) / q')) * (-m / p + e / q') / (-1 / p + m * (-e / q')) ^ 2 := by
        rw [← neg_div, div_mul_div_comm]; congr 1; ring
      rw [this, div_lt_iff₀ (by positivity)]; exact g4

end MissThree
