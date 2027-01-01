import MissThree.Setting

/-! # Two common blockers, each with a witness (096a) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SevenApart SharedRays StarFilling

namespace MissThree

variable {V : Type} {x y : V → E} {F : Finset (Finset V)} {t₀ t₁ : Finset V} {A B C D a b c a' b' d' : V}

theorem ray_eq {y : V → E} (hy : IsRays y) {v w : V} (n : v ≠ w) (h : y v = y w) : False :=
  hy.not_parallel w v n.symm 1 (by rw [one_smul]; exact h)

/-- An added axis in the coordinates of `normal`. -/
theorem axis_form {y : V → E} {g : V} (h : y g 0 = 0 ∧ y g 2 = 1) : y g = !₂[0, y g 1, 1] := by
  conv_lhs => rw [eta (y g), h.1, h.2]

/-- 096a, section 1. -/
theorem case_one (k : Ctx x F t₀ t₁ A B C D) (f : Bl x t₀ A B C D a b c) (g : Bl x t₁ A B D C a' b' d') (r1 : R x A B C) (r2 : R x B A D) : False := by
  have q := k.q
  obtain ⟨y, l, β, γ, sm, hb, hc, yA, yB, yC, y1, y2⟩ := normal k.hs.rays q.ab q.ac q.AB q.AC r1
  have hy := sm.rays k.hs.rays
  have yD := second_coordinate hb yA yB (y1 D q.ad) (sm.R.2 r2)
  generalize y D 2 = δ at yD
  have yG := axis_form (y2 a' g.Aa (isym' g.Da))
  generalize y a' 1 = z at yG
  have e := sm.R.2 g.r
  unfold R at e
  rw [yB, yD, yG] at e; simp only [inner_eq] at e; simp at e
  have e : 1 + β ^ 2 + z ^ 2 = β * δ * z := by linarith
  have d0 : δ ≠ 0 := by rintro rfl; exact ray_eq hy q.BD (yB.trans yD.symm)
  have two := fun h => finish_two k f.ha f.hb g.ha g.hb g.ab f.Aa f.Bb f.Ca f.Da g.Aa g.Bb g.Da g.Ca g.Db g.Cb h
  have free : NoRightAngle y {C, D} := by
    rw [sm.noRight]; rintro p (rfl | rfl) r (rfl | rfl) n
    exacts [absurd rfl n, q.cd, isym' q.cd, absurd rfl n]
  have bc : 0 < β / γ := div_pos hb hc
  rcases lt_or_gt_of_ne d0 with neg | pos
  · refine two (same_filling sm (fill_coord hy (c := 0) (d := β) yA yB (by simp) free (L₁ := 0) (L₂ := 0) (N₁ := -(β / δ)) (N₂ := β / γ) le_rfl le_rfl ?_
      (by simp) (by simp; positivity) (by simp; positivity) (by simp; positivity)))
    have bd : β / δ < 0 := div_neg_of_pos_of_neg hb neg
    rintro p (rfl | rfl)
    · rw [yC]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.toLp_apply]
      simp [hc.ne', neg_div]; exact ⟨bd.le, bc.le⟩
    · rw [yD]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.toLp_apply]
      simp [d0]; exact ⟨bd.le, bc.le⟩
  by_cases four : β ^ 2 < (1 + β ^ 2) * (γ * δ)
  · have := first_filling hy hb hc pos yA yB yC yD four (G := ∅) (by simp) (by simp)
    rw [Set.union_empty] at this
    exact two (same_filling sm this)
  push Not at four
  have bd : 0 < β / δ := div_pos hb pos
  have z0 : 0 < z := by
    have : 0 < β * δ * z := by rw [← e]; positivity
    exact pos_of_mul_pos_right this (by positivity)
  have d2 : 2 < δ := by
    by_contra h; push Not at h
    have : β * δ * z ≤ β * 2 * z := by gcongr
    nlinarith [sq_nonneg (β - z)]
  have gd : γ * δ < 1 := by
    by_contra h; push Not at h
    have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 + β ^ 2); linarith
  have c1 : γ < δ := by nlinarith
  refine finish_one k.swapBC f.ha f.hc f.ac g.ha f.Aa f.Cc f.Ba f.Da f.Bc f.Dc (same_filling sm ?_)
  have L1 : z⁻¹ ≤ δ / β := by
    rw [inv_eq_one_div, div_le_div_iff₀ z0 hb]; nlinarith [mul_pos hb z0]
  have key : γ / β * (δ / β) < 1 := by
    have : γ / β * (δ / β) = γ * δ / β ^ 2 := by field_simp
    rw [this, div_lt_one (by positivity)]; nlinarith [mul_pos hc pos, sq_nonneg β]
  refine fill_gen hy (h := !₂[0, 1, 0]) (w₁ := !₂[0, 0, 1]) (w₂ := !₂[-γ, 0, 1]) (by intro h; simpa using congrArg (fun v : E => v 1) h)
    (by intro h; simpa using congrArg (fun v : E => v 2) h) (by intro h; simpa using congrArg (fun v : E => v 2) h)
    (by simp [inner_eq]) (by simp [inner_eq]) (by rw [yA]; simp [inner_eq]) (by rw [yC]; simp [inner_eq]) (by rw [yA]; simp [inner_eq])
    (by rw [yC]; simp [inner_eq]) (by simp [inner_eq]) ?_ (L₁ := δ / β) (N₁ := 0) (L₂ := δ / β) (N₂ := γ / β) (by positivity) (by positivity) ?_
    (by simp [inner_eq]) (by simp [inner_eq]) (by simp only [inner_eq]; simp; nlinarith [sq_nonneg γ]) (by simp only [inner_eq]; simp; nlinarith [sq_nonneg γ])
  · exact sm.noRight.2 (free3 q.bd g.Ba g.Ca)
  · have cb : 0 < γ / β := by positivity
    have db : 0 < δ / β := by positivity
    rintro p (rfl | rfl | rfl)
    · rw [yB]; simp only [inner_eq]; simp
      refine ⟨hb.ne', db.le, ?_, ?_⟩
      · rw [neg_div]
      · rw [neg_div]; linarith
    · rw [yD]; simp only [inner_eq]; simp
      refine ⟨hb.ne', db.le, ?_, ?_⟩
      · rw [← neg_div]; gcongr; linarith
      · gcongr; linarith
    · rw [yG]; simp only [inner_eq]; simp
      have zi := inv_pos.2 z0
      exact ⟨z0.ne', z0.le, L1, by linarith, L1⟩

/-- 096a, section 2. -/
theorem case_two (k : Ctx x F t₀ t₁ A B C D) (f : Bl x t₀ A B C D a b c) (g : Bl x t₁ A B D C a' b' d') (r1 : R x A B C) (r2 : R x B C D) : False := by
  have q := k.q
  obtain ⟨y, l, ξ, η, sm, hb, hc, yB, yD, yC, y1, y2⟩ := normal k.hs.rays q.bd q.bc q.BD q.BC r2.symm
  have hy := sm.rays k.hs.rays
  have yA := eta (y A)
  rw [y1 A (isym' q.ab)] at yA
  generalize y A 1 = u at yA
  generalize y A 2 = h at yA
  have yf := axis_form (y2 b f.Bb (isym' f.Cb))
  have yg := axis_form (y2 b' g.Bb (isym' g.Db))
  generalize y b 1 = z at yf
  generalize y b' 1 = w at yg
  have e1 := sm.R.2 r1
  have e2 := sm.R.2 f.swapAB.r
  have e3 := sm.R.2 g.swapAB.r
  unfold R at e1 e2 e3
  rw [yA, yB, yC] at e1; rw [yf, yA, yC] at e2; rw [yg, yA, yD] at e3
  simp only [inner_eq] at e1 e2 e3; simp at e1 e2 e3
  have e1 : u ^ 2 + h ^ 2 = h * η := by linarith
  have e2 : (1 + h * η) * z ^ 2 + 1 = u * η * z := by linarith
  have e3 : w ^ 2 + 1 + u * ξ = h * ξ * w := by linarith
  have h0 : h ≠ 0 := by
    rintro rfl
    have : u = 0 := by simpa using e1
    subst this; exact ray_eq hy q.AB (yA.trans yB.symm)
  have hh : 0 < h := by
    have : 0 < h * η := by rw [← e1]; positivity
    exact pos_of_mul_pos_left this hc.le
  have u0 : u ≠ 0 := by
    rintro rfl
    have : h = η := by apply mul_left_cancel₀ h0; linarith
    subst this; exact ray_eq hy q.AC (yA.trans yC.symm)
  have hη : h < η := by
    have : 0 < u ^ 2 := by positivity
    nlinarith
  have zu : 0 < u * η * z := by rw [← e2]; positivity
  have z0 : z ≠ 0 := by rintro rfl; simp at zu
  refine finish_one (k.swap.swapAB.swapCD.swapBC) g.hb g.hc g.bc f.hb g.Bb g.Cc g.Ab g.Db g.Ac g.Dc (same_filling sm ?_)
  have free : NoRightAngle y {A, C, b} := sm.noRight.2 (free3 q.ac f.Ab f.Cb)
  have xe : 0 < ξ / η := by positivity
  rcases lt_or_gt_of_ne u0 with neg | pos
  · have zn : z < 0 := by
      have : 0 < (-u) * η * (-z) := by linarith
      have := pos_of_mul_pos_right this (by nlinarith)
      linarith
    have uh : u / h < 0 := div_neg_of_neg_of_pos neg hh
    have uh' : (u - ξ) / h < 0 := div_neg_of_neg_of_pos (by linarith) hh
    refine fill_coord hy (c := 0) (d := ξ) yB yD (by simp) free (L₁ := 0) (L₂ := 0) (N₁ := -(u / h) - z) (N₂ := -((u - ξ) / h) - z + ξ / η) le_rfl le_rfl ?_
      (by simp) (by simp; positivity) (by simp; positivity) (by simp; positivity)
    rintro p (rfl | rfl | rfl)
    · rw [yA]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.toLp_apply, zero_mul, mul_one, sub_zero]
      exact ⟨h0, by linarith, uh.le, by linarith, uh'.le⟩
    · rw [yC]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.toLp_apply, zero_mul, mul_one, sub_zero, zero_sub, zero_div, neg_div]
      exact ⟨hc.ne', by linarith, le_rfl, by linarith, by linarith⟩
    · rw [yf]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.toLp_apply, zero_mul, mul_zero, sub_zero, div_one]
      exact ⟨one_ne_zero, by linarith, zn.le, by linarith, zn.le⟩
  · have zp : 0 < z := pos_of_mul_pos_right zu (by positivity)
    have uh : 0 < u / h := by positivity
    have zh : z ≤ u / h := by
      rw [le_div_iff₀ hh]
      have : z * (h * η * z) < z * (u * η) := by nlinarith [sq_nonneg z]
      have := lt_of_mul_lt_mul_left this zp.le
      have : z * h * η < u * η := by linarith
      exact (lt_of_mul_lt_mul_right this hc.le).le
    have four : 4 * (1 + u * ξ) ≤ h ^ 2 * ξ ^ 2 := by nlinarith [sq_nonneg (h * ξ - 2 * w)]
    have key : ξ / h * (u / h) < 1 + ξ ^ 2 := by
      have : ξ / h * (u / h) = u * ξ / h ^ 2 := by field_simp
      rw [this, div_lt_iff₀ (by positivity)]; nlinarith [sq_nonneg h, mul_pos pos hb]
    have xh : ξ / η ≤ ξ / h := by gcongr
    have xh0 : 0 < ξ / h := by positivity
    refine fill_coord hy (c := 0) (d := ξ) yB yD (by simp) free (L₁ := u / h) (L₂ := u / h) (N₁ := 0) (N₂ := ξ / h) uh.le uh.le ?_
      (by simp) (by simp; positivity) key (by simpa using key)
    rintro p (rfl | rfl | rfl)
    · rw [yA]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.toLp_apply, zero_mul, mul_one, sub_zero]
      rw [sub_div]
      exact ⟨h0, by linarith, le_rfl, by linarith, by linarith⟩
    · rw [yC]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.toLp_apply, zero_mul, mul_one, sub_zero, zero_sub, zero_div, neg_div]
      exact ⟨hc.ne', by linarith, uh.le, by linarith, by linarith⟩
    · rw [yf]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.toLp_apply, zero_mul, mul_zero, sub_zero, div_one]
      exact ⟨one_ne_zero, by linarith, zh, by linarith, zh⟩

/-- The numbers of 096a, section 3, both factors negative. -/
theorem negative_numbers {b c r s z : ℝ} (hb : 0 < b) (hc : 0 < c) (r0 : 0 < r) (s0 : 0 < s) (X : 0 < b * r - 1) (Y : 0 < c * s - 1)
    (e : (b * r - 1) * (c * s - 1) = 1 + r ^ 2 + s ^ 2) (ez : (c * s - 1) * z ^ 2 = c * r * z + 1) :
    b * (r + b) < (1 + b ^ 2) * (c * s) ∧ (z < 0 → -z * r < s ∧ -z * (r + b) < s * (1 + b ^ 2)) ∧ (0 < z → z < b * c) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : r ^ 2 < (b * r - 1) * (c * s - 1) := by rw [e]; nlinarith [sq_nonneg s]
    have h2 : (b * r - 1) ^ 2 < b ^ 2 * r ^ 2 := by nlinarith
    have h3 : (b * r - 1) * (b * r - 1) < (b * r - 1) * (b ^ 2 * (c * s - 1)) := by
      have := mul_lt_mul_of_pos_left h1 (by positivity : 0 < b ^ 2); nlinarith
    have h4 := lt_of_mul_lt_mul_left h3 X.le
    nlinarith
  · intro zn
    have h1 : -z * (c * r) < 1 := by nlinarith [sq_pos_of_neg zn]
    have h2 : -z * r < s := by
      have : c * (-z * r) < c * s := by linarith
      exact lt_of_mul_lt_mul_left this hc.le
    refine ⟨h2, ?_⟩
    have : r + b ≤ r * (1 + b ^ 2) := by nlinarith
    calc -z * (r + b) ≤ -z * (r * (1 + b ^ 2)) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = -z * r * (1 + b ^ 2) := by ring
      _ < _ := mul_lt_mul_of_pos_right h2 (by positivity)
  · intro zp
    by_contra hz; push Not at hz
    have k1 : z * ((c * s - 1) * z - c * r) = 1 := by linarith
    have h1 : r ^ 2 < (b * r - 1) * (c * s - 1) := by rw [e]; nlinarith [sq_nonneg s]
    have h2 : 0 < b * (c * s - 1) - r := by
      have : 0 < r * (b * (c * s - 1) - r) := by nlinarith
      exact pos_of_mul_pos_right this r0.le
    have h3 : c * (b * (c * s - 1) - r) ≤ (c * s - 1) * z - c * r := by nlinarith
    have h4 : b * c * (c * (b * (c * s - 1) - r)) ≤ 1 := by
      calc b * c * (c * (b * (c * s - 1) - r)) ≤ z * ((c * s - 1) * z - c * r) := mul_le_mul hz h3 (by positivity) zp.le
        _ = 1 := k1
    -- times r² s²
    have h5 : b * c * (c * (b * (c * s - 1) - r)) * (r ^ 2 * s ^ 2) = (b * r) * (c * s) ^ 2 * ((b * r - 1) * (c * s - 1) + (c * s - 1) - r ^ 2) := by ring
    have h6 : b * c * (c * (b * (c * s - 1) - r)) * (r ^ 2 * s ^ 2) ≤ r ^ 2 * s ^ 2 := by
      have := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ r ^ 2 * s ^ 2); linarith
    rw [h5, e] at h6
    have h7 : r ^ 2 * s ^ 2 < (b * r) * (c * s) ^ 2 * (1 + r ^ 2 + s ^ 2 + (c * s - 1) - r ^ 2) := by
      have t1 : r ^ 2 ≤ (b * r) * (c * s) ^ 2 := by
        have : (b * r - 1) * (c * s - 1) ≤ b * r * (c * s) := by nlinarith
        have : b * r * (c * s) ≤ b * r * (c * s) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
        linarith
      have t2 : s ^ 2 < 1 + r ^ 2 + s ^ 2 + (c * s - 1) - r ^ 2 := by linarith
      calc r ^ 2 * s ^ 2 ≤ (b * r) * (c * s) ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_right t1 (by positivity)
        _ < _ := mul_lt_mul_of_pos_left t2 (by positivity)
    linarith

set_option maxHeartbeats 1000000 in
/-- 096a, section 3, after the exchange of `C` and `D`. -/
theorem case_three_le (k : Ctx x F t₀ t₁ A B C D) (f : Bl x t₀ A B C D a b c) (g : Bl x t₁ A B D C a' b' d') (r1 : R x A C D) (r2 : R x B C D)
    (le : ⟪x C, x B⟫_ℝ / (⟪x A, x C⟫_ℝ * ⟪x A, x B⟫_ℝ) ≤ ⟪x D, x B⟫_ℝ / (⟪x A, x D⟫_ℝ * ⟪x A, x B⟫_ℝ)) : False := by
  have q := k.q
  obtain ⟨y, l, β, γ, sm, hb, hc, yA, yC, yD, y1, y2⟩ := normal k.hs.rays q.ac q.ad q.AC q.AD r1
  have hy := sm.rays k.hs.rays
  have yB := eta (y B)
  rw [y1 B q.ab] at yB
  generalize y B 1 = u at yB
  generalize y B 2 = h at yB
  have yf := axis_form (y2 a f.Aa (isym' f.Da))
  have yg := axis_form (y2 a' g.Aa (isym' g.Ca))
  generalize y a 1 = w at yf
  generalize y a' 1 = z at yg
  have e1 := sm.R.2 r2
  have e2 := sm.R.2 f.r
  have e3 := sm.R.2 g.r
  unfold R at e1 e2 e3
  rw [yB, yC, yD] at e1; rw [yf, yB, yC] at e2; rw [yg, yB, yD] at e3
  simp only [inner_eq] at e1 e2 e3; simp at e1 e2 e3
  have le' : β * u ≤ γ * h := by
    have t : ∀ v, ⟪y v, y B⟫_ℝ / (⟪y A, y v⟫_ℝ * ⟪y A, y B⟫_ℝ) = ⟪x v, x B⟫_ℝ / (⟪x A, x v⟫_ℝ * ⟪x A, x B⟫_ℝ) * ((l A) ^ 2)⁻¹ := by
      intro v; rw [sm.inner, sm.inner, sm.inner]
      have := sm.ne A; have := sm.ne B; have := sm.ne v
      have e : l A * l v * ⟪x A, x v⟫_ℝ * (l A * l B * ⟪x A, x B⟫_ℝ) = (l v * l B) * (l A ^ 2 * (⟪x A, x v⟫_ℝ * ⟪x A, x B⟫_ℝ)) := by ring
      rw [e, mul_div_mul_left _ _ (by positivity), div_mul_eq_div_div_swap, div_eq_mul_inv _ (l A ^ 2)]
    have := mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ ((l A) ^ 2)⁻¹)
    rw [← t, ← t, yA, yB, yC, yD] at this
    simp only [inner_eq] at this; simpa using this
  have e1 : (1 + β * u) * (1 + γ * h) = 1 + u ^ 2 + h ^ 2 := by linarith
  have e2 : w ^ 2 + 1 + β * u = β * h * w := by linarith
  have e3 : (1 + γ * h) * z ^ 2 + 1 = γ * u * z := by linarith
  clear le
  have uh : u = 0 → h = 0 → False := by rintro rfl rfl; exact ray_eq hy q.AB (yA.trans yB.symm)
  have pos : 0 < u ^ 2 + h ^ 2 := by
    by_cases u0 : u = 0
    · have : h ≠ 0 := uh u0
      positivity
    · positivity
  refine finish_one k.swapBC f.ha f.hc f.ac g.ha f.Aa f.Cc f.Ba f.Da f.Bc f.Dc (same_filling sm ?_)
  have free : NoRightAngle y {B, D, a'} := sm.noRight.2 (free3 q.bd g.Ba g.Ca)
  have bc : 0 < β / γ := by positivity
  have pB : y B 1 = u ∧ y B 2 = h ∧ y B 0 = 1 := by rw [yB]; exact ⟨rfl, rfl, rfl⟩
  have pD : y D 1 = 0 ∧ y D 2 = γ ∧ y D 0 = 1 := by rw [yD]; exact ⟨rfl, rfl, rfl⟩
  have pG : y a' 1 = z ∧ y a' 2 = 1 ∧ y a' 0 = 0 := by rw [yg]; exact ⟨rfl, rfl, rfl⟩
  -- the shape of the test
  have test : ∀ L₁ N₁ L₂ N₂ : ℝ, 0 ≤ L₁ → 0 ≤ L₂ → 0 ≤ N₁ → h ≠ 0 → -N₁ ≤ u / h → u / h ≤ L₁ → -N₂ ≤ (u - β) / h → (u - β) / h ≤ L₂ → β / γ ≤ N₂ →
      -N₁ ≤ z → z ≤ L₁ → -N₂ ≤ z → z ≤ L₂ → N₁ * L₁ < 1 → N₁ * L₂ < 1 + β ^ 2 → N₂ * L₂ < 1 + β ^ 2 → N₂ * L₁ < 1 + β ^ 2 →
      ∃ s : Set V, {B, D, a'} ⊆ s ∧ NoRightAngle y s ∧ A ∉ s ∧ C ∉ s ∧ ∀ t, IsBase y t → A ∈ t ∨ C ∈ t → Hits s t := by
    intro L₁ N₁ L₂ N₂ l1 l2 n1 h0 b1 b2 b3 b4 b5 b6 b7 b8 b9 c1 c2 c3 c4
    refine fill_coord hy (c := 0) (d := β) yA yC (by simp) free (L₁ := L₁) (N₁ := N₁) (L₂ := L₂) (N₂ := N₂) l1 l2 ?_ (by simpa using c1) (by simpa using c2) c3 (by simpa using c4)
    rintro p (rfl | rfl | rfl)
    · rw [pB.1, pB.2.1, pB.2.2, zero_mul, mul_one, sub_zero]; exact ⟨h0, b1, b2, b3, b4⟩
    · rw [pD.1, pD.2.1, pD.2.2, zero_mul, mul_one, sub_zero, zero_div, zero_sub, neg_div]; exact ⟨hc.ne', by linarith, l1, by linarith, by linarith⟩
    · rw [pG.1, pG.2.1, pG.2.2, zero_mul, mul_zero, sub_zero, div_one]; exact ⟨one_ne_zero, b6, b7, b8, b9⟩
  rcases lt_or_ge 0 (1 + γ * h) with p2 | p2
  · -- both factors positive
    have hh : 0 < h := by
      by_contra hc'; push Not at hc'
      have p1 : 0 < 1 + β * u := by
        have : 0 < (1 + β * u) * (1 + γ * h) := by rw [e1]; linarith
        exact pos_of_mul_pos_left this p2.le
      have : γ * h ≤ 0 := by nlinarith
      nlinarith
    have zu : 0 < γ * u * z := by rw [← e3]; positivity
    have z0 : z ≠ 0 := by rintro rfl; simp at zu
    have u0 : u ≠ 0 := by rintro rfl; simp at zu
    rcases lt_or_gt_of_ne u0 with neg | upos
    · have zn : z < 0 := by
        have : 0 < γ * (-u) * (-z) := by linarith
        have := pos_of_mul_pos_right this (by nlinarith); linarith
      have h1 : u / h < 0 := div_neg_of_neg_of_pos neg hh
      have h2 : (u - β) / h < 0 := div_neg_of_neg_of_pos (by linarith) hh
      exact test 0 (-(u / h) - z) 0 (-((u - β) / h) - z + β / γ) le_rfl le_rfl (by linarith) hh.ne' (by linarith) h1.le (by linarith) h2.le (by linarith) (by linarith) zn.le
        (by linarith) zn.le (by simp) (by simp; positivity) (by simp; positivity) (by simp; positivity)
    · have zp : 0 < z := pos_of_mul_pos_right zu (by positivity)
      have h1 : 0 < u / h := by positivity
      have h2 : 0 < β / h := by positivity
      have zh : z ≤ u / h := by
        rw [le_div_iff₀ hh]
        have : γ * z * (z * h) < γ * z * u := by nlinarith [sq_nonneg z]
        exact (lt_of_mul_lt_mul_left this (by positivity)).le
      have k1 : β / γ * (u / h) ≤ 1 := by
        have : β / γ * (u / h) = β * u / (γ * h) := by field_simp
        rw [this, div_le_one (by positivity)]; exact le'
      have k2 : β / h * (u / h) < 1 + β ^ 2 := by
        have : β / h * (u / h) = β * u / h ^ 2 := by field_simp
        rw [this, div_lt_iff₀ (by positivity)]
        have f4 : 4 + 4 * (β * u) ≤ β ^ 2 * h ^ 2 := by linarith [sq_nonneg (β * h - 2 * w)]
        have : 0 ≤ β ^ 2 * h ^ 2 := by positivity
        linarith [sq_nonneg h]
      have k3 : max (β / γ) (β / h) * (u / h) < 1 + β ^ 2 := by
        rcases max_choice (β / γ) (β / h) with e | e <;> rw [e]
        · nlinarith [sq_pos_of_pos hb]
        · exact k2
      have m1 := le_max_left (β / γ) (β / h)
      have m2 := le_max_right (β / γ) (β / h)
      refine test (u / h) 0 (u / h) (max (β / γ) (β / h)) h1.le h1.le le_rfl hh.ne' (by linarith) le_rfl ?_ ?_ m1 (by linarith) zh (by linarith) zh (by simp) (by simp; positivity) k3 k3
      · rw [sub_div]; linarith
      · rw [sub_div]; linarith
  · -- both negative
    have n2 : 1 + γ * h < 0 := by
      refine lt_of_le_of_ne p2 fun e => ?_
      rw [e] at e1; nlinarith
    have n1 : 1 + β * u < 0 := by
      by_contra hc'; push Not at hc'
      have := mul_nonpos_of_nonneg_of_nonpos hc' p2; nlinarith
    obtain ⟨r, rfl⟩ : ∃ r, u = -r := ⟨-u, by ring⟩
    obtain ⟨s, rfl⟩ : ∃ s, h = -s := ⟨-h, by ring⟩
    have r0 : 0 < r := by by_contra hc'; push Not at hc'; nlinarith
    have s0 : 0 < s := by by_contra hc'; push Not at hc'; nlinarith
    obtain ⟨k1, k2, k3⟩ := negative_numbers (z := z) hb hc r0 s0 (by linarith) (by linarith) (by linarith) (by linarith)
    have e4 : -r / -s = r / s := neg_div_neg_eq _ _
    have e5 : (-r - β) / -s = (r + β) / s := by rw [← neg_div_neg_eq]; congr 1 <;> ring
    have h1 : 0 < r / s := by positivity
    have h2 : 0 < (r + β) / s := by positivity
    have h12 : r / s ≤ (r + β) / s := by gcongr; linarith
    have c1 : β / γ * ((r + β) / s) < 1 + β ^ 2 := by
      have : β / γ * ((r + β) / s) = β * (r + β) / (γ * s) := by field_simp
      rw [this, div_lt_iff₀ (by positivity)]; exact k1
    have z0 : z ≠ 0 := by rintro rfl; simp at e3
    rcases lt_or_gt_of_ne z0 with zn | zp
    · obtain ⟨j1, j2⟩ := k2 zn
      have c2 : -z * (r / s) < 1 := by rw [← mul_div_assoc, div_lt_one s0]; exact j1
      have c3 : -z * ((r + β) / s) < 1 + β ^ 2 := by rw [← mul_div_assoc, div_lt_iff₀ s0]; linarith
      have m1 := le_max_left (β / γ) (-z)
      have m2 := le_max_right (β / γ) (-z)
      have c4 : max (β / γ) (-z) * ((r + β) / s) < 1 + β ^ 2 := by
        rcases max_choice (β / γ) (-z) with e | e <;> rw [e]
        exacts [c1, c3]
      refine test (r / s) (-z) ((r + β) / s) (max (β / γ) (-z)) h1.le h2.le (by linarith) (by linarith) ?_ ?_ ?_ ?_ m1 (by linarith) (by linarith) (by linarith) (by linarith) c2 c3 c4
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left h12 (by linarith)) c4)
      · rw [e4]; linarith
      · rw [e4]
      · rw [e5]; linarith
      · rw [e5]
    · have j := k3 zp
      have c5 : β / γ * z < 1 + β ^ 2 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hc]; nlinarith
      have m1 := le_max_left (r / s) z
      have m2 := le_max_right (r / s) z
      have m3 := le_max_left ((r + β) / s) z
      have m4 := le_max_right ((r + β) / s) z
      refine test (max (r / s) z) 0 (max ((r + β) / s) z) (β / γ) (by linarith) (by linarith) le_rfl (by linarith) ?_ ?_ ?_ ?_ le_rfl (by linarith) m2 (by linarith) m4 (by simp) (by simp; positivity) ?_ ?_
      · rw [e4]; linarith
      · rw [e4]; exact m1
      · rw [e5]; linarith
      · rw [e5]; exact m3
      · rcases max_choice ((r + β) / s) z with e | e <;> rw [e]
        exacts [c1, c5]
      · rcases max_choice (r / s) z with e | e <;> rw [e]
        · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h12 bc.le) c1
        · exact c5

/-- 096a, section 3. -/
theorem case_three (k : Ctx x F t₀ t₁ A B C D) (f : Bl x t₀ A B C D a b c) (g : Bl x t₁ A B D C a' b' d') (r1 : R x A C D) (r2 : R x B C D) : False := by
  rcases le_total (⟪x C, x B⟫_ℝ / (⟪x A, x C⟫_ℝ * ⟪x A, x B⟫_ℝ)) (⟪x D, x B⟫_ℝ / (⟪x A, x D⟫_ℝ * ⟪x A, x B⟫_ℝ)) with h | h
  · exact case_three_le k f g r1 r2 h
  · exact case_three_le k.swap.swapCD g f r1.symm r2.symm h

/-- **Two common blockers, each with a witness** (096a and the table of 096, section 3). -/
theorem two_common (k : Ctx x F t₀ t₁ A B C D) (f : Bl x t₀ A B C D a b c) (g : Bl x t₁ A B D C a' b' d')
    (wA : R x A B C ∨ R x A B D ∨ R x A C D) (wB : R x B A C ∨ R x B A D ∨ R x B C D) : False := by
  have q := k.q
  have hx := k.hs.rays
  have k' := k.swap.swapCD
  rcases wA with a | a | a <;> rcases wB with b | b | b
  · exact a.unique hx q.AB q.ac q.bc b
  · exact case_one k f g a b
  · exact case_two k f g a b
  · exact case_one k' g f a b
  · exact a.unique hx q.AB q.ad q.bd b
  · exact case_two k' g f a b.symm
  · exact case_two k.swapAB f.swapAB g.swapAB b a
  · exact case_two k'.swapAB g.swapAB f.swapAB b a.symm
  · exact case_three k f g a b

end MissThree
