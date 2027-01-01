import ConicBlockers.Rest

/-! # Type 18 (064o): all parameters of one sign; the theorem -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice

namespace ConicBlockers

variable {e a b d x y z t₀ t₁ t₂ z₀ z₁ z₂ : ℝ}

/-- Section 2: `0 < a < b < d`; the root of `d` lies in `(0, h_bd]`. -/
theorem Co.top (h : Co e a b d x y z) (a0 : 0 < a) (ab : a < b) (bd : b < d) : 0 < z ∧ z * (d - b) ≤ 1 + b * d := by
  obtain ⟨⟨e0, e4⟩, -, ⟨-, -, z0⟩, -⟩ := id h
  have b0 : 0 < b := a0.trans ab
  have d0 : 0 < d := b0.trans bd
  have D1 : 0 < 1 + d ^ 2 := by positivity
  obtain ⟨M, hM⟩ : ∃ M, M * (1 + d ^ 2) = 1 + e ^ 2 + d ^ 2 := ⟨(1 + e ^ 2 + d ^ 2) / (1 + d ^ 2), by field_simp⟩
  have M1 : 1 < M := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (1 + d ^ 2) < _ * (1 + d ^ 2)) D1.le; rw [hM]; have : 0 < e ^ 2 := by positivity
    linarith
  have M0 : 0 < M := by linarith
  have db : 0 < d - b := by linarith
  have da : 0 < d - a := by linarith
  have hk := h.swap12.swap01.swap12
  obtain ⟨k, hk1⟩ : ∃ k, k = (1 + b * d) / (d - b) := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [hk1]; positivity
  have t1 : (1 + b * d) / (b - d) = -k := by rw [hk1, ← neg_sub d b, div_neg]
  have t2 : -k ≤ (1 + a * d) / (a - d) := by
    rw [← neg_sub d a, div_neg, hk1]; refine neg_le_neg ?_
    rw [div_le_div_iff₀ da db]; have : 0 < (b - a) * (1 + d ^ 2) := mul_pos (by linarith) D1
    linarith
  have t3 : (1 + a * d) / (a - d) < 0 := div_neg_of_pos_of_neg (by positivity) (by linarith)
  have bk : b < k := by rw [hk1, lt_div_iff₀ db]; have : 0 < b * b := by positivity
                        linarith
  have dk : 1 / d ≤ k := by rw [hk1, div_le_div_iff₀ d0 db]; have : 0 < b * d * d := by positivity
                            linarith
  have id0 : 0 < 1 / d := by positivity
  -- the order `d, b, a` is wanted
  have hk' := hk.swap12
  rcases lt_or_gt_of_ne z0 with c | c
  · exfalso
    obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = -z := ⟨_, rfl⟩
    have zζ : z = -ζ := by rw [hζ]; ring
    have ζ0 : 0 < ζ := by linarith
    have f1 : 1 / z = -(1 / ζ) := by rw [zζ, one_div_neg_eq_neg_one_div]
    have f2 : M / z = -(M / ζ) := by rw [zζ, div_neg]
    have i1 : 0 < 1 / ζ := by positivity
    have i2 : 0 < M / ζ := by positivity
    have : Co e d a b z x y := h.swap12.swap01
    exact this.drop hM 0 (k + 1 / ζ) 0 (b + M / ζ) le_rfl le_rfl (by positivity) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by rw [t1]; linarith) (by rw [t1]; linarith) (by linarith) (by linarith)
      (by rw [f1]; linarith) (by rw [f1]; linarith) (by rw [f2]; linarith) (by rw [f2]; linarith) (by rw [mul_zero]; exact one_pos) (by rw [mul_zero]; exact M0) (by rw [mul_zero]; exact M0) (by rw [mul_zero]; exact M0)
  · refine ⟨c, ?_⟩
    by_contra c'; push Not at c'
    have kz : k < z := by rw [hk1, div_lt_iff₀ db]; exact c'
    have : Co e d a b z x y := h.swap12.swap01
    have i1 : 0 < 1 / z := by positivity
    have i2 : 0 < M / z := by positivity
    have q1 : k * (1 / z) < 1 := by rw [mul_one_div, div_lt_one c]; exact kz
    have q2 : b * (1 / z) < 1 := by rw [mul_one_div, div_lt_one c]; linarith
    have q3 : ∀ q, q * (1 / z) < 1 → q * (M / z) < M := fun q h => by have := mul_lt_mul_of_pos_left h M0; have e1 : q * (M / z) = M * (q * (1 / z)) := by field_simp
                                                                      rw [e1]; linarith
    exact this.drop hM (1 / z) k (M / z) b i1.le i2.le b0.le (by linarith) (by linarith) t2 (by linarith) (by linarith) (by linarith) (by rw [t1]) (by rw [t1]; linarith) le_rfl (by linarith) (by linarith) le_rfl (by linarith) le_rfl q1 (q3 _ q2) (q3 _ q1) (by linarith)

/-- **Section 2**: all parameters of one sign. -/
theorem Co.same_sign (h : Co e a b d x y z) (a0 : 0 < a) (ab : a < b) (bd : b < d) : False := by
  obtain ⟨⟨e0, e4⟩, -, ⟨x0, y0, -⟩, -, ⟨r1, r2, r3⟩, -⟩ := id h
  have l0 : 0 < 1 + e ^ 2 := by positivity
  have b0 : 0 < b := a0.trans ab
  have d0 : 0 < d := b0.trans bd
  obtain ⟨L, L0, hL⟩ : ∃ L : ℝ, 0 < L ∧ L ^ 2 = 1 + e ^ 2 := ⟨√(1 + e ^ 2), Real.sqrt_pos.2 l0, Real.sq_sqrt l0.le⟩
  obtain ⟨z0, zh⟩ := h.top a0 ab bd
  have h' : Co e (L / d) (L / b) (L / a) (L / z) (L / y) (L / x) := (h.exch L0 hL).swap01.swap12.swap01
  obtain ⟨x1, -⟩ := h'.top (div_pos L0 d0) (div_lt_div_of_pos_left L0 b0 bd) (div_lt_div_of_pos_left L0 a0 ab)
  have x1 : 0 < x := by
    by_contra c; push Not at c
    have := div_nonpos_of_nonneg_of_nonpos L0.le c; linarith
  have db : 0 < d - b := by linarith
  have ba : 0 < b - a := by linarith
  have da : 0 < d - a := by linarith
  have e2 : 0 < e ^ 2 := by positivity
  unfold Rel at r1 r2 r3
  -- pair `b, d`
  have R3 : y * (1 + b * d - z * (d - b)) = z * (d - b) * (-1 : ℝ) * 0 + y * (1 + b * d - z * (d - b)) := by ring
  have E3 : z * (d - b - y * (1 + b * d)) = y * (d - b) * 1 + (1 + e ^ 2 + b * d) := by linear_combination (-1 : ℝ) * r3
  have E1 : y * (b - a - x * (1 + a * b)) = x * (b - a) + (1 + e ^ 2 + a * b) := by linear_combination (-1 : ℝ) * r1
  have E2 : z * (d - a - x * (1 + a * d)) = x * (d - a) + (1 + e ^ 2 + a * d) := by linear_combination (-1 : ℝ) * r2
  rcases lt_or_gt_of_ne y0 with c | c
  · -- `y < 0`, so `x > 1 / h_ab`
    have i1 : 0 < y * (b - a - x * (1 + a * b)) := by rw [E1]; positivity
    have i2 : b - a < x * (1 + a * b) := by
      by_contra c'; push Not at c'
      have := mul_nonneg (neg_nonneg.2 c.le) (sub_nonneg.2 c'); linarith
    have i3 : 0 < d - a - x * (1 + a * d) := by
      refine pos_of_mul_pos_right (?_ : 0 < z * _) z0.le; rw [E2]; positivity
    -- `z (d-b) ≤ 1 + b d`
    have i4 := mul_le_mul_of_nonneg_right zh i3.le
    have i5 : z * (d - b) * (d - a - x * (1 + a * d)) = (d - b) * (x * (d - a) + (1 + e ^ 2 + a * d)) := by rw [← E2]; ring
    rw [i5] at i4
    have i6 : 0 < (1 + d ^ 2) * (x * (1 + a * b) - (b - a)) := mul_pos (by positivity) (by linarith)
    have i7 : 0 < (d - b) * e ^ 2 := by positivity
    linarith
  · have i1 : 0 < d - b - y * (1 + b * d) := by
      refine pos_of_mul_pos_right (?_ : 0 < z * _) z0.le; rw [E3]; positivity
    have i2 : z * (d - b - y * (1 + b * d)) ≤ z * (d - b) := mul_le_mul_of_nonneg_left (by have : 0 < y * (1 + b * d) := (by positivity); linarith) z0.le
    rw [E3] at i2; have := mul_pos c db; linarith

/-- All parameters positive, in any order. -/
theorem Co.all_pos (h : Co e t₀ t₁ t₂ z₀ z₁ z₂) (p0 : 0 < t₀) (p1 : 0 < t₁) (p2 : 0 < t₂) : False := by
  obtain ⟨-, -, -, ⟨n0, n1, n2⟩, -⟩ := id h
  rcases lt_or_gt_of_ne n0 with a | a <;> rcases lt_or_gt_of_ne n1 with b | b <;> rcases lt_or_gt_of_ne n2 with c | c
  · exact h.same_sign p0 a c
  · exact h.swap12.same_sign p0 b c
  · linarith
  · exact h.swap12.swap01.same_sign p2 b a
  · exact h.swap01.same_sign p1 a b
  · linarith
  · exact h.swap01.swap12.same_sign p1 c b
  · exact h.swap01.swap12.swap01.same_sign p2 c a

/-- One negative parameter. -/
theorem Co.one_neg (h : Co e t₀ t₁ t₂ z₀ z₁ z₂) (p0 : t₀ < 0) (p1 : 0 < t₁) (p2 : 0 < t₂) : False := by
  obtain ⟨-, -, -, ⟨-, -, n2⟩, -⟩ := id h
  obtain ⟨s, rfl⟩ : ∃ s, t₀ = -s := ⟨-t₀, by ring⟩
  have s0 : 0 < s := by linarith
  have rest : ∀ {e a b s x y z m : ℝ}, Co e (-s) a b x y z → 0 < s → 0 < a → a < b → m * (1 + s ^ 2) = 1 + e ^ 2 + s ^ 2 → (1 + e ^ 2) * a ≤ m * s → m * s ≤ b → (s ^ 2) ^ 2 ≤ 1 + e ^ 2 → False := fun h a b c d e f g => h.rest a b c d e f g
  rcases lt_or_gt_of_ne n2 with c | c
  · exact h.reduce rest s0 p1 c
  · exact h.swap12.reduce rest s0 p2 c

theorem Co.false (h : Co e t₀ t₁ t₂ z₀ z₁ z₂) : False := by
  obtain ⟨-, ⟨a0, a1, a2⟩, -⟩ := id h
  have n : ∀ {t : ℝ}, t < 0 → 0 < -t := fun h => neg_pos.2 h
  have n' : ∀ {t : ℝ}, 0 < t → -t < 0 := fun h => neg_neg_iff_pos.2 h
  rcases lt_or_gt_of_ne a0 with a | a <;> rcases lt_or_gt_of_ne a1 with b | b <;> rcases lt_or_gt_of_ne a2 with c | c
  · exact h.mirror.all_pos (n a) (n b) (n c)
  · exact h.mirror.swap12.swap01.one_neg (n' c) (n a) (n b)
  · exact h.mirror.swap01.one_neg (n' b) (n a) (n c)
  · exact h.one_neg a b c
  · exact h.mirror.one_neg (n' a) (n b) (n c)
  · exact h.swap01.one_neg b a c
  · exact h.swap12.swap01.one_neg c a b
  · exact h.all_pos a b c

/-- Coordinates with `D = (1,0,0)`, `E = (1,e,0)`. -/
theorem plane {V : Type} {x : V → E} {F : Finset (Finset V)} {s₀ : Finset V} {q : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F s₀ single q ax) (r : R x (q 0) (q 3) (q 4)) :
    ∃ (y : V → E) (e : ℝ), (∀ u v w, R y u v w ↔ R x u v w) ∧ Five y F s₀ single q ax ∧ 0 < e ∧ y (q 3) = !₂[1, 0, 0] ∧ y (q 4) = !₂[1, e, 0] := by
  classical
  obtain ⟨y, l, b, c, s, hb, hc, y0, y3, y4, -, -⟩ := normal k.sys.rays (k.non 0 3 (by decide)) (k.non 0 4 (by decide)) (k.inj 0 3 (by decide)) (k.inj 0 4 (by decide)) r
  have K0 : 0 < b ^ 2 + c ^ 2 * (1 + b ^ 2) := by positivity
  have H0 : 0 < 1 + b ^ 2 := by positivity
  obtain ⟨e, e0, he⟩ : ∃ e : ℝ, 0 < e ∧ e ^ 2 = b ^ 2 + c ^ 2 * (1 + b ^ 2) := ⟨√_, Real.sqrt_pos.2 K0, Real.sq_sqrt K0.le⟩
  obtain ⟨ρ, ρ0, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ^ 2 = 1 + b ^ 2 := ⟨√_, Real.sqrt_pos.2 H0, Real.sq_sqrt H0.le⟩
  let g : V → ℝ := fun v => if v = q 3 then 1 / (1 + b ^ 2) else 1
  have g0 : ∀ v, g v ≠ 0 := fun v => by simp only [g]; split_ifs; exacts [one_div_ne_zero H0.ne', one_ne_zero]
  let w : V → E := fun v => g v • !₂[y v 0 + b * y v 1, (b ^ 2 * y v 0 - b * y v 1 + c * (1 + b ^ 2) * y v 2) / e, ρ * (b * c * y v 0 - c * y v 1 - b * y v 2) / e]
  have sm : Same y w (fun v => ρ * g v) := ⟨fun v => mul_ne_zero ρ0.ne' (g0 v), fun v u => by
    simp only [w, real_inner_smul_left, real_inner_smul_right]
    rw [ip3, inner_eq (y v) (y u)]
    have e1 : ρ * (b * c * y v 0 - c * y v 1 - b * y v 2) / e * (ρ * (b * c * y u 0 - c * y u 1 - b * y u 2) / e) = (1 + b ^ 2) * ((b * c * y v 0 - c * y v 1 - b * y v 2) * (b * c * y u 0 - c * y u 1 - b * y u 2)) / (b ^ 2 + c ^ 2 * (1 + b ^ 2)) := by rw [← he, ← hρ]; field_simp
    have e2 : (b ^ 2 * y v 0 - b * y v 1 + c * (1 + b ^ 2) * y v 2) / e * ((b ^ 2 * y u 0 - b * y u 1 + c * (1 + b ^ 2) * y u 2) / e) = (b ^ 2 * y v 0 - b * y v 1 + c * (1 + b ^ 2) * y v 2) * (b ^ 2 * y u 0 - b * y u 1 + c * (1 + b ^ 2) * y u 2) / (b ^ 2 + c ^ 2 * (1 + b ^ 2)) := by rw [← he]; field_simp
    have e3 : ρ * g v * (ρ * g u) = g v * g u * (1 + b ^ 2) := by rw [← hρ]; ring
    rw [e1, e2, e3]; field_simp; ring⟩
  refine ⟨w, e, fun u v v' => sm.R.trans s.R, (k.same s).same sm, e0, ?_, ?_⟩
  · have g3 : g (q 3) = 1 / (1 + b ^ 2) := by simp [g]
    simp only [w, g3, y3, smv]; refine v3 ?_ ?_ ?_ <;> simp <;> field_simp
    · right; left; ring
    · right; left; right; ring
  · have g4 : g (q 4) = 1 := by simp only [g]; rw [ite_eq_right (k.inj 4 3 (by decide))]
    simp only [w, g4, y4, smv]; refine v3 ?_ ?_ ?_ <;> simp <;> field_simp
    linear_combination (-1 : ℝ) * he

theorem type_eighteen {V : Type} {x : V → E} {F : Finset (Finset V)} {s₀ : Finset V} {q : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F s₀ single q ax)
    (rA : R x (q 0) (q 3) (q 4)) (rB : R x (q 1) (q 3) (q 4)) (rC : R x (q 2) (q 3) (q 4)) : False := by
  obtain ⟨y, e, same, k', e0, y3, y4⟩ := plane k rA
  have hx := k'.sys.rays
  have bl : ∀ p : Fin 5, p ≠ 3 → p ≠ 4 → R x (q p) (q 3) (q 4) → ∃ (c t : ℝ), c ≠ 0 ∧ t ≠ 0 ∧ c • y (q p) = A e t := fun p p3 p4 r => by
    have r' := (same _ _ _).2 r
    have nD := k'.non p 3 p3
    obtain ⟨w0, w1, w2, hw⟩ : ∃ w0 w1 w2 : ℝ, y (q p) = !₂[w0, w1, w2] := ⟨_, _, _, StarFilling.eta _⟩
    unfold R at r'
    rw [hw, y3, y4, ip3, ip3, ip3, ip3] at r'
    rw [hw, y3, ip3] at nD
    have n0 : w0 ≠ 0 := fun h => nD (by rw [h]; ring)
    have eq : w1 ^ 2 + w2 ^ 2 = e * w0 * w1 := by linarith
    have n1 : w1 ≠ 0 := by
      intro h; rw [h] at eq
      have h2 : w2 = 0 := by have : w2 ^ 2 = 0 := by linarith
                             exact pow_eq_zero_iff two_ne_zero |>.1 this
      exact hx.not_parallel (q 3) (q p) (k'.inj _ _ p3.symm) w0 (by rw [hw, y3, smv, h, h2]; exact v3 (by ring) (by ring) (by ring))
    have n2 : w2 ≠ 0 := by
      intro h; rw [h] at eq
      have h2 : w1 = e * w0 := by refine mul_left_cancel₀ n1 ?_; linarith
      exact hx.not_parallel (q 4) (q p) (k'.inj _ _ p4.symm) w0 (by rw [hw, y4, smv, h, h2]; exact v3 (by ring) (by ring) (by ring))
    refine ⟨e / w1, w2 / w1, div_ne_zero e0.ne' n1, div_ne_zero n2 n1, ?_⟩
    rw [hw, smv, A]; refine v3 ?_ ?_ ?_ <;> field_simp
    linarith
  obtain ⟨c0, t0, c00, t00, h0⟩ := bl 0 (by decide) (by decide) rA
  obtain ⟨c1, t1, c10, t10, h1⟩ := bl 1 (by decide) (by decide) rB
  obtain ⟨c2, t2, c20, t20, h2⟩ := bl 2 (by decide) (by decide) rC
  obtain ⟨w, k2, w5, w3⟩ := FirstTypes.rescale k' (![c0, c1, c2, 1, 1]) (fun n => by fin_cases n <;> [exact c00; exact c10; exact c20; exact one_ne_zero; exact one_ne_zero])
  have w0 : w (q 0) = A e t0 := by rw [w5]; exact h0
  have w1 : w (q 1) = A e t1 := by rw [w5]; exact h1
  have w2 : w (q 2) = A e t2 := by rw [w5]; exact h2
  have wD : w (q 3) = !₂[1, 0, 0] := by rw [w5]; change (1 : ℝ) • y (q 3) = _; rw [one_smul, y3]
  have wE : w (q 4) = !₂[1, e, 0] := by rw [w5]; change (1 : ℝ) • y (q 4) = _; rw [one_smul, y4]
  have hx := k2.sys.rays
  have axs : ∀ (j : Fin 3) (p : Fin 5) (t : ℝ), single p = some j → w (q p) = A e t → ∃ z : ℝ, z ≠ 0 ∧ ∃ κ : ℝ, κ ≠ 0 ∧ w (ax j) = κ • f e t z := fun j p t hp hw => by
    have n3 : ⟪w (q 3), w (ax j)⟫_ℝ ≠ 0 := fun h => by have := (k2.block 3 j).1 h; simp [single] at this
    have n4 : ⟪w (q 4), w (ax j)⟫_ℝ ≠ 0 := fun h => by have := (k2.block 4 j).1 h; simp [single] at this
    have n5 : ⟪w (q p), w (ax j)⟫_ℝ = 0 := (k2.block p j).2 hp
    obtain ⟨g0, g1, g2, hg⟩ : ∃ g0 g1 g2 : ℝ, w (ax j) = !₂[g0, g1, g2] := ⟨_, _, _, StarFilling.eta _⟩
    rw [hg, wD, ip3] at n3; rw [hg, wE, ip3] at n4; rw [hg, hw, A, ip3] at n5
    have g00 : g0 ≠ 0 := fun h => n3 (by rw [h]; ring)
    refine ⟨-(e * g2 / g0) - t, ?_, g0, g00, ?_⟩
    · intro h; apply n4
      have : e * g2 = -(t * g0) := by field_simp at h; linarith
      linear_combination n5 - t * this
    · rw [hg, f, smv]; refine v3 ?_ ?_ ?_
      · ring
      · field_simp; linear_combination n5
      · field_simp; ring
  obtain ⟨z0, z00, κ0, κ00, f0⟩ := axs 0 0 t0 rfl w0
  obtain ⟨z1, z10, κ1, κ10, f1⟩ := axs 1 1 t1 rfl w1
  obtain ⟨z2, z20, κ2, κ20, f2⟩ := axs 2 2 t2 rfl w2
  have par : ∀ m n : Fin 5, m ≠ n → ∀ t i, w (q m) = A e t → w (q n) = A e i → t ≠ i := fun m n mn t i hm hn h =>
    hx.not_parallel (q m) (q n) (k2.inj _ _ mn) 1 (by rw [hm, hn, h, one_smul])
  have rel : ∀ i j : Fin 3, i ≠ j → ∀ t z i' y κ κ' : ℝ, κ ≠ 0 → κ' ≠ 0 → w (ax i) = κ • f e t z → w (ax j) = κ' • f e i' y → Rel e t z i' y := fun i j ij t z i' y κ κ' k0 k0' h1 h2 => by
    have := k2.perp i j ij
    rw [h1, h2, real_inner_smul_left, real_inner_smul_right, f, f, ip3] at this
    have h3 := (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left k0)).resolve_left k0'
    unfold Rel; field_simp at h3; linarith
  have nf : ∀ t z : ℝ, ⟪f e t z, f e t z⟫_ℝ = (1 + e ^ 2 + t ^ 2 + (1 + t ^ 2) * z ^ 2) / e ^ 2 := fun t z => by rw [f, ip3]; field_simp; ring
  have fA : ∀ t z i : ℝ, ⟪A e i, f e t z⟫_ℝ = (i - t) * (i - z) := fun t z i => by rw [f, A, ip3]; field_simp; ring
  have tri : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l → ∀ p p' : Fin 5, single p = some j → single p' = some l → ∀ t z κ a b : ℝ, κ ≠ 0 → w (ax i) = κ • f e t z → w (q p) = A e a → w (q p') = A e b → Tri e t z a b := fun i j l ij il jl p p' hp hp' t z κ a b κ0 hf ha hb => by
    have P := parseval hx (k2.perp i j ij) (k2.perp i l il) (k2.perp j l jl) (w (q p)) (w (q p'))
    rw [(k2.block p j).2 hp, (k2.block p' l).2 hp', hf, ha, hb] at P
    simp only [real_inner_smul_left, real_inner_smul_right, fA, nf, zero_mul, mul_zero, zero_div, add_zero] at P
    have e1 : ⟪A e a, A e b⟫_ℝ = e ^ 2 * (1 + a * b) + (1 + a ^ 2) * (1 + b ^ 2) := by rw [A, A, ip3]; ring
    rw [e1] at P
    have N0 : 0 < 1 + e ^ 2 + t ^ 2 + (1 + t ^ 2) * z ^ 2 := by positivity
    unfold Tri; rw [P]; field_simp
  have e4 : 4 ≤ e ^ 2 := by
    have P := fun u v => parseval hx (k2.perp 0 1 (by decide)) (k2.perp 0 2 (by decide)) (k2.perp 1 2 (by decide)) (w (q u)) (w (q v))
    have P1 := P 3 3; have P2 := P 3 4; have P3 := P 4 4
    have fD : ∀ t z : ℝ, ⟪(!₂[1, 0, 0] : E), f e t z⟫_ℝ = 1 := fun t z => by rw [f, ip3]; ring
    have fE : ∀ t z : ℝ, ⟪(!₂[1, e, 0] : E), f e t z⟫_ℝ = t * z := fun t z => by rw [f, ip3]; field_simp; ring
    rw [wD, f0, f1, f2] at P1; rw [wD, wE, f0, f1, f2] at P2; rw [wE, f0, f1, f2] at P3
    simp only [real_inner_smul_left, real_inner_smul_right, fD, fE, nf] at P1 P2 P3
    rw [ip3] at P1 P2 P3
    have g : ∀ t z κ : ℝ, κ ≠ 0 → ∃ W : ℝ, 0 < W ∧ κ * 1 * (κ * 1) / (κ * (κ * ((1 + e ^ 2 + t ^ 2 + (1 + t ^ 2) * z ^ 2) / e ^ 2))) = W ∧ κ * 1 * (κ * (t * z)) / (κ * (κ * ((1 + e ^ 2 + t ^ 2 + (1 + t ^ 2) * z ^ 2) / e ^ 2))) = W * (t * z) ∧
        κ * (t * z) * (κ * (t * z)) / (κ * (κ * ((1 + e ^ 2 + t ^ 2 + (1 + t ^ 2) * z ^ 2) / e ^ 2))) = W * (t * z) ^ 2 ∧ W * (1 + e ^ 2) + 2 * (W * (t * z)) + W * (t * z) ^ 2 ≤ e ^ 2 := fun t z κ κ0 => by
      have N0 : 0 < 1 + e ^ 2 + t ^ 2 + (1 + t ^ 2) * z ^ 2 := by positivity
      refine ⟨e ^ 2 / (1 + e ^ 2 + t ^ 2 + (1 + t ^ 2) * z ^ 2), by positivity, by field_simp, by field_simp, by field_simp, ?_⟩
      have e1 : e ^ 2 / (1 + e ^ 2 + t ^ 2 + (1 + t ^ 2) * z ^ 2) * (1 + e ^ 2) + 2 * (e ^ 2 / (1 + e ^ 2 + t ^ 2 + (1 + t ^ 2) * z ^ 2) * (t * z)) + e ^ 2 / (1 + e ^ 2 + t ^ 2 + (1 + t ^ 2) * z ^ 2) * (t * z) ^ 2 = e ^ 2 * (1 + e ^ 2 + 2 * (t * z) + (t * z) ^ 2) / (1 + e ^ 2 + t ^ 2 + (1 + t ^ 2) * z ^ 2) := by field_simp
      rw [e1, div_le_iff₀ N0]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := sq_nonneg (t - z); linarith
    obtain ⟨W0, p0, a0, b0, c0, d0⟩ := g t0 z0 κ0 κ00
    obtain ⟨W1, p1, a1, b1, c1, d1⟩ := g t1 z1 κ1 κ10
    obtain ⟨W2, p2, a2, b2, c2, d2⟩ := g t2 z2 κ2 κ20
    rw [a0, a1, a2] at P1; rw [b0, b1, b2] at P2; rw [c0, c1, c2] at P3
    have P1' := congrArg (· * (1 + e ^ 2)) P1
    linarith
  exact Co.false ⟨⟨e0, e4⟩, ⟨t00, t10, t20⟩, ⟨z00, z10, z20⟩, ⟨par 0 1 (by decide) _ _ w0 w1, par 0 2 (by decide) _ _ w0 w2, par 1 2 (by decide) _ _ w1 w2⟩,
    ⟨rel 0 1 (by decide) _ _ _ _ _ _ κ00 κ10 f0 f1, rel 0 2 (by decide) _ _ _ _ _ _ κ00 κ20 f0 f2, rel 1 2 (by decide) _ _ _ _ _ _ κ10 κ20 f1 f2⟩,
    ⟨tri 0 1 2 (by decide) (by decide) (by decide) 1 2 rfl rfl _ _ _ _ _ κ00 f0 w1 w2, tri 1 0 2 (by decide) (by decide) (by decide) 0 2 rfl rfl _ _ _ _ _ κ10 f1 w0 w2, tri 2 0 1 (by decide) (by decide) (by decide) 0 1 rfl rfl _ _ _ _ _ κ20 f2 w0 w1⟩,
    V, w, F, s₀, q, ax, k2, ⟨w0, w1, w2, wD, wE⟩, ⟨κ0, κ00, f0⟩, ⟨κ1, κ10, f1⟩, ⟨κ2, κ20, f2⟩⟩

end ConicBlockers
