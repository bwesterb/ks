import SecondInterior.Tests

/-! # Type 3: the three-star test `A`, `C`, `E` at small `c` (064zi, section 4), with the interval `[-M, 1]` -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PointsBack

namespace SecondInterior

/-- The last two coordinates exchanged, and an axis in the plane of `A` or `C` with slope in `[-M, 1]`, `9/10 ≤ M < 1`. -/
theorem Thr.swapped {b c V x y : ℝ} (h : Thr b c V x y) : ∃ (Y : Type) (u : Y → E) (F : Finset (Finset Y)) (t₀ : Finset Y) (z : Fin 5 → Y) (ax : Fin 3 → Y), Five u F t₀ single z ax ∧
    u (z 0) = !₂[1, 0, 0] ∧ u (z 1) = !₂[1, 0, b] ∧ u (z 2) = !₂[1, c, 0] ∧ u (z 3) = !₂[1, c * V, b] ∧ u (z 4) = !₂[1, c * y, b * x] ∧
    ∃ M : ℝ, 9 / 10 ≤ M ∧ M < 1 ∧ ∃ r : ℝ, ∃ j : Fin 3, (∀ p : Fin 5, p ≠ 0 → p ≠ 2 → p ≠ 4 → single p ≠ some j) ∧
      (-M ≤ r ∧ ((r ≤ 1 ∧ ∃ κ : ℝ, κ ≠ 0 ∧ u (ax j) = κ • !₂[0, r, 1]) ∨ ((1 + c ^ 2) * r ≤ 1 ∧ ∃ κ : ℝ, κ ≠ 0 ∧ u (ax j) = κ • !₂[-(c * r), r, 1]))) := by
  obtain ⟨hb, hc, hy, Y, u, F, t₀, z, ax, k, y0, y1, y2, y3, y4⟩ := h
  obtain ⟨t, t0, tt, ⟨κ, κ0, fA⟩, -, ⟨κ', κ0', fC⟩⟩ := axes k hb hc y0 y1 y2
  let u' : Y → E := fun v => !₂[u v 0, u v 2, u v 1]
  have sm : Same u u' (fun _ => 1) := ⟨fun _ => one_ne_zero, fun v w => by rw [inner_eq, inner_eq]; simp [u']; ring⟩
  have ev : ∀ v a b c, u v = !₂[a, b, c] → u' v = !₂[a, c, b] := fun v a b c h => by change !₂[_, _, _] = _; rw [h]; simp
  refine ⟨Y, u', F, t₀, z, ax, k.same sm, ev _ _ _ _ y0, ev _ _ _ _ y1, ev _ _ _ _ y2, ev _ _ _ _ y3, ev _ _ _ _ y4, ?_⟩
  rcases le_or_gt 1 t with q | q
  · refine ⟨9 / 10, le_rfl, by norm_num, 1 / t, 0, by decide, by linarith [(by positivity : 0 < 1 / t)], Or.inl ⟨by rw [div_le_one t0]; exact q, κ * t, by positivity, ?_⟩⟩
    rw [ev _ _ _ _ (fA.trans (smv _ _ _ _)), smv]; exact PairTypes.v3 (by ring) (by field_simp) (by ring)
  · refine ⟨max (9 / 10) t, le_max_left _ _, max_lt (by norm_num) q, -t, 2, by decide, neg_le_neg (le_max_right _ _), Or.inr ⟨by have := mul_pos (by positivity : 0 < 1 + c ^ 2) t0; linarith, κ', κ0', ?_⟩⟩
    rw [ev _ _ _ _ (fC.trans (smv _ _ _ _)), smv]; exact PairTypes.v3 (by ring) (by ring) (by ring)

/-- The conditions of the interval test with `Q = 1` need only be checked with `9/10` for `M`. -/
theorem ok1 {u v g M α β γ : ℝ} (M9 : 9 / 10 ≤ M) (h : Ok u v g (9 / 10) 1 α β γ) : Ok u v g M 1 α β γ := by
  have H0 : 0 < 1 + u ^ 2 := by positivity
  have a1 := mul_le_mul_of_nonneg_right M9 h.c0.le; have a2 := mul_le_mul_of_nonneg_right M9 h.t0.le
  have a3 := mul_le_mul_of_nonneg_right M9 (mul_pos H0 h.c0).le; have a4 := mul_le_mul_of_nonneg_right M9 (mul_pos H0 h.t0).le
  have i1 := h.i1; have j1 := h.j1; have k1 := h.k1; have l1 := h.l1
  exact ⟨h.c0, by linarith, h.i2, by linarith, h.j2, h.t0, by linarith, h.k2, by linarith, h.l2⟩

set_option maxHeartbeats 2000000 in
/-- **Section 4, `x > 0`**: `c² ≤ 5/4`, `0 < V`, `c²(1+b²) V ≤ b²`. -/
theorem Thr.ace_pos {b c V x y : ℝ} (h : Thr b c V x y) (x0 : 0 < x) (V0 : 0 < V) (C5 : c ^ 2 ≤ 5 / 4) (V1 : c ^ 2 * (1 + b ^ 2) * V ≤ b ^ 2) : False := by
  have two := h.bc.1
  obtain ⟨Y, u, F, t₀, z, ax, k, y0, y1, y2, y3, y4, M, M9, M1, r, j, hj, hr, hf⟩ := h.swapped
  obtain ⟨hb, hc, hy, -⟩ := h
  have b2 := pow_pos hb 2; have c2 := pow_pos hc 2
  have J0 : 0 < 1 + c ^ 2 := by positivity
  have BC : 4 ≤ b ^ 2 * c ^ 2 := by have := mul_le_mul two two (by norm_num) (by positivity); linarith
  have bx := mul_pos b2 x0
  have bJx := mul_pos bx c2
  have yx : c ^ 2 * (y - 1) = b ^ 2 * (1 + c ^ 2) * x := by linarith
  have y1' : 1 < y := by have : 0 < c ^ 2 * (y - 1) := by rw [yx]; positivity
                         have := (mul_pos_iff_of_pos_left c2).1 this; linarith
  have ypos : 0 < y := by linarith
  -- `c ≤ b`, `b ≥ 2/c`
  have cb : c ≤ b := by by_contra q; have := mul_lt_mul_of_pos_right (not_le.1 q) hc; linarith
  have b2c : 2 * c ≤ b * c ^ 2 := by have := mul_le_mul_of_nonneg_right two hc.le; linarith
  have b32 : 16 / 5 ≤ b ^ 2 := by by_contra q; have := mul_le_mul_of_nonneg_left C5 b2.le; linarith
  obtain ⟨E0, hE⟩ : ∃ E0, E0 = 1 + c ^ 2 * y ^ 2 := ⟨_, rfl⟩
  have cy := mul_pos hc ypos
  have E1 : 2 * (c * y) ≤ E0 := by have := sq_nonneg (c * y - 1); linarith
  have E2 : 1 ≤ E0 := by rw [hE]; have := pow_pos cy 2; linarith
  have E3 : c ^ 2 * y ^ 2 ≤ E0 := by linarith
  -- `36 x (1+y) ≤ 5 c² y²`
  have F1 : 36 * (x * (1 + y)) ≤ 5 * (c ^ 2 * y ^ 2) := by
    refine le_of_mul_le_mul_left (?_ : (b ^ 2 * (1 + c ^ 2)) * _ ≤ (b ^ 2 * (1 + c ^ 2)) * _) (by positivity)
    have e : b ^ 2 * (1 + c ^ 2) * (36 * (x * (1 + y))) = 36 * (c ^ 2 * (y ^ 2 - 1)) := by linear_combination (-36 * (1 + y)) * yx
    have g1 := mul_le_mul_of_nonneg_right BC (by positivity : 0 ≤ (1 + c ^ 2) * y ^ 2)
    have g2 := mul_nonneg (by linarith : 0 ≤ 5 / 4 - c ^ 2) (sq_nonneg y)
    have g3 := mul_nonneg c2.le g2
    rw [e]; linarith
  have xy := mul_pos x0 ypos
  have H0 : 0 < 1 + b ^ 2 := by positivity
  have CV1 : c ^ 2 * V < 1 := by refine lt_of_mul_lt_mul_left (?_ : (1 + b ^ 2) * _ < (1 + b ^ 2) * _) H0.le; linarith
  have E0b := mul_le_mul_of_nonneg_left E2 hb.le
  have cV2 : c * V ≤ b / 2 := by
    refine le_of_mul_le_mul_left (?_ : c * _ ≤ c * _) hc; linarith
  -- `c b² x² V ≤ c (c² y²) / b²`
  have Bxx : c * V * (b ^ 2 * x ^ 2) ≤ b * (c ^ 2 * y ^ 2) * (5 / 16) := by
    have g1 : b ^ 2 * x ≤ c ^ 2 * y := by have := mul_pos bx c2; linarith
    have g2 := mul_le_mul g1 g1 bx.le (by positivity)
    have g3 : c ^ 2 * V ≤ 1 := CV1.le
    -- `c² V ≤ 1`, `B² x² ≤ c⁴ y²`
    have g4 : b ^ 2 * (c * V * (b ^ 2 * x ^ 2)) ≤ c * V * (c ^ 2 * y * (c ^ 2 * y)) := by have := mul_le_mul_of_nonneg_left g2 (mul_pos hc V0).le; linarith
    have g5 : c * V * (c ^ 2 * y * (c ^ 2 * y)) ≤ c * (c ^ 2 * y ^ 2) := by have := mul_le_mul_of_nonneg_right g3 (by positivity : 0 ≤ c * (c ^ 2 * y ^ 2)); linarith
    have g6 : c * (c ^ 2 * y ^ 2) ≤ b * (c ^ 2 * y ^ 2) := mul_le_mul_of_nonneg_right cb (by positivity)
    have g7 : 0 ≤ c * V * (b ^ 2 * x ^ 2) := by positivity
    have g8 := mul_le_mul_of_nonneg_right b32 g7
    linarith
  have JfD : (1 + c ^ 2) * (1 + b ^ 2 * x) = 1 + c ^ 2 * y := by linarith
  -- the conditions for `(1, c v, b)`, `0 ≤ v ≤ V`
  have okv : ∀ v, 0 ≤ v → v ≤ V → Ok c (c * y) (b * x) (9 / 10) 1 1 (c * v) b := fun v v0 vV => by
    have cvV : c * v ≤ b / 2 := (mul_le_mul_of_nonneg_left vV hc.le).trans cV2
    have cv0 : 0 ≤ c * v := mul_nonneg hc.le v0
    have Cv1 : c ^ 2 * v ≤ 1 := (mul_le_mul_of_nonneg_left vV c2.le).trans CV1.le
    obtain ⟨T, hT⟩ : ∃ T, T = (1 + (c * y) ^ 2) * b - b * x * 1 - b * x * (c * y) * (c * v) := ⟨_, rfl⟩
    have T1 : 31 / 36 * (b * E0) ≤ T := by
      have g1 : x * y * (c ^ 2 * v) ≤ x * y * 1 := mul_le_mul_of_nonneg_left Cv1 xy.le
      have g2 := mul_le_mul_of_nonneg_left g1 hb.le
      have g3 := mul_le_mul_of_nonneg_left F1 hb.le
      rw [hT, hE]; linarith
    have bE : 0 < b * E0 := by positivity
    have T0 : 0 < T := by linarith
    have bEc : 2 * (c * E0) ≤ c ^ 2 * (b * E0) := by have := mul_le_mul_of_nonneg_right b2c (by linarith : 0 ≤ E0); linarith
    have vB : c * v * (b ^ 2 * x ^ 2) ≤ b * (c ^ 2 * y ^ 2) * (5 / 16) := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left vV hc.le) (by positivity)).trans Bxx
    have bcy := mul_nonneg hb.le (by positivity : 0 ≤ c ^ 2 * y ^ 2)
    have fδ : 0 < c * y * (1 + b ^ 2 * x) := by positivity
    have up : c * v + c * v * (b ^ 2 * x ^ 2) ≤ T := by rw [hE] at T1; linarith
    -- lower bound for the first slope
    have k1 : c * y * (1 + b ^ 2 * x) ≤ 9 / 10 * T := by
      refine le_trans ?_ (by linarith : 3 / 4 * (b * E0) ≤ 9 / 10 * T)
      refine le_of_mul_le_mul_left (?_ : (c * (1 + c ^ 2)) * _ ≤ (c * (1 + c ^ 2)) * _) (by positivity)
      have e : c * (1 + c ^ 2) * (c * y * (1 + b ^ 2 * x)) = c ^ 2 * (y + c ^ 2 * y ^ 2) := by linear_combination (c ^ 2 * y) * JfD
      have g1 : 2 * E0 ≤ c * (b * E0) := by have := mul_le_mul_of_nonneg_right two (by linarith : 0 ≤ E0); linarith
      have g2 := mul_le_mul_of_nonneg_left g1 J0.le
      have g3 := mul_le_mul_of_nonneg_left E1 hc.le
      have g4 := mul_le_mul_of_nonneg_left E3 c2.le
      have g5 := mul_nonneg (sq_nonneg (c - 1)) (by linarith : 0 ≤ E0)
      rw [e]; linarith
    have l1 : c * y + c * (c ^ 2 * y ^ 2 + b ^ 2 * x ^ 2) + c * (y - 1) * (b ^ 2 * x) ≤ 9 / 10 * (1 + c ^ 2) * T := by
      have JT := mul_le_mul_of_nonneg_left (by linarith : 3 / 4 * (b * E0) ≤ 9 / 10 * T) J0.le
      refine le_trans ?_ (by linarith : 3 / 4 * (1 + c ^ 2) * (b * E0) ≤ 9 / 10 * (1 + c ^ 2) * T)
      refine le_of_mul_le_mul_left (?_ : c * _ ≤ c * _) hc
      have g1 : 2 * E0 ≤ c * (b * E0) := by have := mul_le_mul_of_nonneg_right two (by linarith : 0 ≤ E0); linarith
      have g2 := mul_le_mul_of_nonneg_left g1 J0.le
      have g3 := mul_le_mul_of_nonneg_left E1 hc.le
      have g4 := mul_le_mul_of_nonneg_left E3 c2.le
      have g5 := mul_nonneg (sq_nonneg (c - 1)) (by linarith : 0 ≤ E0)
      -- `b² x (x + y - 1)`
      have g6 : (1 + c ^ 2) * (b ^ 2 * x) ≤ c ^ 2 * y := by linarith
      have g7 : 5 * (x + y - 1) ≤ 6 * y := by
        have : 5 * x ≤ y := by
          refine le_of_mul_le_mul_left (?_ : (b ^ 2 * (1 + c ^ 2)) * _ ≤ (b ^ 2 * (1 + c ^ 2)) * _) (by positivity)
          have i1 := mul_le_mul_of_nonneg_right b32 (by positivity : 0 ≤ (1 + c ^ 2) * y)
          have i2 := mul_nonneg (by linarith : 0 ≤ 5 / 4 - c ^ 2) ypos.le
          linarith
        linarith
      have g8 : (1 + c ^ 2) * (b ^ 2 * x * (5 * (x + y - 1))) ≤ c ^ 2 * y * (6 * y) := by
        have := mul_le_mul g6 g7 (by linarith) (by positivity); linarith
      have g9 : 5 * ((1 + c ^ 2) * (c ^ 2 * (b ^ 2 * x * (x + y - 1)))) ≤ 6 * (c ^ 2 * E0) := by have := mul_le_mul_of_nonneg_left (g8.trans (by linarith : c ^ 2 * y * (6 * y) ≤ 6 * E0)) c2.le; linarith
      have g10 : c ^ 2 * E0 * 9 ≤ 5 * ((1 + c ^ 2) * E0) := by have := mul_nonneg (by linarith : 0 ≤ 5 / 4 - c ^ 2) (by linarith : 0 ≤ E0); linarith
      have g11 : c ^ 2 * (b ^ 2 * x * (x + y - 1)) ≤ 2 / 3 * E0 := by
        refine le_of_mul_le_mul_left (?_ : (1 + c ^ 2) * _ ≤ (1 + c ^ 2) * _) J0; linarith
      have g12 := mul_nonneg (by linarith : 0 ≤ 5 / 4 - c ^ 2) (by linarith : 0 ≤ E0)
      linarith
    have t : (1 + (c * y) ^ 2) * b - b * x * 1 - b * x * (c * y) * (c * v) = T := hT.symm
    have b1 := mul_pos hb J0
    have c12 : c ≤ 9 / 10 * ((1 + c ^ 2) * b) := by have := mul_pos c2 hb; linarith
    have Cvy : c ^ 2 * v * (c * y) ≤ 1 * (c * y) := mul_le_mul_of_nonneg_right Cv1 cy.le
    have yy : 0 ≤ c * (y - 1) * (b ^ 2 * x) := mul_nonneg (mul_nonneg hc.le (by linarith)) bx.le
    have qq : 0 < c * (c ^ 2 * y ^ 2 + b ^ 2 * x ^ 2) := by positivity
    refine ⟨hb, by linarith, by linarith, by linarith, by linarith, by rw [t]; exact T0, ?_, ?_, ?_, ?_⟩ <;> rw [t]
    · have : 0 ≤ c * v * (b ^ 2 * x ^ 2) := by positivity
      linarith
    · linarith
    · have : 0 ≤ c * v * (b ^ 2 * x ^ 2) := by positivity
      have : 0 ≤ c ^ 2 * v * (c * y) := by positivity
      linarith
    · linarith
  have cyc : c < c * y := by have := mul_lt_mul_of_pos_left y1' hc; linarith
  -- `b x ≤ M c (y - 1)`
  have g3 : b * x ≤ 9 / 10 * (c * y - c) := by
    refine le_of_mul_le_mul_left (?_ : (b * (1 + c ^ 2)) * _ ≤ (b * (1 + c ^ 2)) * _) (by positivity)
    have e : b * (1 + c ^ 2) * (b * x) = c ^ 2 * (y - 1) := by linarith
    rw [e]; have i1 := mul_le_mul_of_nonneg_right two (by positivity : 0 ≤ (1 + c ^ 2)); have i2 := mul_le_mul_of_nonneg_right i1 (by linarith : 0 ≤ y - 1); have i3 := mul_nonneg c2.le (by linarith : 0 ≤ y - 1); linarith
  have g3' : 9 / 10 * (c * y - c) ≤ M * (c * y - c) := mul_le_mul_of_nonneg_right M9 (by linarith)
  have Mc := mul_pos (by linarith : 0 < M) hc
  have bxp := mul_pos hb x0
  refine far_test k (m := 0) (n := 2) (o := 4) (by decide) (by decide) (by decide) hj y0 y2 y4 hc cyc (by linarith) zero_le_one (by linarith) (by linarith) (by linarith) (by linarith) (by have := mul_pos J0 bxp; linarith) r hr hf
    (fun _ => 1) (fun _ => 1) (fun p => if p = 3 then c * V else c * 0) (fun _ => b) (fun _ => one_ne_zero) (fun p p0 p1 p4 => ?_) (fun p p0 p1 p4 => ?_) (fun p q p0 p1 p4 q0 q1 q4 pq => ?_)
  all_goals have three : ∀ p : Fin 5, p ≠ 0 → p ≠ 2 → p ≠ 4 → p = 1 ∨ p = 3 := by decide
  · rcases three p p0 p1 p4 with rfl | rfl
    · simp only [show ¬(1 : Fin 5) = 3 by decide, if_false]; rw [y1, one_smul, mul_zero]
    · simp only [if_true]; rw [y3, one_smul]
  · rcases three p p0 p1 p4 with rfl | rfl
    · simp only [show ¬(1 : Fin 5) = 3 by decide, if_false]; exact ok1 M9 (okv 0 le_rfl V0.le)
    · simp only [if_true]; exact ok1 M9 (okv V V0.le le_rfl)
  · rcases three p p0 p1 p4 with rfl | rfl <;> rcases three q q0 q1 q4 with rfl | rfl
    · exact (lt_irrefl _ pq).elim
    · simp only [show ¬(1 : Fin 5) = 3 by decide, if_true, if_false]
      obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 + b ^ 2 * x := ⟨_, rfl⟩
      rw [← hδ] at JfD
      have δ0 : 0 < δ := by rw [hδ]; positivity
      have i1 : δ * (c ^ 2 * y * V) ≤ δ * y := by have := mul_le_mul_of_nonneg_left CV1.le (mul_pos δ0 ypos).le; linarith
      have i2 : δ ^ 2 ≤ E0 * (1 + b ^ 2 * x ^ 2) := by
        -- Cauchy: `(1+c²)² δ² = (1+c²y)² ≤ (1+c²)(1+c²y²)`
        have j1 : ((1 + c ^ 2) * δ) ^ 2 ≤ (1 + c ^ 2) * E0 := by rw [JfD, hE]; have := mul_nonneg c2.le (sq_nonneg (y - 1)); linarith
        have j2 : (1 + c ^ 2) * δ ^ 2 ≤ E0 := by refine le_of_mul_le_mul_left (?_ : (1 + c ^ 2) * _ ≤ (1 + c ^ 2) * _) J0; linarith
        have j3 : 0 ≤ E0 * (b ^ 2 * x ^ 2) := by positivity
        have j4 := mul_nonneg c2.le (sq_nonneg δ)
        linarith
      have i3 : δ * y < b ^ 2 * E0 := by
        refine lt_of_mul_lt_mul_left (?_ : c ^ 2 * _ < c ^ 2 * _) c2.le
        have j1 := mul_le_mul_of_nonneg_right BC (by linarith : 0 ≤ E0)
        have j2 : (1 + c ^ 2) * (δ * y) = y + c ^ 2 * y ^ 2 := by linear_combination y * JfD
        have j3 : δ * y ≤ y + c ^ 2 * y ^ 2 := by rw [← j2]; have := mul_pos c2 (mul_pos δ0 ypos); linarith
        have j4 := mul_le_mul_of_nonneg_left j3 c2.le
        have j5 := mul_le_mul_of_nonneg_left E1 hc.le
        have j6 := mul_nonneg (sq_nonneg (c - 1)) (by linarith : 0 ≤ E0)
        have j7 := mul_nonneg (by linarith : 0 ≤ 5 / 4 - c ^ 2) (by linarith : 0 ≤ E0)
        have j8 := mul_le_mul_of_nonneg_left E3 c2.le
        linarith
      have i4 : (1 + (c * y) ^ 2 + (b * x) ^ 2) = E0 + b ^ 2 * x ^ 2 := by rw [hE]; ring
      have i5 : 0 ≤ b ^ 2 * (b ^ 2 * x ^ 2) := by positivity
      have i6 : δ ^ 2 ≤ E0 := by
        have j1 : ((1 + c ^ 2) * δ) ^ 2 ≤ (1 + c ^ 2) * E0 := by rw [JfD, hE]; have := mul_nonneg c2.le (sq_nonneg (y - 1)); linarith
        have j2 : (1 + c ^ 2) * δ ^ 2 ≤ E0 := by refine le_of_mul_le_mul_left (?_ : (1 + c ^ 2) * _ ≤ (1 + c ^ 2) * _) J0; linarith
        have := mul_nonneg c2.le (sq_nonneg δ); linarith
      have i7 : 0 ≤ b ^ 2 * x ^ 2 := by positivity
      rw [i4]
      have e : (E0 + b ^ 2 * x ^ 2) * (1 * 1 + c * 0 * (c * V) + b * b) - (1 + c * y * (c * 0) + b * x * b) * (1 + c * y * (c * V) + b * x * b) = (E0 + b ^ 2 * x ^ 2) * (1 + b ^ 2) - δ * (δ + c ^ 2 * y * V) := by rw [hδ]; ring
      rw [e]; linarith
    · exact absurd pq (by decide)
    · exact (lt_irrefl _ pq).elim

end SecondInterior
