import SecondInterior.Outer

/-! # Type 3: the test `A`, `C`, `E` for `x < 0` and `c < 1` (064zi, section 4) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PointsBack

namespace SecondInterior

/-- An affine function that is nonnegative at both ends. -/
theorem lin {p r lo hi q : ℝ} (h1 : 0 ≤ p * lo + r) (h2 : 0 ≤ p * hi + r) (q1 : lo ≤ q) (q2 : q ≤ hi) : 0 ≤ p * q + r := by
  rcases le_total 0 p with h | h
  · have := mul_le_mul_of_nonneg_left q1 h; linarith
  · have := mul_le_mul_of_nonneg_left q2 (neg_nonneg.2 h); linarith

set_option maxHeartbeats 2000000 in
/-- **Section 4, `1 + b²x = -η < 0`**: `x = -X`, `y = -Y`, `c < 1`, `0 < V`, `c² V ≤ 1`, `c²(1+b²) V ≤ b²`. -/
theorem Thr.ace_mid {b c V X Y η : ℝ} (h : Thr b c V (-X) (-Y)) (η0 : 0 < η) (hX : b ^ 2 * X = 1 + η) (hY : c ^ 2 * Y = 1 + (1 + c ^ 2) * η) (V0 : 0 < V) (C1 : c ^ 2 < 1) (V1 : c ^ 2 * (1 + b ^ 2) * V ≤ b ^ 2) : False := by
  have two := h.bc.1
  obtain ⟨S, u, F, t₀, z, ax, k, y0, y1, y2, y3, y4, M, M9, M1, r, j, hj, hr, hf⟩ := h.swapped
  obtain ⟨hb, hc, -, -⟩ := h
  have b2 := pow_pos hb 2; have c2 := pow_pos hc 2
  have J0 : 0 < 1 + c ^ 2 := by positivity
  have H0 : 0 < 1 + b ^ 2 := by positivity
  have BC : 4 ≤ b ^ 2 * c ^ 2 := by have := mul_le_mul two two (by norm_num) (by positivity); linarith
  have B4 : 4 < b ^ 2 := by have := mul_lt_mul_of_pos_left C1 b2; linarith
  have c1 : c < 1 := by by_contra q; have := pow_le_pow_left₀ zero_le_one (not_lt.1 q) 2; linarith
  have b2' : 2 < b := by have := mul_lt_mul_of_pos_left c1 hb; linarith
  have X0 : 0 < X := (mul_pos_iff_of_pos_left b2).1 (by linarith)
  have Y0 : 0 < Y := (mul_pos_iff_of_pos_left c2).1 (by have := mul_pos J0 η0; linarith)
  have cη := mul_pos c2 η0
  have Z1 : 1 ≤ c ^ 2 * Y := by linarith
  have Y1 : 1 < Y := by have := mul_lt_mul_of_pos_right C1 Y0; linarith
  have XZ : b ^ 2 * X ≤ c ^ 2 * Y := by linarith
  have CV1 : c ^ 2 * V < 1 := by refine lt_of_mul_lt_mul_left (?_ : (1 + b ^ 2) * _ < (1 + b ^ 2) * _) H0.le; linarith
  -- `P = c² Y²`
  obtain ⟨P, hP⟩ : ∃ P, P = c ^ 2 * Y ^ 2 := ⟨_, rfl⟩
  have P1 : Y ≤ P := by rw [hP]; have := mul_le_mul_of_nonneg_right Z1 Y0.le; linarith
  have P2 : (c ^ 2 * Y) ^ 2 ≤ c ^ 2 * P := by rw [hP]; exact le_of_eq (by ring)
  have P3 : c ^ 2 * Y ≤ c ^ 2 * P := mul_le_mul_of_nonneg_left P1 c2.le
  have cP : c ^ 2 * P ≤ P := by have := mul_le_mul_of_nonneg_right C1.le (Y0.le.trans P1); linarith
  have P0 : 0 < P := by linarith
  have XY := mul_pos X0 Y0
  have jx : (1 + c ^ 2) * (b ^ 2 * X) = c ^ 2 * (1 + Y) := by rw [hX]; linarith
  -- `b² X² ≤ c² P / 4`
  have BX2 : b ^ 2 * X ^ 2 * 4 ≤ c ^ 2 * P := by
    have g1 := mul_le_mul XZ XZ (by positivity) (by positivity)
    have g2 := mul_le_mul_of_nonneg_right B4.le (by positivity : 0 ≤ b ^ 2 * X ^ 2)
    linarith
  have bE := mul_pos hb P0
  have cY := mul_pos hc Y0
  have bX := mul_pos hb X0
  have b2c : 2 * c ≤ b * c ^ 2 := by have := mul_le_mul_of_nonneg_right two hc.le; linarith
  have okv : ∀ v, 0 ≤ v → v ≤ V → Ok c (c * -Y) (b * -X) (9 / 10) 1 1 (c * v) b := fun v v0 vV => by
    have Cv1 : c ^ 2 * v ≤ 1 := (mul_le_mul_of_nonneg_left vV c2.le).trans CV1.le
    have cv0 : 0 ≤ c * v := mul_nonneg hc.le v0
    have cvb : c * v ≤ b / 2 := by refine le_of_mul_le_mul_left (?_ : c * _ ≤ c * _) hc; linarith
    have Hv : c ^ 2 * (1 + b ^ 2) * v ≤ b ^ 2 := (mul_le_mul_of_nonneg_left vV (by positivity)).trans V1
    obtain ⟨T, hT⟩ : ∃ T, T = (1 + (c * -Y) ^ 2) * b - b * -X * 1 - b * -X * (c * -Y) * (c * v) := ⟨_, rfl⟩
    -- `c² v X Y ≤ P / 5`
    have vXY : 5 * (X * Y * (c ^ 2 * v)) ≤ P := by
      have g1 : 5 * (X * (c ^ 2 * v)) ≤ b ^ 2 * X := by
        have i1 := mul_le_mul_of_nonneg_right Hv X0.le
        have i2 := mul_le_mul_of_nonneg_right (by linarith : 5 ≤ 1 + b ^ 2) (by positivity : 0 ≤ X * (c ^ 2 * v)); linarith
      have g2 := mul_le_mul_of_nonneg_right (g1.trans XZ) Y0.le; rw [hP]; linarith
    have T1 : b * (1 + 4 / 5 * P) ≤ T := by have := mul_le_mul_of_nonneg_left vXY hb.le; rw [hT]; rw [hP] at this ⊢; linarith
    have T0 : 0 < T := by linarith
    have t : (1 + (c * -Y) ^ 2) * b - b * -X * 1 - b * -X * (c * -Y) * (c * v) = T := hT.symm
    -- `b² X² c v ≤ b P / 8`
    have vB : 8 * (c * v * (b ^ 2 * X ^ 2)) ≤ b * P := by
      have g1 := mul_le_mul cvb BX2 (by positivity) (by positivity); have g2 := mul_le_mul_of_nonneg_left cP hb.le; linarith
    have vB0 : 0 ≤ c * v * (b ^ 2 * X ^ 2) := by positivity
    have ηY : (1 + c ^ 2) * η ≤ c ^ 2 * Y := by linarith
    have hη : 1 + b * -X * b = -η := by linarith
    have cYη : 0 < c * Y * η := by positivity
    have k1 : c * Y * η ≤ 9 / 10 * T := by
      have g1 : η ≤ c ^ 2 * Y := by linarith
      have g2 := mul_le_mul_of_nonneg_left g1 cY.le
      have g3 : c * (c ^ 2 * Y ^ 2) ≤ b * P / 2 := by rw [← hP]; have := mul_lt_mul_of_pos_right c1 P0; have := mul_lt_mul_of_pos_right b2' P0; linarith
      linarith
    have cvY : c ^ 2 * v * (c * Y) ≤ 1 * (c * Y) := mul_le_mul_of_nonneg_right Cv1 cY.le
    have cvY0 : 0 ≤ c ^ 2 * v * (c * Y) := by positivity
    have l2 : c * v + c * v * (b ^ 2 * X ^ 2) + c * Y - c * Y * (b ^ 2 * X) ≤ T := by have := mul_pos cY η0; rw [hX]; linarith
    have l1 : c * (c ^ 2 * Y ^ 2 + b ^ 2 * X ^ 2) + c * ((1 + Y) * (b ^ 2 * X)) ≤ 9 / 10 * (1 + c ^ 2) * T := by
      refine le_trans ?_ (by have := mul_le_mul_of_nonneg_left T1 J0.le; linarith : 9 / 10 * (1 + c ^ 2) * (b * (1 + 4 / 5 * P)) ≤ 9 / 10 * (1 + c ^ 2) * T)
      -- `(1+Y) b² X ≤ c² (2 + 2Y²) / (1 + c²)`
      have g1 : (1 + c ^ 2) * ((1 + Y) * (b ^ 2 * X)) ≤ 2 * c ^ 2 + 2 * P := by rw [hP]; have := mul_nonneg c2.le (sq_nonneg (Y - 1)); rw [show (1 + c ^ 2) * ((1 + Y) * (b ^ 2 * X)) = (1 + Y) * (c ^ 2 * (1 + Y)) by linear_combination (1 + Y) * jx]; linarith
      refine le_of_mul_le_mul_left (?_ : (c * (1 + c ^ 2)) * _ ≤ (c * (1 + c ^ 2)) * _) (by positivity)
      have g2 := mul_le_mul_of_nonneg_left g1 c2.le
      have g3 := mul_le_mul_of_nonneg_right two (by positivity : 0 ≤ (1 + c ^ 2) ^ 2 * (1 + 4 / 5 * P))
      have g4 := mul_le_mul_of_nonneg_left BX2 (by positivity : 0 ≤ c ^ 2 * (1 + c ^ 2))
      have g5 : c ^ 2 * (1 + c ^ 2) * (c ^ 2 * P) ≤ c ^ 2 * (1 + c ^ 2) * P := mul_le_mul_of_nonneg_left cP (by positivity)
      have g6 : 0 ≤ (1 - c ^ 2) * P := mul_nonneg (by linarith) P0.le
      have g7 : 0 ≤ (1 - c ^ 2) * (c ^ 2 * P) := mul_nonneg (by linarith) (by positivity)
      have g8 : 0 ≤ (1 - c ^ 2) * c ^ 2 := mul_nonneg (by linarith) c2.le
      have g9 : 0 < c ^ 2 * (c ^ 2 * P) := by positivity
      have g10 : 0 < c ^ 2 * P := by positivity
      have g11 : 0 < c ^ 2 * c ^ 2 := by positivity
      rw [← hP]; linarith
    have b1 := mul_pos hb J0
    have cbJ : c ≤ 9 / 10 * ((1 + c ^ 2) * b) := by have := mul_pos c2 hb; linarith
    have q2 : 0 < c * (b ^ 2 * X ^ 2) := by positivity
    have q3 : 0 < c * (c ^ 2 * Y ^ 2) := by positivity
    have q4 : 0 < c * (b ^ 2 * X) := by positivity
    refine ⟨hb, by linarith, by linarith, by linarith, by linarith, by rw [t]; exact T0, ?_, ?_, ?_, ?_⟩ <;> rw [t]
    · have e : (1 + (b * -X) ^ 2) * (c * v) - c * -Y * 1 - c * -Y * (b * -X) * b = c * v + c * v * (b ^ 2 * X ^ 2) + c * Y * (1 + b * -X * b) := by ring
      rw [e, hη]; linarith
    · have e : (1 + (b * -X) ^ 2) * (c * v) - c * -Y * 1 - c * -Y * (b * -X) * b = c * v + c * v * (b ^ 2 * X ^ 2) + c * Y * (1 + b * -X * b) := by ring
      rw [e, hη]; linarith
    · linarith
    · linarith
  -- numbers for the cross projections; `G = b c X`
  obtain ⟨G, hG⟩ : ∃ G, G = b * c * X := ⟨_, rfl⟩
  have G0 : 0 < G := by rw [hG]; positivity
  have G1 : 2 * ((1 + c ^ 2) * G) ≤ c ^ 2 * (c ^ 2 * (1 + Y)) := by
    rw [← jx]
    have g1 : 2 * G ≤ c ^ 2 * (b ^ 2 * X) := by rw [hG]; have := mul_le_mul_of_nonneg_right two (by positivity : 0 ≤ b * c * X); linarith
    have := mul_le_mul_of_nonneg_left g1 J0.le; linarith
  have G2 : 2 * G ≤ c ^ 2 * (c ^ 2 * Y) := by
    have g1 : 2 * G ≤ c ^ 2 * (b ^ 2 * X) := by rw [hG]; have := mul_le_mul_of_nonneg_right two (by positivity : 0 ≤ b * c * X); linarith
    exact g1.trans (mul_le_mul_of_nonneg_left XZ c2.le)
  have G3 : 2 * (G * Y) ≤ c ^ 2 * P := by rw [hP]; have := mul_le_mul_of_nonneg_right G2 Y0.le; linarith
  have GY := mul_pos G0 Y0
  have G4 : 2 * G ≤ c ^ 2 * P := by have := mul_le_mul_of_nonneg_right Y1.le G0.le; linarith
  have GC := mul_pos G0 c2
  have GYC := mul_pos GY c2
  have pc := mul_pos P0 c2
  have B0 : 0 < b ^ 2 * X ^ 2 := by positivity
  -- the decisive square
  have sq : 0 ≤ c ^ 2 * (17 / 20 * Y ^ 2 - 49 / 20 * Y + 2 / 5) + 28 / 20 := by
    have g1 := mul_nonneg c2.le (sq_nonneg (Y - 49 / 34)); linarith
  have J1 : (1 + c ^ 2) * G ≤ c ^ 2 * (1 + Y) / 2 := by have := mul_le_mul_of_nonneg_right C1.le (by positivity : 0 ≤ c ^ 2 * (1 + Y)); linarith
  have J2 : (1 + c ^ 2) * (G * Y) ≤ c ^ 2 * (c ^ 2 * (Y + Y ^ 2)) / 2 := by have := mul_le_mul_of_nonneg_right G1 Y0.le; linarith
  have J3 : G * (Y + 1) ≤ c ^ 2 * (c ^ 2 * (1 + Y) ^ 2) / 2 := by
    have := mul_le_mul_of_nonneg_right G1 (by linarith : 0 ≤ Y + 1); have := mul_pos c2 (mul_pos G0 (by linarith : 0 < Y + 1)); linarith
  have cc : c ^ 2 * c ^ 2 ≤ c ^ 2 := by have := mul_le_mul_of_nonneg_right C1.le c2.le; linarith
  have ccY : c ^ 2 * c ^ 2 * Y ≤ c ^ 2 * Y := mul_le_mul_of_nonneg_right cc Y0.le
  have ccY2 : c ^ 2 * c ^ 2 * Y ^ 2 ≤ c ^ 2 * Y ^ 2 := mul_le_mul_of_nonneg_right cc (sq_nonneg Y)
  have cX : 0 < c * (1 + Y) := by positivity
  have W1 : ∀ q, -M ≤ q → (1 + c ^ 2) * q ≤ 1 → -M * (1 + (c * -Y) ^ 2 - b * -X * (c * -Y - c) * q) ≤ (1 + (b * -X) ^ 2 + c * (c * -Y)) * q - c * -Y * (b * -X) ∧ (1 + (b * -X) ^ 2 + c * (c * -Y)) * q - c * -Y * (b * -X) ≤ 1 * (1 + (c * -Y) ^ 2 - b * -X * (c * -Y - c) * q) ∧ 0 < 1 + (c * -Y) ^ 2 - b * -X * (c * -Y - c) * q := fun q q1 q2 => by
    have d : 0 ≤ -(G * (Y + 1)) * ((1 + c ^ 2) * q) + (1 + c ^ 2) * (1 / 2 + P) := by
      refine lin (lo := -(1 + c ^ 2)) (hi := 1) ?_ ?_ (by have := mul_le_mul_of_nonneg_left (by linarith : -1 ≤ q) J0.le; linarith) q2
      · have : 0 < G * (Y + 1) * (1 + c ^ 2) := by positivity
        have := mul_pos J0 P0; linarith
      · have := mul_pos c2 P0; linarith
    have d' : 0 < 1 + P - G * (Y + 1) * q := by
      refine (mul_pos_iff_of_pos_left J0).1 ?_; linarith
    have a1 := mul_le_mul_of_nonneg_right M9 d'.le
    have lo : 0 ≤ (1 + b ^ 2 * X ^ 2 - c ^ 2 * Y - 9 / 10 * (G * (Y + 1))) * ((1 + c ^ 2) * q) + (1 + c ^ 2) * (9 / 10 * (1 + P) - G * Y) := by
      refine lin (lo := -(1 + c ^ 2)) (hi := 1) ?_ ?_ (by have := mul_le_mul_of_nonneg_left (by linarith : -1 ≤ q) J0.le; linarith) q2
      · have g : 0 ≤ -(1 + b ^ 2 * X ^ 2 - c ^ 2 * Y - 9 / 10 * (G * (Y + 1))) + (9 / 10 * (1 + P) - G * Y) := by linarith
        have := mul_nonneg J0.le g; linarith
      · rw [hP] at *; linarith
    have hi : 0 ≤ -(1 + b ^ 2 * X ^ 2 - c ^ 2 * Y + G * (Y + 1)) * ((1 + c ^ 2) * q) + (1 + c ^ 2) * (1 + P + G * Y) := by
      refine lin (lo := -(1 + c ^ 2)) (hi := 1) ?_ ?_ (by have := mul_le_mul_of_nonneg_left (by linarith : -1 ≤ q) J0.le; linarith) q2
      · have g : 0 ≤ (1 + b ^ 2 * X ^ 2 - c ^ 2 * Y + G * (Y + 1)) + (1 + P + G * Y) := by linarith
        have := mul_nonneg J0.le g; linarith
      · linarith
    have e1 : 1 + (c * -Y) ^ 2 - b * -X * (c * -Y - c) * q = 1 + P - G * (Y + 1) * q := by rw [hP, hG]; ring
    have e2 : (1 + (b * -X) ^ 2 + c * (c * -Y)) * q - c * -Y * (b * -X) = (1 + b ^ 2 * X ^ 2 - c ^ 2 * Y) * q - G * Y := by rw [hG]; ring
    rw [e1, e2]
    refine ⟨?_, ?_, d'⟩
    · have g : 0 ≤ (1 + c ^ 2) * ((1 + b ^ 2 * X ^ 2 - c ^ 2 * Y) * q - G * Y + 9 / 10 * (1 + P - G * (Y + 1) * q)) := by linarith
      have := (mul_nonneg_iff_of_pos_left J0).1 g; linarith
    · have g : 0 ≤ (1 + c ^ 2) * (1 + P - G * (Y + 1) * q - ((1 + b ^ 2 * X ^ 2 - c ^ 2 * Y) * q - G * Y)) := by linarith
      have := (mul_nonneg_iff_of_pos_left J0).1 g; linarith
  have P1' : ∀ q, -M ≤ q → q ≤ 1 → -M * (1 + c ^ 2) * (1 + (c * -Y) ^ 2 - c * -Y * (b * -X) * q) ≤ (1 + (b * -X) ^ 2 + c * (c * -Y)) * q - b * -X * (c * -Y - c) ∧ (1 + (b * -X) ^ 2 + c * (c * -Y)) * q - b * -X * (c * -Y - c) ≤ 1 * (1 + (c * -Y) ^ 2 - c * -Y * (b * -X) * q) ∧ 0 < 1 + (c * -Y) ^ 2 - c * -Y * (b * -X) * q := fun q q1 q2 => by
    have d' : 0 < 1 + P - G * Y * q := by have := mul_le_mul_of_nonneg_left q2 GY.le; linarith
    have a1 := mul_le_mul_of_nonneg_right M9 (mul_pos J0 d').le
    have lo : 0 ≤ (1 + b ^ 2 * X ^ 2 - c ^ 2 * Y - 9 / 10 * ((1 + c ^ 2) * (G * Y))) * q + (9 / 10 * ((1 + c ^ 2) * (1 + P)) - G * (Y + 1)) := by
      refine lin (lo := -1) (hi := 1) ?_ ?_ (by linarith) q2
      · have : 0 < c ^ 2 * (G * Y) := by positivity
        linarith
      · rw [hP] at *; linarith
    have hi : 0 ≤ -(1 + b ^ 2 * X ^ 2 - c ^ 2 * Y + G * Y) * q + (1 + P + G * (Y + 1)) := by
      refine lin (lo := -1) (hi := 1) ?_ ?_ (by linarith) q2 <;> linarith
    have e1 : 1 + (c * -Y) ^ 2 - c * -Y * (b * -X) * q = 1 + P - G * Y * q := by rw [hP, hG]; ring
    have e2 : (1 + (b * -X) ^ 2 + c * (c * -Y)) * q - b * -X * (c * -Y - c) = (1 + b ^ 2 * X ^ 2 - c ^ 2 * Y) * q - G * (Y + 1) := by rw [hG]; ring
    rw [e1, e2]
    exact ⟨by linarith, by linarith, d'⟩
  have cY' : 0 < c * Y + c := by positivity
  have s0 : 10 * (b * X) ≤ 9 * (c * Y) := by
    refine le_of_mul_le_mul_left (?_ : b * _ ≤ b * _) hb
    have := mul_le_mul_of_nonneg_right two Y0.le; linarith [mul_lt_mul_of_pos_right C1 Y0]
  have i0 : ∀ u v : ℝ, 0 < v → 0 ≤ u → 10 * u ≤ 9 * v → -M ≤ -(u / v) ∧ -(u / v) ≤ 0 := fun u v hv hu h => by
    refine ⟨?_, by have : 0 ≤ u / v := by positivity
                   linarith⟩
    rw [neg_le_neg_iff, div_le_iff₀ hv]; have := mul_le_mul_of_nonneg_right M9 hv.le; linarith
  obtain ⟨s1, s1'⟩ := i0 (b * X) (c * Y) cY bX.le s0
  obtain ⟨s2, s2'⟩ := i0 (b * X) (c * Y + c) cY' bX.le (by linarith)
  have JM : ∀ q, -M ≤ q → (1 + c ^ 2) * q ≤ 1 → q ≤ 1 := fun q _ h => by
    rcases le_total 0 q with s | s
    · have := mul_nonneg c2.le s; linarith
    · linarith
  refine interval k (m := 0) (n := 2) (o := 4) (by decide) (by decide) (by decide) hj (v := c * -Y) (g := b * -X) (M := M) (Q := 1) y0 y2 y4 (by linarith) zero_le_one (by linarith) (-(b * X / (c * Y))) (-(b * X / (c * Y + c))) (by field_simp) s1 (by linarith)
    (by have := cY'.ne'; field_simp; ring) s2 (by have := mul_nonneg J0.le (neg_nonneg.2 s2'); linarith) (fun q q1 q2 => (P1' q q1 q2).2.2) (fun q q1 q2 => (W1 q q1 q2).2.2) (fun q q1 q2 => ⟨(W1 q q1 q2).1, (W1 q q1 q2).2.1⟩) (fun q q1 q2 => ⟨(P1' q q1 q2).1, (P1' q q1 q2).2.1⟩) r hr hf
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
      have e : (1 + (c * -Y) ^ 2 + (b * -X) ^ 2) * (1 * 1 + c * 0 * (c * V) + b * b) - (1 + c * -Y * (c * 0) + b * -X * b) * (1 + c * -Y * (c * V) + b * -X * b) = (1 + P + b ^ 2 * X ^ 2) * (1 + b ^ 2) - (b ^ 2 * X - 1) * ((b ^ 2 * X - 1) + c ^ 2 * V * Y) := by rw [hP]; ring
      have g1 : η ≤ c ^ 2 * Y := by linarith
      have g2 := mul_le_mul g1 g1 η0.le (by positivity)
      have g3 : η * (c ^ 2 * V * Y) ≤ P := by
        have i1 := mul_le_mul_of_nonneg_right CV1.le (mul_pos η0 Y0).le; have i2 := mul_le_mul_of_nonneg_right g1 Y0.le; rw [hP]; linarith
      have g4 := mul_le_mul_of_nonneg_right (by linarith : 5 ≤ 1 + b ^ 2) (by positivity : 0 ≤ 1 + P + b ^ 2 * X ^ 2)
      rw [e, show b ^ 2 * X - 1 = η by linarith]; linarith
    · exact absurd pq (by decide)
    · exact (lt_irrefl _ pq).elim

set_option maxHeartbeats 2000000 in
/-- **Section 4, second range**: `x = -X`, `1 - b²X = δ > 0` small, `V = -v < 0`, `c < 1`. -/
theorem Thr.ace_near {b c v X Y δ : ℝ} (h : Thr b c (-v) (-X) (-Y)) (δ0 : 0 < δ) (hX : b ^ 2 * X = 1 - δ) (hY : c ^ 2 * Y = 1 - (1 + c ^ 2) * δ) (v0 : 0 < v) (C1 : c ^ 2 < 1) (V1 : c ^ 2 * v ≤ 1) (sm : 16 * ((1 + c ^ 2) * δ) ≤ 1) : False := by
  have two := h.bc.1
  obtain ⟨S, u, F, t₀, z, ax, k, y0, y1, y2, y3, y4, M, M9, M1, r, j, hj, hr, hf⟩ := h.swapped
  obtain ⟨hb, hc, -, -⟩ := h
  have b2 := pow_pos hb 2; have c2 := pow_pos hc 2
  have J0 : 0 < 1 + c ^ 2 := by positivity
  have BC : 4 ≤ b ^ 2 * c ^ 2 := by have := mul_le_mul two two (by norm_num) (by positivity); linarith
  have B4 : 4 < b ^ 2 := by have := mul_lt_mul_of_pos_left C1 b2; linarith
  have c1 : c < 1 := by by_contra q; have := pow_le_pow_left₀ zero_le_one (not_lt.1 q) 2; linarith
  have b2' : 2 < b := by have := mul_lt_mul_of_pos_left c1 hb; linarith
  have cδ := mul_pos c2 δ0
  have X0 : 0 < X := (mul_pos_iff_of_pos_left b2).1 (by linarith)
  have Y0 : 0 < Y := (mul_pos_iff_of_pos_left c2).1 (by linarith)
  have cY := mul_pos hc Y0
  have bX := mul_pos hb X0
  have Y9 : 15 / 16 ≤ c ^ 2 * Y := by linarith
  have P1 : 7 / 8 ≤ c ^ 2 * Y ^ 2 := by
    have i1 := mul_lt_mul_of_pos_right C1 Y0
    have i2 := mul_le_mul Y9 (by linarith : 15 / 16 ≤ Y) (by norm_num) (by positivity); linarith
  have P2 : c ^ 2 * Y ^ 2 ≤ Y := by have := mul_le_mul_of_nonneg_right (by linarith : c ^ 2 * Y ≤ 1) Y0.le; linarith
  have b2c : 2 * c ≤ b * c ^ 2 := by have := mul_le_mul_of_nonneg_right two hc.le; linarith
  have BX2 : 4 * (b ^ 2 * X ^ 2) ≤ 1 := by
    have g1 := mul_le_mul (by linarith : b ^ 2 * X ≤ 1) (by linarith : b ^ 2 * X ≤ 1) (by positivity) zero_le_one
    have g2 := mul_le_mul_of_nonneg_right B4.le (by positivity : 0 ≤ b ^ 2 * X ^ 2); linarith
  have B0 : 0 < b ^ 2 * X ^ 2 := by positivity
  have cYb : c * Y ≤ b / 2 := by refine le_of_mul_le_mul_left (?_ : c * _ ≤ c * _) hc; linarith
  have okv : ∀ w, 0 ≤ w → w ≤ v → Ok c (-(c * Y)) (b * -X) (9 / 10) 1 1 (c * -w) b := fun w w0 wv => by
    have Cw : c ^ 2 * w ≤ 1 := (mul_le_mul_of_nonneg_left wv c2.le).trans V1
    have cw0 : 0 ≤ c * w := mul_nonneg hc.le w0
    have cwb : c * w ≤ b / 2 := by refine le_of_mul_le_mul_left (?_ : c * _ ≤ c * _) hc; linarith
    obtain ⟨T, hT⟩ : ∃ T, T = (1 + (-(c * Y)) ^ 2) * b - b * -X * 1 - b * -X * -(c * Y) * (c * -w) := ⟨_, rfl⟩
    have T1 : 15 / 8 * b ≤ T := by
      have g1 : 0 ≤ b * X * (c * Y) * (c * w) := by positivity
      have g2 := mul_le_mul_of_nonneg_left P1 hb.le; rw [hT]; linarith
    have T0 : 0 < T := by linarith
    have t : (1 + (-(c * Y)) ^ 2) * b - b * -X * 1 - b * -X * -(c * Y) * (c * -w) = T := hT.symm
    have b1 := mul_pos c2 hb
    have JT := mul_pos c2 T0
    have e : (1 + (b * -X) ^ 2) * (c * -w) - -(c * Y) * 1 - -(c * Y) * (b * -X) * b = -(c * w) - c * w * (b ^ 2 * X ^ 2) + c * Y * (1 - b ^ 2 * X) := by ring
    have cYδ : c * Y * δ ≤ b / 2 * (1 / 16) := mul_le_mul cYb (by linarith) δ0.le (by linarith)
    have cYδ0 := mul_pos cY δ0
    have wB := mul_le_mul_of_nonneg_left BX2 cw0
    have wB0 := mul_nonneg cw0 B0.le
    have e' : (1 + (b * -X) ^ 2 + c * -(c * Y)) * (c * -w) - (-(c * Y) + c * ((-(c * Y)) ^ 2 + (b * -X) ^ 2)) * 1 - (-(c * Y) - c) * (b * -X) * b =
        -(c * w * (1 - c ^ 2 * Y)) - c * w * (b ^ 2 * X ^ 2) - c * (b ^ 2 * X ^ 2) - c * (b ^ 2 * X) - c * Y * (c ^ 2 * Y + b ^ 2 * X - 1) := by ring
    have wJ : c * w * ((1 + c ^ 2) * δ) ≤ b / 2 * (1 / 16) := mul_le_mul cwb (by linarith) (by positivity) (by linarith)
    have wJ0 : 0 ≤ c * w * ((1 + c ^ 2) * δ) := by positivity
    have n1 : c * Y * (c ^ 2 * Y + b ^ 2 * X - 1) ≤ c * Y * 1 := mul_le_mul_of_nonneg_left (by linarith) cY.le
    have n2 : 0 ≤ c * Y * (c ^ 2 * Y + b ^ 2 * X - 1) := mul_nonneg cY.le (by linarith)
    have n3 := mul_le_mul_of_nonneg_left BX2 hc.le
    have n4 := mul_le_mul_of_nonneg_left (by linarith : b ^ 2 * X ≤ 1) hc.le
    have n5 := mul_pos hc B0
    have n6 := mul_pos hc (mul_pos b2 X0)
    have cb2 : c ≤ b / 2 := by linarith
    refine ⟨hb, by linarith, by linarith, by linarith, by linarith, by rw [t]; exact T0, ?_, ?_, ?_, ?_⟩ <;> rw [t]
    · rw [e, show 1 - b ^ 2 * X = δ by linarith]; linarith
    · rw [e, show 1 - b ^ 2 * X = δ by linarith]; linarith
    · rw [e', show 1 - c ^ 2 * Y = (1 + c ^ 2) * δ by linarith]; linarith
    · rw [e', show 1 - c ^ 2 * Y = (1 + c ^ 2) * δ by linarith]; linarith
  have s0 : 10 * (b * X) ≤ 9 * (c * Y) := by
    refine le_of_mul_le_mul_left (?_ : b * _ ≤ b * _) hb
    have := mul_le_mul_of_nonneg_right two Y0.le; have := mul_lt_mul_of_pos_right C1 Y0; linarith
  have McY := mul_le_mul_of_nonneg_right M9 cY.le
  refine near_test k (m := 0) (n := 2) (o := 4) (by decide) (by decide) (by decide) hj (a := c * Y) y0 y2 (y4.trans (PairTypes.v3 rfl (by ring) rfl)) hc cY (by linarith) (by linarith) zero_le_one (by linarith) (by linarith) (by linarith) (by have := mul_pos J0 bX; linarith) r hr hf
    (fun _ => 1) (fun _ => 1) (fun p => if p = 3 then c * -v else c * -0) (fun _ => b) (fun _ => one_ne_zero) (fun p p0 p1 p4 => ?_) (fun p p0 p1 p4 => ?_) (fun p q p0 p1 p4 q0 q1 q4 pq => ?_)
  all_goals have three : ∀ p : Fin 5, p ≠ 0 → p ≠ 2 → p ≠ 4 → p = 1 ∨ p = 3 := by decide
  · rcases three p p0 p1 p4 with rfl | rfl
    · simp only [show ¬(1 : Fin 5) = 3 by decide, if_false]; rw [y1, one_smul, neg_zero, mul_zero]
    · simp only [if_true]; rw [y3, one_smul]
  · rcases three p p0 p1 p4 with rfl | rfl
    · simp only [show ¬(1 : Fin 5) = 3 by decide, if_false]; exact ok1 M9 (okv 0 le_rfl v0.le)
    · simp only [if_true]; exact ok1 M9 (okv v v0.le le_rfl)
  · rcases three p p0 p1 p4 with rfl | rfl <;> rcases three q q0 q1 q4 with rfl | rfl
    · exact (lt_irrefl _ pq).elim
    · simp only [show ¬(1 : Fin 5) = 3 by decide, if_true, if_false]
      have e : (1 + (-(c * Y)) ^ 2 + (b * -X) ^ 2) * (1 * 1 + c * -0 * (c * -v) + b * b) - (1 + -(c * Y) * (c * -0) + b * -X * b) * (1 + -(c * Y) * (c * -v) + b * -X * b) = (1 + c ^ 2 * Y ^ 2 + b ^ 2 * X ^ 2) * (1 + b ^ 2) - (1 - b ^ 2 * X) * ((1 - b ^ 2 * X) + c ^ 2 * Y * v) := by ring
      have vB : 4 * v ≤ b ^ 2 := by refine le_of_mul_le_mul_left (?_ : c ^ 2 * _ ≤ c ^ 2 * _) c2; linarith
      have g1 := mul_le_mul_of_nonneg_right (by linarith : c ^ 2 * Y ≤ 1) v0.le
      have g2 := mul_le_mul (by linarith : δ ≤ 1) (by linarith : δ + c ^ 2 * Y * v ≤ 1 + v) (by positivity) zero_le_one
      have g3 : 0 < (c ^ 2 * Y ^ 2 + b ^ 2 * X ^ 2) * (1 + b ^ 2) := by positivity
      rw [e, show 1 - b ^ 2 * X = δ by linarith]; linarith
    · exact absurd pq (by decide)
    · exact (lt_irrefl _ pq).elim

end SecondInterior
