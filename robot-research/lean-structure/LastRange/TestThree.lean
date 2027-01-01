import LastRange.TestTwo

/-! # Drop `B, A, E`, prescribe the axis of `A` (064zk, section 7) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PointsBack SecondInterior ThirdWitness

namespace LastRange

variable {b c V X y t : ℝ} {V' : Type} {v : V' → E} {F : Finset (Finset V')} {t₀ : Finset V'} {z : Fin 5 → V'} {ax : Fin 3 → V'}

set_option maxHeartbeats 1000000 in
theorem Pos.bae (p : Pos b c V X y t v F t₀ z ax) {H T e : ℝ} (hH : H = 1 + b ^ 2) (hT : T = 1 + b ^ 2 * X ^ 2 + c ^ 2 * y ^ 2) (he : e = 1 - b ^ 2 * X + c ^ 2 * V * y) (δ0 : 0 < 1 - b ^ 2 * X)
    (l1 : b ^ 2 < c ^ 2 * V * H) (i1 : y < H * X) (i2 : b ^ 2 * (T + e * X) < c ^ 2 * H * (V * T - e * y)) (i3 : b ^ 2 * (e * (1 + X)) < c ^ 2 * H * (V * T - e * y)) : False := by
  obtain ⟨k, b0, c0, t0, tt, v0, v1, v2, v3, v4, fA, fB, V0, V1, X0, y0, y1, r1⟩ := p
  have bb : 0 < b ^ 2 := by positivity
  have cc : 0 < c ^ 2 := by positivity
  have H0 : 0 < H := by rw [hH]; positivity
  have T0 : 0 < T := by rw [hT]; positivity
  have e0 : 0 < e := by rw [he]; positivity
  have bX : 0 < b * X := mul_pos b0 X0
  have cy : 0 < c * y := mul_pos c0 y0
  have Y0 : 0 < 1 - y := by linarith
  have L0 : 0 < 1 - V := by linarith
  have J0 : 0 < 1 + c ^ 2 := by positivity
  obtain ⟨q, hq⟩ : ∃ q, q = 1 + c ^ 2 * y := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have qJ : q < 1 + c ^ 2 := by rw [hq]; have := mul_lt_mul_of_pos_left y1 cc; linarith
  obtain ⟨D₁, hD₁⟩ : ∃ D, D = T - q * y := ⟨_, rfl⟩
  obtain ⟨D₂, hD₂⟩ : ∃ D, D = V * T - e * y := ⟨_, rfl⟩
  rw [← hD₂] at i2 i3
  have D1z : 1 - y < D₁ := by rw [hD₁, hT, hq]; have : 0 < b ^ 2 * X ^ 2 := by positivity
                              linarith
  have D10 : 0 < D₁ := by linarith
  have D20 : 0 < D₂ := pos_of_mul_pos_right (lt_trans (by positivity) i2) (by positivity)
  -- the two comparisons for `C'`
  have qX : b ^ 2 * (q * X) < c ^ 2 * (1 - V) * (1 - y) := by
    refine lt_of_mul_lt_mul_left (?_ : (1 + c ^ 2) * _ < (1 + c ^ 2) * _) J0.le
    have := mul_lt_mul_of_pos_right qJ (by positivity : 0 < c ^ 2 * (1 - V) * (1 - y))
    have e : (1 + c ^ 2) * (b ^ 2 * (q * X)) = q * (c ^ 2 * (1 - V) * (1 - y)) := by rw [← r1]; ring
    rw [e]; exact this
  have i4 : b ^ 2 * (q * X) < c ^ 2 * H * D₁ := by
    have a : c ^ 2 * (1 - V) * (1 - y) ≤ c ^ 2 * H * D₁ := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) cc.le) D1z.le Y0.le (by positivity)
    linarith
  have i5 : b ^ 2 * (q * (1 + X) - T) < c ^ 2 * H * D₁ := by
    have a : q * (1 + X) - T = q * X + c ^ 2 * y * (1 - y) - b ^ 2 * X ^ 2 := by rw [hq, hT]; ring
    have b1 : 0 < b ^ 2 * (b ^ 2 * X ^ 2) := by positivity
    have b2 : 0 < b ^ 2 * (c ^ 2 * (1 - y) * (1 - y)) := by positivity
    have b3 : 0 < c ^ 2 * V * (1 - y) := by positivity
    have b4 := mul_lt_mul_of_pos_left D1z (mul_pos cc H0)
    have b5 : c ^ 2 * H * (1 - y) = c ^ 2 * (1 - y) + b ^ 2 * (c ^ 2 * (1 - y)) := by rw [hH]; ring
    rw [a]; linarith
  -- the two bounds
  have tH : t * b < H * c := by
    have a : t < b * c := by
      refine lt_of_mul_lt_mul_right (?_ : _ * t < _ * t) t0.le
      rw [tt]; linarith
    have a2 := mul_lt_mul_of_pos_right a b0
    rw [hH]; linarith
  obtain ⟨a, a1, a2, a0, ab⟩ : ∃ a, b * (q * (1 + X) - T) / (c * D₁) ≤ a ∧ b * (e * (1 + X)) / (c * D₂) ≤ a ∧ 0 ≤ a ∧ a * b < H * c := by
    refine ⟨max (b * (q * (1 + X) - T) / (c * D₁)) (b * (e * (1 + X)) / (c * D₂)), le_max_left _ _, le_max_right _ _, le_trans (by positivity) (le_max_right _ _), ?_⟩
    rcases max_choice (b * (q * (1 + X) - T) / (c * D₁)) (b * (e * (1 + X)) / (c * D₂)) with h | h <;> rw [h, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] <;> linarith
  have mx : ∀ x x' : ℝ, x * b < H ^ 2 * c → x' * b < H ^ 2 * c → ∃ m, x ≤ m ∧ x' ≤ m ∧ m * b < H ^ 2 * c := fun x x' h h' =>
    ⟨max x x', le_max_left _ _, le_max_right _ _, by rcases max_choice x x' with e | e <;> rw [e] <;> assumption⟩
  obtain ⟨β, n1, n2, n3, n4, n5, βb⟩ : ∃ β, H * t ≤ β ∧ H * b / (c * V) ≤ β ∧ b * H * (q * X) / (c * D₁) ≤ β ∧ b * H * (T + e * X) / (c * D₂) ≤ β ∧ c * y * H / (b * X) ≤ β ∧ β * b < H ^ 2 * c := by
    obtain ⟨m₁, p1, p2, p3⟩ := mx (H * t) (H * b / (c * V)) (by have := mul_lt_mul_of_pos_left tH H0; linarith) (by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; have := mul_lt_mul_of_pos_left l1 H0; linarith)
    obtain ⟨m₂, p4, p5, p6⟩ := mx (b * H * (q * X) / (c * D₁)) (b * H * (T + e * X) / (c * D₂)) (by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; have := mul_lt_mul_of_pos_left i4 H0; linarith) (by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; have := mul_lt_mul_of_pos_left i2 H0; linarith)
    obtain ⟨m₃, p7, p8, p9⟩ := mx m₁ m₂ p3 p6
    obtain ⟨m₄, p10, p11, p12⟩ := mx m₃ (c * y * H / (b * X)) p9 (by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; have := mul_lt_mul_of_pos_left i1 (by positivity : 0 < c * H * b); linarith)
    exact ⟨m₄, by linarith, by linarith, by linarith, by linarith, p11, p12⟩
  have β0 : 0 < β := lt_of_lt_of_le (mul_pos H0 t0) n1
  obtain ⟨g, hg⟩ : ∃ g : E, g = (H / (b * (1 + X))) • !₂[1, -(b * X), c * y] := ⟨_, rfl⟩
  have C' : pj g (v (z 2)) = ((H / (b * (1 + X))) ^ 2) • !₂[T * 1 - q, T * 0 - q * -(b * X), T * c - q * (c * y)] := by
    rw [hg, UnequalIntervals.pjs, v2, pjE (T := T) (q := q) (by rw [hT]; ring) (by rw [hq]; ring)]
  have D' : pj g (v (z 3)) = ((H / (b * (1 + X))) ^ 2) • !₂[T * 1 - e, T * b - e * -(b * X), T * (c * V) - e * (c * y)] := by
    rw [hg, UnequalIntervals.pjs, v3, pjE (T := T) (q := e) (by rw [hT]; ring) (by rw [he]; ring)]
  have rr : 0 < (H / (b * (1 + X))) ^ 2 := by positivity
  have m1 : ⟪(!₂[1, b, 0] : E), !₂[1, b, 0]⟫_ℝ = H := by rw [ip3, hH]; ring
  have m2 : ⟪(!₂[0, 0, 1] : E), !₂[0, 0, 1]⟫_ℝ = 1 := by rw [ip3]; ring
  have m3 : ⟪(!₂[b, -1, 0] : E), !₂[b, -1, 0]⟫_ℝ = H := by rw [ip3, hH]; ring
  have W : 1 + b * b = H := by rw [hH]; ring
  have cD1 : 0 < c * D₁ := mul_pos c0 D10
  have cD2 : 0 < c * D₂ := mul_pos c0 D20
  have X1 : 0 < b * (1 + X) := by positivity
  have bcH : β * (b / c) < H ^ 2 := by rw [← mul_div_assoc, div_lt_iff₀ c0]; exact βb
  have acH : a * (b / c) < H := by rw [← mul_div_assoc, div_lt_iff₀ c0]; exact ab
  rw [div_le_iff₀ cD1] at a1 n3
  rw [div_le_iff₀ cD2] at a2 n4
  rw [div_le_iff₀ (by positivity)] at n2 n5
  have bdc : b / c * c = b := by field_simp
  refine PathTwoInteriors.tri k (m := 1) (n := 0) (o := 4) (p₁ := 2) (p₂ := 3) (by decide) (by decide) (by decide) (j := 0) (by decide) (by decide) (e₁ := !₂[1, b, 0]) (e₂ := !₂[0, 0, 1]) (e₃ := !₂[b, -1, 0]) (nz (Or.inl one_ne_zero)) (nz (Or.inr (Or.inr one_ne_zero))) (nz (Or.inl b0.ne'))
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring)
    (γ₁ := 1) (γ₂ := 1 / H) (γ₃ := b * (1 + X) / H) (s := b) (t := (1 - b ^ 2 * X) / (b * (1 + X))) (h := c * y * H / (b * (1 + X))) (σ := b) (a := a) (b := β) (c := b / c) (d := 0) (g := g) one_ne_zero (by positivity) (by positivity) (by rw [v1, one_smul]) ?_ ?_ ?_ (by rw [m1, m3]) b0.le (by positivity) (by positivity) ?_ a0 (by positivity) le_rfl ?_ ?_ ?_ ?_ ?_ !₂[0, t, 1] fA ?_ (Or.inr ⟨by rw [ip3, ip3]; ring, ?_, ?_⟩) ?_ ?_ ?_ ?_ ?_
  · rw [v0, smv, PairTypes.add3, smv]; refine PairTypes.v3 ?_ ?_ ?_ <;> field_simp <;> (try rw [hH]) <;> ring
  · rw [hg, smv, smv, smv, PairTypes.add3, PairTypes.add3]; refine PairTypes.v3 ?_ ?_ ?_ <;> field_simp <;> (try rw [hH]) <;> ring
  · rw [hg, smul_smul, show b * (1 + X) / H * (H / (b * (1 + X))) = 1 by field_simp, one_smul, v4]
  · rw [show b * ((1 - b ^ 2 * X) / (b * (1 + X))) = (1 - b ^ 2 * X) / (1 + X) by field_simp, div_lt_one (by positivity)]
    have := mul_pos bb X0; linarith
  · have e : 1 - b * ((1 - b ^ 2 * X) / (b * (1 + X))) = H * X / (1 + X) := by rw [hH]; field_simp; ring
    rw [W, e, div_mul_eq_mul_div, ← mul_div_assoc, div_le_div_iff₀ X1 (by positivity)]
    have := mul_le_mul_of_nonneg_right n5 (by positivity : 0 ≤ H * (1 + X)); linarith
  · rw [m2, m3, mul_one]; exact acH
  · rw [m2, m3, W]; have := mul_pos H0 H0; linarith
  · rw [m2, m3, W, mul_one]; linarith
  · rw [m2, m3, W]; have := mul_pos H0 H0; linarith
  · rw [ip3]; intro h; linarith
  · rw [ip3, ip3, ip3]; rw [hH] at n1; linarith
  · rw [ip3, ip3, ip3]; have : 0 < t * (1 + b * b) := by positivity
    linarith
  · rw [v2]
    refine PathTwoInteriors.mkIn (κ := 1) (α := 1) (β := c) (γ := b) one_ne_zero c0 (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring) ?_ bdc.ge ?_ ?_
    · have := mul_nonneg a0 c0.le; linarith
    · have := mul_pos β0 c0; linarith
    · linarith
  · rw [v3]
    have cV : 0 < c * V := mul_pos c0 V0
    refine PathTwoInteriors.mkIn (κ := 1) (α := H) (β := c * V) (γ := 0) one_ne_zero cV (by rw [ip3, hH]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring) ?_ (by positivity) ?_ ?_
    · have := mul_nonneg a0 cV.le; linarith
    · linarith
    · have := mul_pos b0 H0; linarith
  · rw [C']
    refine PathTwoInteriors.mkIn (κ := (H / (b * (1 + X))) ^ 2) (α := T - q * (1 - b ^ 2 * X)) (β := c * D₁) (γ := b * (T - q * (1 + X))) rr.ne' cD1 (by rw [real_inner_smul_left, ip3]; ring) (by rw [real_inner_smul_left, ip3, hD₁]; ring) (by rw [real_inner_smul_left, ip3]; ring) ?_ ?_ ?_ ?_
    · linarith
    · have e : b / c * (c * D₁) = b * D₁ := by field_simp
      rw [e]; refine mul_le_mul_of_nonneg_left ?_ b0.le
      rw [hD₁]; have := mul_pos q0 Y0; have := mul_pos q0 X0; linarith
    · have e : b * (T - q * (1 + X)) - b * (T - q * (1 - b ^ 2 * X)) = -(b * H * (q * X)) := by rw [hH]; ring
      rw [e]; linarith
    · have e : b * (T - q * (1 + X)) - b * (T - q * (1 - b ^ 2 * X)) = -(b * H * (q * X)) := by rw [hH]; ring
      have : 0 < b * H * (q * X) := by positivity
      rw [e]; linarith
  · rw [D']
    have e1 : 0 < b * (e * (1 + X)) := by positivity
    have e3 : -(b * (e * (1 + X))) - b * (H * T - e * (1 - b ^ 2 * X)) = -(b * H * (T + e * X)) := by rw [hH]; ring
    refine PathTwoInteriors.mkIn (κ := (H / (b * (1 + X))) ^ 2) (α := H * T - e * (1 - b ^ 2 * X)) (β := c * D₂) (γ := -(b * (e * (1 + X)))) rr.ne' cD2 (by rw [real_inner_smul_left, ip3, hH]; ring) (by rw [real_inner_smul_left, ip3, hD₂]; ring) (by rw [real_inner_smul_left, ip3]; ring) ?_ ?_ ?_ ?_
    · linarith
    · have : 0 < b / c * (c * D₂) := by positivity
      linarith
    · rw [e3]; linarith
    · rw [e3]; have : 0 < b * H * (T + e * X) := by positivity
      linarith
  · rw [C', D', v3, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, ip3, ip3, ip3]
    have e1 : (T * 1 - q) * 0 + (T * 0 - q * -(b * X)) * 0 + (T * c - q * (c * y)) * 1 = c * D₁ := by rw [hD₁]; ring
    have e2 : (T * 1 - e) * 0 + (T * b - e * -(b * X)) * 0 + (T * (c * V) - e * (c * y)) * 1 = c * D₂ := by rw [hD₂]; ring
    have e3 : (T * 1 - q) * 1 + (T * 0 - q * -(b * X)) * b + (T * c - q * (c * y)) * (c * V) = T * (1 + c ^ 2 * V) - q * e := by rw [he]; ring
    have h0 : 0 < 1 + c ^ 2 * V := by positivity
    have Je : (1 + c ^ 2) * e = (1 + c ^ 2 * V) * q := by rw [he, hq]; linear_combination (-1) * r1
    have JT : 0 < (1 + c ^ 2) * T - q ^ 2 := by
      have : (1 + c ^ 2) * T - q ^ 2 = c ^ 2 * (1 - y) ^ 2 + (1 + c ^ 2) * (b ^ 2 * X ^ 2) := by rw [hT, hq]; ring
      rw [this]; positivity
    have pos : 0 < T * (1 + c ^ 2 * V) - q * e := by
      refine pos_of_mul_pos_right (?_ : 0 < (1 + c ^ 2) * _) J0.le
      have : (1 + c ^ 2) * (T * (1 + c ^ 2 * V) - q * e) = (1 + c ^ 2 * V) * ((1 + c ^ 2) * T - q ^ 2) := by linear_combination (-q) * Je
      rw [this]; positivity
    rw [e1, e2, e3]; positivity

end LastRange
