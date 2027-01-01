import LastRange.Tests

/-! # Drop `A, E, C`, prescribe the axis of `A` (064zzk, section 2, second part) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PointsBack SecondInterior ThirdWitness

namespace LastRange

variable {b c V X y t : ℝ} {V' : Type} {v : V' → E} {F : Finset (Finset V')} {t₀ : Finset V'} {z : Fin 5 → V'} {ax : Fin 3 → V'}

set_option maxHeartbeats 1000000 in
theorem Pos.aec (p : Pos b c V X y t v F t₀ z ax) (i1 : X < (1 + c ^ 2) * y) (i2 : b ≤ c * V * t)
    (i3 : (b ^ 2 * (1 + c ^ 2) * X + c ^ 2 * y + c ^ 2 * (b ^ 2 * X ^ 2 + c ^ 2 * y ^ 2)) * (c ^ 2 * y * V - b ^ 2 * X) < b ^ 2 * c ^ 2 * (1 + (b ^ 2 * X ^ 2 + c ^ 2 * y ^ 2)) * ((1 + c ^ 2) * y - X) * (y + X * V)) : False := by
  obtain ⟨k, b0, c0, t0, tt, v0, v1, v2, v3, v4, fA, fB, V0, V1, X0, y0, y1, r1⟩ := p
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = b ^ 2 * X ^ 2 + c ^ 2 * y ^ 2 := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = 1 + c ^ 2 := ⟨_, rfl⟩
  rw [← hZ, ← hJ] at i3; rw [← hJ] at i1 r1
  have bb : 0 < b ^ 2 := by positivity
  have cc : 0 < c ^ 2 := by positivity
  have J0 : 0 < J := by rw [hJ]; positivity
  have Z0 : 0 < Z := by rw [hZ]; positivity
  have bc : 0 < b * c := mul_pos b0 c0
  have L0 : 0 < 1 - V := by linarith
  have Y0 : 0 < 1 - y := by linarith
  have cy : 0 < c * y := mul_pos c0 y0
  have bX : 0 < b * X := mul_pos b0 X0
  obtain ⟨D, hD⟩ : ∃ D, D = J * y - X := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hD]; linarith
  rw [← hD] at i3
  obtain ⟨A, hA⟩ : ∃ A, A = b ^ 2 * J * X + c ^ 2 * y := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; positivity
  rw [← hA] at i3
  have yV : 0 < y + X * V := by positivity
  -- the slope of `D`
  obtain ⟨ρ, h1, ρ0, h3⟩ : ∃ ρ, c ^ 2 * y * V - b ^ 2 * X ≤ ρ * (b * c * (y + X * V)) ∧ 0 ≤ ρ ∧ (A + c ^ 2 * Z) * ρ < b * c * (1 + Z) * D := by
    have q0 : 0 < b * c * (y + X * V) := by positivity
    obtain ⟨r, hr⟩ : ∃ r, r * (b * c * (y + X * V)) = c ^ 2 * y * V - b ^ 2 * X := ⟨_, div_mul_cancel₀ _ q0.ne'⟩
    rcases le_total r 0 with e | e
    · refine ⟨0, ?_, le_rfl, by rw [mul_zero]; positivity⟩
      rw [← hr, zero_mul]; exact mul_nonpos_of_nonpos_of_nonneg e q0.le
    · refine ⟨r, hr.ge, e, lt_of_mul_lt_mul_right (?_ : _ * (b * c * (y + X * V)) < _ * (b * c * (y + X * V))) q0.le⟩
      have : (A + c ^ 2 * Z) * r * (b * c * (y + X * V)) = (A + c ^ 2 * Z) * (c ^ 2 * y * V - b ^ 2 * X) := by rw [← hr]; ring
      rw [this]; linarith
  have AZ : 0 ≤ A * Z := by positivity
  have h3' : A * ρ < b * c * D := by
    have l : A * (1 + Z) ≤ A + c ^ 2 * Z := by
      have : A ≤ c ^ 2 := by
        have e : A = c ^ 2 - c ^ 2 * (V * (1 - y)) := by rw [hA]; linear_combination r1
        have : 0 < c ^ 2 * (V * (1 - y)) := by positivity
        linarith
      have := mul_le_mul_of_nonneg_right this Z0.le; linarith
    refine lt_of_mul_lt_mul_right (?_ : _ * (1 + Z) < _ * (1 + Z)) (by linarith : 0 ≤ 1 + Z)
    have := mul_le_mul_of_nonneg_right l ρ0; linarith
  have B1 : 0 < b * c * D := by positivity
  have fρ : c * y - b * X * t ≤ ρ * (c * y * t + b * X) := by
    have q0 : 0 < b * c * (y + X * V) := by positivity
    have q1 : 0 < c * y * t + b * X := by positivity
    refine le_of_mul_le_mul_right (?_ : _ * (b * c * (y + X * V)) ≤ _ * (b * c * (y + X * V))) q0
    have a := mul_le_mul_of_nonneg_right h1 q1.le
    have a2 := mul_le_mul_of_nonneg_right i2 Z0.le
    have e : (c ^ 2 * y * V - b ^ 2 * X) * (c * y * t + b * X) - (c * y - b * X * t) * (b * c * (y + X * V)) = c * V * t * Z - b * Z := by rw [hZ]; ring
    linarith
  have stp : 0 < J * y - (1 - V) * X := by
    have : 0 < V * X := mul_pos V0 X0
    linarith
  have KZ : c ^ 2 * y - Z = b ^ 2 * X * (J * y - (1 - V) * X) / (1 - V) := by
    rw [eq_div_iff L0.ne', hZ]; linear_combination (-y) * r1
  have KZ0 : 0 < c ^ 2 * y - Z := by rw [KZ]; positivity
  obtain ⟨g, hg⟩ : ∃ g : E, g = (Z / (c ^ 2 * y)) • !₂[1, 0, c] := ⟨_, rfl⟩
  have B' : pj g (v (z 1)) = ((Z / (c ^ 2 * y)) ^ 2) • !₂[J * 1 - 1, J * b - 1 * 0, J * 0 - 1 * c] := by
    rw [hg, UnequalIntervals.pjs, v1, pjE (T := J) (q := 1) (by rw [hJ]; ring) (by ring)]
  have D' : pj g (v (z 3)) = ((Z / (c ^ 2 * y)) ^ 2) • !₂[J * 1 - (1 + c ^ 2 * V), J * b - (1 + c ^ 2 * V) * 0, J * (c * V) - (1 + c ^ 2 * V) * c] := by
    rw [hg, UnequalIntervals.pjs, v3, pjE (T := J) (q := 1 + c ^ 2 * V) (by rw [hJ]; ring) (by ring)]
  have rr : 0 < (Z / (c ^ 2 * y)) ^ 2 := by positivity
  have n1 : ⟪(!₂[1, 0, 0] : E), !₂[1, 0, 0]⟫_ℝ = 1 := by rw [ip3]; ring
  have n2 : ⟪(!₂[0, c * y, b * X] : E), !₂[0, c * y, b * X]⟫_ℝ = Z := by rw [ip3, hZ]; ring
  have n3 : ⟪(!₂[0, -(b * X), c * y] : E), !₂[0, -(b * X), c * y]⟫_ℝ = Z := by rw [ip3, hZ]; ring
  have AD : 0 < A / (b * c * D) := by positivity
  have AE : 0 < (A + c ^ 2 * Z) / (b * c * D) := by positivity
  have W1 : 1 + 1 * Z = 1 + Z := by ring
  have bcase : (A + c ^ 2 * Z) / (b * c * D) * ρ * Z < (1 + Z) * Z := by
    refine mul_lt_mul_of_pos_right ?_ Z0
    rw [div_mul_eq_mul_div, div_lt_iff₀ B1]; linarith
  have acase : A / (b * c * D) * ρ * Z < Z := by
    have : A / (b * c * D) * ρ < 1 := by rw [div_mul_eq_mul_div, div_lt_one B1]; exact h3'
    have := mul_lt_mul_of_pos_right this Z0; linarith
  have Ab : A * y - b ^ 2 * X * D = b ^ 2 * X ^ 2 + c ^ 2 * y ^ 2 := by rw [hA, hD]; ring
  refine PathTwoInteriors.tri k (m := 0) (n := 4) (o := 2) (p₁ := 1) (p₂ := 3) (by decide) (by decide) (by decide) (j := 0) (by decide) (by decide) (e₁ := !₂[1, 0, 0]) (e₂ := !₂[0, c * y, b * X]) (e₃ := !₂[0, -(b * X), c * y]) (nz (Or.inl one_ne_zero)) (nz (Or.inr (Or.inl cy.ne'))) (nz (Or.inr (Or.inr cy.ne')))
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring)
    (γ₁ := 1) (γ₂ := 1) (γ₃ := c ^ 2 * y / Z) (s := 1) (t := Z / (c ^ 2 * y)) (h := b * X / (c * y)) (σ := Z) (a := A / (b * c * D)) (b := (A + c ^ 2 * Z) / (b * c * D)) (c := ρ) (d := ρ) (g := g) one_ne_zero one_ne_zero (by positivity) (by rw [v0, one_smul]) ?_ ?_ ?_ (by rw [n1, n3]; ring) zero_le_one (by positivity) (by positivity) ?_ AD.le ρ0 ρ0 ?_ ?_ ?_ ?_ ?_ !₂[0, t, 1] fA ?_ (Or.inl ⟨by rw [ip3]; ring, ?_, ?_⟩) ?_ ?_ ?_ ?_ ?_
  · rw [v4, smv, PairTypes.add3, smv]; refine PairTypes.v3 ?_ ?_ ?_ <;> ring
  · rw [hg, smv, smv, smv, PairTypes.add3, PairTypes.add3]; refine PairTypes.v3 ?_ ?_ ?_
    · ring
    · field_simp; ring
    · field_simp; rw [hZ]; ring
  · rw [hg, smul_smul, show c ^ 2 * y / Z * (Z / (c ^ 2 * y)) = 1 by field_simp, one_smul, v2]
  · rw [one_mul, div_lt_one (by positivity)]; linarith
  · have e : 1 - 1 * (Z / (c ^ 2 * y)) = (c ^ 2 * y - Z) / (c ^ 2 * y) := by field_simp
    rw [e, W1, div_mul_div_comm, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have a1 : A + c ^ 2 * Z = c ^ 2 * (1 - V) * (1 + Z) + c ^ 2 * V * (y + Z) := by rw [hA]; linear_combination r1
    -- `(1+Z) b² X D ≤ (A + c² Z) (c² y - Z)`
    have a2 : (1 - V) * (c ^ 2 * y - Z) = b ^ 2 * X * (J * y - (1 - V) * X) := by rw [KZ]; field_simp
    have a3 : (1 + Z) * (b ^ 2 * X * D) * (c ^ 2) ≤ (A + c ^ 2 * Z) * (c ^ 2 * y - Z) := by
      have a4 : (1 + Z) * (b ^ 2 * X * D) * c ^ 2 ≤ c ^ 2 * (1 + Z) * (b ^ 2 * X * (J * y - (1 - V) * X)) := by
        have : D ≤ J * y - (1 - V) * X := by rw [hD]; have := mul_pos V0 X0; linarith
        have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ c ^ 2 * (1 + Z) * (b ^ 2 * X)); linarith
      rw [← a2] at a4; rw [a1]
      have : 0 < c ^ 2 * V * (y + Z) * (c ^ 2 * y - Z) := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ c * y * b⁻¹ * b)
    have e5 : b⁻¹ * b = 1 := inv_mul_cancel₀ b0.ne'
    have e6 : c * y * b⁻¹ * b = c * y := by rw [mul_assoc, e5, mul_one]
    rw [e6] at this; linarith
  · rw [n2, n3]; exact acase
  · rw [n2, n3, W1]; have : 0 < Z * Z := by positivity
    linarith
  · rw [n2, n3, W1]; exact bcase
  · rw [n2, n3, W1]; exact bcase
  · rw [ip3]; have : 0 < t * (c * y) := by positivity
    intro h; linarith
  · rw [ip3, ip3]
    have q0 : 0 < 0 * 0 + t * (c * y) + 1 * (b * X) := by have := mul_pos t0 cy; linarith
    have key : -(A / (b * c * D)) * (0 * 0 + t * (c * y) + 1 * (b * X)) ≤ 0 * 0 + t * -(b * X) + 1 * (c * y) := by
      have e : A / (b * c * D) * (t * (c * y)) = t * (A * y) / (b * D) := by field_simp
      have e2 : t * (b * X) ≤ A / (b * c * D) * (t * (c * y)) := by
        rw [e, le_div_iff₀ (by positivity)]
        have : t * (b ^ 2 * X * D) ≤ t * (A * y) := mul_le_mul_of_nonneg_left (by linarith) t0.le
        linarith
      have := mul_pos AD bX; linarith
    have := mul_le_mul_of_nonneg_right key q0.le; linarith
  · rw [ip3, ip3]
    have q0 : 0 < 0 * 0 + t * (c * y) + 1 * (b * X) := by have := mul_pos t0 cy; linarith
    have := mul_le_mul_of_nonneg_right fρ q0.le; linarith
  · rw [v1]
    have β0 : 0 < b * (c * y) := by positivity
    refine PathTwoInteriors.mkIn (κ := 1) (α := 1) (β := b * (c * y)) (γ := -(b ^ 2 * X)) one_ne_zero β0 (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring) ?_ ?_ ?_ ?_
    · have e : A / (b * c * D) * (b * (c * y)) = A * y / D := by field_simp
      rw [neg_mul, e, neg_le_neg_iff, le_div_iff₀ D0]; linarith
    · have := mul_nonneg ρ0 β0.le; have : 0 < b ^ 2 * X := by positivity
      linarith
    · have e : (A + c ^ 2 * Z) / (b * c * D) * (b * (c * y)) = (A + c ^ 2 * Z) * y / D := by field_simp
      have e2 : -(b ^ 2 * X) - Z * 1 = -(b ^ 2 * X + Z) := by ring
      rw [neg_mul, e, e2, neg_le_neg_iff, le_div_iff₀ D0]
      have e3 : (A + c ^ 2 * Z) * y - (b ^ 2 * X + Z) * D = Z * (1 - y) + Z * X := by
        have : (A + c ^ 2 * Z) * y - (b ^ 2 * X + Z) * D = (A * y - b ^ 2 * X * D) + c ^ 2 * Z * y - Z * D := by ring
        rw [this, Ab, hD, hJ, ← hZ]; ring
      have : 0 < Z * (1 - y) + Z * X := by positivity
      linarith
    · have := mul_nonneg ρ0 β0.le; have : 0 < b ^ 2 * X := by positivity
      linarith
  · rw [v3]
    have β0 : 0 < b * c * (y + X * V) := by positivity
    have yβ : b * (c * y) ≤ b * c * (y + X * V) := by have : 0 < b * c * (X * V) := (by positivity); linarith
    have e : A / (b * c * D) * (b * (c * y)) = A * y / D := by field_simp
    have e1 : (A + c ^ 2 * Z) / (b * c * D) * (b * (c * y)) = (A + c ^ 2 * Z) * y / D := by field_simp
    have p0 : 0 < c ^ 2 * y * V := by positivity
    refine PathTwoInteriors.mkIn (κ := 1) (α := 1) (β := b * c * (y + X * V)) (γ := c ^ 2 * y * V - b ^ 2 * X) one_ne_zero β0 (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring) ?_ h1 ?_ (by linarith)
    · have l := mul_le_mul_of_nonneg_left yβ AD.le
      have : b ^ 2 * X ≤ A * y / D := by rw [le_div_iff₀ D0]; linarith
      rw [e] at l; linarith
    · have l := mul_le_mul_of_nonneg_left yβ AE.le
      have : b ^ 2 * X + Z ≤ (A + c ^ 2 * Z) * y / D := by
        rw [le_div_iff₀ D0]
        have e3 : (A + c ^ 2 * Z) * y - (b ^ 2 * X + Z) * D = Z * (1 - y) + Z * X := by
          have : (A + c ^ 2 * Z) * y - (b ^ 2 * X + Z) * D = (A * y - b ^ 2 * X * D) + c ^ 2 * Z * y - Z * D := by ring
          rw [this, Ab, hD, hJ, ← hZ]; ring
        have : 0 < Z * (1 - y) + Z * X := by positivity
        linarith
      rw [e1] at l; linarith
  · rw [B']
    refine PathTwoInteriors.mkIn (κ := (Z / (c ^ 2 * y)) ^ 2) (α := c ^ 2) (β := b * c * D) (γ := -A) rr.ne' B1 (by rw [real_inner_smul_left, ip3, hJ]; ring) (by rw [real_inner_smul_left, ip3, hD]; ring) (by rw [real_inner_smul_left, ip3, hA]; ring) ?_ ?_ ?_ ?_
    · apply le_of_eq; field_simp
    · have := mul_nonneg ρ0 B1.le; linarith
    · apply le_of_eq; field_simp; ring
    · have := mul_nonneg ρ0 B1.le; have : 0 < Z * c ^ 2 := by positivity
      linarith
  · rw [D']
    have β0 : 0 < b * c * (J * y - (1 - V) * X) := by positivity
    have V2 : 0 < V * X := mul_pos V0 X0
    have Dd : J * y - (1 - V) * X = D + V * X := by rw [hD]; ring
    have bβ : b * c * D ≤ b * c * (J * y - (1 - V) * X) := by rw [Dd]; have := mul_pos bc V2; linarith
    have Al : b ^ 2 * J * X + c ^ 2 * (1 - V) * y ≤ A := by
      rw [hA]; have : 0 < c ^ 2 * V * y := by positivity
      linarith
    have x1 := mul_le_mul_of_nonneg_left bβ AD.le
    have x2 := mul_le_mul_of_nonneg_left bβ AE.le
    have e : A / (b * c * D) * (b * c * D) = A := by field_simp
    have e1 : (A + c ^ 2 * Z) / (b * c * D) * (b * c * D) = A + c ^ 2 * Z := by field_simp
    rw [e] at x1; rw [e1] at x2
    have p1 : 0 < b ^ 2 * J * X + c ^ 2 * (1 - V) * y := by positivity
    refine PathTwoInteriors.mkIn (κ := (Z / (c ^ 2 * y)) ^ 2) (α := c ^ 2 * (1 - V)) (β := b * c * (J * y - (1 - V) * X)) (γ := -(b ^ 2 * J * X + c ^ 2 * (1 - V) * y)) rr.ne' β0 (by rw [real_inner_smul_left, ip3, hJ]; ring) (by rw [real_inner_smul_left, ip3, hJ]; ring) (by rw [real_inner_smul_left, ip3, hJ]; ring) ?_ ?_ ?_ ?_
    · linarith
    · have := mul_nonneg ρ0 β0.le; linarith
    · have : 0 < c ^ 2 * V * Z := by positivity
      linarith
    · have := mul_nonneg ρ0 β0.le; have : 0 < Z * (c ^ 2 * (1 - V)) := by positivity
      linarith
  · rw [B', D', v3, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, ip3, ip3, ip3]
    have e1 : (J * 1 - 1) * 0 + (J * b - 1 * 0) * (c * y) + (J * 0 - 1 * c) * (b * X) = b * c * D := by rw [hD]; ring
    have e2 : (J * 1 - (1 + c ^ 2 * V)) * 0 + (J * b - (1 + c ^ 2 * V) * 0) * (c * y) + (J * (c * V) - (1 + c ^ 2 * V) * c) * (b * X) = b * c * (J * y - (1 - V) * X) := by rw [hJ]; ring
    have e3 : (J * 1 - 1) * 1 + (J * b - 1 * 0) * b + (J * 0 - 1 * c) * (c * V) = c ^ 2 * (1 - V) + J * b ^ 2 := by rw [hJ]; ring
    rw [e1, e2, e3]; positivity

end LastRange
