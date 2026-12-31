import ThreeForced.Strips

/-!
# 055d, section 2: the three bounds for the azimuth, and the sum over the strips

`bound1`, `bound2`, `bound3`: the bounds `W₁`, `W₂`, `W₃` of the text at the heights `[j/500, (j+1)/500]`, with certificates `u, v, p, q`
(numbers of units `π/384`) that are checked by comparing integers.  `third_le`: the sum over the strips.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace ThreeForced

open TriangleRules (E)
open StarBases Polygon CapRule Mates
open Independent (ht an)

variable {a b c p : E} {t ρ η φ : ℝ} {j : ℕ}

theorem st_pos : 0 < st := by unfold st; have := Real.pi_pos; positivity

theorem st_half : Real.pi / 2 = 192 * st := by unfold st; ring

/-- `(j/500)² ≤ t² ≤ ((j+1)/500)²`, in whole numbers. -/
theorem strip_sq (C : Coord a b c p t ρ η) (h1 : (j : ℝ) / 500 ≤ t) (h2 : t ≤ (j : ℝ) / 500 + 1 / 500) :
    (j : ℝ) ^ 2 ≤ 250000 * t ^ 2 ∧ 250000 * t ^ 2 ≤ ((j : ℝ) + 1) ^ 2 := by
  have t0 := C.t0
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have a1 : (j : ℝ) ≤ 500 * t := by linarith
  have a2 : 500 * t ≤ j + 1 := by linarith
  constructor <;> nlinarith

/-- `W₁`. -/
theorem bound1 (h3 : Third a b c p) (C : Coord a b c p t ρ η) (h1 : (j : ℝ) / 500 ≤ t) (h2 : t ≤ (j : ℝ) / 500 + 1 / 500)
    {u : ℕ} (hu : u ≤ 192) (hj : (j + 1) ^ 2 < 250000) (hc : (j + 1) ^ 2 * 10 ^ 30 ≤ cl u ^ 2 * (250000 - (j + 1) ^ 2)) :
    u * st ≤ η ∧ η ≤ Real.pi / 2 - u * st := by
  obtain ⟨s1, s2⟩ := strip_sq C h1 h2
  have hj' : ((j : ℝ) + 1) ^ 2 < 250000 := by exact_mod_cast hj
  have hc' : ((j : ℝ) + 1) ^ 2 * 10 ^ 30 ≤ (cl u : ℝ) ^ 2 * (250000 - ((j : ℝ) + 1) ^ 2) := by
    have : (((j + 1) ^ 2 * 10 ^ 30 : ℕ) : ℝ) ≤ ((cl u ^ 2 * (250000 - (j + 1) ^ 2) : ℕ) : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj.le] at this
    push_cast at this; linarith
  have c0 : 0 ≤ Real.cos η := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [C.η0, Real.pi_pos]) C.η1
  have z0 : 0 ≤ Real.sin η := Real.sin_nonneg_of_nonneg_of_le_pi C.η0 (by linarith [C.η1, Real.pi_pos])
  have k1 : ρ * Real.cos η ≤ t := by
    have := h3.ba; rw [C.ha, C.hb] at this; exact le_of_mul_le_mul_left this C.np
  have k2 : ρ * Real.sin η ≤ t := by
    have := h3.ca; rw [C.ha, C.hc] at this; exact le_of_mul_le_mul_left this C.np
  have r0 := C.ρ0
  have key : ∀ z : ℝ, 0 ≤ z → ρ * z ≤ t → (250000 - ((j : ℝ) + 1) ^ 2) * z ^ 2 ≤ ((j : ℝ) + 1) ^ 2 := by
    intro z hz hzt
    have e1 : (ρ * z) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) hzt 2
    rw [mul_pow, C.sq] at e1
    have e2 : (250000 - ((j : ℝ) + 1) ^ 2) * z ^ 2 ≤ (250000 - 250000 * t ^ 2) * z ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg z)
    nlinarith
  constructor
  · exact le_angle hu C.η0 (by linarith) (key _ c0 k1) hc'
  · have := le_angle hu (ω := Real.pi / 2 - η) (by linarith [C.η1]) (X := 250000 - ((j : ℝ) + 1) ^ 2) (Y := ((j : ℝ) + 1) ^ 2) (by linarith)
      (by rw [Real.cos_pi_div_two_sub]; exact key _ z0 k2) hc'
    linarith

/-- `⟪p, y⟫` in the coordinates. -/
theorem inner_y (C : Coord a b c p t ρ η) (φ : ℝ) : ⟪p, at' b c φ⟫_ℝ = ‖p‖ * (ρ * Real.cos (η - φ)) := by
  rw [at', inner_add_right, inner_smul_right, inner_smul_right, C.hb, C.hc, Real.cos_sub]; ring

/-- The other horizontal ray. -/
theorem inner_y' (C : Coord a b c p t ρ η) (φ : ℝ) : ⟪p, at' b c (φ + Real.pi / 2)⟫_ℝ = ‖p‖ * (ρ * Real.sin (η - φ)) := by
  rw [at', inner_add_right, inner_smul_right, inner_smul_right, C.hb, C.hc, Real.sin_sub, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; ring

/-- `y` may win: `|cos| ≥ 1/√3`, on the positive side. -/
structure Up (y p : E) : Prop where
  pos : 0 < ⟪p, y⟫_ℝ
  third : ‖p‖ ^ 2 ≤ 3 * ⟪p, y⟫_ℝ ^ 2

theorem up_cos (C : Coord a b c p t ρ η) (hy : Up (at' b c φ) p) : 0 < Real.cos (η - φ) ∧ 1 ≤ 3 * (1 - t ^ 2) * Real.cos (η - φ) ^ 2 := by
  have h1 := hy.pos
  have h2 := hy.third
  rw [inner_y C] at h1 h2
  have np := C.np
  refine ⟨(mul_pos_iff_of_pos_left C.ρ0).1 ((mul_pos_iff_of_pos_left np).1 h1), ?_⟩
  rw [← C.sq]
  have : ‖p‖ ^ 2 * 1 ≤ ‖p‖ ^ 2 * (3 * ρ ^ 2 * Real.cos (η - φ) ^ 2) := by linarith
  exact le_of_mul_le_mul_left this (by positivity)

/-- `W₂`. -/
theorem bound2 (C : Coord a b c p t ρ η) (h1 : (j : ℝ) / 500 ≤ t) (h2 : t ≤ (j : ℝ) / 500 + 1 / 500) (f0 : 0 ≤ φ) (f1 : φ ≤ Real.pi / 2)
    (hy : Up (at' b c φ) p) {v : ℕ} (hv : v ≤ 192) (hj : j ^ 2 < 250000) (hc : ch v ^ 2 * (3 * (250000 - j ^ 2)) ≤ 250000 * 10 ^ 30) :
    φ - v * st ≤ η ∧ η ≤ φ + v * st := by
  obtain ⟨s1, s2⟩ := strip_sq C h1 h2
  have hj' : (j : ℝ) ^ 2 < 250000 := by exact_mod_cast hj
  have hc' : (ch v : ℝ) ^ 2 * (3 * (250000 - (j : ℝ) ^ 2)) ≤ 250000 * 10 ^ 30 := by
    have : ((ch v ^ 2 * (3 * (250000 - j ^ 2)) : ℕ) : ℝ) ≤ ((250000 * 10 ^ 30 : ℕ) : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj.le] at this
    push_cast at this; linarith
  obtain ⟨c0, c1⟩ := up_cos C hy
  have ha : |η - φ| ≤ v * st := by
    refine angle_le hv (abs_le.2 ⟨by linarith [C.η0, Real.pi_pos], by linarith [C.η1, Real.pi_pos]⟩) (by rw [Real.cos_abs]; exact c0.le)
      (X := 3 * (250000 - (j : ℝ) ^ 2)) (Y := 250000) (by linarith) ?_ hc'
    rw [Real.cos_abs]
    have : (250000 - 250000 * t ^ 2) * Real.cos (η - φ) ^ 2 ≤ (250000 - (j : ℝ) ^ 2) * Real.cos (η - φ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    nlinarith
  obtain ⟨h3, h4⟩ := abs_le.1 ha
  constructor <;> linarith

set_option maxHeartbeats 1600000 in
/-- `W₃`: with `θ` the azimuth from the winner towards the horizontal part of the mates. -/
theorem bound3 (C : Coord a b c p t ρ η) (h1 : (j : ℝ) / 500 ≤ t) (h2 : t ≤ (j : ℝ) / 500 + 1 / 500) {e d θ : ℝ} (e0 : 0 ≤ e) (d0 : 0 ≤ d)
    (ed : e ^ 2 + d ^ 2 = 1) (th : |θ| ≤ Real.pi / 2) (w1 : e * t + d * (ρ * Real.sin θ) ≤ ρ * Real.cos θ)
    (w2 : d * t - e * (ρ * Real.sin θ) ≤ ρ * Real.cos θ) {k P Q A B : ℕ} (k1 : (k : ℝ) ≤ 32 * d ^ 2) (k2 : 32 * d ^ 2 ≤ k + 1) (hk : k < 16)
    (hj : j ^ 2 < 250000) (hP : P ≤ 192) (hQ : Q ≤ 192) (hA : A ≤ 192) (hB : B ≤ 192)
    (cP : ch P ^ 2 * ((250000 - j ^ 2) * (33 + k)) ≤ j ^ 2 * (31 - k) * 10 ^ 30)
    (cQ : Q = 192 ∨ ch Q ^ 2 * ((250000 - j ^ 2) * (64 - k)) ≤ j ^ 2 * k * 10 ^ 30)
    (cA : 32 * 10 ^ 30 ≤ cl A ^ 2 * (32 + k)) (cB : 32 * 10 ^ 30 ≤ cl B ^ 2 * (63 - k)) :
    Real.arctan e - Q * st ≤ θ ∧ θ ≤ P * st - Real.arctan d ∧ A * st ≤ Real.arctan d ∧ B * st ≤ Real.arctan e := by
  have hπ := Real.pi_pos
  obtain ⟨s1, s2⟩ := strip_sq C h1 h2
  have t0 := C.t0
  have r0 := C.ρ0
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hk' : (k : ℝ) + 1 ≤ 16 := by exact_mod_cast hk
  have hj' : (j : ℝ) ^ 2 < 250000 := by exact_mod_cast hj
  obtain ⟨t1, t2⟩ := abs_le.1 th
  -- the sizes of the two arcs
  have ha0 : ∀ z : ℝ, 0 ≤ z → 0 ≤ Real.arctan z := fun z hz => Real.arctan_nonneg.2 hz
  have ha1 : ∀ z : ℝ, Real.arctan z < Real.pi / 2 := Real.arctan_lt_pi_div_two
  have ca : ∀ z : ℝ, 0 < Real.cos (Real.arctan z) := Real.cos_arctan_pos
  have sa : ∀ z : ℝ, Real.sin (Real.arctan z) = z * Real.cos (Real.arctan z) := fun z => by
    rw [Real.sin_arctan, Real.cos_arctan]; ring
  have qa : ∀ z : ℝ, (1 + z ^ 2) * Real.cos (Real.arctan z) ^ 2 = 1 := fun z => by
    rw [Real.cos_sq_arctan]; have : (0 : ℝ) < 1 + z ^ 2 := by positivity
    field_simp
  have ρt : 250000 * ρ ^ 2 ≤ 250000 - (j : ℝ) ^ 2 := by rw [C.sq]; linarith
  -- squares at the ends: `X cos² ≥ Y`
  have ends : ∀ f g ω : ℝ, 0 ≤ f → 0 < g → 0 ≤ Real.cos ω → f * t * g ≤ ρ * Real.cos ω →
      (j : ℝ) ^ 2 * (f ^ 2 * g ^ 2) ≤ (250000 - (j : ℝ) ^ 2) * Real.cos ω ^ 2 := by
    intro f g ω hf hg hc hle
    have q1 := pow_le_pow_left₀ (by positivity) hle 2
    have q2 : (j : ℝ) ^ 2 * (f ^ 2 * g ^ 2) ≤ 250000 * t ^ 2 * (f ^ 2 * g ^ 2) := mul_le_mul_of_nonneg_right s1 (by positivity)
    have q3 : 250000 * ρ ^ 2 * Real.cos ω ^ 2 ≤ (250000 - (j : ℝ) ^ 2) * Real.cos ω ^ 2 := mul_le_mul_of_nonneg_right ρt (sq_nonneg _)
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the lower end
    have e1 : Real.cos (Real.arctan e - θ) = (Real.cos θ + e * Real.sin θ) * Real.cos (Real.arctan e) := by
      rw [Real.cos_sub, sa]; ring
    have g0 := ca e
    have e2 : d * t * Real.cos (Real.arctan e) ≤ ρ * Real.cos (Real.arctan e - θ) := by
      rw [e1]
      have : d * t ≤ ρ * (Real.cos θ + e * Real.sin θ) := by linarith
      nlinarith
    have c0 : 0 ≤ Real.cos (Real.arctan e - θ) := by
      have : 0 ≤ ρ * Real.cos (Real.arctan e - θ) := le_trans (by positivity) e2
      exact nonneg_of_mul_nonneg_right this r0
    have hω : Real.arctan e - θ ≤ Real.pi := by linarith [ha1 e]
    suffices Real.arctan e - θ ≤ Q * st by linarith
    rcases cQ with rfl | cQ
    · push_cast
      rw [← st_half]
      by_contra hn
      push Not at hn
      have := Real.cos_neg_of_pi_div_two_lt_of_lt hn (by linarith)
      linarith
    · have cQ' : (ch Q : ℝ) ^ 2 * ((250000 - (j : ℝ) ^ 2) * (64 - k)) ≤ (j : ℝ) ^ 2 * k * 10 ^ 30 := by
        have : ((ch Q ^ 2 * ((250000 - j ^ 2) * (64 - k)) : ℕ) : ℝ) ≤ ((j ^ 2 * k * 10 ^ 30 : ℕ) : ℝ) := by exact_mod_cast cQ
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj.le, Nat.cast_sub (by omega)] at this
        push_cast at this; linarith
      refine angle_le hQ hω c0 (X := (250000 - (j : ℝ) ^ 2) * (64 - k)) (Y := (j : ℝ) ^ 2 * k) (mul_pos (by linarith) (by linarith)) ?_ cQ'
      have h5 := ends d _ _ d0 g0 c0 e2
      have h6 := qa e
      -- `k ≤ (64 - k) d² cos² (arctan e)`
      have h7 : (k : ℝ) ≤ (64 - k) * (d ^ 2 * Real.cos (Real.arctan e) ^ 2) := by
        have h8 : (k : ℝ) * (1 + e ^ 2) ≤ (64 - k) * d ^ 2 := by nlinarith
        have h9 : (k : ℝ) * ((1 + e ^ 2) * Real.cos (Real.arctan e) ^ 2) ≤ (64 - k) * d ^ 2 * Real.cos (Real.arctan e) ^ 2 := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
        rw [h6] at h9; linarith
      have h10 := mul_le_mul_of_nonneg_left h7 (sq_nonneg (j : ℝ))
      have h11 := mul_le_mul_of_nonneg_right h5 (show (0 : ℝ) ≤ 64 - k by linarith)
      exact h10.trans ((le_of_eq (by ring)).trans (h11.trans (le_of_eq (by ring))))
  · -- the upper end
    have e1 : Real.cos (θ + Real.arctan d) = (Real.cos θ - d * Real.sin θ) * Real.cos (Real.arctan d) := by
      rw [Real.cos_add, sa]; ring
    have g0 := ca d
    have e2 : e * t * Real.cos (Real.arctan d) ≤ ρ * Real.cos (θ + Real.arctan d) := by
      rw [e1]
      have : e * t ≤ ρ * (Real.cos θ - d * Real.sin θ) := by linarith
      nlinarith
    have c0 : 0 ≤ Real.cos (θ + Real.arctan d) := by
      have : 0 ≤ ρ * Real.cos (θ + Real.arctan d) := le_trans (by positivity) e2
      exact nonneg_of_mul_nonneg_right this r0
    suffices θ + Real.arctan d ≤ P * st by linarith
    have cP' : (ch P : ℝ) ^ 2 * ((250000 - (j : ℝ) ^ 2) * (33 + k)) ≤ (j : ℝ) ^ 2 * (31 - k) * 10 ^ 30 := by
      have : ((ch P ^ 2 * ((250000 - j ^ 2) * (33 + k)) : ℕ) : ℝ) ≤ ((j ^ 2 * (31 - k) * 10 ^ 30 : ℕ) : ℝ) := by exact_mod_cast cP
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj.le, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at this
      push_cast at this; linarith
    refine angle_le hP (by linarith [ha1 d]) c0 (X := (250000 - (j : ℝ) ^ 2) * (33 + k)) (Y := (j : ℝ) ^ 2 * (31 - k))
      (mul_pos (by linarith) (by linarith)) ?_ cP'
    have h5 := ends e _ _ e0 g0 c0 e2
    have h6 := qa d
    have h7 : (31 - k : ℝ) ≤ (33 + k) * (e ^ 2 * Real.cos (Real.arctan d) ^ 2) := by
      have h8 : (31 - k : ℝ) * (1 + d ^ 2) ≤ (33 + k) * e ^ 2 := by nlinarith
      have h9 : (31 - k : ℝ) * ((1 + d ^ 2) * Real.cos (Real.arctan d) ^ 2) ≤ (33 + k) * e ^ 2 * Real.cos (Real.arctan d) ^ 2 := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
      rw [h6] at h9; linarith
    have h10 := mul_le_mul_of_nonneg_left h7 (sq_nonneg (j : ℝ))
    have h11 := mul_le_mul_of_nonneg_right h5 (show (0 : ℝ) ≤ 33 + k by linarith)
    exact h10.trans ((le_of_eq (by ring)).trans (h11.trans (le_of_eq (by ring))))
  · have cA' : (32 : ℝ) * 10 ^ 30 ≤ (cl A : ℝ) ^ 2 * (32 + k) := by exact_mod_cast cA
    refine le_angle hA (ha0 d d0) (X := 32 + k) (Y := 32) (by linarith) ?_ cA'
    have h6 := qa d
    nlinarith [sq_nonneg (Real.cos (Real.arctan d))]
  · have cB' : (32 : ℝ) * 10 ^ 30 ≤ (cl B : ℝ) ^ 2 * (63 - k) := by
      have : ((32 * 10 ^ 30 : ℕ) : ℝ) ≤ ((cl B ^ 2 * (63 - k) : ℕ) : ℝ) := by exact_mod_cast cB
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at this
      push_cast at this; linarith
    refine le_angle hB (ha0 e e0) (X := 63 - k) (Y := 32) (by linarith) ?_ cB'
    have h6 := qa e
    nlinarith [sq_nonneg (Real.cos (Real.arctan e))]

/-- `W₃`, the case that no direction is left. -/
theorem bound3_empty (C : Coord a b c p t ρ η) (h1 : (j : ℝ) / 500 ≤ t) (h2 : t ≤ (j : ℝ) / 500 + 1 / 500) {e d θ : ℝ} (e0 : 0 ≤ e) (ed : e ^ 2 + d ^ 2 = 1)
    (w1 : e * t + d * (ρ * Real.sin θ) ≤ ρ * Real.cos θ) {k : ℕ} (k2 : 32 * d ^ 2 ≤ k + 1) (hk : k < 16)
    (hj : j ^ 2 < 250000) (hc : (250000 - j ^ 2) * (33 + k) < j ^ 2 * (31 - k)) : False := by
  obtain ⟨s1, s2⟩ := strip_sq C h1 h2
  have t0 := C.t0
  have hk' : (k : ℝ) + 1 ≤ 16 := by exact_mod_cast hk
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hj' : (j : ℝ) ^ 2 < 250000 := by exact_mod_cast hj
  have hc' : (250000 - (j : ℝ) ^ 2) * (33 + k) < (j : ℝ) ^ 2 * (31 - k) := by
    have : (((250000 - j ^ 2) * (33 + k) : ℕ) : ℝ) < ((j ^ 2 * (31 - k) : ℕ) : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj.le, Nat.cast_sub (by omega)] at this
    push_cast at this; linarith
  have q1 : (e * t) ^ 2 ≤ (ρ * (Real.cos θ - d * Real.sin θ)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have q2 : (Real.cos θ - d * Real.sin θ) ^ 2 ≤ 1 + d ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ + d * Real.cos θ)]
  have q3 : (e * t) ^ 2 ≤ ρ ^ 2 * (1 + d ^ 2) := by
    rw [mul_pow] at q1
    rw [mul_pow] at q1 ⊢
    exact q1.trans (mul_le_mul_of_nonneg_left q2 (sq_nonneg _))
  rw [mul_pow, C.sq] at q3
  have a1 : (31 - k : ℝ) ≤ 32 * e ^ 2 := by linarith
  have a2 : 32 * (1 + d ^ 2) ≤ 33 + k := by linarith
  have a3 : (j : ℝ) ^ 2 * (31 - k) ≤ 250000 * t ^ 2 * (32 * e ^ 2) := mul_le_mul s1 a1 (by linarith) (by positivity)
  have a4 : (250000 - 250000 * t ^ 2) * (32 * (1 + d ^ 2)) ≤ (250000 - (j : ℝ) ^ 2) * (33 + k) :=
    mul_le_mul (by linarith) a2 (by positivity) (by linarith)
  nlinarith

end ThreeForced
