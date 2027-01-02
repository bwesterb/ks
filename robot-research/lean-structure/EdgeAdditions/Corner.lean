import EdgeAdditions.Ring

/-!
# Two gaps at the two ends of a right angle (math-model 077, section 2)

`Corner x v y w e z A A'`: in the plane at a right angle to `v` the neighbour `y` is on the line of `e`; turning from `e` towards `z` the next neighbour is `w`, at the
angle `A`; turning the other way the next one is at the angle `A'`.
-/

open scoped InnerProductSpace
open Classical

namespace EdgeAdditions

open TriangleRules (E)
open Independent Polygon WeightedCircle Mates

variable {V : Type} {x : V → E} {v y w : V} {b c e z e' z' p : E} {ψ : ℕ → ℝ} {σ : ℕ → V} {n i : ℕ} {A A' B B' : ℝ}

structure Corner (x : V → E) (v y w : V) (e z : E) (A A' : ℝ) : Prop where
  frame : Frame (‖x v‖⁻¹ • x v) e z
  near : ∃ s : ℝ, s ≠ 0 ∧ x y = s • e
  far : ∃ s : ℝ, s ≠ 0 ∧ x w = s • (Real.cos A • e + Real.sin A • z)
  rest : ∀ u, ⟪x v, x u⟫_ℝ = 0 → u ≠ y → ∃ θ s : ℝ, A ≤ θ ∧ θ ≤ Real.pi - A' ∧ s ≠ 0 ∧ x u = s • (Real.cos θ • e + Real.sin θ • z)

/-- The neighbour at the end `ε` of the gap `i` (`false`: the beginning). -/
def endV (σ : ℕ → V) (i : ℕ) (ε : Bool) : V := if ε then σ (i + 1) else σ i

/-- The direction of that end. -/
noncomputable def endE (b c : E) (ψ : ℕ → ℝ) (i : ℕ) (ε : Bool) : E := if ε then at' b c (ψ (i + 1)) else at' b c (ψ i)

/-- The direction at a right angle to it, towards the gap. -/
noncomputable def endZ (b c : E) (ψ : ℕ → ℝ) (i : ℕ) (ε : Bool) : E := if ε then -at' b c (ψ (i + 1) + Real.pi / 2) else at' b c (ψ i + Real.pi / 2)

/-- The gap after the end, outside. -/
def other (ψ : ℕ → ℝ) (n i : ℕ) (ε : Bool) : ℝ := if ε then ψ (i + 2) - ψ (i + 1) else ψ (i + n) - ψ (i + n - 1)

theorem at_add (b c : E) (s t : ℝ) : at' b c (s + t) = Real.cos t • at' b c s + Real.sin t • at' b c (s + Real.pi / 2) := by
  unfold at'
  rw [Real.cos_add, Real.sin_add, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; module

theorem Ring.after (R : Ring x v b c ψ σ n) (k : ℕ) {u : V} (o : ⟪x v, x u⟫_ℝ = 0) (ne : u ≠ σ k) : ∃ j, k < j ∧ j < k + n ∧ σ j = u := by
  obtain ⟨j, hj, e⟩ := (R.shift k).all u o
  have : j ≠ 0 := by rintro rfl; exact ne e.symm
  exact ⟨k + j, by omega, by omega, e⟩

theorem frame_neg {a b c : E} (h : Frame a b c) : Frame a b (-c) := ⟨h.na, h.nb, by rw [norm_neg]; exact h.nc, h.ab, by rw [inner_neg_right, h.ac, neg_zero], by rw [inner_neg_right, h.bc, neg_zero]⟩

/-- **The corners of a ring.** -/
theorem Ring.corner (R : Ring x v b c ψ σ n) (i : ℕ) (ε : Bool) :
    Corner x v (endV σ i ε) (endV σ i !ε) (endE b c ψ i ε) (endZ b c ψ i ε) (ψ (i + 1) - ψ i) (other ψ n i ε) := by
  have np := R.pos
  cases ε
  · simp only [endV, endE, endZ, other, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
    refine ⟨R.frame.turn _, R.place i, ?_, fun u o ne => ?_⟩
    · obtain ⟨s, s0, h⟩ := R.place (i + 1)
      exact ⟨s, s0, by rw [← at_add, h]; congr 2; ring⟩
    · obtain ⟨j, h1, h2, rfl⟩ := R.after i o ne
      obtain ⟨s, s0, h⟩ := R.place j
      have m1 := R.strict.monotone (show i + 1 ≤ j by omega)
      have m2 := R.strict.monotone (show j ≤ i + n - 1 by omega)
      have t := R.turn i
      exact ⟨ψ j - ψ i, s, by linarith, by linarith, s0, by rw [← at_add, h]; congr 2; ring⟩
  · simp only [endV, endE, endZ, other, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    have back : ∀ θ : ℝ, Real.cos θ • at' b c (ψ (i + 1)) + Real.sin θ • -at' b c (ψ (i + 1) + Real.pi / 2) = at' b c (ψ (i + 1) - θ) := by
      intro θ
      rw [sub_eq_add_neg, at_add b c (ψ (i + 1)) (-θ), Real.cos_neg, Real.sin_neg]; module
    refine ⟨frame_neg (R.frame.turn _), R.place (i + 1), ?_, fun u o ne => ?_⟩
    · obtain ⟨s, s0, h⟩ := R.place i
      exact ⟨s, s0, by rw [back, h]; congr 2; ring⟩
    · obtain ⟨j, h1, h2, rfl⟩ := R.after (i + 1) o ne
      obtain ⟨s, s0, h⟩ := R.place j
      have m1 := R.strict.monotone (show i + 2 ≤ j by omega)
      have m2 := R.strict.monotone (show j ≤ i + n by omega)
      have t := R.turn i
      refine ⟨ψ (i + 1) + Real.pi - ψ j, -s, by linarith, by linarith, neg_ne_zero.2 s0, ?_⟩
      rw [back, h, show ψ j = ψ (i + 1) - (ψ (i + 1) + Real.pi - ψ j) + Real.pi by ring, at_pi, smul_neg, neg_smul]
      congr 3; ring

/-- From the corner back to the gap of the ring. -/
theorem in_of_corner (b c : E) (ψ : ℕ → ℝ) (i : ℕ) (ε : Bool) {ρ φ : ℝ} (r0 : ρ ≠ 0) (h0 : 0 < φ) (h1 : φ < ψ (i + 1) - ψ i)
    (e1 : ⟪p, endE b c ψ i ε⟫_ℝ = ρ * Real.cos φ) (e2 : ⟪p, endZ b c ψ i ε⟫_ℝ = ρ * Real.sin φ) : In b c ψ i p := by
  cases ε
  · simp only [endE, endZ, Bool.false_eq_true, ite_false, inner_at, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at e1 e2
    have sq := Real.sin_sq_add_cos_sq (ψ i)
    refine ⟨ρ, ψ i + φ, r0, by linarith, by linarith, ?_, ?_⟩
    · rw [Real.cos_add]; linear_combination Real.cos (ψ i) * e1 - Real.sin (ψ i) * e2 - ⟪p, b⟫_ℝ * sq
    · rw [Real.sin_add]; linear_combination Real.sin (ψ i) * e1 + Real.cos (ψ i) * e2 - ⟪p, c⟫_ℝ * sq
  · simp only [endE, endZ, ite_true, inner_neg_right, inner_at, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at e1 e2
    have sq := Real.sin_sq_add_cos_sq (ψ (i + 1))
    refine ⟨ρ, ψ (i + 1) - φ, r0, by linarith, by linarith, ?_, ?_⟩
    · rw [Real.cos_sub]; linear_combination Real.cos (ψ (i + 1)) * e1 + Real.sin (ψ (i + 1)) * e2 - ⟪p, b⟫_ℝ * sq
    · rw [Real.sin_sub]; linear_combination Real.sin (ψ (i + 1)) * e1 - Real.cos (ψ (i + 1)) * e2 - ⟪p, c⟫_ℝ * sq

/-! ### The region -/

/-- **The region (1)** in the chart `f₁ + (1 + h) f₂ + t f₃`. -/
def Region (f₁ f₂ f₃ : E) (U W γ δ : ℝ) : Set E :=
  {p | ∃ h t : ℝ, ⟪p, f₁⟫_ℝ ≠ 0 ∧ ⟪p, f₂⟫_ℝ = ⟪p, f₁⟫_ℝ * (1 + h) ∧ ⟪p, f₃⟫_ℝ = ⟪p, f₁⟫_ℝ * t ∧ 0 < h ∧ W + h * δ < t ∧ t < U - h * γ}

/-- The pairs of auxiliary angles in use. -/
structure Adm (α β : ℝ) : Prop where
  lt : β < α
  low : Real.pi / 6 ≤ β
  high : α ≤ Real.pi / 4
  w : 0.286 ≤ Real.tan (β / 2)
  d : Real.tan (α / 2) - Real.tan (β / 2) ≤ 0.0363 * (Real.cos α / Real.sin α + 1 / Real.sin β)

theorem polar (q s : ℝ) (hq : 0 < q) : ∃ ρ : ℝ, 0 < ρ ∧ ρ * Real.cos (Real.arctan (s / q)) = q ∧ ρ * Real.sin (Real.arctan (s / q)) = s := by
  have r : 0 < √(1 + (s / q) ^ 2) := Real.sqrt_pos.2 (by positivity)
  refine ⟨q * √(1 + (s / q) ^ 2), by positivity, ?_, ?_⟩
  · rw [Real.cos_arctan]; field_simp
  · rw [Real.sin_arctan]; field_simp

theorem tan_half_mul_sin {t : ℝ} (h : Real.cos (t / 2) ≠ 0) : Real.tan (t / 2) * Real.sin t = 1 - Real.cos t := by
  have e1 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by rw [← Real.sin_two_mul]; congr 1; ring
  have e2 : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; congr 1; ring
  rw [e1, e2, Real.tan_eq_sin_div_cos]; field_simp
  linear_combination 2 * Real.sin_sq_add_cos_sq (t / 2)

/-- The planar facts: `q = 1 + h`. -/
theorem planar {α β h t : ℝ} (ad : Adm α β) (h0 : 0 < h) (h1 : Real.tan (β / 2) + h * (1 / Real.sin β) < t) (h2 : t < Real.tan (α / 2) - h * (Real.cos α / Real.sin α)) :
    (∀ θ, α ≤ θ → θ ≤ Real.pi - 7 * Real.pi / 180 → |(1 + h) * Real.cos θ + t * Real.sin θ| < 1) ∧
    (∀ θ, α / 2 ≤ θ → θ ≤ β → 1 + h < Real.cos θ + t * Real.sin θ) ∧
    (0 < Real.arctan (t / (1 + h)) ∧ Real.arctan (t / (1 + h)) < α / 2) ∧ 0 < Real.arctan t ∧ Real.arctan t < α / 2 := by
  have hπ := Real.pi_pos
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  obtain ⟨lt, low, high, w, d⟩ := ad
  have sa : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have ca : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have sb : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have ca2 : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have cb2 : 0 < Real.cos (β / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have t0 : 0.286 < t := by have : 0 < h * (1 / Real.sin β) := by positivity
                            linarith
  have tU : t < Real.tan (α / 2) := by have : 0 < h * (Real.cos α / Real.sin α) := by positivity
                                       linarith
  have hd : h ≤ 0.0363 := by
    have g : 0 < Real.cos α / Real.sin α + 1 / Real.sin β := by positivity
    refine le_of_mul_le_mul_right ?_ g
    linarith
  have at2 : Real.arctan (Real.tan (α / 2)) = α / 2 := Real.arctan_tan (by linarith) (by linarith)
  have φ' : Real.arctan t < α / 2 := by rw [← at2]; exact Real.arctan_strictMono tU
  have φ'0 : 0 < Real.arctan t := Real.arctan_pos.2 (by linarith)
  have φ0 : 0 < Real.arctan (t / (1 + h)) := Real.arctan_pos.2 (by positivity)
  have φ1 : Real.arctan (t / (1 + h)) < α / 2 :=
    lt_of_le_of_lt (Real.arctan_strictMono.monotone (div_le_self (by linarith) (by linarith))) φ'
  refine ⟨fun θ t1 t2 => ?_, fun θ t1 t2 => ?_, ⟨φ0, φ1⟩, φ'0, φ'⟩
  · obtain ⟨ρ, ρ0, e1, e2⟩ := polar (1 + h) t (by linarith)
    set φ := Real.arctan (t / (1 + h)) with hφ
    have ex : ∀ θ, (1 + h) * Real.cos θ + t * Real.sin θ = ρ * Real.cos (θ - φ) := fun θ => by
      rw [Real.cos_sub]; linear_combination (-Real.cos θ) * e1 - Real.sin θ * e2
    have up : ρ * Real.cos (θ - φ) ≤ ρ * Real.cos (α - φ) :=
      mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)) ρ0.le
    have lo : ρ * Real.cos (Real.pi - 7 * Real.pi / 180 - φ) ≤ ρ * Real.cos (θ - φ) :=
      mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)) ρ0.le
    rw [← ex, ← ex] at up lo
    rw [abs_lt]
    constructor
    · refine lt_of_lt_of_le ?_ lo
      rw [Real.cos_pi_sub, Real.sin_pi_sub]
      set ξ := 7 * Real.pi / 180 with hξ
      have x1 : 0.12217 < ξ := by rw [hξ]; linarith
      have x2 : ξ < 0.12218 := by rw [hξ]; linarith
      have c1 : Real.cos ξ ≤ 1 - ξ ^ 2 / 2 + ξ ^ 4 * (5 / 96) := by
        have := Real.cos_bound (x := ξ) (by rw [abs_of_pos (by linarith)]; linarith)
        rw [abs_of_pos (show 0 < ξ by linarith)] at this
        have := (abs_le.1 this).2
        linarith
      have s1 : ξ - ξ ^ 3 / 6 < Real.sin ξ := Real.sin_gt_sub_cube (by linarith)
      have c2 : Real.cos ξ ≤ 0.99256 := by
        have a1 : 0.12217 ^ 2 ≤ ξ ^ 2 := by gcongr
        have a2 : ξ ^ 4 ≤ 0.12218 ^ 4 := by gcongr
        norm_num at a1 a2 ⊢; linarith
      have s2 : 0.12186 ≤ Real.sin ξ := by
        have a2 : ξ ^ 3 ≤ 0.12218 ^ 3 := by gcongr
        norm_num at a2 ⊢; linarith
      have m1 : (1 + h) * Real.cos ξ ≤ 1.0363 * 0.99256 := by
        refine mul_le_mul (by linarith) c2 (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩) (by norm_num)
      have m2 : 0.286 * 0.12186 ≤ t * Real.sin ξ := mul_le_mul t0.le s2 (by norm_num) (by linarith)
      norm_num at m1 m2; linarith
    · refine lt_of_le_of_lt up ?_
      have k := tan_half_mul_sin ca2.ne'
      have : t * Real.sin α < (Real.tan (α / 2) - h * (Real.cos α / Real.sin α)) * Real.sin α := by gcongr
      rw [sub_mul, k, mul_assoc, div_mul_cancel₀ _ sa.ne'] at this
      linarith
  · obtain ⟨ρ, ρ0, e1, e2⟩ := polar 1 t one_pos
    rw [div_one] at e1 e2
    have ex : ∀ θ, Real.cos θ + t * Real.sin θ = ρ * Real.cos (θ - Real.arctan t) := fun θ => by
      rw [Real.cos_sub]; linear_combination (-Real.cos θ) * e1 - Real.sin θ * e2
    have lo : ρ * Real.cos (β - Real.arctan t) ≤ ρ * Real.cos (θ - Real.arctan t) :=
      mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)) ρ0.le
    rw [← ex, ← ex] at lo
    refine lt_of_lt_of_le ?_ lo
    have k := tan_half_mul_sin cb2.ne'
    have : (Real.tan (β / 2) + h * (1 / Real.sin β)) * Real.sin β < t * Real.sin β := by gcongr
    rw [add_mul, k, mul_assoc, one_div, inv_mul_cancel₀ sb.ne'] at this
    linarith

theorem strength_of {g : E} {u : V} (h : ∃ s : ℝ, s ≠ 0 ∧ x u = s • g) (ng : ‖g‖ = 1) (p : E) : strength x p u = ⟪p, g⟫_ℝ ^ 2 := by
  obtain ⟨s, s0, e⟩ := h
  unfold strength
  rw [e, real_inner_smul_right, norm_smul, ng, mul_one, Real.norm_eq_abs, sq_abs]; field_simp

theorem unit_cs {a b c : E} (F : Frame a b c) (t : ℝ) : ‖Real.cos t • b + Real.sin t • c‖ = 1 := (F.turn t).nb

/-- **Section 2**: in the region `y` is the only stronger neighbour of `v`, `y` has a stronger neighbour itself, and the pole is in the two gaps. -/
theorem region_facts {κ α β : ℝ} (Cv : Corner x v y w e z A A') {w' : V} (Cy : Corner x y v w' e' z' B B') (k1 : κ ^ 2 = 1) (kz : z = κ • z')
    (ad : Adm α β) (hA : α ≤ A) (hB : B ≤ β) (h2 : α ≤ 2 * B) (hA' : 7 * Real.pi / 180 ≤ A')
    (hp : p ∈ Region e' (κ • e) z' (Real.tan (α / 2)) (Real.tan (β / 2)) (Real.cos α / Real.sin α) (1 / Real.sin β)) :
    strength x p v < strength x p y ∧ (∀ u, ⟪x v, x u⟫_ℝ = 0 → u ≠ y → strength x p u < strength x p v) ∧ strength x p y < strength x p w' ∧
      (∃ ρ φ : ℝ, ρ ≠ 0 ∧ 0 < φ ∧ φ < A ∧ ⟪p, e⟫_ℝ = ρ * Real.cos φ ∧ ⟪p, z⟫_ℝ = ρ * Real.sin φ) ∧
      (∃ ρ φ : ℝ, ρ ≠ 0 ∧ 0 < φ ∧ φ < B ∧ ⟪p, e'⟫_ℝ = ρ * Real.cos φ ∧ ⟪p, z'⟫_ℝ = ρ * Real.sin φ) := by
  have k0 : κ ≠ 0 := by rintro rfl; norm_num at k1
  obtain ⟨h, t, r0, e1, e2, h0, h1, h3⟩ := hp
  set r := ⟪p, e'⟫_ℝ with hr
  rw [real_inner_smul_right] at e1
  have pe : ⟪p, e⟫_ℝ = κ * r * (1 + h) := by linear_combination κ * e1 - ⟪p, e⟫_ℝ * k1
  have pz : ⟪p, z⟫_ℝ = κ * r * t := by rw [kz, real_inner_smul_right, e2]; ring
  obtain ⟨f1, f2, ⟨f3, f4⟩, f5, f6⟩ := planar ad h0 h1 h3
  have sv : strength x p v = r ^ 2 := strength_of Cy.near Cy.frame.nb p
  have sy : strength x p y = r ^ 2 * (1 + h) ^ 2 := by rw [strength_of Cv.near Cv.frame.nb p, pe]; linear_combination r ^ 2 * (1 + h) ^ 2 * k1
  have r2 : 0 < r ^ 2 := by positivity
  have al := ad.low
  have al2 := ad.lt
  have hπ := Real.pi_pos
  refine ⟨?_, fun u o ne => ?_, ?_, ?_, ?_⟩
  · rw [sv, sy]
    have : 1 < (1 + h) ^ 2 := by nlinarith
    nlinarith
  · obtain ⟨θ, s, t1, t2, s0, hu⟩ := Cv.rest u o ne
    have g := f1 θ (hA.trans t1) (by linarith)
    rw [strength_of ⟨s, s0, hu⟩ (unit_cs Cv.frame θ) p, sv, inner_add_right, real_inner_smul_right, real_inner_smul_right, pe, pz]
    have g2 : ((1 + h) * Real.cos θ + t * Real.sin θ) ^ 2 < 1 := by rw [sq_lt_one_iff_abs_lt_one]; exact g
    calc (Real.cos θ * (κ * r * (1 + h)) + Real.sin θ * (κ * r * t)) ^ 2 = r ^ 2 * ((1 + h) * Real.cos θ + t * Real.sin θ) ^ 2 := by
          linear_combination r ^ 2 * ((1 + h) * Real.cos θ + t * Real.sin θ) ^ 2 * k1
      _ < r ^ 2 * 1 := by gcongr
      _ = r ^ 2 := mul_one _
  · have g := f2 B (by linarith) hB
    rw [strength_of Cy.far (unit_cs Cy.frame B) p, sy, inner_add_right, real_inner_smul_right, real_inner_smul_right, e2]
    calc r ^ 2 * (1 + h) ^ 2 < r ^ 2 * (Real.cos B + t * Real.sin B) ^ 2 := by gcongr
      _ = _ := by rw [← hr]; ring
  · obtain ⟨ρ, ρ0, c1, c2⟩ := polar (1 + h) t (by linarith)
    exact ⟨κ * r * ρ, _, mul_ne_zero (mul_ne_zero k0 r0) ρ0.ne', f3, by linarith, by rw [pe]; linear_combination (-κ * r) * c1, by rw [pz]; linear_combination (-κ * r) * c2⟩
  · obtain ⟨ρ, ρ0, c1, c2⟩ := polar 1 t one_pos
    rw [div_one] at c1 c2
    exact ⟨r * ρ, _, mul_ne_zero r0 ρ0.ne', f5, by linarith, by linear_combination (-r) * c1, by rw [e2]; linear_combination (-r) * c2⟩

/-- The two common normals agree up to sign. -/
theorem normals (Cv : Corner x v y w e z A A') {w' : V} (Cy : Corner x y v w' e' z' B B') : ⟪z, z'⟫_ℝ ^ 2 = 1 ∧ z = ⟪z, z'⟫_ℝ • z' ∧ Frame e' (⟪z, z'⟫_ℝ • e) z' := by
  obtain ⟨s, s0, hv⟩ := Cy.near
  obtain ⟨r, r0, hy⟩ := Cv.near
  have Fv := Cv.frame
  have Fy := Cy.frame
  have zv : ⟪x v, z⟫_ℝ = 0 := by
    have := Fv.ac; rw [real_inner_smul_left] at this
    refine (mul_eq_zero.1 this).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 ?_))
    rw [hv]; exact smul_ne_zero s0 fun h => by have := Fy.nb; rw [h, norm_zero] at this; exact zero_ne_one this
  have ev : ⟪x v, e⟫_ℝ = 0 := by
    have := Fv.ab; rw [real_inner_smul_left] at this
    refine (mul_eq_zero.1 this).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 ?_))
    rw [hv]; exact smul_ne_zero s0 fun h => by have := Fy.nb; rw [h, norm_zero] at this; exact zero_ne_one this
  rw [hv, real_inner_smul_left] at zv ev
  have zv := (mul_eq_zero.1 zv).resolve_left s0
  have ev := (mul_eq_zero.1 ev).resolve_left s0
  have yn : x y ≠ 0 := by rw [hy]; exact smul_ne_zero r0 fun h => by have := Fv.nb; rw [h, norm_zero] at this; exact zero_ne_one this
  have zy : ⟪e, z'⟫_ℝ = 0 := by
    have := Fy.ac; rw [real_inner_smul_left] at this
    have := (mul_eq_zero.1 this).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 yn))
    rw [hy, real_inner_smul_left] at this; exact (mul_eq_zero.1 this).resolve_left r0
  have F : Frame e' e z' := ⟨Fy.nb, Fv.nb, Fy.nc, ev, Fy.bc, zy⟩
  have ex : z = ⟪z, z'⟫_ℝ • z' := by
    have a1 : ⟪z, e'⟫_ℝ = 0 := by rw [real_inner_comm]; exact zv
    have a2 : ⟪z, e⟫_ℝ = 0 := by rw [real_inner_comm]; exact Fv.bc
    have h := F.norm_sq (z - ⟪z, z'⟫_ℝ • z')
    have b1 : ⟪z', e'⟫_ℝ = 0 := by rw [real_inner_comm]; exact F.ac
    have b2 : ⟪z', e⟫_ℝ = 0 := by rw [real_inner_comm]; exact F.bc
    simp only [inner_sub_left, real_inner_smul_left, a1, a2, b1, b2, real_inner_self_eq_norm_sq, F.nc] at h
    exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (by rw [h]; ring)))
  have k1 : ⟪z, z'⟫_ℝ ^ 2 = 1 := by
    have n := congrArg norm ex
    rw [norm_smul, Fv.nc, Fy.nc, mul_one, Real.norm_eq_abs] at n
    rw [← sq_abs, ← n]; norm_num
  refine ⟨k1, ex, Fy.nb, ?_, Fy.nc, by rw [real_inner_smul_right, ev, mul_zero], Fy.bc, by rw [real_inner_smul_left, zy, mul_zero]⟩
  rw [norm_smul, Fv.nb, mul_one, Real.norm_eq_abs, ← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, k1]; norm_num

end EdgeAdditions
