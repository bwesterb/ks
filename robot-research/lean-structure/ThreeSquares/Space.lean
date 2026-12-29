import ThreeSquares.Statement
import TriangleRules.Frame

/-! Proofs of parts 1 and 2. -/

open scoped InnerProductSpace

namespace ThreeSquares

open TriangleRules

/-! ### Unit vectors, cross product -/

noncomputable def nz (u : E) : E := ‖u‖⁻¹ • u

theorem norm_nz {u : E} (h : u ≠ 0) : ‖nz u‖ = 1 := by
  have : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 h
  simp [nz, norm_smul, this]

theorem inner_nz (u v : E) : ⟪nz u, nz v⟫_ℝ = ‖u‖⁻¹ * (‖v‖⁻¹ * ⟪u, v⟫_ℝ) := by
  rw [nz, nz, real_inner_smul_left, real_inner_smul_right]

theorem inner_nz_zero {u v : E} (h : ⟪u, v⟫_ℝ = 0) : ⟪nz u, nz v⟫_ℝ = 0 := by
  rw [inner_nz, h]; ring

theorem cosSq_nz (u v : E) : cosSq u v = ⟪nz u, nz v⟫_ℝ ^ 2 := by
  rw [inner_nz, cosSq, div_eq_mul_inv, mul_inv]; ring

theorem cosSq_eq_cos_angle (u v : E) : cosSq u v = Real.cos (InnerProductGeometry.angle u v) ^ 2 := by
  rw [InnerProductGeometry.cos_angle, cosSq, div_pow, mul_pow]

theorem cosSq_comm (u v : E) : cosSq u v = cosSq v u := by
  rw [cosSq, cosSq, real_inner_comm, mul_comm (‖u‖ ^ 2)]

theorem cosSq_nonneg (u v : E) : 0 ≤ cosSq u v := by unfold cosSq; positivity

theorem cosSq_le_one (u v : E) : cosSq u v ≤ 1 := by
  rw [cosSq_eq_cos_angle]; exact Real.cos_sq_le_one _

theorem cosSq_orth {u v : E} (h : ⟪u, v⟫_ℝ = 0) : cosSq u v = 0 := by simp [cosSq, h]

theorem IsBase.frame {a b c : E} (h : IsBase a b c) : IsFrame (nz a) (nz b) (nz c) :=
  ⟨norm_nz h.1, norm_nz h.2.1, norm_nz h.2.2.1, inner_nz_zero h.2.2.2.1,
    inner_nz_zero h.2.2.2.2.1, inner_nz_zero h.2.2.2.2.2⟩

/-- Cross product. -/
noncomputable def cr (a b : E) : E :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

theorem inner_cr_left (a b : E) : ⟪a, cr a b⟫_ℝ = 0 := by rw [inner_eq]; simp [cr]; ring
theorem inner_cr_right (a b : E) : ⟪b, cr a b⟫_ℝ = 0 := by rw [inner_eq]; simp [cr]; ring
theorem inner_cr_cr (a b c d : E) :
    ⟪cr a b, cr c d⟫_ℝ = ⟪a, c⟫_ℝ * ⟪b, d⟫_ℝ - ⟪a, d⟫_ℝ * ⟪b, c⟫_ℝ := by
  simp only [inner_eq]; simp [cr]; ring

theorem inner_self_one {a : E} (h : ‖a‖ = 1) : ⟪a, a⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, h]; norm_num

theorem norm_one_of {a : E} (h : ⟪a, a⟫_ℝ = 1) : ‖a‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg a) two_ne_zero).1 h

/-- Two orthonormal vectors and their cross product. -/
theorem frame_cr {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : ⟪a, b⟫_ℝ = 0) :
    IsFrame a b (cr a b) := by
  refine ⟨ha, hb, norm_one_of ?_, h, inner_cr_left a b, inner_cr_right a b⟩
  rw [inner_cr_cr, inner_self_one ha, inner_self_one hb, h]; ring

/-- Some nonzero vector is orthogonal to a given one. -/
theorem exists_perp (a : E) : ∃ b : E, b ≠ 0 ∧ ⟪a, b⟫_ℝ = 0 := by
  by_cases h : a 0 = 0 ∧ a 1 = 0
  · refine ⟨!₂[1, 0, 0], fun e => ?_, ?_⟩
    · have := congrArg (fun v : E => v 0) e; simp at this
    · rw [inner_eq]; simp [h.1]
  · refine ⟨!₂[a 1, -a 0, 0], fun e => h ⟨?_, ?_⟩, ?_⟩
    · have := congrArg (fun v : E => v 1) e; simpa using this
    · have := congrArg (fun v : E => v 0) e; simpa using this
    · rw [inner_eq]; simp; ring

/-! ### Part 1 -/

theorem unit_sq {a b c u : E} (h : IsFrame a b c) (hu : ‖u‖ = 1) :
    ⟪u, a⟫_ℝ ^ 2 + ⟪u, b⟫_ℝ ^ 2 + ⟪u, c⟫_ℝ ^ 2 = 1 := by
  have := h.inner u u
  rw [inner_self_one hu] at this; linear_combination -this

theorem baseSum : BaseSum := by
  intro a b c v h hv
  simp only [cosSq_nz]
  exact unit_sq h.frame (norm_nz hv)

/-- The sum is linear in each of `s, t, r`. -/
theorem corners {s t r : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) (hr : 0 ≤ r)
    (hr' : r ≤ 1) : s * t + (1 - s) * (1 - r) + (1 - t) * r ≤ 1 := by
  -- 1 - sum = s (1 - t) (1 - r) + (1 - s) t r
  have h1 := mul_nonneg (mul_nonneg hs (sub_nonneg.2 ht')) (sub_nonneg.2 hr')
  have h2 := mul_nonneg (mul_nonneg (sub_nonneg.2 hs') ht) hr
  nlinarith

theorem threeSquares : ThreeSquaresRule := by
  intro a b c u v w h hu hv hw ua vb wc
  have F := h.frame
  have U := unit_sq F (norm_nz hu)
  have V := unit_sq F (norm_nz hv)
  have W := unit_sq F (norm_nz hw)
  simp only [cosSq_nz]
  rw [F.inner (nz u) (nz v), F.inner (nz u) (nz w), F.inner (nz v) (nz w)]
  rw [inner_nz_zero ua] at U ⊢
  rw [inner_nz_zero vb] at V ⊢
  rw [inner_nz_zero wc] at W ⊢
  generalize ⟪nz u, nz b⟫_ℝ = u2 at *
  generalize ⟪nz u, nz c⟫_ℝ = u3 at *
  generalize ⟪nz v, nz a⟫_ℝ = v1 at *
  generalize ⟪nz v, nz c⟫_ℝ = v3 at *
  generalize ⟪nz w, nz a⟫_ℝ = w1 at *
  generalize ⟪nz w, nz b⟫_ℝ = w2 at *
  have eu : u2 ^ 2 = 1 - u3 ^ 2 := by linarith
  have ev : v1 ^ 2 = 1 - v3 ^ 2 := by linarith
  have ew : w2 ^ 2 = 1 - w1 ^ 2 := by linarith
  have := corners (sq_nonneg u3) (by nlinarith [sq_nonneg u2]) (sq_nonneg v3)
    (by nlinarith [sq_nonneg v1]) (sq_nonneg w1) (by nlinarith [sq_nonneg w2])
  calc _ = u3 ^ 2 * v3 ^ 2 + u2 ^ 2 * w2 ^ 2 + v1 ^ 2 * w1 ^ 2 := by ring
    _ ≤ 1 := by rw [eu, ev, ew]; exact this

theorem pathRule : PathRule := by
  intro p a b q hp ha hb hq pa ab bq
  have F := frame_cr (norm_nz ha) (norm_nz hb) (inner_nz_zero ab)
  have P := unit_sq F (norm_nz hp)
  have Q := unit_sq F (norm_nz hq)
  simp only [cosSq_nz]
  rw [real_inner_comm (nz q) (nz a), F.inner (nz p) (nz q)]
  have qb : ⟪nz q, nz b⟫_ℝ = 0 := inner_nz_zero (by rw [real_inner_comm]; exact bq)
  rw [inner_nz_zero pa] at P ⊢
  rw [qb] at Q ⊢
  generalize ⟪nz p, nz b⟫_ℝ = p2 at *
  generalize ⟪nz p, cr (nz a) (nz b)⟫_ℝ = p3 at *
  generalize ⟪nz q, nz a⟫_ℝ = q1 at *
  generalize ⟪nz q, cr (nz a) (nz b)⟫_ℝ = q3 at *
  -- sum - 1 = p2² q1²
  have e1 : p3 ^ 2 = 1 - p2 ^ 2 := by linarith
  have e2 : q3 ^ 2 = 1 - q1 ^ 2 := by linarith
  have : (0 * q1 + p2 * 0 + p3 * q3) ^ 2 = (1 - p2 ^ 2) * (1 - q1 ^ 2) := by
    rw [← e1, ← e2]; ring
  rw [this]
  nlinarith [mul_nonneg (sq_nonneg p2) (sq_nonneg q1)]

/-! ### Part 2 -/

/-- If a base fits, `1 - x² - y² - z² - 2xyz` is a square. -/
theorem fits_square {p q r s t u : ℝ} (h1 : p ^ 2 + q ^ 2 = 1) (h2 : r ^ 2 + s ^ 2 = 1)
    (h3 : t ^ 2 + u ^ 2 = 1) :
    1 - ((q * s) ^ 2 + (p * u) ^ 2 + (r * t) ^ 2 + 2 * ((q * s) * (p * u) * (r * t)))
      = (r * q * u - p * s * t) ^ 2 := by
  have e1 : q ^ 2 = 1 - p ^ 2 := by linarith
  have e2 : s ^ 2 = 1 - r ^ 2 := by linarith
  have e3 : u ^ 2 = 1 - t ^ 2 := by linarith
  have : 1 - (q ^ 2 * s ^ 2 + p ^ 2 * u ^ 2 + r ^ 2 * t ^ 2)
      = r ^ 2 * q ^ 2 * u ^ 2 + p ^ 2 * s ^ 2 * t ^ 2 := by rw [e1, e2, e3]; ring
  linear_combination this

/-- A nonzero zero of a binary quadratic form with nonnegative discriminant. -/
theorem exists_zero {A B C : ℝ} (h : 0 ≤ B ^ 2 - 4 * A * C) :
    ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧ A * s ^ 2 + B * s * t + C * t ^ 2 = 0 := by
  by_cases hA : A = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by rw [hA]; ring⟩
  · refine ⟨-B + √(B ^ 2 - 4 * A * C), 2 * A, Or.inr (mul_ne_zero two_ne_zero hA), ?_⟩
    linear_combination A * Real.sq_sqrt h

/-- From a vector `a` on which the quadratic form vanishes to a base. -/
theorem fits_of_zero {w₁ w₂ w₃ a : E} (ha : a ≠ 0) (h1 : ⟪a, w₁⟫_ℝ = 0)
    (h : ⟪a, a⟫_ℝ * ⟪w₂, w₃⟫_ℝ = ⟪a, w₂⟫_ℝ * ⟪a, w₃⟫_ℝ) : Fits w₁ w₂ w₃ := by
  have naa : ⟪a, a⟫_ℝ ≠ 0 := inner_self_ne_zero.2 ha
  -- `cr a w = 0` makes everything orthogonal to `a` orthogonal to `w`
  have par : ∀ {w d : E}, cr a w = 0 → ⟪a, d⟫_ℝ = 0 → ⟪d, w⟫_ℝ = 0 := by
    intro w d hw hd
    have := inner_cr_cr a w a d
    rw [hw, inner_zero_left, hd, zero_mul, sub_zero, real_inner_comm d w] at this
    exact (mul_eq_zero.1 this.symm).resolve_left naa
  -- the third vector of a base
  have third : ∀ {d : E}, d ≠ 0 → ⟪a, d⟫_ℝ = 0 → cr a d ≠ 0 := by
    intro d hd had h0
    exact hd (inner_self_eq_zero.1 (par h0 had))
  have sw : ∀ u v : E, ⟪cr u v, v⟫_ℝ = 0 := fun u v => by
    rw [real_inner_comm]; exact inner_cr_right u v
  by_cases h2 : cr a w₂ = 0
  · obtain ⟨c, hc, ac, cw⟩ : ∃ c : E, c ≠ 0 ∧ ⟪a, c⟫_ℝ = 0 ∧ ⟪c, w₃⟫_ℝ = 0 := by
      by_cases h3 : cr a w₃ = 0
      · obtain ⟨c, hc, ac⟩ := exists_perp a
        exact ⟨c, hc, ac, par h3 ac⟩
      · exact ⟨_, h3, inner_cr_left _ _, sw _ _⟩
    exact ⟨a, cr a c, c, ⟨ha, third hc ac, hc, inner_cr_left _ _, ac, sw _ _⟩, h1,
      par h2 (inner_cr_left _ _), cw⟩
  · by_cases h3 : cr a w₃ = 0
    · refine ⟨a, cr a w₂, cr a (cr a w₂), ⟨ha, h2, third h2 (inner_cr_left _ _),
        inner_cr_left _ _, inner_cr_left _ _, inner_cr_right _ _⟩, h1, sw _ _,
        par h3 (inner_cr_left _ _)⟩
    · refine ⟨a, cr a w₂, cr a w₃, ⟨ha, h2, h3, inner_cr_left _ _, inner_cr_left _ _, ?_⟩, h1,
        sw _ _, sw _ _⟩
      rw [inner_cr_cr, h, real_inner_comm a w₂]; ring

theorem baseFits : BaseFits := by
  intro w₁ w₂ w₃ n1 n2 n3
  constructor
  · rintro ⟨a, b, c, h, h1, h2, h3⟩
    have F := h.frame
    have z : ∀ {a w : E}, ⟪a, w⟫_ℝ = 0 → ⟪w, nz a⟫_ℝ = 0 := by
      intro a w h
      rw [nz, real_inner_smul_right, real_inner_comm, h, mul_zero]
    have U := unit_sq F n1
    have V := unit_sq F n2
    have W := unit_sq F n3
    rw [F.inner w₁ w₂, F.inner w₁ w₃, F.inner w₂ w₃]
    rw [z h1] at U ⊢
    rw [z h2] at V ⊢
    rw [z h3] at W ⊢
    have := fits_square (p := ⟪w₁, nz b⟫_ℝ) (q := ⟪w₁, nz c⟫_ℝ) (r := ⟪w₂, nz a⟫_ℝ)
      (s := ⟪w₂, nz c⟫_ℝ) (t := ⟪w₃, nz a⟫_ℝ) (u := ⟪w₃, nz b⟫_ℝ)
      (by linarith) (by linarith) (by linarith)
    have sq := sq_nonneg (⟪w₂, nz a⟫_ℝ * ⟪w₁, nz c⟫_ℝ * ⟪w₃, nz b⟫_ℝ
      - ⟪w₁, nz b⟫_ℝ * ⟪w₂, nz c⟫_ℝ * ⟪w₃, nz a⟫_ℝ)
    rw [← this] at sq
    linear_combination sq
  · intro h
    obtain ⟨e', he', we'⟩ := exists_perp w₁
    have ne := norm_nz he'
    have we : ⟪w₁, nz e'⟫_ℝ = 0 := by rw [nz, real_inner_smul_right, we', mul_zero]
    generalize nz e' = e at ne we
    have F := frame_cr n1 ne we
    generalize cr w₁ e = f at F
    obtain ⟨-, -, nf, -, wf, ef⟩ := F
    have F : IsFrame w₁ e f := ⟨n1, ne, nf, we, wf, ef⟩
    have V := unit_sq F n2
    have W := unit_sq F n3
    have I := F.inner w₂ w₃
    rw [real_inner_comm w₂ w₁, real_inner_comm w₃ w₁] at h
    have fe : ⟪f, e⟫_ℝ = 0 := by rw [real_inner_comm]; exact ef
    obtain ⟨s, t, hst, h0⟩ := exists_zero
      (A := ⟪w₂, w₃⟫_ℝ - ⟪w₂, e⟫_ℝ * ⟪w₃, e⟫_ℝ)
      (B := -(⟪w₂, e⟫_ℝ * ⟪w₃, f⟫_ℝ + ⟪w₂, f⟫_ℝ * ⟪w₃, e⟫_ℝ))
      (C := ⟪w₂, w₃⟫_ℝ - ⟪w₂, f⟫_ℝ * ⟪w₃, f⟫_ℝ) (by
        rw [I] at h ⊢
        generalize ⟪w₂, w₁⟫_ℝ = x at *
        generalize ⟪w₃, w₁⟫_ℝ = y at *
        generalize ⟪w₂, e⟫_ℝ = α at *
        generalize ⟪w₂, f⟫_ℝ = β at *
        generalize ⟪w₃, e⟫_ℝ = γ at *
        generalize ⟪w₃, f⟫_ℝ = δ at *
        -- the discriminant is `1 - x² - y² - z² - 2xyz`
        have key : (-(α * δ + β * γ)) ^ 2 - 4 * (x * y + α * γ + β * δ - α * γ)
            * (x * y + α * γ + β * δ - β * δ)
            = 1 - (x ^ 2 + y ^ 2 + (x * y + α * γ + β * δ) ^ 2
              + 2 * (x * y * (x * y + α * γ + β * δ))) := by
          linear_combination (γ ^ 2 + δ ^ 2) * V + (1 - x ^ 2) * W
        rw [key]; linarith)
    have ea : ∀ w : E, ⟪s • e + t • f, w⟫_ℝ = s * ⟪w, e⟫_ℝ + t * ⟪w, f⟫_ℝ := by
      intro w
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm w e,
        real_inner_comm w f]
    have aa : ⟪s • e + t • f, s • e + t • f⟫_ℝ = s ^ 2 + t ^ 2 := by
      rw [ea, inner_add_left, inner_add_left]
      simp only [real_inner_smul_left, inner_self_one ne, inner_self_one nf, ef, fe]; ring
    refine fits_of_zero (a := s • e + t • f) (fun hz => ?_) ?_ ?_
    · rw [hz, inner_zero_left] at aa
      rcases hst with hs | hs
      · have := pow_pos (abs_pos.2 hs) 2; rw [sq_abs] at this; nlinarith [sq_nonneg t]
      · have := pow_pos (abs_pos.2 hs) 2; rw [sq_abs] at this; nlinarith [sq_nonneg s]
    · rw [ea, we, wf]; ring
    · rw [aa, ea, ea]; linear_combination h0

/-- Gram determinant: with the other sign the inequality always holds. -/
theorem gram (w₁ w₂ w₃ : E) (n1 : ‖w₁‖ = 1) (n2 : ‖w₂‖ = 1) (n3 : ‖w₃‖ = 1) :
    ⟪w₁, w₂⟫_ℝ ^ 2 + ⟪w₁, w₃⟫_ℝ ^ 2 + ⟪w₂, w₃⟫_ℝ ^ 2
      - 2 * (⟪w₁, w₂⟫_ℝ * ⟪w₁, w₃⟫_ℝ * ⟪w₂, w₃⟫_ℝ) ≤ 1 := by
  have e1 := inner_self_one n1
  have e2 := inner_self_one n2
  have e3 := inner_self_one n3
  have hd := sq_nonneg ⟪w₁, cr w₂ w₃⟫_ℝ
  have : ⟪w₁, cr w₂ w₃⟫_ℝ ^ 2 = ⟪w₁, w₁⟫_ℝ * ⟪w₂, w₂⟫_ℝ * ⟪w₃, w₃⟫_ℝ
      + 2 * (⟪w₁, w₂⟫_ℝ * ⟪w₁, w₃⟫_ℝ * ⟪w₂, w₃⟫_ℝ) - ⟪w₁, w₁⟫_ℝ * ⟪w₂, w₃⟫_ℝ ^ 2
      - ⟪w₂, w₂⟫_ℝ * ⟪w₁, w₃⟫_ℝ ^ 2 - ⟪w₃, w₃⟫_ℝ * ⟪w₁, w₂⟫_ℝ ^ 2 := by
    simp only [inner_eq]; simp [cr]; ring
  rw [this, e1, e2, e3] at hd
  linarith

theorem baseFitsAlways : BaseFitsAlways := by
  intro w₁ w₂ w₃ n1 n2 n3 h
  rw [baseFits w₁ w₂ w₃ n1 n2 n3]
  have := gram w₁ w₂ w₃ n1 n2 n3
  linarith

theorem baseFitsAngles : BaseFitsAngles := by
  intro w₁ w₂ w₃ n1 n2 n3 hx hy hz
  rw [baseFits w₁ w₂ w₃ n1 n2 n3]
  have cx := InnerProductGeometry.cos_angle w₁ w₂
  have cy := InnerProductGeometry.cos_angle w₁ w₃
  have cz := InnerProductGeometry.cos_angle w₂ w₃
  rw [n1, n2, mul_one, div_one] at cx
  rw [n1, n3, mul_one, div_one] at cy
  rw [n2, n3, mul_one, div_one] at cz
  have px := InnerProductGeometry.angle_nonneg w₁ w₂
  have py := InnerProductGeometry.angle_nonneg w₁ w₃
  have pz := InnerProductGeometry.angle_nonneg w₂ w₃
  have ax : InnerProductGeometry.angle w₁ w₂ < Real.pi / 2 := by
    by_contra hn
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hn)
      (by linarith [InnerProductGeometry.angle_le_pi w₁ w₂, Real.pi_pos])
    linarith
  have ay : InnerProductGeometry.angle w₁ w₃ < Real.pi / 2 := by
    by_contra hn
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hn)
      (by linarith [InnerProductGeometry.angle_le_pi w₁ w₃, Real.pi_pos])
    linarith
  have qz := InnerProductGeometry.angle_le_pi w₂ w₃
  rw [← cx] at hx ⊢
  rw [← cy] at hy ⊢
  rw [← cz] at hz ⊢
  generalize InnerProductGeometry.angle w₁ w₂ = α at *
  generalize InnerProductGeometry.angle w₁ w₃ = β at *
  generalize InnerProductGeometry.angle w₂ w₃ = γ at *
  have sα := Real.sin_nonneg_of_nonneg_of_le_pi px (by linarith)
  have sβ := Real.sin_nonneg_of_nonneg_of_le_pi py (by linarith)
  -- both sides say `cos γ ≤ cos (π - (α + β)) = sin α sin β - cos α cos β`
  have h1 : Real.pi ≤ α + β + γ ↔ Real.cos γ ≤ Real.cos (Real.pi - (α + β)) := by
    rw [Real.strictAntiOn_cos.le_iff_ge ⟨pz, qz⟩ ⟨by linarith, by linarith⟩]
    constructor <;> intro h <;> linarith
  rw [h1, Real.cos_pi_sub, Real.cos_add]
  have e1 := Real.sin_sq_add_cos_sq α
  have e2 := Real.sin_sq_add_cos_sq β
  have h2 : Real.cos γ ≤ -(Real.cos α * Real.cos β - Real.sin α * Real.sin β) ↔
      Real.cos γ + Real.cos α * Real.cos β ≤ Real.sin α * Real.sin β := by
    constructor <;> intro h <;> linarith
  rw [h2, ← pow_le_pow_iff_left₀ (by positivity) (mul_nonneg sα sβ) two_ne_zero, mul_pow (Real.sin α),
    show Real.sin α ^ 2 = 1 - Real.cos α ^ 2 by linarith,
    show Real.sin β ^ 2 = 1 - Real.cos β ^ 2 by linarith]
  constructor <;> intro h <;> linarith

end ThreeSquares
