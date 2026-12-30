import Independent.Cylinder

/-!
# The constant for two neighbours (note 002), by slices along the other axis

`z, x, y` a base, `a ⟂ x`, `b ⟂ y`.  The text slices along `z`, the ray the two caps have in common, and has to
optimise over the position of `a` and `b`.  Here a direction `p` with `|⟪p,y⟫| ≤ |⟪p,x⟫|` is given by its height
along `x`.  The circle at height `t` meets the gap in arcs of length `π/2 - al t - lo t`, and the cap of `a` in arcs of
length `2 al t`, WHEREVER `a` is on the circle orthogonal to `x`.  So the smaller of the two is a bound for
all positions, and no optimisation is needed.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace Independent

open TriangleRules (E)
open StarBases Polygon CapRule

lemma cos_al {t : ℝ} (h : 2 * t ^ 2 ≤ 1) : Real.cos (al t) = 1 / √(2 * (1 - t ^ 2)) := by
  unfold al
  rw [Real.cos_arctan, Real.sq_sqrt (by linarith)]; congr 2; ring

lemma cos_lo {t : ℝ} (ht0 : 0 < t) (h : 2 * t ^ 2 ≤ 1) : Real.cos (lo t) = t / √(1 - t ^ 2) := by
  unfold lo
  rw [Real.cos_arctan, div_pow, Real.sq_sqrt (by linarith), show 1 + (1 - 2 * t ^ 2) / t ^ 2 = (1 - t ^ 2) / t ^ 2 by
    field_simp; ring, Real.sqrt_div' _ (sq_nonneg t), Real.sqrt_sq ht0.le, one_div_div]

lemma al_nonneg (t : ℝ) : 0 ≤ al t := Real.arctan_nonneg.2 (Real.sqrt_nonneg _)
lemma al_lt (t : ℝ) : al t < Real.pi / 2 := Real.arctan_lt_pi_div_two _
lemma lo_lt (t : ℝ) : lo t < Real.pi / 2 := Real.arctan_lt_pi_div_two _
lemma lo_nonneg {t : ℝ} (h : 0 ≤ t) : 0 ≤ lo t := Real.arctan_nonneg.2 (div_nonneg (Real.sqrt_nonneg _) h)

lemma measurable_al : Measurable al := by unfold al; fun_prop
lemma measurable_lo : Measurable lo := by unfold lo; fun_prop

lemma inv_sqrt_two_sq : (1 / √2) ^ 2 = (1:ℝ) / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma half_le_inv : (1:ℝ) / 2 ≤ 1 / √2 := by
  rw [← sq_le_sq₀ (by norm_num) (by positivity), inv_sqrt_two_sq]; norm_num

/-- `al + lo ≤ π/2` from height `1/2` on. -/
lemma add_le {t : ℝ} (h : 1 / 2 ≤ t) : al t + lo t ≤ Real.pi / 2 := by
  have t0 : 0 < t := by linarith
  by_cases w0 : √(1 - 2 * t ^ 2) = 0
  · unfold al lo; rw [w0]; simp; positivity
  have wp : 0 < √(1 - 2 * t ^ 2) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm w0)
  have w1 := Real.sq_sqrt (Real.sqrt_pos.1 wp).le
  have : al t ≤ Real.arctan ((√(1 - 2 * t ^ 2) / t)⁻¹) := by
    unfold al
    refine Real.arctan_mono ?_
    rw [inv_div, le_div_iff₀ wp]; nlinarith
  rw [Real.arctan_inv_of_pos (by positivity)] at this
  unfold lo; linarith

/-- The width of a slice. -/
noncomputable def width (t : ℝ) : ℝ := min (Real.pi / 2 - al t - lo t) (2 * al t)

lemma width_cont : ContinuousOn width (Icc (1 / 2) (1 / √2)) := by
  have h : ContinuousOn lo (Icc (1 / 2) (1 / √2)) := by
    unfold lo
    refine Real.continuous_arctan.comp_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_)
    linarith [ht.1]
  have h' : Continuous al := by unfold al; fun_prop
  have h1 : ContinuousOn (fun t => Real.pi / 2 - al t - lo t) (Icc (1 / 2) (1 / √2)) :=
    (continuousOn_const.sub h'.continuousOn).sub h
  exact ContinuousOn.inf h1 (continuousOn_const.mul h'.continuousOn)

lemma width_nonneg {t : ℝ} (h : 1 / 2 ≤ t) : 0 ≤ width t :=
  le_min (by linarith [add_le h]) (by linarith [al_nonneg t])

/-- Polar form of the two last coordinates. -/
lemma polar_an {a b c : E} (h : Frame a b c) {p : E} (hp : p ≠ 0) :
    ⟪p, b⟫_ℝ = ‖p‖ * √(1 - ht a p ^ 2) * Real.cos (an b c p) ∧
      ⟪p, c⟫_ℝ = ‖p‖ * √(1 - ht a p ^ 2) * Real.sin (an b c p) := by
  have np := norm_pos_iff.2 hp
  have e : ‖p‖ * √(1 - ht a p ^ 2) = ‖(⟨⟪p, b⟫_ℝ, ⟪p, c⟫_ℝ⟩ : ℂ)‖ := by
    rw [← sq_eq_sq₀ (by positivity) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply, mul_pow]
    have n1 := h.norm_sq p
    have : 1 - ht a p ^ 2 = (⟪p, b⟫_ℝ ^ 2 + ⟪p, c⟫_ℝ ^ 2) / ‖p‖ ^ 2 := by
      unfold ht; rw [div_pow]; field_simp; linarith
    rw [this, Real.sq_sqrt (by positivity)]; field_simp
  rw [e]; unfold an
  exact ⟨(Complex.norm_mul_cos_arg (⟨⟪p, b⟫_ℝ, ⟪p, c⟫_ℝ⟩ : ℂ)).symm,
    (Complex.norm_mul_sin_arg (⟨⟪p, b⟫_ℝ, ⟪p, c⟫_ℝ⟩ : ℂ)).symm⟩

/-- One wedge: a sixteenth of the sphere. -/
lemma wedge {a b c : E} (h : Frame a b c) {φ : ℝ} (φ0 : 0 ≤ φ) (φ1 : φ ≤ Real.pi / 2) :
    sh {p | (0 < ⟪p, a⟫_ℝ ∧ 0 < ⟪p, b⟫_ℝ ∧ 0 < ⟪p, c⟫_ℝ) ∧ ⟪p, b⟫_ℝ ≤ ⟪p, a⟫_ℝ ∧
      2 * ⟪p, a⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 ∧ 2 * ⟪p, c⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 ∧
      ‖p‖ ^ 2 < 2 * (⟪p, b⟫_ℝ * Real.cos φ + ⟪p, c⟫_ℝ * Real.sin φ) ^ 2} ≤ hx / 4 := by
  have hπ := Real.pi_pos
  refine (sh_between h (l := fun t => max (lo t) (φ - al t)) (u := fun t => min (Real.pi / 2 - al t) (φ + al t))
    (w := width) half_le_inv (measurable_lo.max (measurable_const.sub measurable_al))
    ((measurable_const.sub measurable_al).min (measurable_const.add measurable_al)) width_cont
    (fun t ht => width_nonneg ht.1) (fun t ht => ?_) ?_).trans (le_of_eq ?_)
  · refine le_min ?_ ?_
    · linarith [min_le_left (Real.pi / 2 - al t) (φ + al t), le_max_left (lo t) (φ - al t)]
    · linarith [min_le_right (Real.pi / 2 - al t) (φ + al t), le_max_right (lo t) (φ - al t)]
  · rintro p ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩
    have p0 : p ≠ 0 := by rintro rfl; simp at h1
    have np := norm_pos_iff.2 p0
    have n1 := h.norm_sq p
    obtain ⟨e1, e2⟩ := polar_an h p0
    have ea : ⟪p, a⟫_ℝ = ‖p‖ * ht a p := by unfold ht; field_simp
    have t0 : 0 < ht a p := div_pos h1 np
    have q1 : ht a p ∈ Icc (1 / 2) (1 / √2) := by
      constructor
      · have : (1 / 2 * ‖p‖) ^ 2 ≤ ⟪p, a⟫_ℝ ^ 2 := by nlinarith
        have := (sq_le_sq₀ (by positivity) h1.le).1 this
        unfold ht; rwa [le_div_iff₀ np]
      · rw [← sq_le_sq₀ t0.le (by positivity), inv_sqrt_two_sq]
        rw [ea, mul_pow] at h5
        have : 0 < ‖p‖ ^ 2 := by positivity
        nlinarith
    set t := ht a p with ht'
    set η := an b c p with hη
    have t2 : 2 * t ^ 2 ≤ 1 := by
      have := (sq_le_sq₀ t0.le (by positivity)).2 q1.2
      rw [inv_sqrt_two_sq] at this; linarith
    set ρ := √(1 - t ^ 2) with hρ
    have ρ0 : 0 < ρ := Real.sqrt_pos.2 (by linarith)
    have cη : 0 < Real.cos η := by rw [e1] at h2; exact (mul_pos_iff_of_pos_left (by positivity)).1 h2
    have sη : 0 < Real.sin η := by rw [e2] at h3; exact (mul_pos_iff_of_pos_left (by positivity)).1 h3
    have η0 : 0 ≤ η := by
      by_contra hn
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_le.1 hn).le (Complex.neg_pi_lt_arg _).le
      linarith
    have η1 : η ≤ Real.pi / 2 := by
      by_contra hn
      have := Real.cos_nonpos_of_pi_div_two_le_of_le (not_le.1 hn).le (by linarith [Complex.arg_le_pi (⟨⟪p, b⟫_ℝ, ⟪p, c⟫_ℝ⟩ : ℂ), show η = Complex.arg (⟨⟪p, b⟫_ℝ, ⟪p, c⟫_ℝ⟩ : ℂ) from rfl])
      linarith
    have ca : Real.cos (al t) = 1 / (√2 * ρ) := by rw [cos_al t2, Real.sqrt_mul (by norm_num)]
    have a0 := al_nonneg t
    have a1 := al_lt t
    -- `lo ≤ η`
    have c1 : lo t ≤ η := by
      by_contra hn
      have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two η0 (lo_lt t).le (not_le.1 hn)
      rw [cos_lo t0 t2, div_lt_iff₀ ρ0] at this
      rw [e1, ea] at h4
      nlinarith
    -- `η ≤ π/2 - al`
    have r2 : 0 < √2 := by positivity
    have s2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have c2 : η ≤ Real.pi / 2 - al t := by
      by_contra hn
      have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (x := Real.pi / 2 - η) (by linarith) a1.le (by linarith)
      rw [Real.cos_pi_div_two_sub, ca, div_lt_iff₀ (by positivity)] at this
      rw [e2] at h6
      have k : (1:ℝ) < (Real.sin η * (√2 * ρ)) ^ 2 := one_lt_pow₀ this two_ne_zero
      have : 0 < ‖p‖ ^ 2 := by positivity
      have : 2 * (‖p‖ * ρ * Real.sin η) ^ 2 = ‖p‖ ^ 2 * (Real.sin η * (√2 * ρ)) ^ 2 := by
        linear_combination -(‖p‖ * ρ * Real.sin η) ^ 2 * s2
      nlinarith
    -- the cap
    have c3 : |η - φ| ≤ al t := by
      by_contra hn
      have b1 : |η - φ| ≤ Real.pi / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two a0 b1 (not_le.1 hn)
      rw [Real.cos_abs, ca, lt_div_iff₀ (by positivity)] at this
      have k0 : 0 ≤ Real.cos (η - φ) := by
        rw [← Real.cos_abs]; exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg (η - φ)], b1⟩
      have e3 : ⟪p, b⟫_ℝ * Real.cos φ + ⟪p, c⟫_ℝ * Real.sin φ = ‖p‖ * ρ * Real.cos (η - φ) := by
        rw [e1, e2, Real.cos_sub]; ring
      rw [e3] at h7
      have k : (Real.cos (η - φ) * (√2 * ρ)) ^ 2 < 1 := pow_lt_one₀ (by positivity) this two_ne_zero
      have : 0 < ‖p‖ ^ 2 := by positivity
      have : 2 * (‖p‖ * ρ * Real.cos (η - φ)) ^ 2 = ‖p‖ ^ 2 * (Real.cos (η - φ) * (√2 * ρ)) ^ 2 := by
        linear_combination -(‖p‖ * ρ * Real.cos (η - φ)) ^ 2 * s2
      nlinarith
    have c4 := abs_le.1 c3
    exact ⟨h1, q1, max_le c1 (by linarith [c4.1]), le_min c2 (by linarith [c4.2])⟩
  · unfold hx width; field_simp

/-- A sign. -/
lemma sign_split (s : ℝ) (hs : s ≠ 0) : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 < e * s := by
  rcases lt_or_gt_of_ne hs with h | h
  · exact ⟨-1, Or.inr rfl, by linarith⟩
  · exact ⟨1, Or.inl rfl, by linarith⟩

/-- The half `|⟪p,y⟫| ≤ |⟪p,x⟫|` of the region. -/
lemma half_region {z x y a b : E} (nz : ‖z‖ = 1) (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (na : ‖a‖ = 1) (nb : ‖b‖ = 1)
    (zx : ⟪z, x⟫_ℝ = 0) (zy : ⟪z, y⟫_ℝ = 0) (xy : ⟪x, y⟫_ℝ = 0) (ax : ⟪a, x⟫_ℝ = 0) (by' : ⟪b, y⟫_ℝ = 0) :
    sh {p | p ∈ gap z x y ∩ cap a ∩ cap b ∧ ⟪p, y⟫_ℝ ^ 2 ≤ ⟪p, x⟫_ℝ ^ 2} ≤ hx / 2 := by
  have xz : ⟪x, z⟫_ℝ = 0 := by rw [real_inner_comm]; exact zx
  have yz : ⟪y, z⟫_ℝ = 0 := by rw [real_inner_comm]; exact zy
  have yx : ⟪y, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact xy
  have hx0 : 0 ≤ hx := by
    have := (sh_nonneg _).trans (wedge ⟨nx, ny, nz, xy, xz, yz⟩ (φ := 0) le_rfl (by positivity)); linarith
  set R := {p | p ∈ gap z x y ∩ cap a ∩ cap b ∧ ⟪p, y⟫_ℝ ^ 2 ≤ ⟪p, x⟫_ℝ ^ 2} with hR
  have sg : ∀ p ∈ R, 0 < (⟪p, z⟫_ℝ * ⟪p, y⟫_ℝ) * (⟪a, z⟫_ℝ * ⟪a, y⟫_ℝ) ∧
      0 < (⟪p, z⟫_ℝ * ⟪p, x⟫_ℝ) * (⟪b, z⟫_ℝ * ⟪b, x⟫_ℝ) := by
    rintro p ⟨⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩, -⟩
    exact ⟨sign_rule nx nz ny na xz xy zy ax h1 h3 h4, sign_rule ny nz nx nb yz yx zx by' h1 h2 h5⟩
  by_cases hA : ⟪a, z⟫_ℝ * ⟪a, y⟫_ℝ = 0
  · have : R = ∅ := eq_empty_of_forall_notMem fun p hp => by have := (sg p hp).1; rw [hA] at this; simp at this
    rw [this]; simp only [sh, measureReal_empty, zero_div]; linarith
  by_cases hB : ⟪b, z⟫_ℝ * ⟪b, x⟫_ℝ = 0
  · have : R = ∅ := eq_empty_of_forall_notMem fun p hp => by have := (sg p hp).2; rw [hB] at this; simp at this
    rw [this]; simp only [sh, measureReal_empty, zero_div]; linarith
  obtain ⟨e, he, e0⟩ := sign_split _ hA
  obtain ⟨d, hd, d0⟩ := sign_split _ hB
  have e2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have d2 : d * d = 1 := by rcases hd with rfl | rfl <;> norm_num
  have ne' : ‖e‖ = 1 := by rcases he with rfl | rfl <;> simp
  have nd : ‖d‖ = 1 := by rcases hd with rfl | rfl <;> simp
  -- the frame in which the region has positive coordinates
  have fr : Frame x ((e * d) • y) (d • z) := ⟨nx, by rw [norm_smul, norm_mul, ne', nd, ny]; norm_num,
    by rw [norm_smul, nd, nz]; norm_num, by simp [inner_smul_right, xy], by simp [inner_smul_right, xz],
    by simp [inner_smul_left, inner_smul_right, yz]⟩
  obtain ⟨g, hg, g0⟩ := sign_split (⟪a, d • z⟫_ℝ) (by
    rw [inner_smul_right]
    exact mul_ne_zero (by rintro rfl; simp at d2) (left_ne_zero_of_mul hA))
  have g2 : g * g = 1 := by rcases hg with rfl | rfl <;> norm_num
  -- the angle of `a`
  have a1 : (⟪a, (e * d) • y⟫_ℝ) ^ 2 + (⟪a, d • z⟫_ℝ) ^ 2 = 1 := by
    have := fr.norm_sq a; rw [na, ax] at this; linarith
  have pos : 0 < g * ⟪a, (e * d) • y⟫_ℝ := by
    have k : 0 < (g * ⟪a, d • z⟫_ℝ) * (g * ⟪a, (e * d) • y⟫_ℝ) := by
      have : (g * ⟪a, d • z⟫_ℝ) * (g * ⟪a, (e * d) • y⟫_ℝ) = e * (⟪a, z⟫_ℝ * ⟪a, y⟫_ℝ) := by
        simp only [inner_smul_right]
        linear_combination (d * d * e * ⟪a, z⟫_ℝ * ⟪a, y⟫_ℝ) * g2 + (e * ⟪a, z⟫_ℝ * ⟪a, y⟫_ℝ) * d2
      rw [this]; exact e0
    exact (mul_pos_iff_of_pos_left g0).1 k
  have c1 : Real.cos (Real.arcsin (g * ⟪a, d • z⟫_ℝ)) = g * ⟪a, (e * d) • y⟫_ℝ := by
    rw [Real.cos_arcsin, show 1 - (g * ⟪a, d • z⟫_ℝ) ^ 2 = (g * ⟪a, (e * d) • y⟫_ℝ) ^ 2 by
      rw [mul_pow, mul_pow, sq g, g2]; linarith, Real.sqrt_sq pos.le]
  have s1 : Real.sin (Real.arcsin (g * ⟪a, d • z⟫_ℝ)) = g * ⟪a, d • z⟫_ℝ :=
    Real.sin_arcsin (by linarith) (by nlinarith [sq_nonneg (⟪a, (e * d) • y⟫_ℝ)])
  have key := wedge fr (φ := Real.arcsin (g * ⟪a, d • z⟫_ℝ)) (Real.arcsin_nonneg.2 g0.le) (Real.arcsin_le_pi_div_two _)
  rw [c1, s1] at key
  set S := {p | (0 < ⟪p, x⟫_ℝ ∧ 0 < ⟪p, (e * d) • y⟫_ℝ ∧ 0 < ⟪p, d • z⟫_ℝ) ∧ ⟪p, (e * d) • y⟫_ℝ ≤ ⟪p, x⟫_ℝ ∧
      2 * ⟪p, x⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 ∧ 2 * ⟪p, d • z⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 ∧
      ‖p‖ ^ 2 < 2 * (⟪p, (e * d) • y⟫_ℝ * (g * ⟪a, (e * d) • y⟫_ℝ) + ⟪p, d • z⟫_ℝ * (g * ⟪a, d • z⟫_ℝ)) ^ 2} with hS
  have pS : ∀ p ∈ R, 0 < ⟪p, x⟫_ℝ → p ∈ S := by
    intro p hp px
    obtain ⟨h1, h2⟩ := sg p hp
    obtain ⟨⟨⟨⟨g1, g2', g3⟩, g4⟩, g5⟩, g6⟩ := hp
    rw [near_unit nz, not_lt] at g1
    rw [near_unit nx, not_lt] at g2'
    have g4 := (near_unit na).1 g4
    have pz : 0 < d * ⟪p, z⟫_ℝ := by
      have k : 0 < (d * ⟪p, z⟫_ℝ) * (⟪p, x⟫_ℝ * (d * (⟪b, z⟫_ℝ * ⟪b, x⟫_ℝ))) := by
        rw [show (d * ⟪p, z⟫_ℝ) * (⟪p, x⟫_ℝ * (d * (⟪b, z⟫_ℝ * ⟪b, x⟫_ℝ))) =
          (d * d) * ((⟪p, z⟫_ℝ * ⟪p, x⟫_ℝ) * (⟪b, z⟫_ℝ * ⟪b, x⟫_ℝ)) by ring, d2, one_mul]; exact h2
      exact (mul_pos_iff_of_pos_right (mul_pos px d0)).1 k
    have py : 0 < e * d * ⟪p, y⟫_ℝ := by
      have k : 0 < (e * d * ⟪p, y⟫_ℝ) * ((d * ⟪p, z⟫_ℝ) * (e * (⟪a, z⟫_ℝ * ⟪a, y⟫_ℝ))) := by
        rw [show (e * d * ⟪p, y⟫_ℝ) * ((d * ⟪p, z⟫_ℝ) * (e * (⟪a, z⟫_ℝ * ⟪a, y⟫_ℝ))) =
          (d * d) * (e * e) * ((⟪p, z⟫_ℝ * ⟪p, y⟫_ℝ) * (⟪a, z⟫_ℝ * ⟪a, y⟫_ℝ)) by ring, d2, e2, one_mul, one_mul]
        exact h1
      exact (mul_pos_iff_of_pos_right (mul_pos pz e0)).1 k
    have f := norm_sq_frame fr.na fr.nb fr.nc fr.ab fr.ac fr.bc p a
    rw [ax, mul_zero, zero_add] at f
    refine ⟨⟨px, by rw [inner_smul_right]; exact py, by rw [inner_smul_right]; exact pz⟩, ?_, by linarith, ?_, ?_⟩
    · rw [inner_smul_right, ← sq_le_sq₀ py.le px.le, mul_pow, mul_pow, sq e, sq d, e2, d2]; linarith
    · rw [inner_smul_right, mul_pow, sq d, d2]; linarith
    · rw [show ⟪p, (e * d) • y⟫_ℝ * (g * ⟪a, (e * d) • y⟫_ℝ) + ⟪p, d • z⟫_ℝ * (g * ⟪a, d • z⟫_ℝ) = g * ⟪p, a⟫_ℝ by
        rw [f]; ring, mul_pow, sq g, g2]; linarith
  have cov : R ⊆ S ∪ {p | -p ∈ S} := by
    intro p hp
    rcases lt_trichotomy ⟪p, x⟫_ℝ 0 with h | h | h
    · refine Or.inr (pS (-p) ?_ (by rw [inner_neg_left]; linarith))
      have nn : ∀ v, Near (-p) v ↔ Near p v := fun v => by simp [Near]
      simpa only [hR, mem_ofPred_eq, mem_inter_iff, gap, cap, nn, inner_neg_left, neg_sq] using hp
    · have := (sg p hp).2; rw [h] at this; simp at this
    · exact Or.inl (pS p hp h)
  have := (sh_mono cov).trans (sh_union_le _ _)
  rw [sh_neg] at this
  linarith

/-- **The constant for two neighbours** (math-model 002; another proof: slices along the axis `x`). -/
theorem two_le_hx {z x y a b : E} (z0 : z ≠ 0) (x0 : x ≠ 0) (y0 : y ≠ 0) (a0 : a ≠ 0) (b0 : b ≠ 0)
    (zx : ⟪z, x⟫_ℝ = 0) (zy : ⟪z, y⟫_ℝ = 0) (xy : ⟪x, y⟫_ℝ = 0) (ax : ⟪a, x⟫_ℝ = 0) (by' : ⟪b, y⟫_ℝ = 0) :
    sh (gap z x y ∩ cap a ∩ cap b) ≤ hx := by
  rw [← gap_un z0 x0 y0, ← cap_un a0, ← cap_un b0]
  have h1 := half_region (norm_un z0) (norm_un x0) (norm_un y0) (norm_un a0) (norm_un b0) (inner_un zx) (inner_un zy)
    (inner_un xy) (inner_un ax) (inner_un by')
  have h2 := half_region (norm_un z0) (norm_un y0) (norm_un x0) (norm_un b0) (norm_un a0) (inner_un zy) (inner_un zx)
    (inner_un (by rw [real_inner_comm]; exact xy)) (inner_un by') (inner_un ax)
  refine (sh_mono fun p hp => ?_).trans ((sh_union_le _ _).trans ((add_le_add h1 h2).trans (by linarith)))
  rcases le_total (⟪p, un y⟫_ℝ ^ 2) (⟪p, un x⟫_ℝ ^ 2) with h | h
  · exact Or.inl ⟨hp, h⟩
  · exact Or.inr ⟨⟨⟨⟨hp.1.1.1, hp.1.1.2.2, hp.1.1.2.1⟩, hp.2⟩, hp.1.2⟩, h⟩

/-- `hx` can be used in the cap rule (math-model 002). -/
theorem sharpNumbers : SharpNumbers :=
  ⟨numbers_exact.one, fun _ _ _ _ _ z0 x0 y0 a0 b0 zx zy xy ax by' => two_le_hx z0 x0 y0 a0 b0 zx zy xy ax by'⟩

end Independent
