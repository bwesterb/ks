import SeparatedIslands.Main
import TouchingIslands.Examples

/-!
# Controls

* `distance_sharp`: for every angle `θ` up to 90 degrees, (1) is an equality for five suitable unit vectors: the constant cannot be improved from these conditions.
* `ck_instance`: the hypotheses can be met: two islands of the 31 rays of Conway and Kochen at distance 0 that miss different bases, with a path (one contact).
* `arc_sharp`: in the standard basis of space the open arc `(c cos u, c cos u, sin u)`, `0 < u < π/4`, lies in the open gap and has length exactly `π/4`.
* `closed_gap_false`: in the CLOSED gap there is an arc of 90 degrees, so "open" cannot be dropped.
* `sector_false`: two directions in the gap with all coordinates positive can be more than 45 degrees apart, so the arc between them must be assumed to
  stay in the gap (convexity).
* `radius_false`: if the caps have a radius with `cos² > 2/3` (below 35.26 degrees), a whole great circle stays outside them.
* `five_false`: in dimension five a whole great circle lies in the open 45 degree gap.
-/

open scoped InnerProductSpace
open Classical TriangleRules OneMistake TouchingIslands MeasureTheory
open FrameRings (lineAngle SameLine IsAxes)
open Real (arccos arcsin sin cos tan arctan pi)

namespace SeparatedIslands.Examples

lemma norm_one {v : E} (h : ⟪v, v⟫_ℝ = 1) : ‖v‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  rcases sq_eq_one_iff_of_side h with e | e
  · exact e
  · linarith [norm_nonneg v]

/-- **(1) is sharp** as a statement on five unit vectors, for every angle of the blockers. -/
theorem distance_sharp {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ pi / 2) : ∃ p q x z y : E, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ ‖x‖ = 1 ∧ ‖z‖ = 1 ∧ ‖y‖ = 1 ∧
    ⟪y, x⟫_ℝ = 0 ∧ ⟪y, z⟫_ℝ = 0 ∧ 1 / 2 ≤ ⟪p, x⟫_ℝ ^ 2 ∧ 1 / 2 ≤ ⟪p, z⟫_ℝ ^ 2 ∧ 1 / 2 ≤ ⟪q, y⟫_ℝ ^ 2 ∧ lineAngle x z = θ ∧ lineAngle p q = apart θ := by
  have pi0 := Real.pi_pos
  have m := apart_mem (θ := θ)
  set β := pi / 4 - apart θ with hβ
  have s1 := Real.sin_sq_add_cos_sq (θ / 2)
  have s2 := Real.sin_sq_add_cos_sq β
  have s3 := Real.sin_sq_add_cos_sq (pi / 4)
  -- `cos β * cos (θ/2) = 1/√2`
  have cth := Real.cos_sq (θ / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at cth
  have c0 : 0 ≤ cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  have key : (cos β * cos (θ / 2)) ^ 2 = 1 / 2 := by
    obtain ⟨t0, t1⟩ := tan_half_mem h0 h1
    have e : cos β ^ 2 = (1 + tan (θ / 2) ^ 2) / 2 := by
      have := cos_shift (-apart θ)
      rw [show pi / 4 + -apart θ = β by rw [hβ]; ring, show 2 * -apart θ = -(2 * apart θ) by ring, Real.sin_neg, apart,
        mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.sin_arcsin (by linarith) t1] at this
      rw [this]; ring
    rw [mul_pow, e, cth, tan_half_sq h0 h1]; field_simp; ring
  have q4 : cos (pi / 4) ^ 2 = 1 / 2 := by rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let p : E := !₂[cos β, 0, sin β]
  let q : E := !₂[cos (pi / 4), 0, sin (pi / 4)]
  let x : E := !₂[cos (θ / 2), sin (θ / 2), 0]
  let z : E := !₂[cos (θ / 2), -sin (θ / 2), 0]
  let y : E := !₂[0, 0, 1]
  have np : ‖p‖ = 1 := norm_one (by rw [BowTies.inner_coord]; simp [p]; linarith)
  have nq : ‖q‖ = 1 := norm_one (by
    rw [BowTies.inner_coord]; change cos (pi / 4) * cos (pi / 4) + 0 * 0 + sin (pi / 4) * sin (pi / 4) = 1; linarith)
  have nx : ‖x‖ = 1 := norm_one (by rw [BowTies.inner_coord]; simp [x]; linarith)
  have nz : ‖z‖ = 1 := norm_one (by rw [BowTies.inner_coord]; simp [z]; linarith)
  have ny : ‖y‖ = 1 := norm_one (by rw [BowTies.inner_coord]; simp [y])
  have ipx : ⟪p, x⟫_ℝ = cos β * cos (θ / 2) := by rw [BowTies.inner_coord]; simp [p, x]
  have ipz : ⟪p, z⟫_ℝ = cos β * cos (θ / 2) := by rw [BowTies.inner_coord]; simp [p, z]
  have iqy : ⟪q, y⟫_ℝ = sin (pi / 4) := by rw [BowTies.inner_coord]; change cos (pi / 4) * 0 + 0 * 0 + sin (pi / 4) * 1 = _; ring
  have ixz : ⟪x, z⟫_ℝ = cos θ := by rw [BowTies.inner_coord]; simp only [x, z]; simp; linarith
  have ipq : ⟪p, q⟫_ℝ = cos (apart θ) := by
    rw [show apart θ = pi / 4 - β by rw [hβ]; ring, Real.cos_sub, BowTies.inner_coord]
    change cos β * cos (pi / 4) + 0 * 0 + sin β * sin (pi / 4) = _; ring
  refine ⟨p, q, x, z, y, np, nq, nx, nz, ny, by rw [BowTies.inner_coord]; simp [x, y], by rw [BowTies.inner_coord]; simp [z, y],
    by rw [ipx, key], by rw [ipz, key], by rw [iqy]; linarith, ?_, ?_⟩
  · rw [line_lang nx nz, lang, ixz, abs_of_nonneg c0, Real.arccos_cos h0 (by linarith)]
  · rw [line_lang np nq, lang, ipq, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩), Real.arccos_cos m.1 (by linarith)]

open TouchingIslands.Examples Exchange.Examples in
/-- **The hypotheses can be met**: two islands of the 31 rays, at distance 0, missing different bases, with a path of one contact. -/
theorem ck_instance : RaySystem ck (bases ck) ∧ ∃ P Q S S' F F', IsIsland ck (bases ck) P S F ∧ IsIsland ck (bases ck) Q S' F' ∧ F ≠ F' ∧
    islandDist P Q = 0 ∧ ∃ a b B, FailurePath (orthGraph ck) (bases ck) S S' F F' 1 a b B := by
  obtain ⟨P, Q, S, S', h, h', -, ⟨p, hp, hq⟩, ne⟩ := ck_touch
  have p0 : p ≠ 0 := by
    have := hp; rw [h.border ck_system] at this; exact norm_ne_zero_iff.1 (by rw [this.1]; norm_num)
  have d : islandDist P Q = 0 := by
    refine le_antisymm ?_ (Real.sInf_nonneg ?_)
    · have := islandDist_le hp hq
      rwa [SameLine.lineAngle (FrameRings.SameLine.refl _) p0] at this
    · rintro _ ⟨p, -, q, -, rfl⟩; exact FrameRings.lineAngle_nonneg _ _
  obtain ⟨k, a, b, B, w⟩ := (path_exists ck_system.sys (h.spec ck_system).1 (h'.spec ck_system).1).1 ne
  obtain rfl := (turns ck_system h h' w).2.2 d
  exact ⟨ck_system, P, Q, S, S', _, _, h, h', ne, d, a, b, B, w⟩

/-! ### Arcs -/

/-- The standard basis of space. -/
noncomputable abbrev std : OrthonormalBasis (Fin 3) ℝ E := EuclideanSpace.basisFun (Fin 3) ℝ

lemma std_inner (p : E) (i : Fin 3) : ⟪p, std i⟫_ℝ = p i := by
  rw [real_inner_comm, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]; simp

noncomputable def p₀ : E := !₂[1 / √2, 1 / √2, 0]
noncomputable def w₀ : E := !₂[0, 0, 1]

lemma p₀_norm : ‖p₀‖ = 1 := norm_one (by
  have := half_eq; rw [pow_two] at this
  rw [BowTies.inner_coord]; simp only [p₀]
  change 1 / √2 * (1 / √2) + 1 / √2 * (1 / √2) + 0 * 0 = 1; linarith)
lemma w₀_norm : ‖w₀‖ = 1 := norm_one (by rw [BowTies.inner_coord]; simp [w₀])
lemma pw₀ : ⟪p₀, w₀⟫_ℝ = 0 := by rw [BowTies.inner_coord]; simp [p₀, w₀]

lemma circ₀ (u : ℝ) : ⟪circ p₀ w₀ u, std 0⟫_ℝ ^ 2 = cos u ^ 2 / 2 ∧ ⟪circ p₀ w₀ u, std 1⟫_ℝ ^ 2 = cos u ^ 2 / 2 ∧
    ⟪circ p₀ w₀ u, std 2⟫_ℝ ^ 2 = sin u ^ 2 := by
  have h : ∀ i, ⟪circ p₀ w₀ u, std i⟫_ℝ = cos u * p₀ i + sin u * w₀ i := fun i => by rw [circ_inner, std_inner, std_inner]
  rw [h, h, h]
  refine ⟨?_, ?_, ?_⟩
  · change (cos u * (1 / √2) + sin u * 0) ^ 2 = _; rw [mul_zero, add_zero, mul_pow, half_eq]; ring
  · change (cos u * (1 / √2) + sin u * 0) ^ 2 = _; rw [mul_zero, add_zero, mul_pow, half_eq]; ring
  · change (cos u * 0 + sin u * 1) ^ 2 = _; ring

lemma q4 : sin (pi / 4) ^ 2 = 1 / 2 := by rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- **The bound 45 degrees is attained as a supremum.** -/
theorem arc_sharp : ‖p₀‖ = 1 ∧ ‖w₀‖ = 1 ∧ ⟪p₀, w₀⟫_ℝ = 0 ∧ (∀ u ∈ Set.Ioo 0 (pi / 4), circ p₀ w₀ u ∈ openGap std) ∧
    volume (Set.Ioo 0 (pi / 4)) = ENNReal.ofReal (pi / 4) := by
  refine ⟨p₀_norm, w₀_norm, pw₀, fun u hu => ?_, by rw [Real.volume_Ioo, sub_zero]⟩
  rw [mem_gap std (circ_norm p₀_norm w₀_norm pw₀ u)]
  obtain ⟨a, b, c⟩ := circ₀ u
  have s0 : 0 < sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
  have s1 : sin u < sin (pi / 4) := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hu.1, Real.pi_pos]) (by linarith [Real.pi_pos]) hu.2
  have s2 : sin u ^ 2 < 1 / 2 := by rw [← q4]; exact pow_lt_pow_left₀ s1 s0.le (by norm_num)
  have s3 := Real.sin_sq_add_cos_sq u
  have s4 : 0 < sin u ^ 2 := by positivity
  intro i
  match i with
  | 0 => rw [a]; linarith
  | 1 => rw [b]; linarith
  | 2 => rw [c]; exact s2

/-- **False for the closed gap**: an arc of 90 degrees. -/
theorem closed_gap_false : ∀ u ∈ Set.Icc (-(pi / 4)) (pi / 4), circ p₀ w₀ u ∈ closedGap std := by
  intro u hu
  rw [mem_closedGap std (circ_norm p₀_norm w₀_norm pw₀ u)]
  obtain ⟨a, b, c⟩ := circ₀ u
  have s1 : sin u ≤ sin (pi / 4) := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hu.1, Real.pi_pos]) (by linarith [Real.pi_pos]) hu.2
  have s1' : sin (-(pi / 4)) ≤ sin u := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [hu.2, Real.pi_pos]) hu.1
  rw [Real.sin_neg] at s1'
  have s2 : sin u ^ 2 ≤ 1 / 2 := by rw [← q4]; exact sq_le_sq' s1' s1
  have s3 := Real.sin_sq_add_cos_sq u
  intro i
  match i with
  | 0 => rw [a]; linarith [sq_nonneg (sin u)]
  | 1 => rw [b]; linarith [sq_nonneg (sin u)]
  | 2 => rw [c]; exact s2

/-- **False without the arc**: two vectors in the open gap, all coordinates positive, at an angle above 45 degrees. -/
theorem sector_false : ∃ p q : E, p ∈ openGap std ∧ q ∈ openGap std ∧ (∀ i, 0 < p i ∧ 0 < q i) ∧ pi / 4 < lineAngle p q := by
  let p : E := !₂[100, 100, 15]
  let q : E := !₂[15, 100, 100]
  have pp : ⟪p, p⟫_ℝ = 20225 := by rw [BowTies.inner_coord]; simp [p]; norm_num
  have qq : ⟪q, q⟫_ℝ = 20225 := by rw [BowTies.inner_coord]; simp [q]; norm_num
  have pq : ⟪p, q⟫_ℝ = 13000 := by rw [BowTies.inner_coord]; simp [p, q]; norm_num
  have g : ∀ v : E, ⟪v, v⟫_ℝ = 20225 → (∀ i, v i ^ 2 ≤ 10000) → v ∈ openGap std := fun v hv h i => by
    rw [std_inner, ← real_inner_self_eq_norm_sq, hv, std.norm_eq_one]; linarith [h i]
  refine ⟨p, q, g p pp fun i => ?_, g q qq fun i => ?_, fun i => ?_, ?_⟩
  · match i with
    | 0 => change (100:ℝ) ^ 2 ≤ _; norm_num
    | 1 => change (100:ℝ) ^ 2 ≤ _; norm_num
    | 2 => change (15:ℝ) ^ 2 ≤ _; norm_num
  · match i with
    | 0 => change (15:ℝ) ^ 2 ≤ _; norm_num
    | 1 => change (100:ℝ) ^ 2 ≤ _; norm_num
    | 2 => change (100:ℝ) ^ 2 ≤ _; norm_num
  · match i with
    | 0 => change (0:ℝ) < 100 ∧ (0:ℝ) < 15; norm_num
    | 1 => change (0:ℝ) < 100 ∧ (0:ℝ) < 100; norm_num
    | 2 => change (0:ℝ) < 15 ∧ (0:ℝ) < 100; norm_num
  · rw [FrameRings.lineAngle_eq, FrameRings.cosSq, pp, qq, pq, ← arccos_c]
    refine Real.arccos_lt_arccos (by linarith [Real.sqrt_nonneg ((13000:ℝ) ^ 2 / (20225 * 20225))]) ?_
      (by rw [div_le_one (by positivity)]; exact Real.one_le_sqrt.2 (by norm_num))
    rw [Real.sqrt_lt' (by positivity), half_eq]; norm_num

/-- **Smaller caps**: outside three caps with `cos² > 2/3` (radius below 35.26 degrees) there is a whole great circle. -/
theorem radius_false : ∃ p w : Fin 3 → ℝ, ∑ i, p i ^ 2 = 1 ∧ ∑ i, w i ^ 2 = 1 ∧ ∑ i, p i * w i = 0 ∧
    ∀ u i, (cos u * p i + sin u * w i) ^ 2 ≤ 2 / 3 := by
  have a : (1 / √2 : ℝ) ^ 2 = 1 / 2 := half_eq
  have b : (1 / √6 : ℝ) ^ 2 = 1 / 6 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨![1 / √2, -(1 / √2), 0], ![1 / √6, 1 / √6, -(2 * (1 / √6))], ?_, ?_, ?_, fun u i => ?_⟩
  · simp only [Fin.sum_univ_three, Matrix.cons_val]; linear_combination 2 * a
  · simp only [Fin.sum_univ_three, Matrix.cons_val]; linear_combination 6 * b
  · simp only [Fin.sum_univ_three, Matrix.cons_val]; ring
  · have s := Real.sin_sq_add_cos_sq u
    have cs : ∀ P W : ℝ, (cos u * P + sin u * W) ^ 2 ≤ P ^ 2 + W ^ 2 := fun P W => by
      nlinarith [sq_nonneg (cos u * W - sin u * P)]
    refine (cs _ _).trans ?_
    match i with
    | 0 => change (1 / √2) ^ 2 + (1 / √6) ^ 2 ≤ (2 / 3 : ℝ); linarith
    | 1 => change (-(1 / √2)) ^ 2 + (1 / √6) ^ 2 ≤ (2 / 3 : ℝ); rw [neg_sq]; linarith
    | 2 => change (0:ℝ) ^ 2 + (-(2 * (1 / √6))) ^ 2 ≤ (2 / 3 : ℝ); rw [neg_sq, mul_pow]; linarith

/-- **Dimension five**: a whole great circle in the open 45 degree gap. -/
theorem five_false : ∃ p w : Fin 5 → ℝ, ∑ i, p i ^ 2 = 1 ∧ ∑ i, w i ^ 2 = 1 ∧ ∑ i, p i * w i = 0 ∧
    ∀ u i, (cos u * p i + sin u * w i) ^ 2 < 1 / 2 := by
  have a : (1 / √20 : ℝ) ^ 2 = 1 / 20 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  set r := 1 / √20 with hr
  refine ⟨![3 * r, 3 * r, r, r, 0], ![1 / 6, 1 / 6, -(3 / 6), -(3 / 6), 4 / 6], ?_, ?_, ?_, fun u i => ?_⟩
  · simp only [Fin.sum_univ_five, Matrix.cons_val]; linear_combination 20 * a
  · simp only [Fin.sum_univ_five, Matrix.cons_val]; norm_num
  · simp only [Fin.sum_univ_five, Matrix.cons_val]; ring
  · have s := Real.sin_sq_add_cos_sq u
    have cs : ∀ P W : ℝ, (cos u * P + sin u * W) ^ 2 ≤ P ^ 2 + W ^ 2 := fun P W => by
      nlinarith [sq_nonneg (cos u * W - sin u * P)]
    refine (cs _ _).trans_lt ?_
    match i with
    | 0 => change (3 * r) ^ 2 + (1 / 6) ^ 2 < (1 / 2 : ℝ); rw [mul_pow, a]; norm_num
    | 1 => change (3 * r) ^ 2 + (1 / 6) ^ 2 < (1 / 2 : ℝ); rw [mul_pow, a]; norm_num
    | 2 => change r ^ 2 + (-(3 / 6)) ^ 2 < (1 / 2 : ℝ); rw [a]; norm_num
    | 3 => change r ^ 2 + (-(3 / 6)) ^ 2 < (1 / 2 : ℝ); rw [a]; norm_num
    | 4 => change (0:ℝ) ^ 2 + (4 / 6) ^ 2 < (1 / 2 : ℝ); norm_num

end SeparatedIslands.Examples
