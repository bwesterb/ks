import AngularCost.Statement
import QuadrantSwitches.Groups
import Exchange.Proofs
import Mathlib.MeasureTheory.Group.AddCircle

/-! The directions on the horizontal circle at which a ray is selected: an arc, and its length. -/

open scoped InnerProductSpace
open Classical TriangleRules Exchange Cutting QuadrantSwitches MeasureTheory

namespace AngularCost

/-! ### Length on the circle of angles -/

instance fact_two_pi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
noncomputable instance : MeasureSpace Real.Angle := inferInstanceAs (MeasureSpace (AddCircle (2 * Real.pi)))
instance : BorelSpace Real.Angle := inferInstanceAs (BorelSpace (AddCircle (2 * Real.pi)))
instance : IsFiniteMeasure (volume : Measure Real.Angle) := inferInstanceAs (IsFiniteMeasure (volume : Measure (AddCircle (2 * Real.pi))))
instance : (volume : Measure Real.Angle).IsAddHaarMeasure := inferInstanceAs ((volume : Measure (AddCircle (2 * Real.pi))).IsAddHaarMeasure)

theorem circle_length : volume.real (Set.univ : Set Real.Angle) = 2 * Real.pi := by
  unfold Measure.real
  rw [show volume (Set.univ : Set Real.Angle) = ENNReal.ofReal (2 * Real.pi) from AddCircle.measure_univ (2 * Real.pi)]
  exact ENNReal.toReal_ofReal Real.two_pi_pos.le

theorem angle_norm (θ : Real.Angle) : ‖θ‖ = |θ.toReal| := by
  conv_lhs => rw [← Real.Angle.coe_toReal θ]
  refine (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').2 ?_
  rw [abs_of_pos Real.two_pi_pos]; have := Real.Angle.abs_toReal_le_pi θ; linarith

theorem lt_cos_iff {c : ℝ} (h0 : -1 ≤ c) (h1 : c ≤ 1) (θ : Real.Angle) : c < θ.cos ↔ |θ.toReal| < Real.arccos c := by
  rw [← Real.Angle.cos_toReal, ← Real.cos_abs]
  have h := Real.Angle.abs_toReal_le_pi θ
  conv_lhs => rw [← Real.cos_arccos h0 h1]
  exact Real.strictAntiOn_cos.lt_iff_gt ⟨Real.arccos_nonneg c, Real.arccos_le_pi c⟩ ⟨abs_nonneg _, h⟩

theorem arc_length {c : ℝ} (h0 : -1 ≤ c) (h1 : c ≤ 1) (β : Real.Angle) : volume.real {ψ : Real.Angle | c < (ψ - β).cos} = Real.pi - 2 * Real.arcsin c := by
  have e : {ψ : Real.Angle | c < (ψ - β).cos} = Metric.ball β (Real.arccos c) := by
    ext ψ; rw [Metric.mem_ball, dist_eq_norm, angle_norm]; exact lt_cos_iff h0 h1 _
  have k : volume (Metric.ball β (Real.arccos c)) = ENNReal.ofReal (min (2 * Real.pi) (2 * Real.arccos c)) := by
    rw [← AddCircle.volume_closedBall (T := 2 * Real.pi) (x := β)]
    exact (measure_congr (AddCircle.closedBall_ae_eq_ball (T := 2 * Real.pi) (x := β))).symm
  rw [e]; unfold Measure.real
  rw [k, min_eq_right (by have := Real.arccos_le_pi c; linarith), ENNReal.toReal_ofReal (by have := Real.arccos_nonneg c; linarith)]
  unfold Real.arccos; ring

/-! ### The arc of a ray -/

/-- The horizontal projection of `v` as a complex number. -/
noncomputable def flat (a b v : E) : ℂ := ⟨⟪v, a⟫_ℝ, ⟪v, b⟫_ℝ⟩

/-- **The arc of `v`**, on the circle of doubled angles: the directions `ψ = 2 φ` for which `e(φ)` is less than 45 degrees from the line of `v` (`mem_arc`). -/
noncomputable def arc (p a b v : E) : Set Real.Angle :=
  {ψ | ⟪p, v⟫_ℝ ^ 2 < ‖flat a b v‖ ^ 2 * (ψ - (2 : ℕ) • ((flat a b v).arg : Real.Angle)).cos}

variable {p a b u v w : E}

theorem flat_sq (a b v : E) : ‖flat a b v‖ ^ 2 = ⟪v, a⟫_ℝ ^ 2 + ⟪v, b⟫_ℝ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; unfold flat; ring

theorem frame_inner (hp : ‖p‖ = 1) (X : Axes p a b) (u w : E) :
    ⟪u, w⟫_ℝ = ⟪u, a⟫_ℝ * ⟪w, a⟫_ℝ + ⟪u, b⟫_ℝ * ⟪w, b⟫_ℝ + ⟪p, u⟫_ℝ * ⟪p, w⟫_ℝ := by
  rw [X.inner (by rintro rfl; simp at hp) u w, hp]; ring

theorem frame_norm (hp : ‖p‖ = 1) (X : Axes p a b) (v : E) : ‖v‖ ^ 2 = ‖flat a b v‖ ^ 2 + ⟪p, v⟫_ℝ ^ 2 := by
  rw [flat_sq, ← real_inner_self_eq_norm_sq, frame_inner hp X]; ring

theorem flat_arg (z : ℂ) : ‖z‖ * Real.cos z.arg = z.re ∧ ‖z‖ * Real.sin z.arg = z.im := by
  constructor
  · exact Complex.norm_mul_cos_arg z
  · exact Complex.norm_mul_sin_arg z

theorem horiz_norm (X : Axes p a b) (φ : ℝ) : ‖horiz a b φ‖ = 1 := by
  have : ‖horiz a b φ‖ ^ 2 = 1 := by
    unfold horiz
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, X.ab, real_inner_comm a b, real_inner_self_eq_norm_sq, norm_smul, X.norm_a, X.norm_b, mul_one, Real.norm_eq_abs, sq_abs]
    have := Real.sin_sq_add_cos_sq φ; linear_combination this
  nlinarith [norm_nonneg (horiz a b φ)]

theorem mem_arc (hp : ‖p‖ = 1) (X : Axes p a b) (v : E) (ψ : Real.Angle) : ψ ∈ arc p a b v ↔ Near (horiz a b (ψ.toReal / 2)) v := by
  set φ := ψ.toReal / 2 with hφ
  obtain ⟨h1, h2⟩ := flat_arg (flat a b v)
  have e : (ψ - (2 : ℕ) • ((flat a b v).arg : Real.Angle)) = ((2 * (φ - (flat a b v).arg) : ℝ) : Real.Angle) := by
    rw [mul_sub, Real.Angle.coe_sub, show 2 * φ = ψ.toReal by rw [hφ]; ring, Real.Angle.coe_toReal]
    congr 1; rw [← Real.Angle.coe_nsmul]; simp
  have i : ⟪horiz a b φ, v⟫_ℝ = ‖flat a b v‖ * Real.cos (φ - (flat a b v).arg) := by
    unfold horiz
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm v a, real_inner_comm v b, Real.cos_sub]
    change _ * (flat a b v).re + _ * (flat a b v).im = _
    linear_combination -Real.cos φ * h1 - Real.sin φ * h2
  unfold arc Near
  rw [Set.mem_ofPred_eq, e, Real.Angle.cos_coe, Real.cos_two_mul, horiz_norm X, i, frame_norm hp X v]
  constructor <;> intro h <;> nlinarith

theorem arc_disjoint (hp : ‖p‖ = 1) (X : Axes p a b) (h : ⟪v, w⟫_ℝ = 0) : Disjoint (arc p a b v) (arc p a b w) :=
  Set.disjoint_left.2 fun ψ h1 h2 => near_not_orth ((mem_arc hp X v ψ).1 h1) ((mem_arc hp X w ψ).1 h2) h

theorem arc_open (p a b v : E) : IsOpen (arc p a b v) :=
  isOpen_lt continuous_const (continuous_const.mul (Real.Angle.continuous_cos.comp (continuous_id.sub continuous_const)))

/-! ### Angles and heights -/

theorem lineAngle_cos (hp : ‖p‖ = 1) (v : E) : Real.cos (lineAngle p v) = |⟪p, v⟫_ℝ| / ‖v‖ := by
  unfold lineAngle
  rw [hp, one_mul]
  refine Real.cos_arccos (by have : 0 ≤ |⟪p, v⟫_ℝ| / ‖v‖ := by positivity
                             linarith) ?_
  have := abs_real_inner_le_norm p v
  rw [hp, one_mul] at this
  exact div_le_one_of_le₀ this (norm_nonneg v)

theorem lineAngle_mem (p v : E) : 0 ≤ lineAngle p v ∧ lineAngle p v ≤ Real.pi / 2 :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.2 (by positivity)⟩

theorem lineAngle_cos_sq (hp : ‖p‖ = 1) (hv : v ≠ 0) : Real.cos (lineAngle p v) ^ 2 * ‖v‖ ^ 2 = ⟪p, v⟫_ℝ ^ 2 := by
  have := norm_pos_iff.2 hv
  rw [lineAngle_cos hp, div_pow, sq_abs]; field_simp

theorem lineAngle_sin_sq (hp : ‖p‖ = 1) (X : Axes p a b) (hv : v ≠ 0) : Real.sin (lineAngle p v) ^ 2 * ‖v‖ ^ 2 = ‖flat a b v‖ ^ 2 := by
  have h := lineAngle_cos_sq hp hv
  rw [Real.sin_sq, sub_mul, h, one_mul, frame_norm hp X]; ring

theorem quarter_lt_iff (hp : ‖p‖ = 1) (X : Axes p a b) (hv : v ≠ 0) :
    (Real.pi / 4 < lineAngle p v ↔ ⟪p, v⟫_ℝ ^ 2 < ‖flat a b v‖ ^ 2) ∧ (lineAngle p v < Real.pi / 4 ↔ ‖flat a b v‖ ^ 2 < ⟪p, v⟫_ℝ ^ 2) := by
  have hn : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.2 hv; positivity
  have h1 := lineAngle_cos_sq hp hv
  have h2 := lineAngle_sin_sq hp X hv
  have h3 : ⟪p, v⟫_ℝ ^ 2 - ‖flat a b v‖ ^ 2 = Real.cos (2 * lineAngle p v) * ‖v‖ ^ 2 := by
    rw [Real.cos_two_mul, ← h1, ← h2, Real.sin_sq]; ring
  obtain ⟨h4, h5⟩ := lineAngle_mem p v
  have hpi := Real.pi_pos
  constructor
  · constructor
    · intro h
      have : Real.cos (2 * lineAngle p v) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
      nlinarith
    · intro h
      by_contra! c
      have : 0 ≤ Real.cos (2 * lineAngle p v) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
      nlinarith
  · constructor
    · intro h
      have : 0 < Real.cos (2 * lineAngle p v) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      nlinarith
    · intro h
      by_contra! c
      have : Real.cos (2 * lineAngle p v) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
      nlinarith

theorem near_iff (hp : ‖p‖ = 1) (hv : v ≠ 0) : Near p v ↔ lineAngle p v < Real.pi / 4 := by
  obtain ⟨a, b, X⟩ := exists_axes (p := p) (by rintro rfl; simp at hp)
  rw [(quarter_lt_iff hp X hv).2]; unfold Near; rw [hp, frame_norm hp X v]
  constructor <;> intro h <;> nlinarith

/-- `tan²` and `cot²` of the angle in the coordinates of a frame. -/
theorem tan_sq (hp : ‖p‖ = 1) (X : Axes p a b) (hv : v ≠ 0) : Real.tan (lineAngle p v) ^ 2 = ‖flat a b v‖ ^ 2 / ⟪p, v⟫_ℝ ^ 2 := by
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [Real.tan_eq_sin_div_cos, div_pow, ← lineAngle_cos_sq hp hv, ← lineAngle_sin_sq hp X hv, mul_div_mul_right _ _ (by positivity)]

theorem cot_sq (hp : ‖p‖ = 1) (X : Axes p a b) (hv : v ≠ 0) :
    (Real.cos (lineAngle p v) / Real.sin (lineAngle p v)) ^ 2 = ⟪p, v⟫_ℝ ^ 2 / ‖flat a b v‖ ^ 2 := by
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [div_pow, ← lineAngle_cos_sq hp hv, ← lineAngle_sin_sq hp X hv, mul_div_mul_right _ _ (by positivity)]

theorem tilt_eq (hp : ‖p‖ = 1) (X : Axes p a b) (hv : v ≠ 0) :
    tilt p v = if ⟪p, v⟫_ℝ ^ 2 < ‖flat a b v‖ ^ 2 then Real.arcsin (⟪p, v⟫_ℝ ^ 2 / ‖flat a b v‖ ^ 2) else Real.pi / 2 := by
  unfold tilt; simp only [(quarter_lt_iff hp X hv).1, cot_sq hp X hv]

theorem tilt_mem (p v : E) : 0 ≤ tilt p v ∧ tilt p v ≤ Real.pi / 2 := by
  unfold tilt; split_ifs
  · exact ⟨Real.arcsin_nonneg.2 (sq_nonneg _), Real.arcsin_le_pi_div_two _⟩
  · exact ⟨by have := Real.pi_pos; positivity, le_rfl⟩

/-- **The length of the arc** is `π - 2 f`, on a circle of length `2π`. -/
theorem arc_measure (hp : ‖p‖ = 1) (X : Axes p a b) (hv : v ≠ 0) : volume.real (arc p a b v) = Real.pi - 2 * tilt p v := by
  rw [tilt_eq hp X hv]
  split_ifs with h
  · have h0 : 0 < ‖flat a b v‖ ^ 2 := lt_of_le_of_lt (sq_nonneg _) h
    have e : arc p a b v = {ψ | ⟪p, v⟫_ℝ ^ 2 / ‖flat a b v‖ ^ 2 < (ψ - (2 : ℕ) • ((flat a b v).arg : Real.Angle)).cos} := by
      ext ψ; unfold arc; simp only [Set.mem_ofPred_eq]; rw [div_lt_iff₀' h0]
    have k : 0 ≤ ⟪p, v⟫_ℝ ^ 2 / ‖flat a b v‖ ^ 2 := by positivity
    rw [e, arc_length (by linarith) ((div_le_one h0).2 h.le)]
  · have e : arc p a b v = ∅ := by
      ext ψ; unfold arc; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have : (ψ - (2 : ℕ) • ((flat a b v).arg : Real.Angle)).cos ≤ 1 := by rw [← Real.Angle.cos_toReal]; exact Real.cos_le_one _
      nlinarith [sq_nonneg ‖flat a b v‖]
    rw [e]; simp; ring

end AngularCost
