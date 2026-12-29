import TakeOver.Degrees

/-!
# Sectors and lunes

In cylindrical coordinates about an axis the angle is independent of the rest: a set that is
symmetric about the axis meets a sector of half-width `w` in the part `w/π` of itself (`sh_sector`).
Hence a lune (one plane positive, one negative) has the share angle/(2π) (`sh_lune`), and a
spherical triangle at least the share given by its angles (`sh_tri`, Girard).
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace Polygon

open TriangleRules (E)
open StarBases
open TenBases (ballMeasure)

/-! ### The plane -/

lemma sector_iff {w θ : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ Real.pi / 2) (hθ : |θ| < Real.pi) :
    |Real.sin θ| * Real.cos w < Real.cos θ * Real.sin w ↔ |θ| < w := by
  have h1 : |Real.sin θ| = Real.sin |θ| := by
    rcases abs_cases θ with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h] at hθ ⊢; exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h' hθ.le)
    · rw [h] at hθ ⊢
      rw [Real.sin_neg]
      apply abs_of_nonpos
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -θ) (by linarith) hθ.le
      rw [Real.sin_neg] at this; linarith
  have h2 : Real.cos θ = Real.cos |θ| := (Real.cos_abs θ).symm
  have h3 : Real.sin (w - |θ|)
      = Real.cos θ * Real.sin w - |Real.sin θ| * Real.cos w := by
    rw [Real.sin_sub, h1, h2]; ring
  constructor
  · intro h
    by_contra h'
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := w - |θ|) (by linarith) (by linarith)
    linarith
  · intro h
    have := Real.sin_pos_of_pos_of_lt_pi (x := w - |θ|) (by linarith)
      (by linarith [abs_nonneg θ, Real.pi_pos])
    linarith

/-- The sector of half-width `w` about the first axis of the plane. -/
def Sec (w : ℝ) : Set (ℝ × ℝ) := {q | |q.2| * Real.cos w < q.1 * Real.sin w}

lemma measurableSet_Sec (w : ℝ) : MeasurableSet (Sec w) :=
  measurableSet_lt (by fun_prop) (by fun_prop)

/-- Points of the plane whose distance from the origin lies in `B`. -/
def Rad (B : Set ℝ) : Set (ℝ × ℝ) := {q | √(q.1 ^ 2 + q.2 ^ 2) ∈ B}

lemma measurableSet_Rad {B : Set ℝ} (hB : MeasurableSet B) : MeasurableSet (Rad B) :=
  (show Measurable fun q : ℝ × ℝ => √(q.1 ^ 2 + q.2 ^ 2) by fun_prop) hB

lemma polar_product {B J : Set ℝ} (hB : MeasurableSet B) (hJ : MeasurableSet J)
    (hJ' : J ⊆ Ioo (-Real.pi) Real.pi) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    (h : ∀ r θ : ℝ, 0 < r → θ ∈ Ioo (-Real.pi) Real.pi →
      ((r * Real.cos θ, r * Real.sin θ) ∈ A ↔ r ∈ B ∧ θ ∈ J)) :
    volume A = (∫⁻ r in Ioi (0:ℝ), B.indicator (fun r => ENNReal.ofReal r) r) * volume J := by
  rw [← lintegral_indicator_one hA, ← lintegral_comp_polarCoord_symm]
  have e : ∀ x ∈ polarCoord.target, ENNReal.ofReal x.1 • A.indicator 1 (polarCoord.symm x)
      = B.indicator (fun r => ENNReal.ofReal r) x.1 * J.indicator (1 : ℝ → ℝ≥0∞) x.2 := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    have := h r θ hr hθ
    simp only [polarCoord_symm_apply, smul_eq_mul]
    by_cases h1 : r ∈ B <;> by_cases h2 : θ ∈ J <;> simp [indicator, this, h1, h2]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet e, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_mul]
  · congr 1
    rw [lintegral_indicator_one hJ, Measure.restrict_apply hJ, inter_eq_left.2 hJ']
  · exact (Measurable.indicator (by fun_prop) hB).aemeasurable
  · exact (Measurable.indicator measurable_one hJ).aemeasurable

lemma volume_Rad_Sec {B : Set ℝ} (hB : MeasurableSet B) {w : ℝ} (hw0 : 0 ≤ w)
    (hw : w ≤ Real.pi / 2) :
    volume (Rad B ∩ Sec w) = ENNReal.ofReal (w / Real.pi) * volume (Rad B) := by
  have hπ := Real.pi_pos
  have hr : ∀ r θ : ℝ, 0 < r → √((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = r := by
    intro r θ hr
    rw [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 by
      linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ, Real.sqrt_sq hr.le]
  rw [polar_product (J := Ioo (-w) w) hB measurableSet_Ioo
      (Ioo_subset_Ioo (by linarith) (by linarith))
      ((measurableSet_Rad hB).inter (measurableSet_Sec w)),
    polar_product (J := Ioo (-Real.pi) Real.pi) hB measurableSet_Ioo subset_rfl
      (measurableSet_Rad hB), Real.volume_Ioo, Real.volume_Ioo, mul_left_comm,
      ← ENNReal.ofReal_mul (by positivity)]
  · congr 2; field_simp
  · intro r θ h0 hθ
    simp only [Rad, mem_ofPred_eq, hr r θ h0]
    tauto
  · intro r θ h0 hθ
    simp only [Rad, Sec, mem_inter_iff, mem_ofPred_eq, hr r θ h0]
    rw [mem_Ioo, ← abs_lt, ← sector_iff hw0 hw (abs_lt.2 hθ), abs_mul, abs_of_pos h0, mul_assoc,
      mul_assoc, mul_lt_mul_iff_right₀ h0]

/-! ### Space -/

/-- `a, b, c` orthonormal. -/
structure Frame (a b c : E) : Prop where
  na : ‖a‖ = 1
  nb : ‖b‖ = 1
  nc : ‖c‖ = 1
  ab : ⟪a, b⟫_ℝ = 0
  ac : ⟪a, c⟫_ℝ = 0
  bc : ⟪b, c⟫_ℝ = 0

/-- The coordinates. -/
noncomputable def co (a b c p : E) : ℝ × ℝ × ℝ := (⟪p, a⟫_ℝ, ⟪p, b⟫_ℝ, ⟪p, c⟫_ℝ)

lemma co_preserving {a b c : E} (h : Frame a b c) :
    MeasurePreserving (co a b c) volume volume := by
  obtain ⟨na, nb, nc, ab, ac, bc⟩ := h
  have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ab
  have ca : ⟪c, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ac
  have cb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact bc
  have hon : Orthonormal ℝ ((univ : Set (Fin 3)).domRestrict ![a, b, c]) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    fin_cases i <;> fin_cases j <;> simp [Set.domRestrict, *]
  obtain ⟨f, hf⟩ := hon.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ E = Fintype.card (Fin 3))
  have h0 : f 0 = a := by simpa using hf 0 (by simp)
  have h1 : f 1 = b := by simpa using hf 1 (by simp)
  have h2 : f 2 = c := by simpa using hf 2 (by simp)
  have h := ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (volume_preserving_finTwoArrow ℝ)).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
      ((PiLp.volume_preserving_ofLp (Fin 3)).comp f.measurePreserving_repr))
  have he : co a b c = (Prod.map id (MeasurableEquiv.finTwoArrow (α := ℝ))) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) ∘ (WithLp.ofLp ∘ f.repr) := by
      funext p
      simp only [co, Function.comp_apply, Prod.map, id]
      rw [← h0, ← h1, ← h2, real_inner_comm, real_inner_comm (f 1), real_inner_comm (f 2),
        ← f.repr_apply_apply, ← f.repr_apply_apply, ← f.repr_apply_apply]
      rfl
  rw [he]; exact h

lemma Frame.norm_sq {a b c : E} (h : Frame a b c) (p : E) :
    ‖p‖ ^ 2 = ⟪p, a⟫_ℝ ^ 2 + ⟪p, b⟫_ℝ ^ 2 + ⟪p, c⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, norm_sq_frame h.na h.nb h.nc h.ab h.ac h.bc p p]; ring

/-- **Independence of the angle.**  `D` any measurable set of pairs (height along `a`, distance from
the axis): a sector of half-width `w` about `b` contains the part `w/π` of the set given by `D`. -/
lemma sh_sector {a b c : E} (h : Frame a b c) {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) {w : ℝ}
    (hw0 : 0 ≤ w) (hw : w ≤ Real.pi / 2) :
    sh {p | (⟪p, a⟫_ℝ, √(⟪p, b⟫_ℝ ^ 2 + ⟪p, c⟫_ℝ ^ 2)) ∈ D ∧
        |⟪p, c⟫_ℝ| * Real.cos w < ⟪p, b⟫_ℝ * Real.sin w}
      = w / Real.pi * sh {p | (⟪p, a⟫_ℝ, √(⟪p, b⟫_ℝ ^ 2 + ⟪p, c⟫_ℝ ^ 2)) ∈ D} := by
  set D' : Set (ℝ × ℝ) := D ∩ {x | x.1 ^ 2 + x.2 ^ 2 < 1} with hD'
  have mD' : MeasurableSet D' := hD.inter (measurableSet_lt (by fun_prop) (by fun_prop))
  set W : Set (ℝ × ℝ × ℝ) := {x | (x.1, √(x.2.1 ^ 2 + x.2.2 ^ 2)) ∈ D'} with hW
  have mW : MeasurableSet W :=
    (show Measurable fun x : ℝ × ℝ × ℝ => (x.1, √(x.2.1 ^ 2 + x.2.2 ^ 2)) by fun_prop) mD'
  have mS : MeasurableSet (W ∩ {x | x.2 ∈ Sec w}) := mW.inter (measurable_snd (measurableSet_Sec w))
  have key : volume (W ∩ {x | x.2 ∈ Sec w}) = ENNReal.ofReal (w / Real.pi) * volume W := by
    rw [Measure.volume_eq_prod, Measure.prod_apply mS, Measure.prod_apply mW,
      ← lintegral_const_mul _ (measurable_measure_prodMk_left mW)]
    congr 1; funext x
    exact volume_Rad_Sec (B := Prod.mk x ⁻¹' D') (measurable_prodMk_left mD') hw0 hw
  have hball : ∀ p : E, p ∈ Metric.ball (0 : E) 1 ↔
      ⟪p, a⟫_ℝ ^ 2 + √(⟪p, b⟫_ℝ ^ 2 + ⟪p, c⟫_ℝ ^ 2) ^ 2 < 1 := by
    intro p
    rw [Real.sq_sqrt (by positivity), ← add_assoc, ← h.norm_sq, mem_ball_zero_iff,
      sq_lt_one_iff₀ (norm_nonneg p)]
  have e1 : ballMeasure {p | (⟪p, a⟫_ℝ, √(⟪p, b⟫_ℝ ^ 2 + ⟪p, c⟫_ℝ ^ 2)) ∈ D} = volume W := by
    rw [← (co_preserving h).measure_preimage mW.nullMeasurableSet, ballMeasure,
      Measure.restrict_apply' measurableSet_ball]
    congr 1; ext p
    simp only [mem_inter_iff, hball]; rfl
  have e2 : ballMeasure {p | (⟪p, a⟫_ℝ, √(⟪p, b⟫_ℝ ^ 2 + ⟪p, c⟫_ℝ ^ 2)) ∈ D ∧
        |⟪p, c⟫_ℝ| * Real.cos w < ⟪p, b⟫_ℝ * Real.sin w} = volume (W ∩ {x | x.2 ∈ Sec w}) := by
    rw [← (co_preserving h).measure_preimage mS.nullMeasurableSet, ballMeasure,
      Measure.restrict_apply' measurableSet_ball]
    congr 1; ext p
    simp only [mem_inter_iff, hball]
    exact and_right_comm
  unfold sh Measure.real
  rw [e1, e2, key, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_div_assoc]

lemma sh_neg (A : Set E) : sh {p | -p ∈ A} = sh A := by
  unfold sh Measure.real ballMeasure
  rw [Measure.restrict_apply' measurableSet_ball, Measure.restrict_apply' measurableSet_ball]
  have : {p : E | -p ∈ A} ∩ Metric.ball 0 1 = Neg.neg ⁻¹' (A ∩ Metric.ball 0 1) := by
    ext p; simp
  rw [this, Measure.measure_preimage_neg]

lemma sh_plane {v : E} (hv : v ≠ 0) : sh {p | ⟪p, v⟫_ℝ = 0} = 0 := by
  have h : volume (((ℝ ∙ v)ᗮ : Submodule ℝ E) : Set E) = 0 := by
    apply Measure.addHaar_submodule
    intro h
    have : v ∈ (ℝ ∙ v)ᗮ := by rw [h]; trivial
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_self_eq_zero] at this
    exact hv this
  have h2 : ballMeasure {p | ⟪p, v⟫_ℝ = 0} = 0 := by
    refine le_antisymm (((Measure.restrict_apply_le _ _).trans (measure_mono ?_)).trans h.le) bot_le
    intro p hp
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.2 hp
  unfold sh Measure.real; rw [h2]; simp

lemma sh_pos {v : E} (hv : v ≠ 0) : 1 / 2 ≤ sh {p | 0 < ⟪p, v⟫_ℝ} := by
  have h1 : sh {p | ⟪p, v⟫_ℝ < 0} = sh {p | 0 < ⟪p, v⟫_ℝ} := by
    rw [← sh_neg {p | 0 < ⟪p, v⟫_ℝ}]; congr 1; ext p; simp
  have h2 : sh (univ : Set E) ≤ _ := sh_mono (B := {p | 0 < ⟪p, v⟫_ℝ} ∪ {p | ⟪p, v⟫_ℝ < 0} ∪
      {p | ⟪p, v⟫_ℝ = 0}) fun p _ => by
    rcases lt_trichotomy ⟪p, v⟫_ℝ 0 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  have h3 := sh_union_le ({p | 0 < ⟪p, v⟫_ℝ} ∪ {p | ⟪p, v⟫_ℝ < 0}) {p | ⟪p, v⟫_ℝ = 0}
  have h4 := sh_union_le {p | 0 < ⟪p, v⟫_ℝ} {p | ⟪p, v⟫_ℝ < 0}
  rw [sh_plane hv] at h3; rw [sh_univ] at h2
  linarith

lemma inner_self_one {v : E} (h : ‖v‖ = 1) : ⟪v, v⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, h]; norm_num

lemma norm_one {v : E} (h : ⟪v, v⟫_ℝ = 1) : ‖v‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg v]

/-- Two orthonormal vectors are part of a frame. -/
lemma exists_third {b c : E} (nb : ‖b‖ = 1) (nc : ‖c‖ = 1) (bc : ⟪b, c⟫_ℝ = 0) :
    ∃ a, Frame a b c := by
  have cb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact bc
  have hon : Orthonormal ℝ (({1, 2} : Set (Fin 3)).domRestrict ![0, b, c]) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [Set.domRestrict, *]
  obtain ⟨f, hf⟩ := hon.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ E = Fintype.card (Fin 3))
  have h1 : f 1 = b := by simpa using hf 1 (by simp)
  have h2 : f 2 = c := by simpa using hf 2 (by simp)
  refine ⟨f 0, f.orthonormal.1 0, nb, nc, ?_, ?_, bc⟩
  · rw [← h1]; exact f.orthonormal.2 (by decide)
  · rw [← h2]; exact f.orthonormal.2 (by decide)

/-- **A lune**: the share of the directions on the positive side of `u` and the negative side of
`v` is the angle between `u` and `v`, divided by `2π`. -/
lemma sh_lune {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h1 : -1 < ⟪u, v⟫_ℝ) (h2 : ⟪u, v⟫_ℝ < 1) :
    sh {p | 0 < ⟪p, u⟫_ℝ ∧ ⟪p, v⟫_ℝ < 0} = Real.arccos ⟪u, v⟫_ℝ / (2 * Real.pi) := by
  have hπ := Real.pi_pos
  have uu := inner_self_one hu
  have vv := inner_self_one hv
  have vu : ⟪v, u⟫_ℝ = ⟪u, v⟫_ℝ := real_inner_comm _ _
  set w := Real.arccos ⟪u, v⟫_ℝ / 2 with hw
  have w0 : 0 < w := by have := Real.arccos_pos.2 h2; positivity
  have w1 : w < Real.pi / 2 := by
    have : Real.arccos ⟪u, v⟫_ℝ < Real.pi := by
      rw [← Real.arccos_neg_one]; exact Real.arccos_lt_arccos le_rfl h1 h2.le
    rw [hw]; linarith
  have hs := Real.sin_pos_of_pos_of_lt_pi w0 (by linarith)
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith, w1⟩
  have h2w : ⟪u, v⟫_ℝ = Real.cos (2 * w) := by
    rw [hw, mul_div_cancel₀ _ two_ne_zero, Real.cos_arccos h1.le h2.le]
  have sq := Real.sin_sq_add_cos_sq w
  rw [Real.cos_two_mul] at h2w
  set s := Real.sin w
  set c := Real.cos w
  have fs : (1 / (2 * s)) * (2 * s) = 1 := by field_simp
  have fc : (1 / (2 * c)) * (2 * c) = 1 := by field_simp
  set S := 1 / (2 * s)
  set C := 1 / (2 * c)
  obtain ⟨a, fr⟩ := exists_third (b := S • (u - v)) (c := C • (u + v))
    (norm_one (by
      simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, uu, vv, vu,
        conj_trivial, h2w]
      linear_combination (S * (2 * s) + 1) * fs - 4 * S ^ 2 * sq))
    (norm_one (by
      simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, uu, vv, vu,
        conj_trivial, h2w]
      linear_combination (C * (2 * c) + 1) * fc))
    (by
      simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_add_right, uu, vv, vu,
        conj_trivial]; ring)
  have h := sh_sector fr (D := univ) MeasurableSet.univ w0.le w1.le
  simp only [mem_univ, true_and, ofPred_true, sh_univ, mul_one] at h
  rw [show Real.arccos ⟪u, v⟫_ℝ / (2 * Real.pi) = w / Real.pi by rw [hw]; field_simp, ← h]
  congr 1; ext p
  simp only [mem_ofPred_eq, inner_smul_right, inner_sub_right, inner_add_right]
  set x := ⟪p, u⟫_ℝ
  set y := ⟪p, v⟫_ℝ
  have e1 : S * (x - y) * s = (x - y) / 2 := by linear_combination (x - y) / 2 * fs
  have e2 : C * (x + y) * c = (x + y) / 2 := by linear_combination (x + y) / 2 * fc
  rw [show |C * (x + y)| * c = |(x + y) / 2| by rw [← e2, abs_mul _ c, abs_of_pos hc], e1, abs_lt]
  constructor
  · rintro ⟨h, h'⟩; constructor <;> linarith
  · rintro ⟨h, h'⟩; constructor <;> linarith

lemma measurable_side (v : E) : MeasurableSet {p : E | 0 < ⟪p, v⟫_ℝ} :=
  measurableSet_lt (by fun_prop) (by fun_prop)

lemma measurable_side' (v : E) : MeasurableSet {p : E | ⟪p, v⟫_ℝ < 0} :=
  measurableSet_lt (by fun_prop) (by fun_prop)

/-- **A spherical triangle** (half of Girard's theorem): the directions on the positive side of three
planes with unit normals `u, v, w` have at least the share `1/2 - (sum of the angles)/(4π)`. -/
lemma sh_tri {u v w : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (uv : |⟪u, v⟫_ℝ| < 1) (uw : |⟪u, w⟫_ℝ| < 1) (vw : |⟪v, w⟫_ℝ| < 1) :
    1 / 2 - (Real.arccos ⟪u, v⟫_ℝ + Real.arccos ⟪u, w⟫_ℝ + Real.arccos ⟪v, w⟫_ℝ) / (4 * Real.pi)
      ≤ sh {p | 0 < ⟪p, u⟫_ℝ ∧ 0 < ⟪p, v⟫_ℝ ∧ 0 < ⟪p, w⟫_ℝ} := by
  have n0 : ∀ v : E, ‖v‖ = 1 → v ≠ 0 := fun v h => by rintro rfl; simp at h
  have l1 := sh_lune hu hv (abs_lt.1 uv).1 (abs_lt.1 uv).2
  have l2 := sh_lune hu hw (abs_lt.1 uw).1 (abs_lt.1 uw).2
  have l3 := sh_lune hv hw (abs_lt.1 vw).1 (abs_lt.1 vw).2
  have hp := sh_pos (n0 u hu)
  set A := {p : E | 0 < ⟪p, u⟫_ℝ ∧ 0 < ⟪p, v⟫_ℝ ∧ 0 < ⟪p, w⟫_ℝ}
  set M1 := {p : E | 0 < ⟪p, u⟫_ℝ ∧ 0 < ⟪p, v⟫_ℝ ∧ ⟪p, w⟫_ℝ < 0} with hM1
  set M2 := {p : E | 0 < ⟪p, u⟫_ℝ ∧ ⟪p, v⟫_ℝ < 0 ∧ 0 < ⟪p, w⟫_ℝ} with hM2
  set M3 := {p : E | 0 < ⟪p, u⟫_ℝ ∧ ⟪p, v⟫_ℝ < 0 ∧ ⟪p, w⟫_ℝ < 0} with hM3
  set M2' := {p : E | ⟪p, u⟫_ℝ < 0 ∧ 0 < ⟪p, v⟫_ℝ ∧ ⟪p, w⟫_ℝ < 0} with hM2'
  have m2 : MeasurableSet M2 :=
    (measurable_side u).inter ((measurable_side' v).inter (measurable_side w))
  have m3 : MeasurableSet M3 :=
    (measurable_side u).inter ((measurable_side' v).inter (measurable_side' w))
  have m2' : MeasurableSet M2' :=
    (measurable_side' u).inter ((measurable_side v).inter (measurable_side' w))
  have e2 : sh M2' = sh M2 := by
    rw [← sh_neg M2]; congr 1; ext p; simp [hM2, hM2']
  have cover : {p : E | 0 < ⟪p, u⟫_ℝ} ⊆
      ((((A ∪ M1) ∪ M2) ∪ M3) ∪ {p | ⟪p, v⟫_ℝ = 0}) ∪ {p | ⟪p, w⟫_ℝ = 0} := by
    intro p hp
    have hp : 0 < ⟪p, u⟫_ℝ := hp
    rcases lt_trichotomy ⟪p, v⟫_ℝ 0 with h | h | h
    · rcases lt_trichotomy ⟪p, w⟫_ℝ 0 with h' | h' | h'
      · exact Or.inl (Or.inl (Or.inr ⟨hp, h, h'⟩))
      · exact Or.inr h'
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hp, h, h'⟩)))
    · exact Or.inl (Or.inr h)
    · rcases lt_trichotomy ⟪p, w⟫_ℝ 0 with h' | h' | h'
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hp, h, h'⟩))))
      · exact Or.inr h'
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hp, h, h'⟩))))
  have c0 := sh_mono cover
  have c1 := sh_union_le ((((A ∪ M1) ∪ M2) ∪ M3) ∪ {p | ⟪p, v⟫_ℝ = 0}) {p | ⟪p, w⟫_ℝ = 0}
  have c2 := sh_union_le (((A ∪ M1) ∪ M2) ∪ M3) {p | ⟪p, v⟫_ℝ = 0}
  have c3 := sh_union_le ((A ∪ M1) ∪ M2) M3
  have c4 := sh_union_le (A ∪ M1) M2
  have c5 := sh_union_le A M1
  rw [sh_plane (n0 w hw)] at c1
  rw [sh_plane (n0 v hv)] at c2
  have d1 : sh M2 + sh M3 ≤ sh {p | 0 < ⟪p, u⟫_ℝ ∧ ⟪p, v⟫_ℝ < 0} := by
    rw [← sh_union (disjoint_left.2 fun p h h' => lt_asymm h.2.2 h'.2.2) m3]
    exact sh_mono (union_subset (fun p h => ⟨h.1, h.2.1⟩) fun p h => ⟨h.1, h.2.1⟩)
  have d2 : sh M1 + sh M3 ≤ sh {p | 0 < ⟪p, u⟫_ℝ ∧ ⟪p, w⟫_ℝ < 0} := by
    rw [← sh_union (disjoint_left.2 fun p h h' => lt_asymm h.2.1 h'.2.1) m3]
    exact sh_mono (union_subset (fun p h => ⟨h.1, h.2.2⟩) fun p h => ⟨h.1, h.2.2⟩)
  have d3 : sh M1 + sh M2' ≤ sh {p | 0 < ⟪p, v⟫_ℝ ∧ ⟪p, w⟫_ℝ < 0} := by
    rw [← sh_union (disjoint_left.2 fun p h h' => lt_asymm h.1 h'.1) m2']
    exact sh_mono (union_subset (fun p h => ⟨h.2.1, h.2.2⟩) fun p h => ⟨h.2.1, h.2.2⟩)
  rw [l1] at d1; rw [l2] at d2; rw [l3, e2] at d3
  have e : (Real.arccos ⟪u, v⟫_ℝ + Real.arccos ⟪u, w⟫_ℝ + Real.arccos ⟪v, w⟫_ℝ) / (4 * Real.pi)
      = (Real.arccos ⟪u, v⟫_ℝ / (2 * Real.pi) + Real.arccos ⟪u, w⟫_ℝ / (2 * Real.pi)
        + Real.arccos ⟪v, w⟫_ℝ / (2 * Real.pi)) / 2 := by ring
  rw [e]; linarith

end Polygon
