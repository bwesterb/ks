import TwoWinners.Tetra
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# The share of a cone over a triangle, from the mean of the squared length

For three vectors `V 0, V 1, V 2` let `M` be the mean of `‖∑ μ i V i‖²` over the barycentric simplex.  The cone they span has at
least the share `|det V|/(8 π M^(3/2))` of all directions.  This is Jensen's inequality for the exponent `-3/2` (044, section 2:
"by convexity of the inverse three-halves power"); no chart is needed, and the three vectors need not have the same height.

Proof: `∫ φ(√q)` over the octant `l > 0` with `φ(r) = (1+r) e^(-r)`, `q` the quadratic form; `φ(√q)` is convex in `q` with the
derivative `-e^(-√q)/2`, so its tangent at `q = M (∑ l)²` has integrals that are products of three.
-/

open MeasureTheory Set Real
open scoped ENNReal Pointwise

namespace ThirtySixContacts

/-- The open octant. -/
def Oct : Set (Fin 3 → ℝ) := univ.pi fun _ => Ioi 0

lemma measurable_Oct : MeasurableSet Oct := MeasurableSet.univ_pi fun _ => measurableSet_Ioi

lemma mem_Oct {l : Fin 3 → ℝ} : l ∈ Oct ↔ ∀ i, 0 < l i := by simp [Oct]

lemma moment_one {c : ℝ} (hc : 0 < c) (k : ℕ) :
    IntegrableOn (fun t => t ^ k * exp (-(c * t))) (Ioi 0) ∧ ∫ t in Ioi (0:ℝ), t ^ k * exp (-(c * t)) = k.factorial / c ^ (k + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := k + 1) (r := c) (by positivity) hc
  have e : ∀ t : ℝ, t ^ ((k:ℝ) + 1 - 1) = t ^ k := fun t => by rw [add_sub_cancel_right, rpow_natCast]
  simp only [e] at h
  rw [Real.Gamma_nat_eq_factorial, show ((k:ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; rfl, rpow_natCast] at h
  have v : ∫ t in Ioi (0:ℝ), t ^ k * exp (-(c * t)) = k.factorial / c ^ (k + 1) := by rw [h, one_div, inv_pow]; field_simp
  refine ⟨?_, v⟩
  by_contra hn
  have := integral_undef hn
  rw [v] at this
  have : (0:ℝ) < k.factorial / c ^ (k + 1) := by positivity
  linarith

/-- Integrable on the octant, with the integral `v`. -/
def IV (f : (Fin 3 → ℝ) → ℝ) (v : ℝ) : Prop := IntegrableOn f Oct ∧ ∫ l in Oct, f l = v

lemma IV.add' {f g : (Fin 3 → ℝ) → ℝ} {v w : ℝ} (hf : IV f v) (hg : IV g w) : IV (fun l => f l + g l) (v + w) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

lemma IV.mul' {f : (Fin 3 → ℝ) → ℝ} {v : ℝ} (hf : IV f v) (r : ℝ) : IV (fun l => r * f l) (r * v) :=
  ⟨hf.1.const_mul r, by rw [integral_const_mul, hf.2]⟩

/-- The integral of a monomial times `e^(-c ∑ l)` over the octant. -/
lemma moment {c : ℝ} (hc : 0 < c) (k : Fin 3 → ℕ) :
    IV (fun l : Fin 3 → ℝ => ∏ i, l i ^ k i * exp (-(c * l i))) (∏ i, ((k i).factorial : ℝ) / c ^ (k i + 1)) := by
  have r : (volume : Measure (Fin 3 → ℝ)).restrict Oct = Measure.pi fun _ => (volume : Measure ℝ).restrict (Ioi 0) := by
    rw [Oct, volume_pi, Measure.restrict_pi_pi]
  constructor
  · rw [IntegrableOn, r]
    exact Integrable.fintype_prod (f := fun i t => t ^ k i * exp (-(c * t))) fun i => (moment_one hc (k i)).1
  · rw [r, integral_fintype_prod_eq_prod (f := fun i t => t ^ k i * exp (-(c * t)))]
    exact Finset.prod_congr rfl fun i _ => (moment_one hc (k i)).2

/-- `φ(√q) = (1 + √q) e^(-√q)` lies above its tangents. -/
lemma phi_tangent {q m : ℝ} (hq : 0 ≤ q) (hm : 0 ≤ m) :
    (1 + m) * exp (-m) - exp (-m) / 2 * (q - m ^ 2) ≤ (1 + √q) * exp (-√q) := by
  obtain ⟨r, r0, rfl⟩ : ∃ r, 0 ≤ r ∧ q = r ^ 2 := ⟨√q, sqrt_nonneg q, (sq_sqrt hq).symm⟩
  rw [sqrt_sq r0]
  -- g r = (1+r) e^{-r} + e^{-m}/2 r² has its minimum at m
  let g : ℝ → ℝ := fun r => (1 + r) * exp (-r) + exp (-m) / 2 * r ^ 2
  have dg : ∀ r, HasDerivAt g (r * (exp (-m) - exp (-r))) r := fun r => by
    have h1 : HasDerivAt (fun r : ℝ => exp (-r)) (exp (-r) * (-1)) r := (hasDerivAt_neg r).exp
    refine ((((hasDerivAt_id r).const_add 1).mul h1).add ((hasDerivAt_pow 2 r).const_mul (exp (-m) / 2))).congr_deriv ?_
    simp only [id]; push_cast; ring
  have cg : Continuous g := continuous_iff_continuousAt.2 fun r => (dg r).continuousAt
  have key : g m ≤ g r := by
    rcases le_total m r with h | h
    · refine monotoneOn_of_deriv_nonneg (convex_Ici m) cg.continuousOn (fun x _ => (dg x).differentiableAt.differentiableWithinAt)
        (fun x hx => ?_) (mem_Ici.2 le_rfl) h h
      rw [interior_Ici] at hx
      rw [(dg x).deriv]
      exact mul_nonneg (hm.trans hx.le) (sub_nonneg.2 (exp_le_exp.2 (by linarith [mem_Ioi.1 hx])))
    · refine antitoneOn_of_deriv_nonpos (convex_Icc 0 m) cg.continuousOn (fun x _ => (dg x).differentiableAt.differentiableWithinAt)
        (fun x hx => ?_) ⟨r0, h⟩ ⟨hm, le_rfl⟩ h
      rw [interior_Icc] at hx
      rw [(dg x).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos hx.1.le (sub_nonpos.2 (exp_le_exp.2 (by linarith [hx.2])))
  simp only [g] at key
  linarith

/-- The quadratic form of three vectors (rows). -/
def qf (V : Matrix (Fin 3) (Fin 3) ℝ) (l : Fin 3 → ℝ) : ℝ := ∑ j, (∑ i, l i * V i j) ^ 2

/-- The mean of the quadratic form over the simplex. -/
noncomputable def mean (V : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (∑ j, (V 0 j ^ 2 + V 1 j ^ 2 + V 2 j ^ 2 + V 0 j * V 1 j + V 0 j * V 2 j + V 1 j * V 2 j)) / 6

lemma qf_nonneg (V : Matrix (Fin 3) (Fin 3) ℝ) (l : Fin 3 → ℝ) : 0 ≤ qf V l := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma continuous_qf (V : Matrix (Fin 3) (Fin 3) ℝ) : Continuous (qf V) := by unfold qf; fun_prop

lemma qf_smul (V : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ) (l : Fin 3 → ℝ) : qf V (r • l) = r ^ 2 * qf V l := by
  unfold qf; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_pow, Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring

/-- The part of the octant where the form is less than 1. -/
def QB (V : Matrix (Fin 3) (Fin 3) ℝ) : Set (Fin 3 → ℝ) := {l | l ∈ Oct ∧ qf V l < 1}

lemma measurable_QB (V : Matrix (Fin 3) (Fin 3) ℝ) : MeasurableSet (QB V) :=
  measurable_Oct.inter (measurableSet_lt (continuous_qf V).measurable measurable_const)

lemma volume_scaled (V : Matrix (Fin 3) (Fin 3) ℝ) {s : ℝ} (hs : 0 < s) :
    volume {l | l ∈ Oct ∧ √(qf V l) < s} = ENNReal.ofReal (s ^ 3) * volume (QB V) := by
  have e : {l | l ∈ Oct ∧ √(qf V l) < s} = s • QB V := by
    ext l
    rw [mem_smul_set_iff_inv_smul_mem₀ hs.ne']
    simp only [QB, mem_ofPred_eq, mem_Oct, qf_smul, Pi.smul_apply, smul_eq_mul, sqrt_lt' hs]
    refine and_congr (forall_congr' fun i => (mul_pos_iff_of_pos_left (inv_pos.2 hs)).symm) ?_
    rw [inv_pow, inv_mul_lt_one₀ (by positivity)]
  rw [e, Measure.addHaar_smul]
  congr 2
  rw [Module.finrank_fin_fun, abs_of_pos (by positivity)]

/-- `φ(r) = ∫_r^∞ s e^(-s) ds`. -/
lemma phi_int {r : ℝ} (hr : 0 ≤ r) : ENNReal.ofReal ((1 + r) * exp (-r)) = ∫⁻ s in Ioi (0:ℝ), if r < s then ENNReal.ofReal (s * exp (-s)) else 0 := by
  have d : ∀ x ∈ Ici r, HasDerivAt (fun s => -((1 + s) * exp (-s))) (x * exp (-x)) x := fun x _ => by
    have h1 : HasDerivAt (fun r : ℝ => exp (-r)) (exp (-x) * (-1)) x := (hasDerivAt_neg x).exp
    refine (((hasDerivAt_id x).const_add 1).mul h1).neg.congr_deriv ?_
    simp only [id]; ring
  have lim : Filter.Tendsto (fun s : ℝ => -((1 + s) * exp (-s))) Filter.atTop (nhds 0) := by
    have a := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have b := tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    have := (a.add b).neg
    simp only [add_zero, neg_zero] at this
    refine this.congr fun s => ?_
    rw [pow_one, pow_zero]; ring
  have p : ∀ x ∈ Ioi r, 0 ≤ x * exp (-x) := fun x hx => mul_nonneg (hr.trans (le_of_lt hx)) (exp_pos _).le
  have i := integrableOn_Ioi_deriv_of_nonneg' d p lim
  have v := integral_Ioi_of_hasDerivAt_of_nonneg' d p lim
  rw [zero_sub, neg_neg] at v
  rw [← v, ofReal_integral_eq_lintegral_ofReal i ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall p))]
  have e : ∀ s : ℝ, (if r < s then ENNReal.ofReal (s * exp (-s)) else 0) = (Ioi r).indicator (fun s => ENNReal.ofReal (s * exp (-s))) s :=
    fun s => by simp [indicator_apply]
  simp only [e]
  rw [setLIntegral_indicator measurableSet_Ioi, inter_eq_self_of_subset_left (Ioi_subset_Ioi hr)]

/-- The layers. -/
lemma layers (V : Matrix (Fin 3) (Fin 3) ℝ) :
    ∫⁻ l in Oct, ENNReal.ofReal ((1 + √(qf V l)) * exp (-√(qf V l))) = 24 * volume (QB V) := by
  simp only [phi_int (sqrt_nonneg _)]
  have cs : Continuous fun l => √(qf V l) := continuous_sqrt.comp (continuous_qf V)
  rw [lintegral_lintegral_swap]
  swap
  · refine Measurable.aemeasurable ?_
    refine Measurable.ite (measurableSet_lt (cs.measurable.comp measurable_fst) measurable_snd) ?_ measurable_const
    exact ((continuous_snd.mul (Real.continuous_exp.comp continuous_snd.neg)).measurable).ennreal_ofReal
  have e : ∀ s ∈ Ioi (0:ℝ), (∫⁻ l in Oct, if √(qf V l) < s then ENNReal.ofReal (s * exp (-s)) else 0) =
      ENNReal.ofReal (s ^ 4 * exp (-(1 * s))) * volume (QB V) := by
    intro s hs
    have hs : (0:ℝ) < s := hs
    have mS : MeasurableSet {l | √(qf V l) < s} := measurableSet_lt cs.measurable measurable_const
    have e1 : ∀ l, (if √(qf V l) < s then ENNReal.ofReal (s * exp (-s)) else 0) =
      {l | √(qf V l) < s}.indicator (fun _ => ENNReal.ofReal (s * exp (-s))) l := fun l => by simp [indicator_apply]
    simp only [e1]
    rw [lintegral_indicator_const mS, Measure.restrict_apply mS, inter_comm]
    change _ * volume {l | l ∈ Oct ∧ √(qf V l) < s} = _
    rw [volume_scaled V hs, ← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hs.le (exp_pos _).le)]
    congr 2; rw [one_mul]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi e, lintegral_mul_const _ (by fun_prop)]
  obtain ⟨i, v⟩ := moment_one one_pos 4
  rw [← ofReal_integral_eq_lintegral_ofReal i ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun s (hs : (0:ℝ) < s) => by positivity)), v]
  congr 1; norm_num [Nat.factorial]

/-- **The volume** of the part of the octant where the form is less than 1. -/
theorem volume_QB (V : Matrix (Fin 3) (Fin 3) ℝ) (hM : 0 < mean V) : ENNReal.ofReal (1 / (6 * √(mean V) ^ 3)) ≤ volume (QB V) := by
  set c := √(mean V) with hc
  have c0 : 0 < c := sqrt_pos.2 hM
  have c2 : c ^ 2 = mean V := sq_sqrt hM.le
  let mon : (Fin 3 → ℕ) → (Fin 3 → ℝ) → ℝ := fun k l => ∏ i, l i ^ k i * exp (-(c * l i))
  let q : Fin 3 → Fin 3 → ℝ := fun i i' => ∑ j, V i j * V i' j
  let T : (Fin 3 → ℝ) → ℝ := fun l => mon ![0, 0, 0] l + (c * mon ![1, 0, 0] l + (c * mon ![0, 1, 0] l + (c * mon ![0, 0, 1] l +
    ((c ^ 2 - q 0 0) / 2 * mon ![2, 0, 0] l + ((c ^ 2 - q 1 1) / 2 * mon ![0, 2, 0] l + ((c ^ 2 - q 2 2) / 2 * mon ![0, 0, 2] l +
    ((c ^ 2 - q 0 1) * mon ![1, 1, 0] l + ((c ^ 2 - q 0 2) * mon ![1, 0, 1] l + (c ^ 2 - q 1 2) * mon ![0, 1, 1] l))))))))
  have eT : ∀ l, T l = (1 + c * (l 0 + l 1 + l 2)) * exp (-(c * (l 0 + l 1 + l 2))) -
      exp (-(c * (l 0 + l 1 + l 2))) / 2 * (qf V l - (c * (l 0 + l 1 + l 2)) ^ 2) := fun l => by
    have : exp (-(c * (l 0 + l 1 + l 2))) = exp (-(c * l 0)) * exp (-(c * l 1)) * exp (-(c * l 2)) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    rw [this]
    simp only [T, mon, q, qf, Fin.prod_univ_three, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have i := fun k => moment c0 k
  have all := (i ![0, 0, 0]).add' (((i ![1, 0, 0]).mul' c).add' (((i ![0, 1, 0]).mul' c).add' (((i ![0, 0, 1]).mul' c).add'
    (((i ![2, 0, 0]).mul' ((c ^ 2 - q 0 0) / 2)).add' (((i ![0, 2, 0]).mul' ((c ^ 2 - q 1 1) / 2)).add' (((i ![0, 0, 2]).mul' ((c ^ 2 - q 2 2) / 2)).add'
    (((i ![1, 1, 0]).mul' (c ^ 2 - q 0 1)).add' (((i ![1, 0, 1]).mul' (c ^ 2 - q 0 2)).add' ((i ![0, 1, 1]).mul' (c ^ 2 - q 1 2))))))))))
  have iT : IntegrableOn T Oct := all.1
  have vT : ∫ l in Oct, T l = 4 / c ^ 3 := by
    refine all.2.trans ?_
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have h6 : 6 * c ^ 2 = q 0 0 + q 1 1 + q 2 2 + q 0 1 + q 0 2 + q 1 2 := by
      rw [c2]; simp only [mean, q, Fin.sum_univ_three]; ring
    norm_num [Nat.factorial]
    field_simp
    linarith
  have le : ENNReal.ofReal (4 / c ^ 3) ≤ 24 * volume (QB V) := by
    rw [← vT, ← layers V]
    have a : ∫ l in Oct, T l ≤ ∫ l in Oct, max (T l) 0 := integral_mono iT iT.pos_part fun l => le_max_left _ _
    refine (ENNReal.ofReal_le_ofReal a).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal iT.pos_part (.of_forall fun l => le_max_right _ _)]
    refine setLIntegral_mono' measurable_Oct fun l hl => ENNReal.ofReal_le_ofReal (max_le ?_ (by positivity))
    have p := mem_Oct.1 hl
    have : 0 ≤ c * (l 0 + l 1 + l 2) := mul_nonneg c0.le (by linarith [p 0, p 1, p 2])
    rw [eT]
    exact phi_tangent (qf_nonneg V l) this
  have e : ENNReal.ofReal (4 / c ^ 3) = 24 * ENNReal.ofReal (1 / (6 * c ^ 3)) := by
    rw [show (24 : ENNReal) = ENNReal.ofReal 24 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; field_simp; norm_num
  rw [e] at le
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 le

open TriangleRules (E) in
open scoped InnerProductSpace in
/-- **The share of a cone** spanned by three vectors (rows of `V`, coordinates in the frame) is at least `|det V|/(8 π M^(3/2))`,
`M` the mean of the squared length over the triangle. -/
theorem cone_mean {a b c : E} (h : Polygon.Frame a b c) (V : Matrix (Fin 3) (Fin 3) ℝ) :
    |V.det| / (8 * π * √(mean V) ^ 3) ≤
      StarBases.sh {p | ∃ l : Fin 3 → ℝ, (∀ i, 0 < l i) ∧ ∀ j, TwoWinners.cf a b c p j = ∑ i, l i * V i j} := by
  rcases le_or_gt (mean V) 0 with hM | hM
  · rw [sqrt_eq_zero_of_nonpos hM]; simpa using StarBases.sh_nonneg _
  by_cases d0 : V.det = 0
  · rw [d0]; simpa using StarBases.sh_nonneg _
  set S := {p | ∃ l : Fin 3 → ℝ, (∀ i, 0 < l i) ∧ ∀ j, TwoWinners.cf a b c p j = ∑ i, l i * V i j} with hS
  have c0 : 0 < √(mean V) := sqrt_pos.2 hM
  let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' V.transpose
  have hL : ∀ l j, L l j = ∑ i, l i * V i j := by
    intro l j
    simp only [L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  have dL : LinearMap.det L = V.det := by simp only [L]; rw [LinearMap.det_toLin', Matrix.det_transpose]
  have sub : TwoWinners.cf a b c ⁻¹' (L '' QB V) ⊆ S ∩ Metric.ball 0 1 := by
    rintro p ⟨l, ⟨l0, l1⟩, hp⟩
    refine ⟨⟨l, mem_Oct.1 l0, fun j => by rw [← hp, hL]⟩, ?_⟩
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg p), TwoWinners.cf_norm h, ← hp]
    simp only [hL]; exact l1
  have inj : Function.Injective L := by
    have : LinearMap.det L ≠ 0 := by rw [dL]; exact d0
    exact (LinearEquiv.ofIsUnitDet (f := L) (v := Pi.basisFun ℝ (Fin 3)) (v' := Pi.basisFun ℝ (Fin 3)) (by
      rw [LinearMap.det_toMatrix]; exact this.isUnit)).injective
  have mL : MeasurableSet (L '' QB V) :=
    (measurable_QB V).image_of_continuousOn_injOn (LinearMap.continuous_of_finiteDimensional L).continuousOn inj.injOn
  have vol : ENNReal.ofReal (|V.det| * (1 / (6 * √(mean V) ^ 3))) ≤ TenBases.ballMeasure S := by
    rw [TenBases.ballMeasure, Measure.restrict_apply' measurableSet_ball]
    refine le_trans ?_ (measure_mono sub)
    rw [(TwoWinners.cf_preserving h).measure_preimage mL.nullMeasurableSet, Measure.addHaar_image_linearMap, dL,
      ENNReal.ofReal_mul (abs_nonneg _)]
    gcongr
    exact volume_QB V hM
  have fin : TenBases.ballMeasure S ≠ ⊤ := by
    rw [TenBases.ballMeasure, Measure.restrict_apply' measurableSet_ball]
    exact ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have := (ENNReal.ofReal_le_iff_le_toReal fin).1 vol
  unfold StarBases.sh Measure.real
  rw [le_div_iff₀ StarBases.ball_pos]
  refine le_trans (le_of_eq ?_) this
  field_simp; ring

end ThirtySixContacts
