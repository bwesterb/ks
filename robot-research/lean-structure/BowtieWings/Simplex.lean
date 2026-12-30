import Mates.Area
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The share of a thin triangle, from below

The cone over a triangle with corners `v 0, v 1, v 2` contains, inside the unit ball, the simplex with corners
`0` and `v i / ‖v i‖`.  So its share is at least `|det| / (8 π ‖v 0‖ ‖v 1‖ ‖v 2‖)`.  This replaces the
density bound of math-model 017.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace BowtieWings

open TriangleRules (E)
open StarBases Polygon

/-- The open simplex of the coordinate vectors. -/
def Splx : Set (Fin 3 → ℝ) := {q | (∀ i, 0 < q i) ∧ ∑ i, q i < 1}

lemma measurable_Splx : MeasurableSet Splx := by
  unfold Splx
  rw [ofPred_and, ofPred_forall]
  exact (MeasurableSet.iInter fun i => measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))

/-- Changing signs. -/
lemma flip_preserving (σ : Fin 3 → Bool) :
    MeasurePreserving (fun q : Fin 3 → ℝ => fun i => if σ i then q i else -q i) := by
  refine volume_preserving_pi (f := fun i (r : ℝ) => if σ i then r else -r) fun i => ?_
  cases σ i
  · simpa using Measure.measurePreserving_neg (volume : Measure ℝ)
  · simp only [ite_true]; exact MeasurePreserving.id (volume : Measure ℝ)

lemma vol_octahedron : volume {q : Fin 3 → ℝ | ∑ i, |q i| < 1} = ENNReal.ofReal (4 / 3) := by
  have h := MeasureTheory.volume_sum_rpow_lt_one (Fin 3) (p := 1) le_rfl
  simp only [Real.rpow_one] at h
  rw [h]
  congr 1
  have g4 : Real.Gamma ((3:ℕ) / 1 + 1) = 6 := by
    rw [div_one, Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  have g2 : Real.Gamma (1 / 1 + 1) = 1 := by norm_num
  rw [Fintype.card_fin, g4, g2]; norm_num

lemma coord_null (i : Fin 3) : volume {q : Fin 3 → ℝ | q i = 0} = 0 := by
  have : {q : Fin 3 → ℝ | q i = 0} = (fun q : Fin 3 → ℝ => q i) ⁻¹' {0} := rfl
  rw [this]
  exact (volume_preserving_eval_null i)
where
  volume_preserving_eval_null (i : Fin 3) :
      volume ((fun q : Fin 3 → ℝ => q i) ⁻¹' {0}) = 0 := by
    have := (Measure.quasiMeasurePreserving_eval (fun _ : Fin 3 => (volume : Measure ℝ)) i).preimage_null
      (s := {0}) (by simp)
    exact this

lemma vol_Splx : ENNReal.ofReal (1 / 6) ≤ volume Splx := by
  have hc : {q : Fin 3 → ℝ | ∑ i, |q i| < 1} ⊆
      (⋃ σ : Fin 3 → Bool, (fun q : Fin 3 → ℝ => fun i => if σ i then q i else -q i) ⁻¹' Splx) ∪
        ⋃ i : Fin 3, {q | q i = 0} := by
    intro q hq
    by_cases h : ∃ i, q i = 0
    · obtain ⟨i, hi⟩ := h; exact Or.inr (mem_iUnion.2 ⟨i, hi⟩)
    push Not at h
    refine Or.inl (mem_iUnion.2 ⟨fun i => decide (0 < q i), ?_⟩)
    have e : ∀ i, (if decide (0 < q i) = true then q i else -q i) = |q i| := by
      intro i
      by_cases hi : 0 < q i
      · simp [hi, abs_of_pos hi]
      · simp [hi, abs_of_nonpos (not_lt.1 hi)]
    refine ⟨fun i => ?_, ?_⟩
    · show 0 < (if decide (0 < q i) = true then q i else -q i)
      rw [e]; exact abs_pos.2 (h i)
    · show ∑ i, (if decide (0 < q i) = true then q i else -q i) < 1
      simp only [e]; exact hq
  have h := measure_mono (μ := volume) hc
  rw [vol_octahedron] at h
  have h2 := h.trans (measure_union_le _ _)
  have h3 : volume (⋃ i : Fin 3, {q : Fin 3 → ℝ | q i = 0}) = 0 := measure_iUnion_null coord_null
  rw [h3, add_zero] at h2
  have h4 := h2.trans (measure_iUnion_fintype_le _ _)
  simp only [fun σ => (flip_preserving σ).measure_preimage measurable_Splx.nullMeasurableSet,
    Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Fintype.card_fin, nsmul_eq_mul] at h4
  norm_num at h4
  have fin : volume Splx ≠ ⊤ := by
    refine ((measure_mono (fun q hq => ?_)).trans_lt (vol_octahedron.trans_lt ENNReal.ofReal_lt_top)).ne
    show ∑ i, |q i| < 1
    simp only [abs_of_pos (hq.1 _)]; exact hq.2
  have h5 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) fin) h4
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_mul] at h5
  refine (ENNReal.ofReal_le_iff_le_toReal fin).2 ?_
  norm_num at h5
  linarith

/-- The orthonormal basis of a frame. -/
lemma exists_basis {a b c : E} (h : Frame a b c) : ∃ B : OrthonormalBasis (Fin 3) ℝ E,
    B 0 = a ∧ B 1 = b ∧ B 2 = c := by
  have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.ab
  have ca : ⟪c, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.ac
  have cb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.bc
  have on : Orthonormal ℝ ![a, b, c] := by
    refine ⟨fun i => by fin_cases i <;> simp [h.na, h.nb, h.nc], fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all [h.ab, h.ac, h.bc]
  have hc : Fintype.card (Fin 3) = Module.finrank ℝ E := by simp
  refine ⟨(basisOfOrthonormalOfCardEqFinrank on hc).toOrthonormalBasis (by simpa using on), ?_, ?_, ?_⟩ <;>
    simp

/-- The point of the plane at distance 1 with the coordinates `y`, `t`. -/
def pt (a b c : E) (y t : ℝ) : E := a + y • b + t • c

lemma norm_pt {a b c : E} (h : Frame a b c) (y t : ℝ) : ‖pt a b c y t‖ ^ 2 = 1 + y ^ 2 + t ^ 2 := by
  have aa := inner_self_one h.na
  have bb := inner_self_one h.nb
  have cc := inner_self_one h.nc
  have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.ab
  have ca : ⟪c, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.ac
  have cb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.bc
  rw [← real_inner_self_eq_norm_sq]
  simp only [pt, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, aa, bb, cc, h.ab, h.ac,
    h.bc, ba, ca, cb, conj_trivial]
  ring

/-- **The share of a triangle, from below.** -/
theorem simplex_share {a b c : E} (h : Frame a b c) (y t : Fin 3 → ℝ) {A : Set E}
    (hA : ∀ r : Fin 3 → ℝ, (∀ i, 0 < r i) → ∑ i, r i • pt a b c (y i) (t i) ∈ A) :
    |(y 1 - y 0) * (t 2 - t 0) - (y 2 - y 0) * (t 1 - t 0)| /
      (8 * Real.pi * ∏ i, √(1 + y i ^ 2 + t i ^ 2)) ≤ sh A := by
  have hπ := Real.pi_pos
  obtain ⟨B, rfl, rfl, rfl⟩ := exists_basis h
  set n : Fin 3 → ℝ := fun i => √(1 + y i ^ 2 + t i ^ 2) with hn
  have n0 : ∀ i, 0 < n i := fun i => Real.sqrt_pos.2 (by positivity)
  have nn : ∀ i, ‖pt (B 0) (B 1) (B 2) (y i) (t i)‖ = n i := fun i => by
    show _ = √(1 + y i ^ 2 + t i ^ 2)
    rw [← norm_pt h, Real.sqrt_sq (norm_nonneg _)]
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![1 / n 0, 1 / n 1, 1 / n 2; y 0 / n 0, y 1 / n 1, y 2 / n 2;
    t 0 / n 0, t 1 / n 1, t 2 / n 2]
  let L : E →ₗ[ℝ] E := Matrix.toLin B.toBasis B.toBasis M
  have dL : LinearMap.det L = ((y 1 - y 0) * (t 2 - t 0) - (y 2 - y 0) * (t 1 - t 0)) / ∏ i, n i := by
    rw [LinearMap.det_toLin, Matrix.det_fin_three, Fin.prod_univ_three]
    have := (n0 0).ne'; have := (n0 1).ne'; have := (n0 2).ne'
    simp [M]
    field_simp
    ring
  let S : Set E := {q | WithLp.ofLp (B.repr q) ∈ Splx}
  have LB : ∀ q, L q = ∑ i, (B.repr q i / n i) • pt (B 0) (B 1) (B 2) (y i) (t i) := by
    intro q
    conv_lhs => rw [← B.sum_repr q]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := Matrix.toLin_self B.toBasis B.toBasis M j
    simp only [OrthonormalBasis.coe_toBasis] at this
    rw [map_smul, this, Fin.sum_univ_three]
    have := (n0 j).ne'
    simp only [pt, smul_add, smul_smul]
    fin_cases j <;> simp [M] <;> module
  have vS : volume S = volume Splx := by
    have m1 := B.measurePreserving_repr
    have m2 := PiLp.volume_preserving_ofLp (Fin 3)
    exact (m2.comp m1).measure_preimage measurable_Splx.nullMeasurableSet
  have sub : L '' S ⊆ Metric.ball 0 1 ∩ A := by
    rintro _ ⟨q, ⟨hq, hq1⟩, rfl⟩
    rw [LB]
    refine ⟨?_, hA _ fun i => div_pos (hq i) (n0 i)⟩
    rw [mem_ball_zero_iff]
    refine (norm_sum_le _ _).trans_lt (lt_of_le_of_lt (le_of_eq ?_) hq1)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_smul, nn, Real.norm_eq_abs, abs_of_pos (div_pos (hq i) (n0 i))]
    have := (n0 i).ne'; field_simp
  have v1 := measure_mono (μ := (volume : Measure E)) sub
  rw [Measure.addHaar_image_linearMap, vS] at v1
  have v2 := (mul_le_mul_right vol_Splx _).trans v1
  rw [← ENNReal.ofReal_mul (abs_nonneg _)] at v2
  have fin : volume (Metric.ball (0:E) 1 ∩ A) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  have v3 := (ENNReal.ofReal_le_iff_le_toReal fin).1 v2
  have e : sh A = (volume (Metric.ball (0:E) 1 ∩ A)).toReal / (4 / 3 * Real.pi) := by
    unfold sh TenBases.ballMeasure Measure.real
    rw [Measure.restrict_apply' measurableSet_ball, inter_comm]
  rw [e, dL, abs_div, abs_of_pos (Finset.prod_pos fun i _ => n0 i)] at *
  have np : 0 < ∏ i, n i := Finset.prod_pos fun i _ => n0 i
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [div_mul_eq_mul_div, div_le_iff₀ np] at v3
  nlinarith [mul_le_mul_of_nonneg_left v3 hπ.le]

end BowtieWings
