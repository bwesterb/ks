import FrameCover.Frames
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! # Rotation-invariant random frames exist (so the theorems about `Uniform` are not empty) -/

open MeasureTheory
open TriangleRules

namespace FrameCover

/-- The group of all isometries of space. -/
noncomputable abbrev U3 : Type := ↥(unitary (E →L[ℝ] E))

instance : ContinuousStar (E →L[ℝ] E) := ⟨(ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).continuous⟩

instance : CompactSpace U3 := by
  have : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper_real _
  refine isCompact_iff_compactSpace.1 (Metric.isCompact_of_isClosed_isBounded isClosed_unitary ?_)
  refine (Metric.isBounded_closedBall (x := (0 : E →L[ℝ] E)) (r := 1)).subset fun u hu => ?_
  rw [mem_closedBall_zero_iff]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    rw [one_mul]; exact (Unitary.norm_map (⟨u, hu⟩ : U3) p).le

/-- **There is a rotation-invariant probability measure on frames**: the image of Haar measure on the group of all isometries. -/
theorem exists_uniform : ∃ μ : Measure (Fin 3 → E), Uniform μ := by
  borelize U3
  let ν : Measure U3 := Measure.haarMeasure ⊤
  have p : IsProbabilityMeasure ν := ⟨by
    have := Measure.haarMeasure_self (G := U3) (K₀ := ⊤); simpa [ν] using this⟩
  have li : ν.IsMulLeftInvariant := inferInstanceAs (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts U3)).IsMulLeftInvariant
  let F : U3 → Fin 3 → E := fun u i => (u : E →L[ℝ] E) (ax i)
  have cF : Continuous F := continuous_pi fun i =>
    (ContinuousLinearMap.apply ℝ E (ax i)).continuous.comp continuous_subtype_val
  have mF : Measurable F := cF.measurable
  refine ⟨ν.map F, (Measure.isProbabilityMeasure_map_iff mF.aemeasurable).2 p, ?_, fun S _ => ?_⟩
  · refine (ae_map_iff mF.aemeasurable ?_).2 (Filter.Eventually.of_forall fun u => ?_)
    · have : {e : Fin 3 → E | Orthonormal ℝ e} = ⋂ i, ⋂ j, {e | inner ℝ (e i) (e j) = if i = j then (1:ℝ) else 0} := by
        ext e; simp only [Set.mem_iInter]; exact orthonormal_iff_ite
      rw [this]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        (isClosed_eq (by fun_prop) continuous_const).measurableSet
    · exact ax_on.comp_linearIsometryEquiv (Unitary.linearIsometryEquiv u)
  · let s : U3 := Unitary.linearIsometryEquiv.symm S
    have mS : Measurable fun (e : Fin 3 → E) i => S (e i) :=
      measurable_pi_iff.2 fun i => S.continuous.measurable.comp (measurable_pi_apply i)
    rw [Measure.map_map mS mF]
    have e : (fun (e : Fin 3 → E) i => S (e i)) ∘ F = F ∘ fun u => s * u := by
      funext u i
      show S ((u : E →L[ℝ] E) (ax i)) = ((s * u : U3) : E →L[ℝ] E) (ax i)
      have : S = Unitary.linearIsometryEquiv s := (Unitary.linearIsometryEquiv.apply_symm_apply S).symm
      rw [this]; rfl
    rw [e, ← Measure.map_map mF (measurable_const_mul s), map_mul_left_eq_self]

end FrameCover
