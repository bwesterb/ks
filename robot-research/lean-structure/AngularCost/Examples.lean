import AngularCost.General
import Exchange.Examples

/-!
# Examples and controls

`six_bases`, `fourteen_bases`: the examples for `m = 3` and `m = 7` in the standard frame.  `six_further`: for `m = 3` the high rays of each ring are a base.
`marks_needed`: without a mark in every required base (1) is false, for every Kochen-Specker system; `marks_needed_ck` is a concrete one.
`constant_sharp`: `π` cannot be replaced by a larger number.
-/

open scoped InnerProductSpace
open Classical TriangleRules Exchange Cutting QuadrantSwitches

namespace AngularCost.Examples

noncomputable def e₁ : E := !₂[1, 0, 0]
noncomputable def e₂ : E := !₂[0, 1, 0]
noncomputable def e₃ : E := !₂[0, 0, 1]

theorem norm_e₃ : ‖e₃‖ = 1 := by unfold e₃; rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]

theorem standard : Axes e₃ e₁ e₂ where
  norm_a := by unfold e₁; rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
  norm_b := by unfold e₂; rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
  ab := by simp [e₁, e₂, PiLp.inner_apply, Fin.sum_univ_three]
  pa := by simp [e₁, e₃, PiLp.inner_apply, Fin.sum_univ_three]
  pb := by simp [e₂, e₃, PiLp.inner_apply, Fin.sum_univ_three]

/-- **`m = 3`**: 18 rays, six required bases, marks at `atan √(1/2) = 35.26...°`; they cannot all be 0. -/
theorem six_bases : IsRays (ringRay e₃ e₁ e₂ 3) ∧ Fintype.card (Place 3) = 18 ∧ (ringBases 3).card = 6 ∧ Capped (ringRay e₃ e₁ e₂ 3) (ringBases 3) (ringMarks 3) e₃ ∧
    (∀ s ∈ ringMarks 3, lineAngle e₃ (ringRay e₃ e₁ e₂ 3 s) = Real.arctan (Real.sqrt (1 / 2))) ∧ ¬CanSwitchOff (ringRay e₃ e₁ e₂ 3) (ringBases 3) (ringMarks 3) := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := example_rings norm_e₃ standard (m := 3) (by norm_num)
  refine ⟨h1, by simp [Place], h3, h2, fun s hs => ?_, h5⟩
  rw [h4 s hs, show Real.pi / (2 * ((3 : ℕ) : ℝ)) = Real.pi / 6 by push_cast; ring, Real.sin_pi_div_six]

/-- **`m = 7`**: 42 rays, fourteen required bases, marks at `atan √(sin (π/14)) = 25.25...°`. -/
theorem fourteen_bases : IsRays (ringRay e₃ e₁ e₂ 7) ∧ Fintype.card (Place 7) = 42 ∧ (ringBases 7).card = 14 ∧ Capped (ringRay e₃ e₁ e₂ 7) (ringBases 7) (ringMarks 7) e₃ ∧
    (∀ s ∈ ringMarks 7, lineAngle e₃ (ringRay e₃ e₁ e₂ 7 s) = Real.arctan (Real.sqrt (Real.sin (Real.pi / 14)))) ∧
    ¬CanSwitchOff (ringRay e₃ e₁ e₂ 7) (ringBases 7) (ringMarks 7) := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := example_rings norm_e₃ standard (m := 7) (by norm_num)
  refine ⟨h1, by simp [Place], h3, h2, fun s hs => ?_, h5⟩
  rw [h4 s hs, show Real.pi / (2 * ((7 : ℕ) : ℝ)) = Real.pi / 14 by push_cast; ring]

/-- For `m = 3` the three high rays of each ring are one further base, not in the required list. -/
theorem six_further {p a b : E} (hp : ‖p‖ = 1) (X : Axes p a b) (r : Fin 2) :
    IsBase (ringRay p a b 3) {((r, 0, 0) : Place 3), (r, 1, 0), (r, 2, 0)} ∧ ({((r, 0, 0) : Place 3), (r, 1, 0), (r, 2, 0)} : Finset (Place 3)) ∉ ringBases 3 := by
  have o : ∀ k : ZMod 3, ⟪ringRay p a b 3 (r, k, 0), ringRay p a b 3 (r, k + 1, 0)⟫_ℝ = 0 := fun k => by
    unfold ringRay
    rw [high_high hp X (height_mem (m := 3) le_rfl).1, longitude_next (by norm_num)]; simp
  have o0 := o 0; have o1 := o 1; have o2 := o 2
  rw [show (0 : ZMod 3) + 1 = 1 by decide] at o0; rw [show (1 : ZMod 3) + 1 = 2 by decide] at o1; rw [show (2 : ZMod 3) + 1 = 0 by decide] at o2
  have n01 : ((r, 0, 0) : Place 3) ≠ (r, 1, 0) := by simp
  have n02 : ((r, 0, 0) : Place 3) ≠ (r, 2, 0) := by simp; decide
  have n12 : ((r, 1, 0) : Place 3) ≠ (r, 2, 0) := by simp; decide
  constructor
  · unfold Exchange.IsBase
    rw [SimpleGraph.is3Clique_triple_iff]
    exact ⟨⟨n01, o0⟩, ⟨n02, by rw [real_inner_comm]; exact o2⟩, ⟨n12, o1⟩⟩
  · intro h
    obtain ⟨r', k', e⟩ := mem_ringBases.1 h
    have m1 := mem_ringBase.1 (e ▸ (by simp : ((r, 0, 0) : Place 3) ∈ ({(r, 0, 0), (r, 1, 0), (r, 2, 0)} : Finset (Place 3))))
    have m2 := mem_ringBase.1 (e ▸ (by simp : ((r, 1, 0) : Place 3) ∈ ({(r, 0, 0), (r, 1, 0), (r, 2, 0)} : Finset (Place 3))))
    exact absurd (m1.2.trans m2.2.symm) (show ¬(0 : ZMod 3) = 1 by decide)

/-- **A mark in every required base is needed**: in a Kochen-Specker system with no marks and all bases required, nothing can be coloured and the sum is 0. -/
theorem marks_needed {V : Type} [Fintype V] {x : V → E} (h : IsKS x) (p : E) :
    ¬CanSwitchOff x (Finset.univ.filter (IsBase x)) ∅ ∧
      ∑ s ∈ usedMarks (Finset.univ.filter (IsBase x)) (∅ : Set V), (times (Finset.univ.filter (IsBase x)) s : ℝ) * Real.arcsin (Real.tan (lineAngle p (x s)) ^ 2) < Real.pi := by
  constructor
  · rintro ⟨c, h1, -, h3⟩
    obtain ⟨t, ht, n⟩ := ks_miss h c h1
    obtain ⟨v, hv, vc⟩ := h3 t (by simpa using ht)
    exact n v hv vc
  · unfold usedMarks; simp [Real.pi_pos]

/-- The same for the 31 rays of Conway and Kochen. -/
theorem marks_needed_ck : ∃ (V : Type) (_ : Fintype V) (x : V → E) (T : Finset (Finset V)), (∀ t ∈ T, IsBase x t) ∧ ¬CanSwitchOff x T ∅ ∧
    ∑ s ∈ usedMarks T (∅ : Set V), (times T s : ℝ) * Real.arcsin (Real.tan (lineAngle e₃ (x s)) ^ 2) < Real.pi :=
  ⟨_, inferInstance, _, _, fun _ ht => (Finset.mem_filter.1 ht).2, marks_needed Exchange.Examples.ck_isKS e₃⟩

/-- **The number `π` is the best one.** -/
theorem constant_sharp {c : ℝ} (h : ∀ (V : Type) (x : V → E) (T : Finset (Finset V)) (A : Set V) (p : E), Capped x T A p → ¬CanSwitchOff x T A →
    c ≤ ∑ s ∈ usedMarks T A, (times T s : ℝ) * Real.arcsin (Real.tan (lineAngle p (x s)) ^ 2)) : c ≤ Real.pi := by
  obtain ⟨-, h2, -, -, h5, h6⟩ := example_rings norm_e₃ standard (m := 3) (by norm_num)
  exact h6 ▸ h _ _ _ _ _ h2 h5

end AngularCost.Examples
