import Hinges.Span

/-!
# The rays with changing angles: main theorems (math-model 079, sections 2, 3, 4 and 6)

Not in Lean: section 1 (a derivation whose constants are exactly the algebraic closure), the field statement of
section 5, and note 079b.
-/

open Matrix

namespace Hinges

variable {F V : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {x : V → Fin 3 → F}
  {D : Derivation ℤ F F}

theorem half_count : HalfCountTheorem := by
  intro F V _ _ _ _ x D hm p
  obtain ⟨φ, h1, h2⟩ := half x D hm p
  have hle : (Block x D p ∩ {h | Hinge x D h}).ncard ≤ ({h | Hinge x D h} \ Block x D p).ncard := by
    apply Set.ncard_le_ncard_of_injOn φ
    · intro u hu
      exact ⟨(h1 u hu.1 hu.2).1, (h1 u hu.1 hu.2).2⟩
    · intro u hu w hw e
      exact h2 u hu.1 w hw.1 hu.2 hw.2 e
  have hsum := Set.ncard_inter_add_ncard_diff_eq_ncard {h | Hinge x D h} (Block x D p)
  rw [Set.inter_comm] at hsum
  omega

theorem reconstruction_step : ReconstructionStep := by
  intro F V _ _ _ x D hm z
  obtain ⟨z', hz'⟩ := hm.nbr z
  have hz : z ∈ Block x D (vel x D z z') := ⟨z', hz', rfl⟩
  obtain ⟨u, hu, v, hv, ne, hhu, hhv⟩ := two_hinges hm ⟨z, hz⟩
  refine ⟨u, v, hhu, hhv, hm.distinct u v ne, block_const hm.unit hu hz, block_const hm.unit hv hz, ?_⟩
  exact D_dot_rot D (block_rot hm.unit hz) (rot_cross (block_rot hm.unit hu) (block_rot hm.unit hv))

/-! ### Main theorems -/

/-- **Section 2**: the angular velocity of an edge exists and is unique. -/
theorem velocity_theorem : VelocityTheorem := velocity

/-- **Section 2**: the three edges of a base have the same point. -/
theorem base_theorem : BaseTheorem := base

/-- **Section 2**: the points at a ray lie on a line, and `D (y·z) = (p_xy - p_xz)·(y × z)`. -/
theorem line_theorem : LineTheorem := line

/-- **Section 2**: a ray is a hinge exactly when its line carries two different points. -/
theorem hinge_theorem : HingeTheorem := hinge

/-- **Section 2**: blocks. -/
theorem block_theorem : BlockTheorem := block

/-- **Section 2**: at least two blocks, at least two hinges in every block. -/
theorem two_hinges_theorem : TwoHingesTheorem := two_hinges_thm

/-- **Section 3**: no triangle of blocks. -/
theorem no_triangle_theorem : NoTriangleTheorem := no_triangle

/-- **Section 3**: a block contains at most half the hinges. -/
theorem half_theorem : HalfTheorem := half

theorem half_count_theorem : HalfCountTheorem := half_count

/-- **Section 4**: the hinges span three-space, also after leaving one out. -/
theorem span_theorem : SpanTheorem := span

theorem span_theorem' : SpanTheorem' := span'

/-- **Section 4**: at least four hinges. -/
theorem four_theorem : FourTheorem := four

/-- **Section 4**: the angular velocities of the edges span three-space affinely. -/
theorem velocity_span_theorem : VelocitySpanTheorem := velocity_span

/-- **Section 5**, the step that uses the derivation. -/
theorem reconstruction_step_theorem : ReconstructionStep := reconstruction_step

end Hinges
