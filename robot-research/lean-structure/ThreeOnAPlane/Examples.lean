import ThreeOnAPlane.Main

/-! # Controls -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive TwoZeros

namespace ThreeOnAPlane.Examples

/-! ### "In one plane" cannot be left out: a base -/

/-- The three axes. -/
noncomputable def axes (i : Fin 3) : E := EuclideanSpace.single i 1

theorem axes_orth {i j : Fin 3} (h : i ≠ j) : Orth axes i j := by
  simp [Orth, axes, EuclideanSpace.inner_single_left, h]

theorem axes_rays : IsRays axes := by
  have h1 : ∀ i, axes i ≠ 0 := fun i => by simp [axes]
  refine ⟨h1, fun i j hij r e => h1 j ?_⟩
  have o := axes_orth hij
  rw [Orth, e, real_inner_smul_right] at o
  rcases mul_eq_zero.1 o with h | h
  · rw [e, h, zero_smul]
  · exact absurd (inner_self_eq_zero.1 h) (h1 i)

/-- **A base** has the irredundant requirement "at least one of the three is 1" on three rays only; the three rays do not
lie in a plane.  So `three_marked` is false without the plane. -/
theorem base_irredundant : Irredundant axes Set.univ ∧ (Set.univ : Set (Fin 3)).ncard = 3 ∧
    ∀ n : E, n ≠ 0 → ¬(Set.univ : Set (Fin 3)) ⊆ plane axes n := by
  refine ⟨⟨?_, fun x _ => ⟨{x}, ⟨fun _ _ => trivial, ?_, fun T hT _ => ?_⟩, rfl, fun w _ hw => hw⟩⟩, by simp, ?_⟩
  · rintro ⟨c, hc, h0⟩
    obtain ⟨i, hi⟩ := hc.meets id (fun i j hij => axes_orth hij) fun _ => trivial
    exact h0 _ trivial hi
  · intro v hv w hw hvw
    exact absurd (hv.trans hw.symm) hvw
  · have hinj : Function.Injective T := fun i j e => by
      by_contra h
      have := hT i j h
      rw [Orth, e] at this
      exact axes_rays.ne_zero _ (inner_self_eq_zero.1 this)
    exact (Finite.injective_iff_surjective.1 hinj) x
  · intro n hn h
    apply hn
    ext i
    have : ⟪n, axes i⟫_ℝ = 0 := h (Set.mem_univ i)
    simpa [axes, EuclideanSpace.inner_single_right] using this

/-! ### The forced right angles matter -/

/-- **Without the right angle 14-19 the graph A allows 001**, so 17 and 18 can both be 0; every placement of A forbids it
(`raysA_counts`).  With the listed right angles alone, A would look like a second requirement on three rays. -/
theorem graphA_type : (List.range 8).map (fun p => ((enum graphA 20).filter fun O => pattern O == p).length) =
    [0, 2, 5, 4, 5, 4, 4, 0] := by decide +kernel

/-- B without 2-14: more colourings, the same seven patterns. -/
theorem graphB_type : (List.range 8).map (fun p => ((enum graphB 20).filter fun O => pattern O == p).length) =
    [0, 5, 7, 2, 5, 2, 1, 2] := by decide +kernel

/-! ### The hypotheses of the uniqueness results can be met -/

/-- The example B satisfies all hypotheses of `three_marked`, the nineteen rays those of `four_marked`, and the 21
whole-number rays those of `RationalZeroNeeds`. -/
theorem met : (IsRays raysB ∧ Fintype.card (Fin 20) ≤ 20 ∧ exB 20 ≠ 0 ∧ {17, 18, 19} ⊆ plane raysB (exB 20) ∧
      Irredundant raysB {17, 18, 19}) ∧
    (IsRays raysFour ∧ Fintype.card (Fin 19) ≤ 20 ∧ ex 19 ≠ 0 ∧ {8, 10, 15, 18} ⊆ plane raysFour (ex 19) ∧
      Irredundant raysFour {8, 10, 15, 18}) ∧
    IsRays raysZ ∧ RationalUpToRotation raysZ ∧ Forced raysZ 20 := by
  obtain ⟨a1, a2, a3⟩ := raysB_irredundant
  obtain ⟨b1, b2⟩ := raysFour_irredundant
  exact ⟨⟨raysB_rays, by simp, a3, a1.ge, a2⟩, ⟨raysFour_rays, by simp, ex_ne_zero (by norm_num), b1.ge, b2⟩, raysZ_rays,
    raysZ_rational, raysZ_forced⟩

end ThreeOnAPlane.Examples
