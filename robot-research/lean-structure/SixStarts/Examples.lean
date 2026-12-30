import SixStarts.Main
import SixStarts.Realify
import SevenStarts.Examples

/-! # Controls -/

open scoped InnerProductSpace

namespace SixStarts

open TriangleRules SevenStarts

/-- The axes, `(1, 1, 1)` and `(1, i, 1)` in `ℂ³`. -/
noncomputable def five : Fin 5 → EuclideanSpace ℂ (Fin 3) :=
  ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[1, 1, 1], !₂[1, Complex.I, 1]]

lemma five_ne : ∀ v, five v ≠ 0 := by
  intro v h
  have h0 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 0) h
  have h1 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 1) h
  have h2 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 2) h
  fin_cases v <;> simp [five] at h0 h1 h2

lemma five_np : ∀ v w, v ≠ w → ∀ r : ℂ, five w ≠ r • five v := by
  intro v w hvw r h
  have h0 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 0) h
  have h1 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 1) h
  have h2 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 2) h
  fin_cases v <;> fin_cases w <;> simp [five] at hvw h0 h1 h2 <;>
    first
    | (exfalso; rw [← h0] at h2; norm_num at h2; done)
    | (exfalso; rw [← h0] at h1; have := congrArg Complex.im h1; norm_num at this; done)
    | (exfalso; rw [← h0] at h1; norm_num at h1; done)

/-- **"One more ray" is needed**: with *two* further rays the conclusion of the theorem of math-model 035
fails.  `five` are different rays, the first three a base, and no unitary map makes all five
real. -/
theorem two_not_real : (∀ v, five v ≠ 0) ∧ (∀ v w, v ≠ w → ∀ r : ℂ, five w ≠ r • five v) ∧
    (perpGraph ℂ five).IsNClique 3 {0, 1, 2} ∧
    ¬∃ (φ : EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3)) (y : Fin 5 → E),
      ∀ v, ∃ c : ℂ, c ≠ 0 ∧ φ (five v) = c • cplx (y v) := by
  refine ⟨five_ne, five_np, ?_, ?_⟩
  · rw [SimpleGraph.is3Clique_iff]
    refine ⟨0, 1, 2, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, rfl⟩ <;>
      simp [five, PiLp.inner_apply, Fin.sum_univ_three]
  · rintro ⟨φ, y, h⟩
    choose c hc e using h
    -- the product `⟨0,3⟩⟨3,1⟩⟨1,4⟩⟨4,0⟩` is real for real rays and `i` here
    have p : ∀ v w, ⟪five v, five w⟫_ℂ = (starRingEnd ℂ) (c v) * c w * ((⟪y v, y w⟫_ℝ : ℝ) : ℂ) := fun v w => by
      rw [← φ.inner_map_map, e, e, inner_smul_left, inner_smul_right, cplx_inner]; ring
    have a : ⟪five 0, five 3⟫_ℂ * ⟪five 3, five 1⟫_ℂ * ⟪five 1, five 4⟫_ℂ * ⟪five 4, five 0⟫_ℂ = Complex.I := by
      simp [five, PiLp.inner_apply, Fin.sum_univ_three]
    rw [p, p, p, p] at a
    have b : (starRingEnd ℂ) (c 0) * c 3 * ((⟪y 0, y 3⟫_ℝ : ℝ) : ℂ) *
        ((starRingEnd ℂ) (c 3) * c 1 * ((⟪y 3, y 1⟫_ℝ : ℝ) : ℂ)) *
        ((starRingEnd ℂ) (c 1) * c 4 * ((⟪y 1, y 4⟫_ℝ : ℝ) : ℂ)) *
        ((starRingEnd ℂ) (c 4) * c 0 * ((⟪y 4, y 0⟫_ℝ : ℝ) : ℂ)) =
        ((Complex.normSq (c 0) * Complex.normSq (c 1) * Complex.normSq (c 3) * Complex.normSq (c 4) *
          (⟪y 0, y 3⟫_ℝ * ⟪y 3, y 1⟫_ℝ * ⟪y 1, y 4⟫_ℝ * ⟪y 4, y 0⟫_ℝ) : ℝ) : ℂ) := by
      push_cast
      simp only [Complex.normSq_eq_conj_mul_self]
      ring
    rw [b] at a
    have := congrArg Complex.im a
    rw [Complex.ofReal_im] at this
    simp at this

/-- The hypotheses of `RealTheorem` are met by rays that are not real: the axes and `(1, i, 1)`. -/
theorem one_met : ∃ (x : Fin 4 → EuclideanSpace ℂ (Fin 3)), (∀ v, x v ≠ 0) ∧
    (∀ v w, v ≠ w → ∀ r : ℂ, x w ≠ r • x v) ∧ (perpGraph ℂ x).IsNClique 3 {0, 1, 2} ∧ x 3 1 = Complex.I ∧
    ∀ v, Built (perpGraph ℂ x) (({0, 1, 2} : Finset (Fin 4)) ∪ {3} : Set (Fin 4)) v := by
  let g : Fin 4 → Fin 5 := ![0, 1, 2, 4]
  have gi : Function.Injective g := by decide
  refine ⟨fun v => five (g v), fun v => five_ne _, fun v w h => five_np _ _ (gi.ne h), ?_, by simp [g, five],
    fun v => .known ?_⟩
  · rw [SimpleGraph.is3Clique_iff]
    refine ⟨0, 1, 2, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, rfl⟩ <;>
      simp [g, five, PiLp.inner_apply, Fin.sum_univ_three]
  · fin_cases v <;> simp

/-- The table is attained at ten vertices: `L10` is not empty (16 edges, no ring of four). -/
theorem ten_attained : (L10.any fun R => tot 10 R == 32 && (List.range 10).all fun i => (List.range i).all fun j =>
    decide (cnt 10 (row R i &&& row R j) ≤ 1)) = true := by decide +kernel

open Classical in
/-- **Criticality is needed**: a base and eight rays without right angles need eight starts, not six. -/
theorem critical_needed' : ∃ (V : Type) (_ : Fintype V) (x : V → E) (B : Finset V), BowTies.IsRays x ∧
    Fintype.card V ≤ 30 ∧ (orthGraph x).IsNClique 3 B ∧
    ∀ D : Finset V, (∀ v, Built (orthGraph x) (B ∪ D : Set V) v) → ¬D.card ≤ 6 :=
  ⟨_, inferInstance, free8, _, critical_needed.1, by simp, critical_needed.2.1,
    fun D h => by have := critical_needed.2.2 D h; omega⟩

end SixStarts
