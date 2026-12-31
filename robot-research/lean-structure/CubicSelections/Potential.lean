import CubicSelections.Statement
import FrameCubics.Forced
import Mathlib.Order.WellFounded
import Mathlib.SetTheory.Cardinal.Order

/-!
# From a potential to a selection

`N a φ` means: `a` is an admissible representative of its ray, with potential `φ`.  Rays of positive
potential are selected, and one of each two perpendicular rays of potential zero.
-/

open scoped InnerProductSpace
open TriangleRules (E)
open FrameCubics

namespace CubicSelections

variable {C : E → E → E → ℝ}

structure IsPotential (N : E → ℝ → Prop) : Prop where
  pos : ∀ a b φ ψ, N a φ → N b ψ → 0 ≤ φ + ψ → 0 ≤ ⟪a, b⟫_ℝ ∧ (⟪a, b⟫_ℝ = 0 → φ + ψ = 0)
  unique : ∀ a b b', N a 0 → N b 0 → N b' 0 → ⟪a, b⟫_ℝ = 0 → ⟪a, b'⟫_ℝ = 0 → b = b'

/-- The frame has a member of positive potential or two members with opposite potentials. -/
def Hit (N : E → ℝ → Prop) (v : OrthonormalBasis (Fin 3) ℝ E) : Prop :=
  (∃ a, ∃ r φ : ℝ, r ≠ 0 ∧ 0 < φ ∧ N (r • v a) φ) ∨
  ∃ a b, a ≠ b ∧ ∃ r s φ ψ : ℝ, r ≠ 0 ∧ s ≠ 0 ∧ N (r • v a) φ ∧ N (s • v b) ψ ∧ φ + ψ = 0

/-- A linear order of the lines, by choice. -/
def before (x y : E) : Prop := WellOrderingRel (Submodule.span ℝ {x}) (Submodule.span ℝ {y})

theorem span_smul {r : ℝ} (hr : r ≠ 0) (x : E) : Submodule.span ℝ {r • x} = Submodule.span ℝ {x} :=
  Submodule.span_singleton_smul_eq (IsUnit.mk0 r hr) x

/-- The selected rays. -/
def Sel (N : E → ℝ → Prop) : Set E :=
  {x | ∃ r : ℝ, r ≠ 0 ∧ ((∃ φ, 0 < φ ∧ N (r • x) φ) ∨
    (N (r • x) 0 ∧ ∃ b, N b 0 ∧ ⟪r • x, b⟫_ℝ = 0 ∧ before x b))}

theorem Sel.rep {N : E → ℝ → Prop} {x : E} (h : x ∈ Sel N) : ∃ r φ : ℝ, r ≠ 0 ∧ 0 ≤ φ ∧ N (r • x) φ := by
  obtain ⟨r, hr, ⟨φ, h1, h2⟩ | ⟨h1, -⟩⟩ := h
  exacts [⟨r, φ, hr, h1.le, h2⟩, ⟨r, 0, hr, le_rfl, h1⟩]

theorem sel_smul {N : E → ℝ → Prop} {r : ℝ} {x : E} (hr : r ≠ 0) : r • x ∈ Sel N ↔ x ∈ Sel N := by
  have key : ∀ (r : ℝ) x, r ≠ 0 → r • x ∈ Sel N → x ∈ Sel N := by
    rintro r x hr ⟨s, hs, h⟩
    refine ⟨s * r, mul_ne_zero hs hr, ?_⟩
    simpa only [smul_smul, before, span_smul hr] using h
  refine ⟨key r x hr, fun h => key r⁻¹ _ (inv_ne_zero hr) ?_⟩
  rwa [smul_smul, inv_mul_cancel₀ hr, one_smul]

theorem IsPotential.indep {N : E → ℝ → Prop} (hN : IsPotential N) {x y : E} (hx : x ∈ Sel N) (hy : y ∈ Sel N) :
    ⟪x, y⟫_ℝ ≠ 0 := by
  intro o
  obtain ⟨r, hr, h⟩ := hx
  obtain ⟨s, hs, h'⟩ := hy
  have o' : ⟪r • x, s • y⟫_ℝ = 0 := by rw [inner_smul_left, inner_smul_right, o]; simp
  rcases h with ⟨φ, h0, h⟩ | ⟨h, b, hb, hob, lb⟩ <;> rcases h' with ⟨ψ, k0, k⟩ | ⟨k, d, hd, hod, ld⟩
  · linarith [(hN.pos _ _ _ _ h k (by linarith)).2 o']
  · linarith [(hN.pos _ _ _ _ h k (by linarith)).2 o']
  · linarith [(hN.pos _ _ _ _ h k (by linarith)).2 o']
  · have e1 := hN.unique _ _ _ h k hb o' hob
    have e2 := hN.unique _ _ _ k h hd (by rw [real_inner_comm]; exact o') hod
    rw [← e1, before, span_smul hs] at lb
    rw [← e2, before, span_smul hr] at ld
    exact asymm lb ld

theorem IsPotential.selection {N : E → ℝ → Prop} (hN : IsPotential N) (hC : IsCubic C)
    (hit : ∀ v : OrthonormalBasis (Fin 3) ℝ E, C (v 0) (v 1) (v 2) = 0 → Hit N v) :
    IsSelection C (Sel N) ∧ Coherent (Sel N) := by
  refine ⟨⟨fun r x hr => sel_smul hr, fun x hx y hy => hN.indep hx hy, fun a b c f e => ?_⟩, ?_⟩
  · obtain ⟨v, ea, eb, ec⟩ := f.onb
    have na := norm_ne_zero_iff.2 f.ne_a
    have nb := norm_ne_zero_iff.2 f.ne_b
    have nc := norm_ne_zero_iff.2 f.ne_c
    have e' : C (v 0) (v 1) (v 2) = 0 := by
      rw [ea, eb, ec, hC.smul, hC.smul2, hC.smul3] at e
      simpa [na, nb, nc] using e
    suffices h : ∃ i, v i ∈ Sel N by
      obtain ⟨i, hi⟩ := h
      rw [ea, eb, ec, sel_smul na, sel_smul nb, sel_smul nc]
      fin_cases i
      exacts [Or.inl hi, Or.inr (Or.inl hi), Or.inr (Or.inr hi)]
    rcases hit v e' with ⟨i, r, φ, hr, h0, h⟩ | ⟨i, j, ij, r, s, φ, ψ, hr, hs, h1, h2, h0⟩
    · exact ⟨i, r, hr, Or.inl ⟨φ, h0, h⟩⟩
    have o : ⟪v i, v j⟫_ℝ = 0 := onb_ne v ij
    have o' : ⟪r • v i, s • v j⟫_ℝ = 0 := by rw [inner_smul_left, inner_smul_right, o]; simp
    rcases lt_trichotomy φ 0 with q | q | q
    · exact ⟨j, s, hs, Or.inl ⟨ψ, by linarith, h2⟩⟩
    · have q' : ψ = 0 := by linarith
      subst q q'
      have ne : Submodule.span ℝ {v i} ≠ Submodule.span ℝ {v j} := by
        intro h
        have : v i ∈ Submodule.span ℝ {v j} := h ▸ Submodule.mem_span_singleton_self _
        obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 this
        have k := onb_self v i
        rw [← ht, inner_smul_right, ht, o, mul_zero] at k
        exact zero_ne_one k
      rcases trichotomous_of WellOrderingRel (Submodule.span ℝ {v i}) (Submodule.span ℝ {v j}) with l | l | l
      · exact ⟨i, r, hr, Or.inr ⟨h1, _, h2, o', by rwa [before, span_smul hs]⟩⟩
      · exact absurd l ne
      · exact ⟨j, s, hs, Or.inr ⟨h2, _, h1, by rw [real_inner_comm]; exact o', by rwa [before, span_smul hr]⟩⟩
    · exact ⟨i, r, hr, Or.inl ⟨φ, q, h1⟩⟩
  · refine ⟨{a | a ∈ Sel N ∧ ∃ φ, 0 ≤ φ ∧ N a φ}, ?_, fun x hx => ?_⟩
    · rintro a ⟨ha, φ, h1, h2⟩ b ⟨hb, ψ, k1, k2⟩
      exact lt_of_le_of_ne (hN.pos _ _ _ _ h2 k2 (by linarith)).1 (hN.indep ha hb).symm
    · obtain ⟨r, φ, hr, h1, h2⟩ := Sel.rep hx
      exact ⟨r, hr, (sel_smul hr).2 hx, φ, h1, h2⟩

end CubicSelections
