import AlmostAllContacts.General
import TwoMoreLines.Examples

/-!
# Controls

* `family_met`: a family of two disjoint bases in contact: `NoFamily 2 []` and the corresponding `Bad` are false.
* `equal_bases`: without the condition "disjoint" the bound for eight bases is false (eight equal bases have 28 contacts).
* `wrong_certificate`, `wrong_tree`: the check refuses a wrong certificate and a tree with a missing branch.
* `shown8_symm`, `shown8_rules`: the pattern in `EightUnique` has three missing contacts with six different ends, and it obeys the two rules for
  triangles and cycles of four, so it is not excluded for a trivial reason.
-/

open scoped InnerProductSpace
open TriangleRules
open TwoMoreLines (DisjointBases contacts ContactBound)

namespace AlmostAllContacts.Examples
open AlmostAllContacts

theorem family_met : ¬NoFamily 2 [] := fun h => by
  refine h TwoMoreLines.Examples.two TwoMoreLines.Examples.disjoint_met fun i j hij => ?_
  refine ⟨fun hc => absurd ?_ hc, fun h => by simp [InList] at h⟩
  have h01 : Contact TwoMoreLines.Examples.two 0 1 := ⟨0, 0, by simp [TwoMoreLines.Examples.two, PiLp.inner_apply, Fin.sum_univ_three]⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h01
  · exact h01.symm
  · exact absurd rfl hij

theorem bad_not_trivial : ¬Bad (Real' 2) 2 0 0 := fun h =>
  family_met (noFamily_of_bad (σ := [0, 1]) (by decide +kernel) h)

/-- The coordinate rays. -/
noncomputable def axes (a : Fin 3) : E := EuclideanSpace.single a 1

/-- Eight times the same base: every pair is "in contact", so 25 is false without the condition that the bases are disjoint. -/
theorem equal_bases : ∃ e : Fin 8 → Fin 3 → E, (∀ i a, e i a ≠ 0) ∧ (∀ i a b, a ≠ b → ⟪e i a, e i b⟫_ℝ = 0) ∧ 25 < contacts e := by
  classical
  refine ⟨fun _ => axes, fun _ a h => ?_, fun _ a b hab => ?_, ?_⟩
  · have := congrArg (fun v : E => v a) h
    simp [axes] at this
  · simp [axes, EuclideanSpace.inner_single_left, hab]
  · have h1 : contacts (fun _ : Fin 8 => axes) = ((Finset.univ : Finset (Fin 8 × Fin 8)).filter fun p => p.1 < p.2).card := by
      unfold contacts
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      exact fun _ => ⟨0, 1, by simp [axes, EuclideanSpace.inner_single_left]⟩
    rw [h1]; decide +kernel

theorem wrong_certificate : certOK 8 0 0 = false ∧ certOK 8 0 1 = false ∧ certOK 8 0 2 = false := by decide +kernel
theorem wrong_tree : chk 8 0 [] (.n 0 1 .z .z .z .z .z .z .z .z .z) 0 = false := by decide +kernel

theorem shown8_symm : (∀ i j : Fin 8, i ≠ j → (shown8 i j = 3 ↔ shown8 j i = 3)) ∧
    ((Finset.univ : Finset (Fin 8 × Fin 8)).filter fun p => p.1 < p.2 ∧ shown8 p.1 p.2 = 3).card = 3 ∧
    ∀ i j k : Fin 8, i ≠ j → i ≠ k → j ≠ k → shown8 i j = 3 → shown8 i k ≠ 3 := by decide +kernel

theorem shown8_rules : ∀ i j k : Fin 8, i ≠ j → i ≠ k → j ≠ k → shown8 i j < 3 → shown8 i k < 3 → shown8 j k < 3 →
    ¬(shown8 i j = shown8 i k ∧ shown8 j i = shown8 j k) := by decide +kernel

end AlmostAllContacts.Examples
