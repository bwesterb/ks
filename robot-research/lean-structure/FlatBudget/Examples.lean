import FlatBudget.General
import FlatBudget.Main
import TakeOver.Examples

/-!
# Controls

* `budget_met`: the hypotheses of `BudgetTheorem` can be met (the places of the 31 rays of Conway and
  Kochen; several vertices lie on one line).
* `budget_uncolourable_needed`: for one base, which has a colouring, the inequality is false.
* `matching_met`: the hypotheses of `matching` can be met (the Petersen graph and one more vertex).
* `stability_uncolourable_needed`: (`Control.lean`) eleven bases on 24 rays, all counts at most 2: all
  hypotheses of `StabilityTheorem` but one hold, and there are not 32 rays.
That the hypotheses of `StabilityTheorem` can be met is not known: no system with eleven bases is known.
-/

namespace FlatBudget.Examples

open Classical TriangleRules
open NoFourfold (Covered Shared through Extra)
open Exchange.Examples TakeOver.Examples PatternRule

theorem budget_met : ∃ (V : Type) (_ : Fintype V) (x : V → E) (G : SimpleGraph V)
    (T : Finset (Finset V)), TakeOver.Position G x ∧ (∀ t ∈ T, G.IsNClique 3 t) ∧ Linear T ∧ Flat T ∧
      GraphUncolourable G T ∧ 33 ≤ numExtra G T := by
  exact budget_hypotheses ck_isKS

theorem budget_uncolourable_needed : ∃ (x : Fin 3 → E) (G : SimpleGraph (Fin 3))
    (T : Finset (Finset (Fin 3))), TakeOver.Position G x ∧ (∀ t ∈ T, G.IsNClique 3 t) ∧ Linear T ∧
      Flat T ∧ ¬10 ^ 7 ≤ 311048 * numExtra G T + 231628 * numPairs T + 158840 * numShared T := by
  have dis : ∀ v, ¬Shared ({Finset.univ} : Finset (Finset (Fin 3))) v := by
    rintro v ⟨s, hs, t, ht, hst, -⟩
    exact hst ((Finset.mem_singleton.1 hs).trans (Finset.mem_singleton.1 ht).symm)
  refine ⟨ax, ⊤, {Finset.univ}, axes_position, ?_, (flat_of_disjoint dis).1, (flat_of_disjoint dis).2, ?_⟩
  · intro t ht
    rw [Finset.mem_singleton.1 ht]
    exact ⟨fun _ _ _ _ h => h, by simp⟩
  · have e : numExtra (⊤ : SimpleGraph (Fin 3)) {Finset.univ} = 0 := by
      unfold numExtra
      rw [Finset.card_eq_zero, SimpleGraph.edgeFinset_eq_empty]
      ext v u
      simp [extraGraph, Extra]
    have w0 : numShared ({Finset.univ} : Finset (Finset (Fin 3))) = 0 := by simp [numShared, dis]
    have W0 : numPairs ({Finset.univ} : Finset (Finset (Fin 3))) = 0 := by simp [numPairs, sharedIn, dis]
    rw [e, w0, W0]; norm_num

/-! ### The Petersen graph and a vertex -/

/-- Outer ring `0 … 4`, inner star `5 … 9`, and `10`. -/
def pet : Fin 11 → Fin 11 → Bool := fun a b =>
  let e := fun (a b : ℕ) => (a < 5 && b < 5 && (a + 1) % 5 == b) || (a < 5 && b == a + 5) ||
    (5 ≤ a && a < 10 && 5 ≤ b && b < 10 && (a - 5 + 2) % 5 + 5 == b)
  e a.1 b.1 || e b.1 a.1

def petersen : SimpleGraph (Fin 11) where
  Adj a b := pet a b = true
  symm := ⟨by show ∀ a b, pet a b = true → pet b a = true; decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel petersen.Adj := fun a b => inferInstanceAs (Decidable (pet a b = true))

lemma pet_degree (a : Fin 11) : petersen.degree a = (Finset.univ.filter fun b => pet a b = true).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext b
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]; exact (and_iff_right (Finset.mem_univ b)).symm

theorem matching_met : Fintype.card (Fin 11) = 11 ∧
    (∀ a b, petersen.Adj a b → petersen.degree a = 3 → petersen.degree b = 3) ∧
    (∀ a b c, petersen.Adj a b → petersen.Adj b c → petersen.Adj c a → False) ∧
    (∀ a b c d, petersen.Adj a b → petersen.Adj b c → petersen.Adj c d → petersen.Adj d a →
      a = c ∨ b = d) ∧ petersen.degree 0 = 3 := by
  have deg : ∀ a : Fin 11, a ≠ 10 → (Finset.univ.filter fun b => pet a b = true).card = 3 := by
    decide +kernel
  have ten : ∀ a : Fin 11, pet a 10 = false := by decide +kernel
  refine ⟨by simp, fun a b h _ => ?_, ?_, ?_, ?_⟩
  · rw [pet_degree]; exact deg b (by rintro rfl; have h : pet a 10 = true := h; rw [ten] at h; cases h)
  · show ∀ a b c, pet a b = true → pet b c = true → pet c a = true → False
    decide +kernel
  · show ∀ a b c d, pet a b = true → pet b c = true → pet c d = true → pet d a = true → a = c ∨ b = d
    decide +kernel
  · rw [pet_degree]; exact deg 0 (by decide)

end FlatBudget.Examples
