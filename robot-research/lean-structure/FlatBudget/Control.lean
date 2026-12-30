import FlatBudget.Main
import Exchange.Examples

/-! # Control: `StabilityTheorem` is false for bases that have a colouring -/

namespace FlatBudget.Examples

open TriangleRules
open Exchange.Examples

/-- Eleven of the 17 bases of the 31 rays of Conway and Kochen. -/
def L11 : List (Finset (Fin 31)) :=
  [{0, 3, 15}, {0, 10, 20}, {0, 24, 27}, {1, 7, 15}, {2, 4, 15}, {2, 21, 26}, {10, 18, 21},
   {10, 19, 22}, {5, 6, 15}, {11, 14, 25}, {9, 16, 23}]

def T11 : Finset (Finset (Fin 31)) := L11.toFinset

/-- Only the right angles inside these bases. -/
def G11 : SimpleGraph (Fin 31) where
  Adj a b := a ≠ b ∧ ∃ t ∈ T11, a ∈ t ∧ b ∈ t
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ h => ⟨h.1, h.2.2, h.2.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `u` counts for `v` and `t`, for the kernel. -/
def cnt (t : Finset (Fin 31)) (v u : Fin 31) : Bool :=
  decide (v ≠ u) && L11.any (fun s => decide (v ∈ s) && decide (u ∈ s)) && decide (u ∉ t) &&
    !L11.all fun s => !decide (u ∈ s) || decide (v ∈ s)

/-- All hypotheses of `StabilityTheorem` except "no colouring", and only 24 rays. -/
theorem stability_uncolourable_needed : IsEmbedding G11 ck ∧ T11.card = 11 ∧
    (∀ t ∈ T11, G11.IsNClique 3 t) ∧ (∀ t ∈ T11, ∀ v ∈ t, TakeOver.deg G11 T11 t v ≤ 2) ∧
    (T11.biUnion id).card = 24 := by
  have o : (L11.all fun t => decide (∀ v ∈ t, ∀ w ∈ t, v ≠ w → dot (z v) (z w) = 0)) = true := by
    decide +kernel
  have c3 : (L11.all fun t => decide (t.card = 3)) = true := by decide +kernel
  have d : (L11.all fun t => decide (∀ v ∈ t, (Finset.univ.filter fun u => cnt t v u = true).card ≤ 2)) =
      true := by decide +kernel
  simp only [List.all_eq_true, decide_eq_true_eq] at o c3 d
  have m : ∀ {t}, t ∈ T11 ↔ t ∈ L11 := List.mem_toFinset
  refine ⟨⟨ck_isKS.ne_zero, ck_isKS.not_parallel, ?_⟩, by decide +kernel, ?_, ?_, by decide +kernel⟩
  · rintro v w ⟨hne, t, ht, hv, hw⟩
    exact ck_orth.2 (o t (m.1 ht) v hv w hw hne)
  · exact fun t ht => ⟨fun v hv w hw hne => ⟨hne, t, ht, hv, hw⟩, c3 t (m.1 ht)⟩
  · intro t ht v hv
    refine le_trans (le_of_eq ?_) (d t (m.1 ht) v hv)
    classical
    unfold TakeOver.deg
    rw [Fintype.card_subtype]; congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [TakeOver.Counts, TakeOver.Private, G11, cnt, m, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true, Bool.not_eq_true', List.all_eq_false, Bool.or_eq_true, decide_eq_false_iff_not,
      not_or, not_not, not_forall, exists_prop, and_assoc]

end FlatBudget.Examples
