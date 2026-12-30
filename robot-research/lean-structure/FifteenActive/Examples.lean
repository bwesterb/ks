import FifteenActive.Price
import Exchange.Examples

/-! # Controls -/

open scoped InnerProductSpace
open TriangleRules

namespace FifteenActive

theorem ex_checks : (∀ t ∈ triples ∪ pairs, ∀ i ∈ t, ∀ j ∈ t, i ≠ j → oZ i j = true) ∧ oZ 3 17 = true ∧
    (∀ t ∈ pairs, ∃ i ∈ actives, ∃ j ∈ actives, ∃ k ∈ hors, t = {i, j} ∧ oZ i j = true ∧
      oZ k i = true ∧ oZ k j = true) := by decide +kernel

/-- **The example is a placement** of the graph: `Placement` and `rigidity` are about something. -/
theorem ex_placement : Placement ex (ex 19) where
  state := ex_ne_zero (by norm_num)
  ne_zero i hi := ex_ne_zero (actives_lt hi)
  not_parallel i hi j hj hij r := ex_not_parallel (actives_lt hi) (actives_lt hj) hij r
  triple t ht i hi j hj hij := inner_ex_zero.2 (ex_checks.1 t (Finset.mem_union_left _ ht) i hi j hj hij)
  pair t ht i hi j hj hij := inner_ex_zero.2 (ex_checks.1 t (Finset.mem_union_right _ ht) i hi j hj hij)
  spans t ht := by
    obtain ⟨i, hi, j, hj, k, hk, rfl, oij, oi, oj⟩ := ex_checks.2.2 t ht
    obtain ⟨r, s, e⟩ := mem_span_pair (ex_ne_zero (actives_lt hi)) (ex_ne_zero (actives_lt hj))
      (ex_ne_zero (hors_lt hk)) (inner_ex_zero.2 oij) (inner_ex_zero.2 oi) (inner_ex_zero.2 oj)
      (inner_ex_zero.2 (hors_state k hk))
    rw [Finset.coe_pair, Set.image_pair]
    exact Submodule.mem_span_pair.2 ⟨r, s, e.symm⟩
  extra := inner_ex_zero.2 ex_checks.2.1

/-- **Fifteen is attained by a GHZ proof**: so `AtLeast 16` is false, and the sixteen of
`sixteen_active` needs the second colouring (the one with the state at 0). -/
theorem fifteen_attained : ∃ (W : Type) (_ : Fintype W) (y : W → E) (p : E) (C : Set (Finset W)),
    IsGHZ y p C ∧ (∀ w, Active y p w) ∧ Fintype.card W = 15 :=
  ⟨{i // i ∈ actives}, inferInstance, _, _, _, ex_placement.isGHZ,
    fun w => ex_placement.facts.2.1 w.1 w.2, by rw [Fintype.card_coe]; decide⟩

theorem not_atLeast_16 : ¬AtLeast 16 := by
  intro h
  obtain ⟨W, _, y, p, C, hg, ha, h15⟩ := fifteen_attained
  have := h W y p C hg ha
  omega

/-- The right angle between 3 and 17 cannot be left out: without it there is a choice. -/
theorem extra_needed : ∃ c ⊆ actives,
    (∀ a ∈ c, ∀ b ∈ c, a ≠ b → oZ a b = true → ({a, b} : Finset ℕ) = {3, 17}) ∧
      ∀ t ∈ contexts, ∃ a ∈ t, a ∈ c := by
  refine ⟨{2, 3, 6, 9, 14, 17}, ?_⟩; decide +kernel

/-- The hypothesis `IsKS` can be met, and the degree bound holds there by direct count: every ray of
the system on 31 rays has degree at most 14 = 31 - 17. -/
theorem ck_control : IsKS Exchange.Examples.ck ∧ ∀ v : Fin 31,
    (Finset.univ.filter fun w => w ≠ v ∧ Exchange.Examples.dot (Exchange.Examples.z v) (Exchange.Examples.z w) = 0).card + 17 ≤ 31 :=
  ⟨Exchange.Examples.ck_isKS, by decide +kernel⟩

end FifteenActive
