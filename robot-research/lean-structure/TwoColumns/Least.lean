import TwoColumns.Statement
import EqualPairs.Main
import SingleBit.Minimal

/-!
# A smallest list with a boundary of two rays (057zzbh, section 1)

READ THIS.  `pairList`: such a list has all the properties of `PairList`, so the numbers of 057zzbd, 057zzbe and 057zzbh.
-/

open TriangleRules Finset
open SevenAndThree (RealRays)
open EvenBases (mult used mem_used mult_pos mem_mates numFour)
open ParityBlocks

namespace TwoColumns

variable {V : Type} [DecidableEq V] {x : V → E} {T : Finset (Finset V)}

/-- Rows without a relation over two elements are independent over ℝ. -/
theorem indep_real (no : ∀ T' ⊆ T, T'.Nonempty → boundary T' ≠ ∅) : ModularRank.Indep ℝ T := by
  have two : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ModularRank.Indep.real (p := 2) fun c hc t ht => ?_
  refine two _ fun k => no (T.filter fun t => c t = 1) (filter_subset _ _) ⟨t, mem_filter.2 ⟨ht, k⟩⟩ (eq_empty_of_forall_notMem fun w hw => ?_)
  exact Nat.not_even_iff_odd.2 (mem_boundary.1 hw) ((ZMod.natCast_eq_zero_iff_even).1 (by rw [SingleBit.mult_filter, hc]))

/-- **Section 1**: a smallest list with a boundary of two rays, on 28 to 31 rays, if no list has a boundary of no or of one ray. -/
theorem pairList (hx : RealRays x) (no : ∀ T', Bases x T' → T'.Nonempty → 2 ≤ (boundary T').card) (h : Bases x T) (b : (boundary T).card = 2)
    (least : ∀ T', Bases x T' → (boundary T').card = 2 → T.card ≤ T'.card) (n28 : 28 ≤ (used T).card) (n31 : (used T).card ≤ 31) : PairList x T := by
  obtain ⟨T₀, sub, b0, sep⟩ := minimal_pair hx h (Or.inr b)
  obtain rfl : T₀ = T := eq_of_subset_of_card_le sub (least T₀ (h.sub sub) b0)
  have inner : ∀ T' ⊆ T₀, T'.Nonempty → T' ≠ T₀ → 3 ≤ (boundary T').card := fun T' s ne n => by
    have := no T' (h.sub s) ne
    by_contra k
    exact n (eq_of_subset_of_card_le s (least T' (h.sub s) (by omega)))
  obtain ⟨y, u, -⟩ := unit_of hx h
  have pt : ∀ v ∈ boundary T₀, privates T₀ v = 0 := fun v hv => privates_zero sep hv
  have pl : ∀ v, privates T₀ v ≤ 1 := privates_le sep
  have tm : ∀ v ∈ boundary T₀, mult T₀ v = 1 ∨ mult T₀ v = 3 ∨ mult T₀ v = 5 ∧ 31 ≤ (used T₀).card := fun v hv => by
    have := count_rays u (boundary_used hv); have := pt v hv; obtain ⟨j, hj⟩ := mem_boundary.1 hv; omega
  have rest : ∀ v ∈ used T₀, v ∉ boundary T₀ → mult T₀ v = 2 ∨ mult T₀ v = 4 := fun v hv nb => by
    have := count_rays u hv; have := pl v; have := mult_pos.1 hv
    rw [mem_boundary, Nat.not_odd_iff_even] at nb; obtain ⟨j, hj⟩ := nb; omega
  -- the incidences
  have count : 2 * (used T₀).card + ∑ v ∈ boundary T₀, mult T₀ v + 2 * numFour T₀ = 3 * T₀.card + 4 := by
    have s := sum_mult h.three
    rw [← sum_sdiff (boundary_used (T := T₀))] at s
    have e : ∑ v ∈ used T₀ \ boundary T₀, mult T₀ v = 2 * (used T₀ \ boundary T₀).card + 2 * numFour T₀ := by
      have f : (used T₀).filter (fun v => mult T₀ v = 4) = (used T₀ \ boundary T₀).filter fun v => mult T₀ v = 4 := by
        ext v; rw [mem_filter, mem_filter, mem_sdiff]
        exact ⟨fun k => ⟨⟨k.1, fun m => by have := mem_boundary.1 m; rw [k.2] at this; exact absurd this (by decide)⟩, k.2⟩, fun k => ⟨k.1.1, k.2⟩⟩
      rw [show numFour T₀ = ((used T₀).filter fun v => mult T₀ v = 4).card from rfl, f, card_filter, card_eq_sum_ones, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun v hv => ?_
      rw [mem_sdiff] at hv
      rcases rest v hv.1 hv.2 with k | k <;> simp [k]
    have c := card_sdiff_add_card_eq_card (boundary_used (T := T₀))
    omega
  have t18 : 18 ≤ T₀.card := by
    have : 2 ≤ ∑ v ∈ boundary T₀, mult T₀ v := by
      rw [← b, card_eq_sum_ones]
      exact sum_le_sum fun v hv => Nat.one_le_iff_ne_zero.2 (mult_pos.1 (boundary_used hv))
    omega
  have sb : (single T₀).card ≤ 2 := b ▸ card_le_card fun v hv => single_boundary sep hv
  -- a basis without private rays
  have five : T₀.card + 5 ≤ (used T₀).card := by
    obtain ⟨t, ht, nt⟩ : ∃ t ∈ T₀, ∀ w ∈ t, w ∉ single T₀ := by
      by_contra k; push Not at k
      have : T₀ ⊆ (single T₀).biUnion fun w => T₀.filter fun t => w ∈ t := fun t ht => by
        obtain ⟨w, hw, ws⟩ := k t ht
        exact mem_biUnion.2 ⟨w, ws, mem_filter.2 ⟨ht, hw⟩⟩
      have := (card_le_card this).trans (card_biUnion_le_card_mul _ _ 1 fun w hw => (mem_single.1 hw).le)
      omega
    refine SingleBit.card_add_five' u ht (fun w hw => ?_) (indep_real fun T' s ne e => by have := no T' (h.sub s) ne; rw [e, card_empty] at this; omega)
    have := mult_pos.1 (mem_used.2 ⟨t, ht, hw⟩); have : mult T₀ w ≠ 1 := fun k => nt w hw (mem_single.2 k)
    omega
  refine ⟨h, b, least, inner, fun v hv w hw vw t ht k => ?_, fun v hv w hw vw z k => ?_, tm, rest, ?_, by omega, five, count, fun v hv => ?_⟩
  · -- no basis with both terminals
    obtain ⟨T', h1, h2⟩ := EqualPairs.boundary_toggle h ht
    have e : boundary T₀ = {v, w} := (eq_of_subset_of_card_le (insert_subset hv (singleton_subset_iff.2 hw)) (by rw [b, card_pair vw])).symm
    have i : boundary T₀ ∩ t = {v, w} := by rw [e]; exact inter_eq_left.2 (insert_subset k.1 (singleton_subset_iff.2 k.2))
    have c := symm_card (boundary T₀) t
    rw [i, b, card_pair vw, ht.card_eq, ← h2] at c
    have := no T' h1 (by by_contra m; rw [not_nonempty_iff_eq_empty] at m; subst m; simp [boundary, used] at c)
    omega
  · exact sep.mates v hv w hw vw z ⟨mate_adj k.1, mate_adj k.2⟩
  · have o : Even (∑ v ∈ boundary T₀, mult T₀ v) := by
      obtain ⟨v, w, vw, e⟩ := card_eq_two.1 b
      rw [e, sum_pair vw]
      exact (mem_boundary.1 (e ▸ mem_insert_self v _)).add_odd (mem_boundary.1 (by rw [e]; simp))
    obtain ⟨j, hj⟩ := o
    rw [Nat.even_iff]; omega
  · have a := count_rays u hv; have o := outer_add u v; obtain ⟨c1, c2⟩ := count_bases u hv
    have := card_le_card (inter_subset_right : EvenBases.mates T₀ v ∩ single T₀ ⊆ single T₀)
    change privates T₀ v ≤ _ at this
    rw [SingleBit.excess_eq]
    exact ⟨by omega, by omega, fun k => by have := c2 k; omega⟩

end TwoColumns
