import AtMost36.Rules
import EndpointCaps.Certificate

/-!
# End counts (math-model 031c, "End counts after fixing the centres")

Everything here follows from the rules by counting; no space.
-/

namespace AtMost36

open Classical TriangleRules
open EndPrices
open EndpointCaps (between between_le)
open ThreeLoose (numExtra)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- The private extra neighbours. -/
noncomputable def pp (G : SimpleGraph V) (v : V) : Finset V := {u ∈ partners G v | ¬IsShared G u}

theorem qq_le (v : V) : qq G v ≤ mm G v := Finset.card_filter_le _ _

theorem card_pp (v : V) : (pp G v).card = mm G v - qq G v := by
  have := card_not (partners G v) (IsShared G)
  unfold pp mm qq; omega

theorem mem_pp {v u : V} : u ∈ pp G v ↔ Partner G v u ∧ ¬IsShared G u := by
  simp [pp, partners]

/-- PP ends as ordered PP pairs. -/
theorem ppEnds_eq (P : V → Prop) : ppEnds G P =
    ({p | ¬IsShared G p.1 ∧ P p.1 ∧ Partner G p.1 p.2 ∧ ¬IsShared G p.2} : Finset (V × V)).card := by
  unfold ppEnds
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← card_pp, ← Finset.card_filter]
  split_ifs with h
  · congr 1; ext u; simp [mem_pp, h]
  · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u _ hu => h ⟨hu.1, hu.2.1⟩)).symm

/-- Ends with `P` point to rays with `Q`: at most as many as ends with `Q`. -/
theorem ppEnds_le {P Q : V → Prop} (h : ∀ v u, Partner G v u → P v → Q u) : ppEnds G P ≤ ppEnds G Q := by
  rw [ppEnds_eq, ppEnds_eq]
  refine Finset.card_le_card_of_injOn Prod.swap ?_ Prod.swap_injective.injOn
  rintro ⟨v, u⟩ hp
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Prod.swap] at hp ⊢
  exact ⟨hp.2.2.2, h v u hp.2.2.1 hp.2.1, partner_symm hp.2.2.1, hp.1⟩

theorem ppEnds_split (P : V → Prop) : ppEnds G P + ppEnds G (fun v => ¬P v) = ppEnds G fun _ => True := by
  unfold ppEnds
  simp only [and_true]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun v => ¬IsShared G v) P,
    Finset.filter_filter, Finset.filter_filter]

/-- Every ray lies in a base. -/
theorem exists_base (hf : EndPrices.Flat G) (v : V) : ∃ t ∈ bases G, v ∈ t := by
  obtain ⟨t, ht⟩ := Finset.card_pos.1 (by rcases hf v with h | h <;> omega : 0 < numBases G v)
  exact ⟨t, mem_basesAt.1 ht⟩

/-- PP ends with `P` whose partner has `P` too: at most one for each ordered pair of linked bases. -/
theorem within (hN : NoSquare G) (hf : EndPrices.Flat G) {P : V → Prop} {C : Finset (Finset V)}
    (h : ∀ v, ¬IsShared G v → P v → ∀ t ∈ bases G, v ∈ t → t ∈ C) :
    ({p | ¬IsShared G p.1 ∧ P p.1 ∧ Partner G p.1 p.2 ∧ ¬IsShared G p.2 ∧ P p.2} : Finset (V × V)).card ≤
      linked G C := by
  choose b hb hv using exists_base hf
  unfold linked
  refine Finset.card_le_card_of_injOn (fun p => (b p.1, b p.2)) ?_ ?_
  · rintro ⟨v, u⟩ hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_product] at hp ⊢
    exact ⟨⟨h v hp.1 hp.2.1 _ (hb v) (hv v), h u hp.2.2.2.1 hp.2.2.2.2 _ (hb u) (hv u)⟩, v, hv v, u, hv u,
      hp.2.2.1, hp.1, hp.2.2.2.1⟩
  · rintro ⟨v, u⟩ hp ⟨v', u'⟩ hp' e
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Prod.mk.injEq] at hp hp' e
    have hl := between_le hN (hb v) (hb u)
    have e2 : between G (b v) (b u) = ((b v ×ˢ b u).filter fun p => Partner G p.1 p.2).card := by
      unfold between
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.card_filter]
      congr 1; ext u; simp [partners, and_comm]
    rw [e2] at hl
    have : ((b v ×ˢ b u).filter fun p => Partner G p.1 p.2).card ≤ 1 := by split_ifs at hl <;> omega
    exact Finset.card_le_one.1 this (v, u) (by simp [hv, hp.2.2.1]) (v', u')
      (by rw [e.1, e.2]; simp [hv, hp'.2.2.1])

theorem split_card (P : V → Prop) : ppEnds G P =
    ({p | ¬IsShared G p.1 ∧ P p.1 ∧ Partner G p.1 p.2 ∧ ¬IsShared G p.2 ∧ P p.2} : Finset (V × V)).card +
    ({p | ¬IsShared G p.1 ∧ P p.1 ∧ Partner G p.1 p.2 ∧ ¬IsShared G p.2 ∧ ¬P p.2} : Finset (V × V)).card := by
  rw [ppEnds_eq, ← Finset.card_filter_add_card_filter_not (fun p : V × V => P p.2), Finset.filter_filter,
    Finset.filter_filter]
  congr 2 <;> (ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto)

theorem cross_card (P : V → Prop) :
    ({p | ¬IsShared G p.1 ∧ P p.1 ∧ Partner G p.1 p.2 ∧ ¬IsShared G p.2 ∧ ¬P p.2} : Finset (V × V)).card ≤
    ({p | ¬IsShared G p.1 ∧ ¬P p.1 ∧ Partner G p.1 p.2 ∧ ¬IsShared G p.2 ∧ P p.2} : Finset (V × V)).card := by
  refine Finset.card_le_card_of_injOn Prod.swap ?_ Prod.swap_injective.injOn
  rintro ⟨v, u⟩ hp
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Prod.swap] at hp ⊢
  exact ⟨hp.2.2.2.1, hp.2.2.2.2, partner_symm hp.2.2.1, hp.1, hp.2.1⟩

/-- Ends with `P` against ends without `P`. -/
theorem class_le (hN : NoSquare G) (hf : EndPrices.Flat G) {P : V → Prop} {C : Finset (Finset V)}
    (h : ∀ v, ¬IsShared G v → P v → ∀ t ∈ bases G, v ∈ t → t ∈ C) :
    2 * ppEnds G P ≤ ppEnds G (fun _ => True) + linked G C := by
  have a1 := split_card (G := G) P
  have a2 := split_card (G := G) fun v => ¬P v
  have a3 := cross_card (G := G) P
  have a4 := within hN hf h
  have a5 := ppEnds_split (G := G) P
  simp only [not_not] at a2
  omega

theorem endCountsTheorem : EndCountsTheorem := by
  intro V _ G hf R
  have hN := R.square
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← sum_mm, add_comm]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  · have h1 := ppEnds_split (G := G) fun v => 4 ≤ kk G v
    have h2 : ppEnds G (fun v => 4 ≤ kk G v) ≤ ppEnds G fun v => ¬4 ≤ kk G v :=
      ppEnds_le fun v u h h' => by have := R.pair v u h; omega
    omega
  · exact ppEnds_le fun v u h h' => by have := R.pair v u h; omega
  · have h1 := class_le hN hf (P := fun v => ¬zz G v = 0) (C := {t ∈ bases G | dd G t ≠ 0})
      fun v hv h t ht hvt =>
        Finset.mem_filter.2 ⟨ht, by rwa [EndpointCaps.dd_private hN hf hv ht hvt]⟩
    have h2 := ppEnds_split (G := G) fun v => zz G v = 0
    omega
  · exact class_le hN hf fun v hv h t ht hvt =>
      Finset.mem_filter.2 ⟨ht, by rwa [EndpointCaps.dd_private hN hf hv ht hvt]⟩
  · have h := price_total (G := G) (fun v u => if ¬IsShared G v ∧ ¬IsShared G u then 2 * (kk G v : ℤ) - 7 else 0)
      fun v u hvu => by
        have := R.pair v u hvu
        by_cases h1 : IsShared G v <;> by_cases h2 : IsShared G u <;> simp [h1, h2]
        omega
    refine le_trans (le_of_eq ?_) h
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : IsShared G v
    · simp [h1]
    · rw [if_pos h1, Finset.sum_congr rfl (g := fun u => if ¬IsShared G u then 2 * (kk G v : ℤ) - 7 else 0)
        fun u _ => by simp [h1], ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      change _ = ((pp G v).card : ℤ) * _
      rw [card_pp, Nat.cast_sub (qq_le v)]
  · intro v hv
    choose b hb hbv using exists_base hf
    rw [← card_pp]
    refine Finset.card_le_card_of_injOn b ?_ ?_
    · intro u hu
      have hu := mem_pp.1 (Finset.mem_coe.1 hu)
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hb u, u, hbv u, hu⟩)
    · intro u hu u' hu' e
      have hu := mem_pp.1 (Finset.mem_coe.1 hu)
      have hu' := mem_pp.1 (Finset.mem_coe.1 hu')
      by_contra hne
      have := mem_of_two hN (hb u) (hbv u) (by rw [e]; exact hbv u') hne hu.1.1 hu'.1.1
      exact (partner_iff.1 hu.1).2 ⟨b u, hb u, this, hbv u⟩

end AtMost36
