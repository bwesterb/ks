import TwelveThroughThirty.Statement

/-!
# The limit of 057k in the form that 056p uses

`ElevenThrough28` counts unordered pairs without a contact, `LastPattern` bounds the pairs in contact.  The second gives the first.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace TwelveThroughThirty

open EndPrices

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

/-- **Four contacts are missing among eight bases** (057k), from the limit of 24 contacts. -/
theorem eight_untouched (H : LastPattern.EightBound) (h : IsKS x) (h11 : (bases 𝔾).card ≤ 12) {R : Finset (Finset V)} (hR : R ⊆ bases 𝔾)
    (c : R.card = 8) (hd : ∀ s ∈ R, ∀ t ∈ R, s ≠ t → Disjoint s t) (hT : ElevenThrough28.NoTransverse x R) : 4 ≤ Turns.untouched x R := by
  have h1 := LastPattern.eight_contacts H h h11 c hR hd fun s hs t ht r hr hst hsr htr a ha b hb c hc k =>
    hT s hs t ht r hr (hd s hs t ht hst) (hd s hs r hr hsr) (hd t ht r hr htr) a ha b hb c hc ⟨k.1.2, k.2.1.2, k.2.2.2⟩
  let O := {p ∈ R ×ˢ R | p.1 ≠ p.2 ∧ ¬∃ a ∈ p.1, ∃ b ∈ p.2, (𝔾).Adj a b}
  have h2 : ({p ∈ R ×ˢ R | p.1 ≠ p.2 ∧ ∃ a ∈ p.1, ∃ b ∈ p.2, (𝔾).Adj a b} : Finset (Finset V × Finset V)).card + O.card = 56 := by
    rw [← Finset.card_union_of_disjoint, show 56 = R.card * R.card - R.card by rw [c], ← Finset.offDiag_card]
    · congr 1; ext ⟨s, t⟩
      simp only [O, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
      by_cases k : ∃ a ∈ s, ∃ b ∈ t, (𝔾).Adj a b <;> simp only [k, not_true_eq_false, not_false_eq_true, and_true, and_false, or_false, false_or, and_assoc]
    · rw [Finset.disjoint_left]
      exact fun p k k' => (Finset.mem_filter.1 k').2.2 (Finset.mem_filter.1 k).2.2
  have h3 : O.card ≤ 2 * Turns.untouched x R := by
    unfold Turns.untouched
    refine Finset.card_le_mul_card_image_of_maps_to (f := fun p : Finset V × Finset V => ({p.1, p.2} : Finset (Finset V))) (fun p hp => ?_) 2 fun P _ => ?_
    · obtain ⟨k1, k2, k3⟩ := Finset.mem_filter.1 hp
      obtain ⟨k4, k5⟩ := Finset.mem_product.1 k1
      push Not at k3
      have good : ∀ {s t}, s ∈ R → t ∈ R → s ≠ t → (∀ a ∈ s, ∀ b ∈ t, ¬(𝔾).Adj a b) → Disjoint s t ∧ ∀ b ∈ s, ∀ c ∈ t, ⟪x b, x c⟫_ℝ ≠ 0 := fun hs ht hst k =>
        ⟨hd _ hs _ ht hst, fun b hb c hc o => k b hb c hc ⟨fun e => Finset.disjoint_left.1 (hd _ hs _ ht hst) hb (e ▸ hc), o⟩⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, Finset.card_pair k2⟩, fun B hB C hC hBC => ?_⟩
      · intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact k4
        · rw [Finset.mem_singleton.1 hz]; exact k5
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hB hC
        rcases hB with rfl | rfl <;> rcases hC with rfl | rfl
        · exact absurd rfl hBC
        · exact good k4 k5 k2 k3
        · exact good k5 k4 k2.symm fun a ha b hb o => k3 b hb a ha o.symm
        · exact absurd rfl hBC
    · by_cases he : ({p ∈ O | ({p.1, p.2} : Finset (Finset V)) = P} : Finset (Finset V × Finset V)) = ∅
      · rw [he]; simp
      obtain ⟨⟨s, t⟩, hst⟩ := Finset.nonempty_iff_ne_empty.2 he
      obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hst
      refine (Finset.card_le_card (t := {(s, t), (t, s)}) fun ⟨s', t'⟩ k => ?_).trans Finset.card_le_two
      obtain ⟨k1, k2⟩ := Finset.mem_filter.1 k
      have hne := (Finset.mem_filter.1 k1).2.1
      have a1 : s' ∈ ({s, t} : Finset (Finset V)) := k2 ▸ (by simp)
      have a2 : t' ∈ ({s, t} : Finset (Finset V)) := k2 ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at a1 a2 ⊢
      rcases a1 with rfl | rfl <;> rcases a2 with rfl | rfl
      exacts [absurd rfl hne, Or.inl rfl, Or.inr rfl, absurd rfl hne]
  omega

end TwelveThroughThirty
