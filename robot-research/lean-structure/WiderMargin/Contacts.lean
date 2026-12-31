import WiderMargin.Statement
import EightMargin.Cases

/-!
# The contacts that are left after the low slots are discarded (056bp36, section 1, inequality (1))

`le_28`: at most 28 contacts, no hypothesis.  With the two hypotheses: `le_26`; `le_25` if two bases have a low slot; `le_24` if four have.  With **one** low slot 26 is possible (`Examples.one_free`):
pattern A has a base with an unused slot, against the text ("Equality E = 26 uses every slot of every basis").
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)
open SevenApart (Contact)

namespace WiderMargin

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {A : Set V}

theorem mem_contacts {k : Sym2 V} : k ∈ contacts x A F ↔ ∃ S ∈ F, ∃ T ∈ F, ∃ a b, k = s(a, b) ∧ Contact x A S T a b := by
  classical
  unfold contacts
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨S, hS, T, hT, a, b, rfl, h⟩
  rw [Finset.mk_mem_sym2_iff]
  exact ⟨Finset.mem_biUnion.2 ⟨S, hS, h.memS⟩, Finset.mem_biUnion.2 ⟨T, hT, h.memT⟩⟩

theorem sub_univ : contacts x A F ⊆ contacts x Set.univ F := by
  intro k hk
  obtain ⟨S, hS, T, hT, a, b, e, h⟩ := mem_contacts.1 hk
  exact mem_contacts.2 ⟨S, hS, T, hT, a, b, e, h.disj, h.memS, h.memT, trivial, trivial, h.orth⟩

/-- Members of a contact between rays of `A` are in `A`. -/
theorem mem_of_contacts {k : Sym2 V} (hk : k ∈ contacts x A F) {a : V} (ha : a ∈ k) : a ∈ A := by
  obtain ⟨S, hS, T, hT, b, c, rfl, h⟩ := mem_contacts.1 hk
  rcases Sym2.mem_iff.1 ha with rfl | rfl
  exacts [h.avS, h.avT]

/-- Two disjoint bases have at most one contact, so there are at most as many contacts as pairs of bases. -/
theorem le_choose (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) : (contacts x A F).card ≤ F.card.choose 2 := by
  classical
  obtain ⟨K, -, k2, k3, -⟩ := EightMargin.exists_ends hx hF A
  have h1 : contacts x A F ⊆ K := fun k hk => by
    obtain ⟨S, hS, T, hT, a, b, rfl, h⟩ := mem_contacts.1 hk
    exact k2 S hS T hT a b h
  have := EightMargin.card_meets x A F
  exact (Finset.card_le_card h1).trans (k3.trans (by omega))

/-- A base that is not free loses a contact with each low slot. -/
theorem lost {S : Finset V} (hS : S ∈ F) (hf : ¬Free x F S) {a : V} (ha : a ∈ S) (h0 : a ∉ A) : ∃ k ∈ contacts x Set.univ F, k ∉ contacts x A F ∧ a ∈ k := by
  unfold Free at hf
  push Not at hf
  obtain ⟨T, hT, b, h⟩ := hf a ha
  exact ⟨s(a, b), mem_contacts.2 ⟨S, hS, T, hT, a, b, rfl, h⟩, fun hk => h0 (mem_of_contacts hk (Sym2.mem_mk_left a b)), Sym2.mem_mk_left a b⟩

section patterns
variable {p : Fin 8 → Fin 8 → Fin 3} {e : Fin 8 → Fin 3 → V}

/-- In both patterns every slot outside base 4 is used. -/
theorem usedA : ∀ i : Fin 8, i ≠ 4 → ∀ a : Fin 3, ∃ j, i ≠ j ∧ ¬Missing i j ∧ patternA i j = a := by decide

theorem usedB : ∀ i : Fin 8, ∀ a : Fin 3, ∃ j, i ≠ j ∧ ¬Missing i j ∧ patternB i j = a := by decide

/-- **At 26 contacts at most one base is free.** -/
theorem not_free (he : ∀ i j a b, e i a = e j b → i = j ∧ a = b) (hF : ∀ i, Finset.univ.map ⟨e i, fun a b h => (he i i a b h).2⟩ ∈ F) (hp : HasPattern x p e) {i : Fin 8}
    (hu : ∀ a : Fin 3, ∃ j, i ≠ j ∧ ¬Missing i j ∧ p i j = a) : ¬Free x F (Finset.univ.map ⟨e i, fun a b h => (he i i a b h).2⟩) := by
  rintro ⟨r, hr, h⟩
  obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hr
  obtain ⟨j, hij, hm, rfl⟩ := hu a
  refine h _ (hF j) (e j (p j i)) ⟨?_, hr, Finset.mem_map.2 ⟨_, Finset.mem_univ _, rfl⟩, trivial, trivial, hp i j hij hm⟩
  rw [Finset.disjoint_left]
  intro z hz hz'
  obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hz
  obtain ⟨c, -, hc⟩ := Finset.mem_map.1 hz'
  exact hij (he _ _ _ _ hc).1.symm

end patterns

/-- **What Hypothesis 1 gives at 26 contacts**: different bases are disjoint, and one base `S₀` is the only one that may be free. -/
theorem at_26 (h26 : TwentySix) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hc : F.card = 8) (h : (contacts x Set.univ F).card = 26) :
    (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧ ∃ S₀, ∀ S ∈ F, S ≠ S₀ → ¬Free x F S := by
  classical
  obtain ⟨e, he, hFe, hp⟩ := (h26 V x F hx hF hc).2 h
  let g : Fin 8 → Finset V := fun i => Finset.univ.map ⟨e i, fun a b h => (he i i a b h).2⟩
  have hg : ∀ i, Finset.univ.image (e i) = g i := fun i => by ext z; simp only [g, Finset.mem_image, Finset.mem_map]; rfl
  have mg : ∀ S, S ∈ F ↔ ∃ i, g i = S := fun S => by rw [hFe, Finset.mem_image]; simp [hg]
  have gF : ∀ i, g i ∈ F := fun i => (mg _).2 ⟨i, rfl⟩
  refine ⟨fun S hS T hT hne => ?_, g 4, fun S hS hne => ?_⟩
  · obtain ⟨i, rfl⟩ := (mg S).1 hS
    obtain ⟨j, rfl⟩ := (mg T).1 hT
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hz
    obtain ⟨c, -, hc⟩ := Finset.mem_map.1 hz'
    exact hne (by rw [(he _ _ _ _ hc).1])
  · obtain ⟨i, rfl⟩ := (mg S).1 hS
    have hi : i ≠ 4 := fun h => hne (by rw [h])
    rcases hp with hp | hp
    · exact not_free he gF hp (usedA i hi)
    · exact not_free he gF hp (usedB i)

variable (h26 : TwentySix) (h25 : TwentyFive) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hc : F.card = 8)

include hx hF hc in
/-- **At most 28 contacts**, no hypothesis. -/
theorem le_28 : (contacts x A F).card ≤ 28 := by
  have := le_choose (A := A) hx hF
  rwa [hc] at this

include h26 hx hF hc in
/-- **(1), first line.** -/
theorem le_26 : (contacts x A F).card ≤ 26 := (Finset.card_le_card sub_univ).trans (h26 V x F hx hF hc).1

include h26 hx hF hc in
/-- **(1), second line**, for low slots in two bases. -/
theorem le_25 {B : Finset (Finset V)} (hB : B ⊆ F) (h2 : 2 ≤ B.card) (hl : ∀ S ∈ B, ∃ a ∈ S, a ∉ A) : (contacts x A F).card ≤ 25 := by
  classical
  have h := (h26 V x F hx hF hc).1
  have hs := Finset.card_le_card (sub_univ (x := x) (A := A) (F := F))
  by_contra hcon
  have e : (contacts x Set.univ F).card = 26 := by omega
  obtain ⟨-, S₀, h0⟩ := at_26 h26 hx hF hc e
  obtain ⟨S, hS, hne⟩ := Finset.exists_mem_ne (by omega : 1 < B.card) S₀
  obtain ⟨a, ha, haA⟩ := hl S hS
  obtain ⟨k, k1, k2, -⟩ := lost (hB hS) (h0 S (hB hS) hne) ha haA
  have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨sub_univ (x := x) (A := A) (F := F), fun h => k2 (h ▸ k1)⟩)
  omega

include h26 h25 hx hF hc in
/-- **(1), third line**, for low slots in four bases. -/
theorem le_24 {B : Finset (Finset V)} (hB : B ⊆ F) (h4 : 4 ≤ B.card) (hl : ∀ S ∈ B, ∃ a ∈ S, a ∉ A) : (contacts x A F).card ≤ 24 := by
  classical
  have h := (h26 V x F hx hF hc).1
  have sub := sub_univ (x := x) (A := A) (F := F)
  have hs := Finset.card_le_card sub
  by_contra hcon
  rcases (by omega : (contacts x Set.univ F).card = 26 ∨ (contacts x Set.univ F).card = 25) with e | e
  · obtain ⟨dis, S₀, h0⟩ := at_26 h26 hx hF hc e
    have cB : 3 ≤ (B.erase S₀).card := by have := Finset.pred_card_le_card_erase (s := B) (a := S₀); omega
    obtain ⟨S₁, S₂, S₃, m1, m2, m3, n12, n13, n23⟩ := Finset.two_lt_card_iff.1 (by omega : 2 < (B.erase S₀).card)
    have get : ∀ S ∈ B.erase S₀, ∃ a ∈ S, ∃ k ∈ contacts x Set.univ F, k ∉ contacts x A F ∧ a ∈ k := fun S hS => by
      obtain ⟨hne, hS⟩ := Finset.mem_erase.1 hS
      obtain ⟨a, ha, haA⟩ := hl S hS
      exact ⟨a, ha, lost (hB hS) (h0 S (hB hS) hne) ha haA⟩
    have ne : ∀ {S T a b}, S ∈ B.erase S₀ → T ∈ B.erase S₀ → S ≠ T → a ∈ S → b ∈ T → a ≠ b := fun hS hT hne ha hb e =>
      Finset.disjoint_left.1 (dis _ (hB (Finset.mem_of_mem_erase hS)) _ (hB (Finset.mem_of_mem_erase hT)) hne) ha (e ▸ hb)
    obtain ⟨a₁, a1, k₁, k1, l1, q1⟩ := get S₁ m1
    obtain ⟨a₂, a2, k₂, k2, l2, q2⟩ := get S₂ m2
    obtain ⟨a₃, a3, k₃, k3, l3, q3⟩ := get S₃ m3
    have two : ∃ k k', k ≠ k' ∧ (k ∈ contacts x Set.univ F ∧ k ∉ contacts x A F) ∧ k' ∈ contacts x Set.univ F ∧ k' ∉ contacts x A F := by
      by_cases h12 : k₁ = k₂
      · refine ⟨k₁, k₃, fun h13 => ?_, ⟨k1, l1⟩, k3, l3⟩
        subst h12; subst h13
        have e1 := (Sym2.mem_and_mem_iff (ne m1 m2 n12 a1 a2)).1 ⟨q1, q2⟩
        rw [e1] at q3
        rcases Sym2.mem_iff.1 q3 with h | h
        · exact ne m1 m3 n13 a1 a3 h.symm
        · exact ne m2 m3 n23 a2 a3 h.symm
      · exact ⟨k₁, k₂, h12, ⟨k1, l1⟩, k2, l2⟩
    obtain ⟨k, k', hne, hk, hk'⟩ := two
    have h2 := Finset.card_le_card (show ({k, k'} : Finset (Sym2 V)) ⊆ contacts x Set.univ F \ contacts x A F from fun z hz => by
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      exacts [Finset.mem_sdiff.2 hk, Finset.mem_sdiff.2 hk'])
    rw [Finset.card_pair hne, Finset.card_sdiff_of_subset sub] at h2
    omega
  · have h3 := h25 V x F hx hF hc e
    obtain ⟨S, hS, hf⟩ : ∃ S ∈ B, ¬Free x F S := by
      by_contra hcon
      push Not at hcon
      have : B ⊆ F.filter (Free x F) := fun S hS => Finset.mem_filter.2 ⟨hB hS, hcon S hS⟩
      have := Finset.card_le_card this
      have h3 : (F.filter (Free x F)).card ≤ 3 := by convert h3
      omega
    obtain ⟨a, ha, haA⟩ := hl S hS
    obtain ⟨k, k1, k2, -⟩ := lost (hB hS) hf ha haA
    have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨sub, fun h => k2 (h ▸ k1)⟩)
    omega

end WiderMargin
