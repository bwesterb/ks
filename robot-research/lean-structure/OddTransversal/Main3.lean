import OddTransversal.Poles

/-!
# Section 3 of 070: main theorems

`ν` is any valuation of the field `F = cosField x` (Mathlib writes it multiplicatively: a pole is a value above 1), `MaxPair ν v w`: `v`, `w` have a pole of the largest order, `ends ν`
the endpoints `U` of these pairs.  No Kochen-Specker assumption; the family may be infinite if a largest pole exists.
-/

open scoped InnerProductSpace
open TriangleRules CosineField IsLocalRing

namespace OddTransversal

variable {V : Type} {x : V → E} {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation (cosField x) Γ}

/-- In a finite family with some pole there is a maximal pair. -/
theorem exists_maxPair [Finite V] (h : ∃ v w, 1 < ν (cosEl x v w)) : ∃ a b, MaxPair ν a b := by
  obtain ⟨v, w, h⟩ := h
  have : Nonempty (V × V) := ⟨(v, w)⟩
  obtain ⟨⟨a, b⟩, m⟩ := Finite.exists_max fun p : V × V => ν (cosEl x p.1 p.2)
  exact ⟨a, b, lt_of_lt_of_le h (m (v, w)), fun p q => m (p, q)⟩

/-- **Main theorem of section 3.**  The pairs with the largest denominator form a complete multipartite graph on their endpoints: "not a maximal pair" is an equivalence relation on `U`. -/
theorem complete_multipartite : ((poleGraph ν).induce (ends ν)).IsCompleteMultipartite := multipartite

/-- **Above two at most `q + 1` parts**, `q` the size of the residue field of `F`. -/
theorem parts_le [Finite (ResidueField ν.valuationSubring)] (h2 : ν 2 < 1) :
    Finite (Quotient (multipartite (ν := ν)).setoid) ∧ Nat.card (Quotient (multipartite (ν := ν)).setoid) ≤ Nat.card (ResidueField ν.valuationSubring) + 1 := by
  classical
  let Q := Quotient (multipartite (ν := ν)).setoid
  have bound : ∀ K : Finset Q, K.card ≤ Nat.card (ResidueField ν.valuationSubring) + 1 := fun K => by
    have inj : Function.Injective fun c : Q => ((Quotient.out c : ends ν) : V) := fun c d e => by
      have := Subtype.val_injective e
      rw [← Quotient.out_eq c, ← Quotient.out_eq d, this]
    have := clique_le h2 (K.image fun c : Q => ((Quotient.out c : ends ν) : V)) (by
      intro v hv w hw vw
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hw
      by_contra k
      refine vw ?_
      have : c = d := by
        rw [← Quotient.out_eq c, ← Quotient.out_eq d]
        exact Quotient.sound k
      rw [this])
    rwa [Finset.card_image_of_injective _ inj] at this
  have fin : Finite Q := by
    by_contra k
    rw [not_finite_iff_infinite] at k
    obtain ⟨K, hK⟩ := Infinite.exists_subset_card_eq Q (Nat.card (ResidueField ν.valuationSubring) + 2)
    have := bound K
    omega
  have := Fintype.ofFinite Q
  exact ⟨fin, by rw [Nat.card_eq_fintype_card, ← Finset.card_univ]; exact bound Finset.univ⟩

/-- **Residue field with two elements: two or three parts.** -/
theorem two_or_three (hb : Binary ν) (h : ∃ a b, MaxPair ν a b) : Nat.card (Quotient (multipartite (ν := ν)).setoid) = 2 ∨ Nat.card (Quotient (multipartite (ν := ν)).setoid) = 3 := by
  obtain ⟨fin, c⟩ := card_of_binary hb
  have two : ν (2 : cosField x) < 1 := by
    have := (hb (-1) (by rw [Valuation.map_neg, map_one])).resolve_left (by rw [Valuation.map_neg, map_one]; exact lt_irrefl _)
    rwa [show (-1 - 1 : cosField x) = -2 by ring, Valuation.map_neg] at this
  obtain ⟨f, le⟩ := parts_le (ν := ν) two
  rw [c] at le
  obtain ⟨a, b, hab⟩ := h
  have : Nontrivial (Quotient (multipartite (ν := ν)).setoid) := by
    refine ⟨Quotient.mk _ ⟨a, b, hab⟩, Quotient.mk _ ⟨b, a, hab.symm⟩, fun e => ?_⟩
    exact (Quotient.exact e : ¬MaxPair ν a b) hab
  have := Finite.one_lt_card (α := Quotient (multipartite (ν := ν)).setoid)
  omega

/-- **Bases.**  The members of a base in `U` lie in one part; if there is one there are at least two; with residue field of two elements exactly two. -/
theorem bases (h0 : ∀ v, x v ≠ 0) {a b d : V} (h : OneFailure.Base (orthGraph x) a b d) :
    (¬MaxPair ν a b ∧ ¬MaxPair ν a d ∧ ¬MaxPair ν b d) ∧
    (a ∈ ends ν → b ∈ ends ν ∨ d ∈ ends ν) ∧
    (Binary ν → a ∈ ends ν → (b ∈ ends ν ∧ d ∉ ends ν) ∨ (b ∉ ends ν ∧ d ∈ ends ν)) := by
  refine ⟨⟨not_max_of_perp h.1.2, not_max_of_perp h.2.1.2, not_max_of_perp h.2.2.2⟩, second_end h0 h, fun hb ha => ?_⟩
  by_cases k : b ∈ ends ν
  · exact Or.inl ⟨k, fun hd => not_all_ends h0 hb h ha k hd⟩
  · exact Or.inr ⟨k, (second_end h0 h ha).resolve_left k⟩

end OddTransversal
