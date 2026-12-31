import EightPairs.Statement

/-! # The second generator (051g) reaches every graph without a ring of four in which each vertex lies in a triangle -/

open OneCut

namespace EightPairs

variable {U : Type} {g g' : SimpleGraph U}

/-- Removing an edge of a graph without a ring of four leaves its ends at distance at least four, if no path of length two is left. -/
theorem far_of (sq : NoSquare g) (le : g' ≤ g) {i j : U} (h : g.Adj i j) (h' : ¬g'.Adj i j) (h2 : ∀ a, g'.Adj i a → ¬g'.Adj a j) :
    Far g' i j :=
  ⟨h.ne, h', h2, fun a b h3 h4 h5 => sq i a b j (fun e => h' (e ▸ h5)) (fun e => h' (e ▸ h3)) (le h3) (le h4) (le h5) h.symm⟩

/-- The three edges of a triangle. -/
abbrev three (i j k : U) : SimpleGraph U := SimpleGraph.edge i j ⊔ SimpleGraph.edge i k ⊔ SimpleGraph.edge j k

theorem three_adj {i j k p q : U} : (three i j k).Adj p q ↔ p ≠ q ∧ (p = i ∨ p = j ∨ p = k) ∧ (q = i ∨ q = j ∨ q = k) := by
  simp only [three, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  constructor
  · rintro ((⟨h, n⟩ | ⟨h, n⟩) | ⟨h, n⟩) <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [n]
  · rintro ⟨n, rfl | rfl | rfl, rfl | rfl | rfl⟩ <;> first | exact absurd rfl n | simp [n]

theorem three_le {i j k : U} (h1 : g.Adj i j) (h2 : g.Adj i k) (h3 : g.Adj j k) : three i j k ≤ g :=
  sup_le (sup_le ((SimpleGraph.edge_le_iff _).2 (Or.inr h1)) ((SimpleGraph.edge_le_iff _).2 (Or.inr h2))) ((SimpleGraph.edge_le_iff _).2 (Or.inr h3))

theorem noSquare_mono (sq : NoSquare g) (le : g' ≤ g) : NoSquare g' := fun a b c d h1 h2 h3 h4 h5 h6 =>
  sq a b c d h1 h2 (le h3) (le h4) (le h5) (le h6)

theorem edges_lt [Finite U] (le : g' ≤ g) {i j : U} (h : g.Adj i j) (h' : ¬g'.Adj i j) : g'.edgeSet.ncard < g.edgeSet.ncard :=
  Set.ncard_lt_ncard ⟨SimpleGraph.edgeSet_mono le, fun hs => h' (hs (show s(i, j) ∈ g.edgeSet from h))⟩ (Set.toFinite _)

/-- First phase: a graph in which every edge lies in a triangle. -/
theorem triangleUnion [Finite U] : ∀ (n : ℕ) (g : SimpleGraph U), g.edgeSet.ncard = n → NoSquare g →
    (∀ a b, g.Adj a b → ∃ c, g.Adj a c ∧ g.Adj b c) → TriangleUnion g := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g hn sq ht
    by_cases h0 : ∃ a b, g.Adj a b
    · obtain ⟨i, j, hij⟩ := h0
      obtain ⟨k, hik, hjk⟩ := ht i j hij
      have le : g \ three i j k ≤ g := sdiff_le
      have hT : ∀ {p q}, (g \ three i j k).Adj p q ↔ g.Adj p q ∧ ¬(three i j k).Adj p q := SimpleGraph.sdiff_adj _ _ _ _
      have out : ∀ p q, p ≠ q → (p = i ∨ p = j ∨ p = k) → (q = i ∨ q = j ∨ q = k) → ¬(g \ three i j k).Adj p q := fun p q h1 h2 h3 h =>
        (hT.1 h).2 (three_adj.2 ⟨h1, h2, h3⟩)
      -- a point joined to two corners is the third corner
      have two : ∀ p r s q, (p = i ∨ p = j ∨ p = k) → (r = i ∨ r = j ∨ r = k) → p ≠ r → g.Adj p s → g.Adj r s → g.Adj p q → g.Adj r q → q = s :=
        fun p r s q _ _ n h1 h2 h3 h4 => by
          by_contra hne
          exact sq p s r q n (Ne.symm hne) h1 h2.symm h4 h3.symm
      have far : ∀ p q r, (p = i ∨ p = j ∨ p = k) → (q = i ∨ q = j ∨ q = k) → (r = i ∨ r = j ∨ r = k) → g.Adj p q → g.Adj p r → g.Adj q r →
          Far (g \ three i j k) p q := fun p q r h1 h2 h3 a1 a2 a3 =>
        far_of sq le a1 (out p q a1.ne h1 h2) fun a b1 b2 => by
          obtain rfl := two p q r a h1 h2 a1.ne a2 a3 (le b1) (le b2).symm
          exact out p a a2.ne h1 h3 b1
      have e : g \ three i j k ⊔ three i j k = g := sdiff_sup_cancel (three_le hij hik hjk)
      rw [← e]
      refine .add _ i j k (ih _ ?_ _ rfl (noSquare_mono sq le) fun a b hab => ?_)
        (far i j k (by simp) (by simp) (by simp) hij hik hjk) (far i k j (by simp) (by simp) (by simp) hik hij hjk.symm)
        (far j k i (by simp) (by simp) (by simp) hjk hij.symm hik.symm)
      · rw [← hn]; exact edges_lt le hij (out i j hij.ne (by simp) (by simp))
      · obtain ⟨hab, nT⟩ := hT.1 hab
        obtain ⟨c, hac, hbc⟩ := ht a b hab
        have third : ∀ p r, (three i j k).Adj p r → ∃ s, (s = i ∨ s = j ∨ s = k) ∧ g.Adj p s ∧ g.Adj r s := fun p r h => by
          obtain ⟨n, h1 | h1 | h1, h2 | h2 | h2⟩ := three_adj.1 h
          all_goals first
            | exact absurd (h1.trans h2.symm) n
            | exact ⟨k, by simp, by rw [h1]; exact hik, by rw [h2]; exact hjk⟩
            | exact ⟨k, by simp, by rw [h1]; exact hjk, by rw [h2]; exact hik⟩
            | exact ⟨j, by simp, by rw [h1]; exact hij, by rw [h2]; exact hjk.symm⟩
            | exact ⟨j, by simp, by rw [h1]; exact hjk.symm, by rw [h2]; exact hij⟩
            | exact ⟨i, by simp, by rw [h1]; exact hij.symm, by rw [h2]; exact hik.symm⟩
            | exact ⟨i, by simp, by rw [h1]; exact hik.symm, by rw [h2]; exact hij.symm⟩
        have key : ∀ a b, g.Adj a b → g.Adj a c → g.Adj b c → ¬(three i j k).Adj a b → ¬(three i j k).Adj a c := fun a b hab hac hbc nT h => by
          obtain ⟨n, h1, h2⟩ := three_adj.1 h
          obtain ⟨s, h3, h4, h5⟩ := third a c h
          obtain rfl := two a c s b h1 h2 n h4 h5 hab hbc.symm
          exact nT (three_adj.2 ⟨hab.ne, h1, h3⟩)
        exact ⟨c, hT.2 ⟨hac, key a b hab hac hbc nT⟩, hT.2 ⟨hbc, key b a hab.symm hbc hac fun h => nT h.symm⟩⟩
    · have : g = ⊥ := by
        ext a b
        simp only [SimpleGraph.bot_adj, iff_false]
        exact fun h => h0 ⟨a, b, h⟩
      rw [this]; exact .empty

/-- **The list of cores is complete.** -/
theorem built [Finite U] : ∀ (n : ℕ) (g : SimpleGraph U), g.edgeSet.ncard = n → NoSquare g → (∀ u, InTriangle g u) → Built g := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g hn sq ht
    by_cases h0 : ∃ i j, g.Adj i j ∧ ∀ c, g.Adj i c → ¬g.Adj j c
    · obtain ⟨i, j, hij, hc⟩ := h0
      have le : g \ SimpleGraph.edge i j ≤ g := sdiff_le
      have hT : ∀ {p q}, (g \ SimpleGraph.edge i j).Adj p q ↔ g.Adj p q ∧ ¬(SimpleGraph.edge i j).Adj p q := SimpleGraph.sdiff_adj _ _ _ _
      have out : ¬(g \ SimpleGraph.edge i j).Adj i j := fun h => (hT.1 h).2 (by rw [SimpleGraph.edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, hij.ne⟩)
      have keep : ∀ a b c, g.Adj a b → g.Adj a c → g.Adj b c → (g \ SimpleGraph.edge i j).Adj a b := fun a b c h1 h2 h3 => by
        refine hT.2 ⟨h1, fun h => ?_⟩
        rw [SimpleGraph.edge_adj] at h
        rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hc c h2 h3, hc c h3 h2]
      rw [← sdiff_sup_cancel ((SimpleGraph.edge_le_iff _).2 (Or.inr hij))]
      refine .add _ i j (ih _ (by rw [← hn]; exact edges_lt le hij out) _ rfl (noSquare_mono sq le) fun u => ?_)
        (far_of sq le hij out fun a h1 h2 => hc a (le h1) (le h2).symm)
      obtain ⟨b, c, h1, h2, h3⟩ := ht u
      exact ⟨b, c, keep u b c h1 h2 h3, keep u c b h2 h1 h3.symm, keep b c u h3 h1.symm h2.symm⟩
    · push Not at h0
      refine .start _ (triangleUnion _ g rfl sq h0) fun u => ?_
      obtain ⟨b, _, h, _⟩ := ht u
      exact ⟨b, h⟩

/-- The core of a graph without a ring of four is built by the second generator. -/
theorem built_core {N : Type} [Finite N] {R : SimpleGraph N} (sq : NoSquare R) : Built (core R) :=
  built _ _ rfl (fun a b c d h1 h2 => sq a b c d (fun e => h1 (Subtype.ext e)) fun e => h2 (Subtype.ext e)) fun ⟨u, b, c, h1, h2, h3⟩ =>
    ⟨⟨b, u, c, h1.symm, h3, h2⟩, ⟨c, u, b, h2.symm, h3.symm, h1⟩, h1, h2, h3⟩

end EightPairs
