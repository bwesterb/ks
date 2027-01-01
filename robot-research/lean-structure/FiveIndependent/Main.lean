import PendantPairs.Main

/-! # At most five independent rays in two bases, at 29 rays and thirteen bases (math-model 097h)

From other libraries: `LooseFull.Flat x`: 29 rays without a colouring, exactly thirteen bases, every ray in one or two of them; `mul G v`: the number of bases through `v`;
`SlidingBasis.Input x N h S F`: what the input lists of `near.py` describe for `N` rays and `h` interiors: six independent rays `S` that meet all bases except `F`, and so on. -/

open scoped Classical
open Finset TriangleRules
open TwoThreefold (bases mul)
open LooseFull (Flat)
open SlidingBasis

namespace FiveIndependent

/-- **The theorem of 097h**: among any six rays that are in two bases, two are at a right angle. -/
def SixHavePair : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → ∀ S : Finset V, S.card = 6 → (∀ v ∈ S, mul (orthGraph x) v = 2) → ∃ v ∈ S, ∃ w ∈ S, (orthGraph x).Adj v w

/-- **"In particular"**: `k` independent rays meet at most `k + 5` bases. -/
def MeetAtMost : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → ∀ S : Finset V, (∀ v ∈ S, ∀ w ∈ S, ¬(orthGraph x).Adj v w) →
  ((bases (orthGraph x)).filter fun t => ∃ v ∈ S, v ∈ t).card ≤ S.card + 5

/-- **The run of 097h**: three interiors, 29 rays, without a full base; nothing is left.  (That the records cover all such families is part of the hypothesis.) -/
def Run097h : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (S F : Finset V), Input x 29 3 S F → HasFull (orthGraph x)

theorem family {V : Type} [Fintype V] {x : V → E} (h : Flat x) : Family x := ⟨h.ks, by rw [h.order]; norm_num, h.thirteen, h.once_or_twice⟩

/-- **The theorem.** -/
theorem sixHavePair (H : LooseFull.ThirteenBases) (L : AtLeast26) (D : TwoInteriors) (R : Runs) (T : TwoPendants) (Q : Run097h) : SixHavePair := by
  intro V _ x h S six two
  by_contra no
  push Not at no
  have hf := family h
  obtain ⟨F, c⟩ := exists_choice hf.thirteen two six no
  have i := input H hf c
  rw [three_interiors H L D R hf c, h.order] at i
  have a := atMostFive H L D R T V x hf h.order (Q V x S F i) S no
  rw [filter_true_of_mem two, six] at a
  omega

theorem meetAtMost (A : SixHavePair) : MeetAtMost := by
  intro V _ x h S hS
  have five : (S.filter fun v => mul (orthGraph x) v = 2).card ≤ 5 := by
    by_contra k
    obtain ⟨I, sub, six⟩ := exists_subset_card_eq (show 6 ≤ (S.filter fun v => mul (orthGraph x) v = 2).card by omega)
    obtain ⟨v, hv, w, hw, a⟩ := A V x h I six fun v hv => (mem_filter.1 (sub hv)).2
    exact hS v (mem_filter.1 (sub hv)).1 w (mem_filter.1 (sub hw)).1 a
  calc ((bases (orthGraph x)).filter fun t => ∃ v ∈ S, v ∈ t).card ≤ (S.biUnion fun v => (bases (orthGraph x)).filter fun t => v ∈ t).card :=
        card_le_card fun t ht => by
          obtain ⟨b, v, hv, vt⟩ := mem_filter.1 ht
          exact mem_biUnion.2 ⟨v, hv, mem_filter.2 ⟨b, vt⟩⟩
    _ ≤ ∑ v ∈ S, mul (orthGraph x) v := card_biUnion_le
    _ = ∑ v ∈ S, (1 + if mul (orthGraph x) v = 2 then 1 else 0) := sum_congr rfl fun v _ => by rcases h.once_or_twice v with k | k <;> simp [k]
    _ = S.card + (S.filter fun v => mul (orthGraph x) v = 2).card := by rw [sum_add_distrib, ← card_eq_sum_ones, ← card_filter]
    _ ≤ S.card + 5 := by omega

/-- **The example of section 2** (a cycle of length eight and two paths of two bases): two rays `p`, `q` not at a right angle, and two disjoint sets of four independent rays; each set
has a ray at a right angle to `p` or `q`. -/
theorem two_contacts (A : SixHavePair) {V : Type} [Fintype V] {x : V → E} (h : Flat x) {p q : V} (pq : p ≠ q) (n : ¬(orthGraph x).Adj p q) {I J : Finset V} (d : Disjoint I J)
    (hI : I.card = 4) (hJ : J.card = 4) (pI : p ∉ I ∪ J) (qI : q ∉ I ∪ J) (two : ∀ v, v = p ∨ v = q ∨ v ∈ I ∪ J → mul (orthGraph x) v = 2)
    (iI : ∀ v ∈ I, ∀ w ∈ I, ¬(orthGraph x).Adj v w) (iJ : ∀ v ∈ J, ∀ w ∈ J, ¬(orthGraph x).Adj v w) :
    ∃ a ∈ I, ∃ b ∈ J, a ≠ b ∧ ((orthGraph x).Adj a p ∨ (orthGraph x).Adj a q) ∧ ((orthGraph x).Adj b p ∨ (orthGraph x).Adj b q) := by
  have key : ∀ K : Finset V, K ⊆ I ∪ J → K.card = 4 → (∀ v ∈ K, ∀ w ∈ K, ¬(orthGraph x).Adj v w) → ∃ a ∈ K, (orthGraph x).Adj a p ∨ (orthGraph x).Adj a q := by
    intro K sub c i
    obtain ⟨v, hv, w, hw, a⟩ := A V x h (insert p (insert q K)) (by
      rw [card_insert_of_notMem, card_insert_of_notMem fun k => qI (sub k), c]
      intro k; rcases mem_insert.1 k with k | k
      exacts [pq k, pI (sub k)]) fun v hv => two v (by
        rcases mem_insert.1 hv with k | k
        · exact Or.inl k
        · rcases mem_insert.1 k with k | k
          exacts [Or.inr (Or.inl k), Or.inr (Or.inr (sub k))])
    simp only [mem_insert] at hv hw
    rcases hv with e | e | hv' <;> rcases hw with e' | e' | hw'
    · exact absurd (e.trans e'.symm) a.ne
    · exact absurd (e ▸ e' ▸ a) n
    · exact ⟨w, hw', Or.inl (e ▸ a.symm)⟩
    · exact absurd (e ▸ e' ▸ a.symm) n
    · exact absurd (e.trans e'.symm) a.ne
    · exact ⟨w, hw', Or.inr (e ▸ a.symm)⟩
    · exact ⟨v, hv', Or.inl (e' ▸ a)⟩
    · exact ⟨v, hv', Or.inr (e' ▸ a)⟩
    · exact absurd a (i v hv' w hw')
  obtain ⟨a, aI, ha⟩ := key I subset_union_left hI iI
  obtain ⟨b, bJ, hb⟩ := key J subset_union_right hJ iJ
  exact ⟨a, aI, b, bJ, fun e => disjoint_left.1 d aI (e ▸ bJ), ha, hb⟩

end FiveIndependent
