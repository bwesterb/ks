import SixStarts.Small
import SevenStarts.Closure
import DenseStarts.Numbers

/-!
# Counting in a graph without a ring of four (034g §§2, 3)

`pairs G P Q`: the number of ordered pairs of joined vertices, first in `P`, second in `Q`;
`dg G W v`: the number of neighbours of `v` in `W`.
-/

open Classical Finset
open SevenStarts SixStarts NoFourfold
namespace DenseStarts

variable {V : Type} {G : SimpleGraph V}

theorem pairs_symm (P Q : Finset V) : pairs G P Q = pairs G Q P := by
  unfold pairs; rw [sum_comm]; simp only [G.adj_comm]

theorem pairs_union_left {P P' : Finset V} (h : Disjoint P P') (Q : Finset V) :
    pairs G (P ∪ P') Q = pairs G P Q + pairs G P' Q := by unfold pairs; exact sum_union h

theorem pairs_union_right {P P' : Finset V} (h : Disjoint P P') (Q : Finset V) :
    pairs G Q (P ∪ P') = pairs G Q P + pairs G Q P' := by
  rw [pairs_symm, pairs_union_left h, pairs_symm P, pairs_symm P']

/-- The pairs of a union. -/
theorem pairs_union {P P' : Finset V} (h : Disjoint P P') :
    pairs G (P ∪ P') (P ∪ P') = pairs G P P + pairs G P' P' + 2 * pairs G P P' := by
  rw [pairs_union_left h, pairs_union_right h, pairs_union_right h, pairs_symm P' P]; ring

/-- **Each pair has at most one common neighbour.** -/
theorem common_le (hN : NoSquare G) (A T : Finset V) :
    ∑ w ∈ T, dg G A w * (dg G A w - 1) ≤ A.card * (A.card - 1) := by
  have e : ∀ B : Finset V, B.card * (B.card - 1) = B.offDiag.card := fun B => by
    rw [offDiag_card, Nat.mul_sub, mul_one]
  rw [e A]
  unfold dg
  simp only [e]
  rw [← card_biUnion]
  · refine card_le_card fun z hz => ?_
    simp only [mem_biUnion, mem_offDiag, mem_filter] at hz ⊢
    obtain ⟨w, -, h1, h2, h3⟩ := hz
    exact ⟨h1.1, h2.1, h3⟩
  · intro u _ w _ huw
    rw [Function.onFun, disjoint_left]
    intro z h1 h2
    simp only [mem_offDiag, mem_filter] at h1 h2
    rcases hN u z.1 w z.2 h1.1.2 h2.1.2.symm h2.2.1.2 h1.2.1.2.symm with h | h
    · exact huw h
    · exact h1.2.2 h

/-- The vertices of `T` that touch `A`. -/
noncomputable def touch (G : SimpleGraph V) (A T : Finset V) : Finset V := T.filter fun v => dg G A v ≠ 0

theorem mem_touch {A T : Finset V} {v : V} : v ∈ touch G A T ↔ v ∈ T ∧ ∃ u ∈ A, G.Adj v u := by
  unfold touch dg
  rw [mem_filter, Ne, card_eq_zero, filter_eq_empty_iff]; push Not; rfl

theorem pairs_touch (A T : Finset V) : pairs G A T = ∑ v ∈ touch G A T, dg G A v := by
  rw [pairs_symm, pairs_dg]
  symm
  refine sum_subset (filter_subset _ _) fun v hv h => ?_
  by_contra h0; exact h (mem_filter.2 ⟨hv, h0⟩)

/-- **The numbers of one component** `A` and the set `K` of far vertices. -/
theorem comp_numbers (hN : NoSquare G) {A K : Finset V} (hd : Disjoint A K) {f : ℕ}
    (hf : pairs G A A = 2 * f) (h1 : 1 ≤ A.card) (h4 : A.card ≤ 4) :
    Comp A.card f (pairs G A K) (touch G A K).card (∑ v ∈ touch G A K, dg G A v * (dg G A v - 1))
      (∑ u ∈ A, dg G A u * (dg G A u - 1)) (∑ u ∈ A, dg G K u * (dg G K u - 1)) := by
  have poly1 : ∀ a : ℕ, 2 * a ≤ a * (a - 1) + 2 := fun a => by
    rcases a with _ | _ | a
    · omega
    · omega
    · rw [show a + 1 + 1 - 1 = a + 1 by omega]; nlinarith
  have poly2 : ∀ a : ℕ, 4 * a ≤ a * (a - 1) + 6 := fun a => by
    rcases a with _ | _ | _ | a
    · omega
    · omega
    · omega
    · rw [show a + 1 + 1 + 1 - 1 = a + 2 by omega]; nlinarith
  have poly3 : ∀ a : ℕ, 6 * a ≤ a * (a - 1) + 12 := fun a => by
    rcases a with _ | _ | _ | _ | a
    · omega
    · omega
    · omega
    · omega
    · rw [show a + 1 + 1 + 1 + 1 - 1 = a + 3 by omega]; nlinarith
  have hff := le_ff hN (W := A) (by omega)
  have e1 := pairs_touch (G := G) A K
  have e2 := pairs_dg (G := G) A A
  have e3 := pairs_dg (G := G) A K
  have up : ∀ (T : Finset V) (g : V → ℕ) (a b : ℕ), (∀ n : ℕ, a * n ≤ n * (n - 1) + b) →
      a * ∑ v ∈ T, g v ≤ ∑ v ∈ T, g v * (g v - 1) + b * T.card := by
    intro T g a b h
    rw [mul_sum, mul_comm b, ← smul_eq_mul T.card, ← sum_const, ← sum_add_distrib]
    exact sum_le_sum fun v _ => h _
  have com := common_le hN A (A ∪ touch G A K)
  have dj : Disjoint A (touch G A K) := disjoint_of_subset_right (filter_subset _ _) hd
  rw [sum_union dj] at com
  refine ⟨h1, h4, ?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · generalize A.card = c at *; interval_cases c <;> simp [ff] at hff <;> omega
  · generalize A.card = c at *; interval_cases c <;> simp [ff] at hff <;> omega
  · rw [e1]; exact up _ _ _ _ poly1
  · rw [e1]; exact up _ _ _ _ poly3
  · have := up A (dg G A) 2 2 poly1; omega
  · rw [e3]; exact up _ _ _ _ poly1
  · rw [e3]; exact up _ _ _ _ poly2
  · intro hc
    obtain ⟨u, hu⟩ := card_eq_one.1 hc
    rw [e3, hu, sum_singleton, sum_singleton]

end DenseStarts
