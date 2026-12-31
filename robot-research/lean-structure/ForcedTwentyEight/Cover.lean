import Mathlib.Tactic
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Vertex covers of a few pairs

A symmetric set `M` of ordered pairs.
-/

open Classical

namespace ForcedTwentyEight

variable {α : Type*}

/-- `k` unordered pairs have a cover of `k` first members, outside `A` if no pair is inside `A`. -/
theorem cover (A : Finset α) (k : ℕ) : ∀ M : Finset (α × α), (∀ p ∈ M, p.swap ∈ M) → (∀ p ∈ M, p.1 ≠ p.2) → (∀ p ∈ M, ¬(p.1 ∈ A ∧ p.2 ∈ A)) → M.card ≤ 2 * k →
    ∃ C : Finset α, C.card ≤ k ∧ Disjoint C A ∧ C ⊆ M.image Prod.fst ∧ ∀ p ∈ M, p.1 ∈ C ∨ p.2 ∈ C := by
  induction k with
  | zero =>
    intro M _ _ _ h
    have : M = ∅ := Finset.card_eq_zero.1 (by omega)
    exact ⟨∅, by simp, by simp, by simp, by simp [this]⟩
  | succ k ih =>
    intro M hs hne hA h
    rcases M.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
    · exact ⟨∅, by simp, by simp, by simp, by simp⟩
    obtain ⟨p, hp, pA⟩ : ∃ p ∈ M, p.1 ∉ A := by
      by_cases h1 : q.1 ∈ A
      · exact ⟨q.swap, hs q hq, fun h2 => hA q hq ⟨h1, h2⟩⟩
      · exact ⟨q, hq, h1⟩
    let M' := M.filter fun r => r.1 ≠ p.1 ∧ r.2 ≠ p.1
    have sub : M' ⊆ (M.erase p).erase p.swap := fun r hr => by
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hr
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, h1⟩⟩
      · rintro rfl; exact h3 rfl
      · rintro rfl; exact h2 rfl
    have c := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨fun e => hne p hp (congrArg Prod.snd e), hs p hp⟩), Finset.card_erase_of_mem hp] at c
    obtain ⟨C, c1, c2, c3, c4⟩ := ih M' (fun r hr => by
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hr
        exact Finset.mem_filter.2 ⟨hs r h1, h3, h2⟩) (fun r hr => hne r (Finset.mem_filter.1 hr).1) (fun r hr => hA r (Finset.mem_filter.1 hr).1) (by omega)
    refine ⟨insert p.1 C, (Finset.card_insert_le _ _).trans (by omega), Finset.disjoint_insert_left.2 ⟨pA, c2⟩, ?_, fun r hr => ?_⟩
    · exact Finset.insert_subset (Finset.mem_image_of_mem _ hp) (c3.trans (Finset.image_subset_image (Finset.filter_subset _ _)))
    · by_cases h1 : r.1 = p.1
      · exact Or.inl (by rw [h1]; simp)
      by_cases h2 : r.2 = p.1
      · exact Or.inr (by rw [h2]; simp)
      rcases c4 r (Finset.mem_filter.2 ⟨hr, h1, h2⟩) with h | h
      · exact Or.inl (Finset.mem_insert_of_mem h)
      · exact Or.inr (Finset.mem_insert_of_mem h)

/-- One vertex `p.1` of a pair, and `k` more. -/
theorem cover_after (A : Finset α) (k : ℕ) (M : Finset (α × α)) (hs : ∀ p ∈ M, p.swap ∈ M) (hne : ∀ p ∈ M, p.1 ≠ p.2) (hA : ∀ p ∈ M, ¬(p.1 ∈ A ∧ p.2 ∈ A))
    (h : M.card ≤ 2 * k + 2) {p : α × α} (hp : p ∈ M) :
    ∃ C : Finset α, C.card ≤ k ∧ Disjoint C A ∧ ∀ r ∈ M, r.1 ≠ p.1 → r.2 ≠ p.1 → r.1 ∈ C ∨ r.2 ∈ C := by
  let M' := M.filter fun r => r.1 ≠ p.1 ∧ r.2 ≠ p.1
  have sub : M' ⊆ (M.erase p).erase p.swap := fun r hr => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hr
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, h1⟩⟩
    · rintro rfl; exact h3 rfl
    · rintro rfl; exact h2 rfl
  have c := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨fun e => hne p hp (congrArg Prod.snd e), hs p hp⟩), Finset.card_erase_of_mem hp] at c
  obtain ⟨C, c1, c2, -, c4⟩ := cover A k M' (fun r hr => by
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hr
      exact Finset.mem_filter.2 ⟨hs r h1, h3, h2⟩) (fun r hr => hne r (Finset.mem_filter.1 hr).1) (fun r hr => hA r (Finset.mem_filter.1 hr).1) (by omega)
  exact ⟨C, c1, c2, fun r hr h1 h2 => c4 r (Finset.mem_filter.2 ⟨hr, h1, h2⟩)⟩

/-- The number of ordered pairs is even. -/
theorem even_card (M : Finset (α × α)) (hs : ∀ p ∈ M, p.swap ∈ M) (hne : ∀ p ∈ M, p.1 ≠ p.2) : Even M.card := by
  have h : ∑ _p ∈ M, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun p _ => p.swap) (fun _ _ => by decide) (fun p hp _ e => hne p hp (congrArg Prod.snd e)) hs fun p _ => p.swap_swap
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact (ZMod.natCast_eq_zero_iff_even).1 h

end ForcedTwentyEight
