import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Changes between two kinds of neighbours around a vertex (104d, section 3, inequality (5))

`D` is the set of pairs (sector, one of its two radial edges) at a vertex on `m` lines; `σ` goes to the other sector at the same edge, `τ` to the
other edge of the same sector.  `O d`: the edge of `d` ends at an ordinary vertex.  The cyclic order is used only through connectedness.
-/

open Finset
namespace SeventyFive

variable {δ : Type*} [DecidableEq δ]

/-- `f` is an involution of `D` without fixed points. -/
def Inv (D : Finset δ) (f : δ → δ) : Prop := ∀ d ∈ D, f d ∈ D ∧ f (f d) = d ∧ f d ≠ d

theorem Inv.even {D S : Finset δ} {f : δ → δ} (h : Inv D f) (hS : S ⊆ D) (hf : ∀ d ∈ S, f d ∈ S) : Even S.card := by
  have : ∑ d ∈ S, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun d _ => f d) (fun _ _ => by decide) (fun d hd _ => (h d (hS hd)).2.2) (fun d hd => hf d hd)
      fun d hd => (h d (hS hd)).2.1
  rw [sum_const, nsmul_eq_mul, mul_one] at this
  exact (ZMod.natCast_eq_zero_iff_even).1 this

theorem Inv.card_le {D S T : Finset δ} {f : δ → δ} (h : Inv D f) (hS : S ⊆ D) (hf : ∀ d ∈ S, f d ∈ T) : S.card ≤ T.card := by
  refine card_le_card_of_injOn f hf fun a ha b hb e => ?_
  rw [← (h a (hS ha)).2.1, e, (h b (hS hb)).2.1]

theorem Inv.card_eq {D S T : Finset δ} {f : δ → δ} (h : Inv D f) (hS : S ⊆ D) (hT : T ⊆ D) (hf : ∀ d ∈ S, f d ∈ T) (hg : ∀ d ∈ T, f d ∈ S) :
    S.card = T.card := le_antisymm (h.card_le hS hf) (h.card_le hT hg)

/-- The right side `2i - 4 + [i = 4] + 2 [i = 3]` of (5). -/
def cc (m : ℕ) : ℕ := 2 * m - 4 + (if m = 4 then 1 else 0) + 2 * (if m = 3 then 1 else 0)

/-- **Inequality (5)**, in pairs (sector, edge): `k = 2r` changes, `si = 2u`, `in = 2I`. -/
theorem changes {D : Finset δ} {σ τ : δ → δ} (hσ : Inv D σ) (hτ : Inv D τ) {O : δ → Prop} [DecidablePred O]
    (ho : ∀ d ∈ D, (O (σ d) ↔ O d)) (conn : ∀ S ⊆ D, S.Nonempty → (∀ d ∈ S, σ d ∈ S ∧ τ d ∈ S) → S = D) {m : ℕ} (hm : 3 ≤ m)
    (hD : D.card = 4 * m) :
    10 * (D.filter fun d => O d ∧ ¬O (τ d)).card + 3 * (D.filter fun d => O d ∧ O (τ d) ∧ O (τ (σ d)) ∧ O (τ (σ (τ d)))).card ≤
      10 * cc m + 5 * (D.filter fun d => O d ∧ ¬O (τ d) ∧ ¬O (τ (σ d))).card := by
  have s1 := fun d hd => (hσ d hd).1
  have s2 := fun d hd => (hσ d hd).2.1
  have t1 := fun d hd => (hτ d hd).1
  have t2 := fun d hd => (hτ d hd).2.1
  have fs : ∀ P : δ → Prop, [DecidablePred P] → D.filter P ⊆ D := fun P _ => filter_subset _ _
  set K := D.filter fun d => O d ∧ ¬O (τ d) with hK
  set N := D.filter fun d => O d ∧ O (τ d) ∧ O (τ (σ d)) ∧ O (τ (σ (τ d))) with hN
  set S := D.filter fun d => O d ∧ ¬O (τ d) ∧ ¬O (τ (σ d)) with hS
  let H := D.filter fun d => ¬O d
  let A := D.filter fun d => O d
  let X := D.filter fun d => O d ∧ ¬O (τ d) ∧ O (τ (σ d))
  let X' := D.filter fun d => O d ∧ O (τ d) ∧ ¬O (τ (σ d))
  let Z := D.filter fun d => O d ∧ O (τ d) ∧ O (τ (σ d))
  let W := D.filter fun d => O d ∧ O (τ d)
  have cD : A.card + H.card = 4 * m := by rw [← hD]; exact card_filter_add_card_filter_not _
  have cK : S.card + X.card = K.card := by
    have := card_filter_add_card_filter_not (s := K) fun d => ¬O (τ (σ d))
    rw [hK, filter_filter, filter_filter] at this
    rw [← this]; congr 2 <;> ext d <;> simp [S, X, and_assoc]
  have cW : X'.card + Z.card = W.card := by
    have := card_filter_add_card_filter_not (s := W) fun d => ¬O (τ (σ d))
    rw [filter_filter, filter_filter] at this
    rw [← this]; congr 2 <;> ext d <;> simp [X', Z, and_assoc]
  have cA : W.card + K.card = A.card := by
    have := card_filter_add_card_filter_not (s := A) fun d => O (τ d)
    rw [filter_filter, filter_filter] at this
    exact this
  have cX : X.card = X'.card := by
    refine hσ.card_eq (fs _) (fs _) (fun d hd => ?_) fun d hd => ?_ <;> rw [mem_filter] at hd ⊢ <;> obtain ⟨h1, h2, h3, h4⟩ := hd
    · exact ⟨s1 d h1, (ho d h1).2 h2, h4, by rw [s2 d h1]; exact h3⟩
    · exact ⟨s1 d h1, (ho d h1).2 h2, h4, by rw [s2 d h1]; exact h3⟩
  have cH : K.card ≤ H.card := hτ.card_le (fs _) fun d hd => by
    rw [mem_filter] at hd ⊢; exact ⟨t1 d hd.1, hd.2.2⟩
  have cN : N.card ≤ Z.card := card_le_card fun d hd => by
    rw [mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1⟩
  have eA : Even A.card := hσ.even (fs _) fun d hd => by rw [mem_filter] at hd ⊢; exact ⟨s1 d hd.1, (ho d hd.1).2 hd.2⟩
  have eW : Even W.card := hτ.even (fs _) fun d hd => by
    rw [mem_filter] at hd ⊢; exact ⟨t1 d hd.1, hd.2.2, by rw [t2 d hd.1]; exact hd.2.1⟩
  have eS : Even S.card := hσ.even (fs _) fun d hd => by
    rw [mem_filter] at hd ⊢; obtain ⟨h1, h2, h3, h4⟩ := hd
    exact ⟨s1 d h1, (ho d h1).2 h2, h4, by rw [s2 d h1]; exact h3⟩
  have eN : Even N.card := hτ.even (fs _) fun d hd => by
    rw [mem_filter] at hd ⊢; obtain ⟨h1, h2, h3, h4, h5⟩ := hd
    exact ⟨t1 d h1, h3, by rw [t2 d h1]; exact h2, h5, by rw [t2 d h1]; exact h4⟩
  have eZ : Even Z.card := hσ.even (fs _) fun d hd => by
    rw [mem_filter] at hd ⊢; obtain ⟨h1, h2, h3, h4⟩ := hd
    exact ⟨s1 d h1, (ho d h1).2 h2, h4, by rw [s2 d h1]; exact h3⟩
  -- an interior sector and a change: not all `Z` is interior
  have lt : 0 < N.card → 0 < K.card → N.card < Z.card := by
    intro h1 h2
    by_contra h
    have sub : N ⊆ Z := fun d hd => by rw [mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1⟩
    have e : N = Z := eq_of_subset_of_card_le sub (by omega)
    have all := conn N (fs _) (card_pos.1 h1) fun d hd => by
      constructor
      · rw [e, mem_filter] at hd ⊢; obtain ⟨h1, h2, h3, h4⟩ := hd
        exact ⟨s1 d h1, (ho d h1).2 h2, h4, by rw [s2 d h1]; exact h3⟩
      · rw [mem_filter] at hd ⊢; obtain ⟨h1, h2, h3, h4, h5⟩ := hd
        exact ⟨t1 d h1, h3, by rw [t2 d h1]; exact h2, h5, by rw [t2 d h1]; exact h4⟩
    obtain ⟨d, hd⟩ := card_pos.1 h2
    rw [hK, mem_filter] at hd
    have hd' := hd.1
    rw [← all, mem_filter] at hd'
    exact hd.2.2 hd'.2.2.1
  obtain ⟨a, ea⟩ := eA
  obtain ⟨b, eb⟩ := eW
  obtain ⟨c, ec⟩ := eS
  obtain ⟨n, en⟩ := eN
  obtain ⟨z, ez⟩ := eZ
  have c0 : K.card = 0 → S.card = 0 := by omega
  generalize K.card = k at *
  generalize N.card = ν at *
  generalize S.card = s at *
  generalize Z.card = ζ at *
  generalize W.card = ω at *
  generalize X.card = x at *
  generalize X'.card = x' at *
  generalize A.card = α at *
  generalize H.card = η at *
  unfold cc
  by_cases m3 : m = 3
  · subst m3; rw [ite_eq_right (by decide), ite_eq_left rfl]; rcases Nat.eq_zero_or_pos ν with h | h <;> rcases Nat.eq_zero_or_pos k with h' | h' <;> omega
  by_cases m4 : m = 4
  · subst m4; rw [ite_eq_left rfl, ite_eq_right (by decide)]; rcases Nat.eq_zero_or_pos ν with h | h <;> rcases Nat.eq_zero_or_pos k with h' | h' <;> omega
  rw [ite_eq_right m4, ite_eq_right m3]
  rcases Nat.eq_zero_or_pos ν with h | h <;> rcases Nat.eq_zero_or_pos k with h' | h' <;> omega

end SeventyFive
