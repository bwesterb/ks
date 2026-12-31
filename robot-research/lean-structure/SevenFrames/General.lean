import SevenFrames.Main

/-!
# Consequences for any number of bases

`Linked B i j`: the bases `i`, `j` are disjoint and in contact.  Without a mixed triple the pairs that are *not* linked (a common ray,
or no contact) meet every set of seven bases.
-/

open scoped InnerProductSpace
open TriangleRules

namespace SevenFrames

/-- Disjoint and in contact. -/
def Linked {ι : Type*} (B : ι → Fin 3 → E) (i j : ι) : Prop := Apart (B i) (B j) ∧ InContact (B i) (B j)

lemma InContact.symm {A B : Fin 3 → E} (h : InContact A B) : InContact B A := by
  obtain ⟨a, b, h⟩ := h; exact ⟨b, a, by rwa [real_inner_comm]⟩

/-- **At most six bases are pairwise disjoint and in contact**, in any family without a mixed triple. -/
theorem linked_le_six {ι : Type*} (B : ι → Fin 3 → E) (hB : ∀ i, IsBase (B i)) (hm : NoMixedTriple B) (S : Finset ι)
    (hS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Linked B i j) : S.card ≤ 6 := by
  by_contra h
  obtain ⟨U, hU, hc⟩ := Finset.exists_subset_card_eq (show 7 ≤ S.card by omega)
  let e : Fin 7 ≃ U := (U.equivFinOfCardEq hc).symm
  have he : ∀ i j, i ≠ j → Linked B (e i) (e j) := fun i j hij =>
    hS _ (hU (e i).2) _ (hU (e j).2) fun h => hij (e.injective (Subtype.ext h))
  exact sevenApart (fun i => B (e i)) (fun i => hB _) (fun i j h => (he i j h).1) (fun i j h => (he i j h).2)
    (fun i j k => hm _ _ _)

/-- **The cover statement of section 4**: if `C` meets every pair that is not linked, all but at most six bases are in `C`.  For ten
bases: no vertex cover of size three or smaller. -/
theorem cover_large {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ι → Fin 3 → E) (hB : ∀ i, IsBase (B i)) (hm : NoMixedTriple B)
    (C : Finset ι) (hC : ∀ i j, i ≠ j → ¬Linked B i j → i ∈ C ∨ j ∈ C) : Fintype.card ι ≤ C.card + 6 := by
  have h := linked_le_six B hB hm Cᶜ fun i hi j hj hij => by
    by_contra h
    rcases hC i j hij h with h1 | h1
    · exact (Finset.mem_compl.1 hi) h1
    · exact (Finset.mem_compl.1 hj) h1
  rw [Finset.card_compl] at h; omega

/-- **Counting**: `N` bases without a mixed triple have at least `N - 6` pairs that share a ray or have no contact.  (`F` is any set of
pairs that contains all of them in one of the two orders.) -/
theorem pairs_large {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ι → Fin 3 → E) (hB : ∀ i, IsBase (B i)) (hm : NoMixedTriple B)
    (F : Finset (ι × ι)) (hF : ∀ i j, i ≠ j → ¬Linked B i j → (i, j) ∈ F ∨ (j, i) ∈ F) : Fintype.card ι ≤ F.card + 6 := by
  refine (cover_large B hB hm (F.image Prod.fst) fun i j hij h => ?_).trans (Nat.add_le_add_right Finset.card_image_le 6)
  rcases hF i j hij h with h1 | h1
  · exact Or.inl (Finset.mem_image.2 ⟨_, h1, rfl⟩)
  · exact Or.inr (Finset.mem_image.2 ⟨_, h1, rfl⟩)

/-- **What section 5 uses of the displayed pattern.**  In seven bases as in `sevenOnePair` with the shared ray `v`: exactly three of the
five other bases are in contact with `B i₀` through the shared ray, and one other ray of `B i₀` handles the other two. -/
theorem shown_shared : (Finset.univ.filter fun j : Fin 7 => j ≠ 5 ∧ j ≠ 6 ∧ shown 5 j = 0).card = 3 ∧
    (Finset.univ.filter fun j : Fin 7 => j ≠ 5 ∧ j ≠ 6 ∧ shown 6 j = 0).card = 3 ∧
    (∀ j : Fin 7, j ≠ 5 → j ≠ 6 → shown 5 j ≠ 0 → shown 5 j = 1) ∧ (∀ j : Fin 7, j ≠ 5 → j ≠ 6 → shown 6 j ≠ 0 → shown 6 j = 1) ∧
    ∀ j : Fin 7, j ≠ 5 → j ≠ 6 → (shown 5 j = 0 ↔ shown 6 j = 0) := by decide

/-! ### The numbers of section 4

`U` is the number of disjoint pairs without contact.  The bounds before subtraction are those of 057d; they are not proved here. -/

theorem numbers_section4 (U : ℕ) :
    ¬(10000000 ≤ 9961812) ∧ (10000000 + 52480 * U ≤ 10169122 → U ≤ 3) ∧ (10000000 + 52480 * U ≤ 10098042 → U ≤ 1) ∧
      (10000000 + 52480 * U ≤ 10144935 → U ≤ 2) ∧ (10000000 + 52480 * U ≤ 10191828 → U ≤ 3) ∧
      78750 + 24 * 188500 + 2 * 431200 + 2 * 229600 + 2 * 50400 * (45 - 2 - 1) = 10157950 ∧ 2 * 50400 - 16000 = 84800 ∧
      (10000000 + 84800 * U ≤ 10157950 → U ≤ 1) ∧ 10191828 - 3 * 52480 - 2 * 21419 = 9991550 ∧ 9991550 < 10000000 := by
  refine ⟨by norm_num, by omega, by omega, by omega, by omega, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩

end SevenFrames
