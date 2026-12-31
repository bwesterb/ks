import SevenAndThree.Masks

/-!
# Section 3 of 056bp24: the kernel checks the triples
-/

open Finset

namespace SevenAndThree

/-! ### The checks -/

theorem high_ok : high.Pairwise (fun a b => b.2.2 ≤ a.2.2) := by
  rw [← List.isChain_iff_pairwise]; decide +kernel

theorem high_price : ∀ q ∈ high, q.1 < 2 ^ 24 ∧ q.2.1 < 2 ^ 24 ∧ 2 * ones 24 q.1 + ones 24 q.2.1 = q.2.2 := by decide +kernel

theorem pivots_price : ∀ q ∈ pivots, q.1 < 2 ^ 24 ∧ q.2.2.1 < 2 ^ 24 ∧ q.2.2.1 &&& q.2.1 = q.2.2.1 ∧ 2 * ones 24 q.1 + ones 24 q.2.1 + ones 24 q.2.2.1 = q.2.2.2 := by decide +kernel

/-- The check of the triples for a list of marked cases. -/
def Triples (L : List (ℕ × ℕ × ℕ × ℕ)) : Prop := (L.all fun q => force (Nat.lor q.1 q.2.2.1) fun dm => outer q.2.2.2 dm q.2.1 high) = true

instance (L : List (ℕ × ℕ × ℕ × ℕ)) : Decidable (Triples L) := by unfold Triples; infer_instance

theorem triples0 : Triples pivots0 := by decide +kernel
theorem triples1 : Triples pivots1 := by decide +kernel
theorem triples2 : Triples pivots2 := by decide +kernel
theorem triples3 : Triples pivots3 := by decide +kernel
theorem triples4 : Triples pivots4 := by decide +kernel
theorem triples5 : Triples pivots5 := by decide +kernel
theorem triples6 : Triples pivots6 := by decide +kernel
theorem triples7 : Triples pivots7 := by decide +kernel
theorem triples8 : Triples pivots8 := by decide +kernel
theorem triples9 : Triples pivots9 := by decide +kernel
theorem triples10 : Triples pivots10 := by decide +kernel
theorem triples11 : Triples pivots11 := by decide +kernel
theorem triples12 : Triples pivots12 := by decide +kernel
theorem triples13 : Triples pivots13 := by decide +kernel
theorem triples14 : Triples pivots14 := by decide +kernel
theorem triples15 : Triples pivots15 := by decide +kernel
theorem triples16 : Triples pivots16 := by decide +kernel

theorem Triples.append {L L' : List (ℕ × ℕ × ℕ × ℕ)} (h : Triples L) (h' : Triples L') : Triples (L ++ L') := by
  unfold Triples at *; rw [List.all_append, h, h']; rfl

/-- **The triples of section 3**, 326,886 after removing dominated cases. -/
theorem triples_ok : Triples pivots :=
  triples0.append (triples1.append (triples2.append (triples3.append (triples4.append (triples5.append (triples6.append (triples7.append (triples8.append (triples9.append (triples10.append (triples11.append (triples12.append (triples13.append (triples14.append (triples15.append triples16)))))))))))))))

end SevenAndThree
