import SevenFrames.Arrange
import SevenFrames.CasesA
import SevenFrames.CasesB
import SevenFrames.CasesC
import SevenFrames.CasesD
import SevenFrames.CasesE
import SevenFrames.CasesF
import SevenFrames.CasesG
import SevenFrames.CasesH
import SevenFrames.CasesI

/-!
# The seven-base theorem (math-model 057e, sections 1 to 3), without any hypothesis

* `sevenApart`: seven pairwise disjoint bases, pairwise in contact, without a mixed triple, do not exist.
* `sevenOnePair`: with exactly one pair of bases sharing a ray, only the displayed pattern of contacts is possible.
* `sevenBases`: both together, in the words of the text.
-/

open scoped InnerProductSpace
open TriangleRules

namespace SevenFrames

/-- The finite part: no case of the normal form occurs. -/
theorem noCases : NoCases where
  A := by
    intro c hc
    simp only [rowsA, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [noA0, noA1, noA2, noA3, noA4, noA5]
  B := ⟨noB00, noB01, noB02, noB10, noB11, noB12, noB20, noB21, noB22, noB30, noB31, noB32⟩
  C := by
    intro c hc
    simp only [casesC, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [noC0, noC1, noC2, noC3, noC4, noC5, noC6, noC7, noC8, noC9, noC10, noC11, noC12, noC13, noC14, noC15, noC16,
      noC17, noC18, noC19, noC20, noC21, noC22, noC23, noC24, noC25, noC26]

/-- **Seven disjoint bases, pairwise in contact, have a mixed triple.** -/
theorem sevenApart : SevenApartTheorem := seven_apart noCases

/-- **One sharing pair: only the displayed pattern.** -/
theorem sevenOnePair : SevenOnePairTheorem := seven_one_pair noCases

/-- **The seven-base theorem** (math-model 057e).  Seven distinct bases, at most one pair of them shares a ray, every disjoint pair is
in contact, and no three pairwise disjoint bases supply one ray each forming another orthogonal triple.  Then some pair
shares a ray, and up to labelling the contacts are as displayed. -/
theorem sevenBases (B : Fin 7 → Fin 3 → E) (hB : ∀ i, IsBase (B i)) (hne : ∀ i j, i ≠ j → ¬SameBase (B i) (B j))
    (hone : ∀ i j k l, i < j → k < l → ¬Apart (B i) (B j) → ¬Apart (B k) (B l) → i = k ∧ j = l)
    (hcon : ∀ i j, Apart (B i) (B j) → InContact (B i) (B j)) (hm : NoMixedTriple B) :
    (∃ i j, i ≠ j ∧ ¬Apart (B i) (B j)) ∧ Displayed B := by
  have h : ∃ i j, i < j ∧ ¬Apart (B i) (B j) := by
    by_contra h
    push Not at h
    have hap : ∀ i j, i ≠ j → Apart (B i) (B j) := fun i j hij => by
      rcases lt_or_gt_of_ne hij with h1 | h1
      · exact h i j h1
      · exact (h j i h1).symm (hB i)
    exact sevenApart B hB hap (fun i j hij => hcon i j (hap i j hij)) hm
  obtain ⟨i, j, hij, hs⟩ := h
  refine ⟨⟨i, j, hij.ne, hs⟩, sevenOnePair B i j hB hij.ne hs (hne i j hij.ne) (fun k l hkl h1 h2 => ?_) hm⟩
  have : Apart (B k) (B l) := by
    by_contra h
    rcases lt_or_gt_of_ne hkl with h3 | h3
    · have := hone i j k l hij h3 hs h
      exact h1 ⟨this.1.symm, this.2.symm⟩
    · have := hone i j l k hij h3 hs (fun h' => h (h'.symm (hB k)))
      exact h2 ⟨this.2.symm, this.1.symm⟩
  exact ⟨this, hcon k l this⟩

end SevenFrames
