import SelectionCode.Colour
import SelectionCode.Sites
import SelectionCode.Lines
import SelectionCode.FourBits
import SelectionCode.Equal

/-!
# Main theorems (math-model 082b, 082c, 082d, 054e)

Collected from the other files.  Hypotheses that stand for results of other texts: `FullRank` (057zzaq), `Inputs` (056ay, 056x), `CutInputs` (also 054d and the searches behind 051c, 051e, 053).
-/

open scoped InnerProductSpace

namespace SelectionCode

open Classical Module TriangleRules
open TwoThreefold (bases mul)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)}

/-- **082b, section 1.**  A word of the code without a hole is a colouring (its zeros are the selected rays); uncolourable means that every word has a hole; the dimension is `n` minus the rank of
the incidence matrix; labels in `U` sum to zero iff `U` is a symmetric difference of bases. -/
theorem code_and_colourings (hT : Tri G T) :
    (∀ b : V → F2, (b ∈ code T ∧ ∀ F ∈ sites G T, ¬Hole b F) ↔ IsCol G T {v | b v = 0}) ∧ (GraphUncolourable G T ↔ ∀ b ∈ code T, ∃ F ∈ sites G T, Hole b F) ∧
      finrank F2 (code T) + finrank F2 (LinearMap.range (comb T)) = Fintype.card V ∧ ∀ U : Finset V, ∑ v ∈ U, lam T v = 0 ↔ ∃ S ⊆ T, ∀ v, v ∈ U ↔ Odds S v :=
  ⟨word_iff hT, uncolourable_iff hT, dim_code, relation_iff⟩

/-- **Dimension `n - T`** for an uncolourable list of bases on at most 31 rays (057zzaq). -/
theorem dimension (N : FullRank) (x : V → E) (T : Finset (Finset V)) (hx : BowTies.IsRays x) (hT : Tri (orthGraph x) T) (hU : GraphUncolourable (orthGraph x) T) (hn : Fintype.card V ≤ 31) :
    finrank F2 (code T) + T.card = Fintype.card V := dim_code_independent (N x T hx hT hU hn)

/-- **082b, section 2.**  The matrix across a cut of the sites has rank `2 ^ h` over every field, `h` the rank of the labels of the common rays, `= dim V_A + dim V_D - d`. -/
theorem cut_rank (K : Type) [Field K] {A D : Finset (Finset V)} (h : A ∪ D = sites G T) (hV : ∀ v, v ∈ rays A ∨ v ∈ rays D) :
    (cutMatrix T K A D).rank = 2 ^ rk T (rays A ∩ rays D) ∧ rk T (rays A ∩ rays D) + finrank F2 (code T) = rk T (rays A) + rk T (rays D) ∧
      labels T (rays A) ⊓ labels T (rays D) = labels T (rays A ∩ rays D) := by
  have hT : ∀ t ∈ T, t ∈ A ∨ t ∈ D := fun t ht => Finset.mem_union.1 (h ▸ mem_sites.2 (Or.inl ht))
  exact ⟨rank_cut K hT, rk_cut hT hV, labels_inter hT⟩

/-- **082c, section 3.**  An uncolourable set of 29 or 30 rays with exactly twelve bases, each ray in one: the bases are independent, `c ≤ 1`, and every irredundant list `I` of sites has at least
`n - 11 - c` members; if it consists of extra pairs and of the `h` bases with two or three shared rays, at least `n - 11 - c - h` extra pairs. -/
theorem twelve_tests (N : Inputs) {x : V → E} (h : TwelveCovered x) (hn : Fintype.card V = 29 ∨ Fintype.card V = 30) :
    finrank F2 (code (bases (orthGraph x))) + 12 = Fintype.card V ∧ finrank F2 (cycles (bases (orthGraph x))) ≤ 1 ∧
      Sufficient (bases (orthGraph x)) (extraPairs (orthGraph x) (bases (orthGraph x)) ∪ linked (bases (orthGraph x))) ∧
      ∀ I, Irredundant (bases (orthGraph x)) I →
        (I ⊆ sites (orthGraph x) (bases (orthGraph x)) → Fintype.card V ≤ I.card + 11 + finrank F2 (cycles (bases (orthGraph x)))) ∧
        (I ⊆ extraPairs (orthGraph x) (bases (orthGraph x)) ∪ linked (bases (orthGraph x)) →
          Fintype.card V ≤ (I ∩ extraPairs (orthGraph x) (bases (orthGraph x))).card + (linked (bases (orthGraph x))).card + 11 + finrank F2 (cycles (bases (orthGraph x)))) := by
  have F := h.facts N hn
  exact ⟨F.dim, cycles_le_one F.tri F.flat F.girth F.seven, F.suffices, fun I hR => ⟨fun hI => (F.sites_ge hI hR).2, fun hI => F.extra_ge hI hR⟩⟩

/-- **Lines 33 and 41 of `flat12.txt`**: at least fifteen and fourteen extra pairs. -/
theorem twelve_lines (N : Inputs) {x : Fin 29 → E} (h : TwelveCovered x) {I : Finset (Finset (Fin 29))} (hI : I ⊆ extraPairs (orthGraph x) (bases (orthGraph x)) ∪ linked (bases (orthGraph x)))
    (hR : Irredundant (bases (orthGraph x)) I) :
    (bases (orthGraph x) = line33 → 15 ≤ (I ∩ extraPairs (orthGraph x) (bases (orthGraph x))).card) ∧ (bases (orthGraph x) = line41 → 14 ≤ (I ∩ extraPairs (orthGraph x) (bases (orthGraph x))).card) := by
  have := lines (h.facts N (Or.inl (by simp))) (by convert hI) hR
  convert this

end SelectionCode
