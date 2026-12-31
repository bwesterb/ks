import FourOrdinary.Count

/-!
# Four active ordinary rays at a threefold ray: main theorems (math-model 056be)

* `exists_form`: sections 1 and 2 by hand, no hypothesis: a `Case` gives a form on one of seven tables, with `k(X)` slots, `2 ≤ k(X)`.
* `no_mate_thirty` (n = 30), `no_single_mate` (n = 29): the two cases are impossible.  `ordinary_mates`: the theorem.

Hypotheses: `SplitSearchFour` (this text's search); `ConnectedSearchFour` (056bc); `AtMostOne` (056v), `NoExtraThreeTwo` (056z); at 29 rays also
`FourPairContexts.FourSearch` (056bf) and `ConnectedSearch`, `SplitSearch` (056bb, 056bd).
-/

open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate HeightSupports ActiveProblem
open TwoHighStars (AtMostOne)

namespace FourOrdinary

variable {V : Type} [Fintype V] {x : V → E} {o : V}

local notation "𝔾" => orthGraph x

/-- **Sections 1 and 2 by hand**, for both orders at once: one of the two connected tables (path, fork) or of the five others, and a form on it with `k(X) ≥ 2`
slots. -/
theorem exists_form (C : Case x o) : ∃ T ∈ connectedFour ++ splitFour, ∃ P F, P.card = load 𝔾 o ∧ 2 ≤ P.card ∧ Form (triples T) P F := by
  obtain ⟨T, hT, P, F, c, H⟩ := exists_form_four C.setting C.four
  exact ⟨T, hT, P, F, c, c ▸ C.two_le, H⟩

/-- **The common problem has no solution with `b ≤ 3`.** -/
theorem no_case (H₁ : ConnectedSearchFour) (H₂ : SplitSearchFour) (C : Case x o) : ¬load 𝔾 o ≤ 3 := by
  intro h
  obtain ⟨T, hT, P, F, c, c2, hF⟩ := exists_form C
  have b : P.card = 2 ∨ P.card = 3 := by omega
  exact (List.mem_append.1 hT).elim (fun h => H₁ T h P F b hF) fun h => H₂ T h P F b hF

/-- The conditions of a `Case` from 056v and 056z. -/
theorem case_of (A : AtMostOne) (Z : NoExtraThreeTwo) (h : Twelve x) (h29 : 29 ≤ Fintype.card V) (h3 : mul 𝔾 o = 3)
    (s : Fintype.card V + ordinaryMates x o = 30) : Case x o :=
  ⟨h, h3, low A h h29 h3, fun v e => (low A h h29 h3 v e.1.ne').resolve_right (Z x h h29 o v e h3), h29, s⟩

/-- **30 rays**: a ray in three bases has at least one mate in two bases. -/
theorem no_mate_thirty (A : AtMostOne) (Z : NoExtraThreeTwo) (H₁ : ConnectedSearchFour) (H₂ : SplitSearchFour) (h : Twelve x)
    (h30 : Fintype.card V = 30) (h3 : mul 𝔾 o = 3) : 1 ≤ ordinaryMates x o := by
  by_contra n
  have C := case_of A Z h (by omega) h3 (by omega)
  exact no_case H₁ H₂ C (C.le_three_private h30)

/-- **29 rays**: not exactly one mate in two bases. -/
theorem no_single_mate (A : AtMostOne) (Z : NoExtraThreeTwo) (H₁ : ConnectedSearchFour) (H₂ : SplitSearchFour) (H₃ : FourPairContexts.FourSearch)
    (h : Twelve x) (h29 : Fintype.card V = 29) (h3 : mul 𝔾 o = 3) : ordinaryMates x o ≠ 1 := by
  intro e
  have C := case_of A Z h h29.ge h3 (by omega)
  refine no_case H₁ H₂ C ?_
  rcases C.split with ⟨a, -⟩ | ⟨-, y, m, y2, p⟩
  · omega
  · exact (FourPairContexts.at_most_two_extra A Z H₃ h h29 h3 m y2 fun u mu n => by rw [p u mu.1 n]; norm_num).2

/-- **The theorem of 056be.**  A ray-critical uncolourable family of 29 or 30 different rays with exactly twelve bases (all right angles and all bases count).
If a ray occurs in three bases, then of its six mates at least two occur in exactly two bases at 29 rays, and at least one at 30 rays. -/
theorem ordinary_mates (A : AtMostOne) (Z : NoExtraThreeTwo) (H₁ : ConnectedSearchFour) (H₂ : SplitSearchFour) (H₃ : FourPairContexts.FourSearch)
    (H₄ : ConnectedSearch) (H₅ : SplitSearch) (h : Twelve x) (h3 : mul 𝔾 o = 3) :
    (Finset.univ.filter fun u => Mate 𝔾 o u).card = 6 ∧ (Fintype.card V = 29 → 2 ≤ ordinaryMates x o) ∧ (Fintype.card V = 30 → 1 ≤ ordinaryMates x o) := by
  refine ⟨by rw [mates_twice h.ks, h3], fun h29 => ?_, fun h30 => no_mate_thirty A Z H₁ H₂ h h30 h3⟩
  obtain ⟨y, m, y2⟩ := needs_ordinary_mate A Z H₄ H₅ h h29 h3
  have a : 0 < ordinaryMates x o := Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, m, y2⟩⟩
  have b := no_single_mate A Z H₁ H₂ H₃ h h29 h3
  omega

/-- The same with the inputs of 056v written out. -/
theorem ordinary_mates' (I : TwoHighStars.Interiors 15) (S₇ : SevenApart30.SevenSearch) (S : TwoThreefold.HighSearch) (T : ThreeStars.CentreTable)
    (D : TwoHighStars.DoubleSearch) (Z : NoExtraThreeTwo) (H₁ : ConnectedSearchFour) (H₂ : SplitSearchFour) (H₃ : FourPairContexts.FourSearch)
    (H₄ : ConnectedSearch) (H₅ : SplitSearch) (h : Twelve x) (h3 : mul 𝔾 o = 3) :
    (Finset.univ.filter fun u => Mate 𝔾 o u).card = 6 ∧ (Fintype.card V = 29 → 2 ≤ ordinaryMates x o) ∧ (Fintype.card V = 30 → 1 ≤ ordinaryMates x o) :=
  ordinary_mates (TwoHighStars.atMostOne I S₇ S T D) Z H₁ H₂ H₃ H₄ H₅ h h3

end FourOrdinary
