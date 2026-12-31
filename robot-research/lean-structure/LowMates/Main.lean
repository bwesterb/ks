import LowMates.Sizes
import LowMates.Pairs

/-! # Main theorems (math-model 051g section 1 and 051k sections 1, 2), with the searches that remain -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut OneSide ClosedNeighbourhood FifteenActive SeventeenActive EighteenActive

namespace LowMates

/-- **051g from the searches**: the enumeration at 15 active rays, the search at 16, the search at 17 and the search for pairs give
`LowMatesNeed 25`: a colourable set of rays with a forced one whose mates all have degree at most three has at least 25 rays. -/
theorem lowMates_25 (h : Enumeration) (h16 : OnlyOne16) (h17 : TwoZeros.Search17With graphs17) (hP : PairsSearch 23) : LowMatesNeed 25 :=
  lowMatesNeed_of (N := 23) (ForcedOne.oneNeeds_22 h h16) (TwoZeros.zeroZeroNeeds_twenty h h16 h17) hP (by norm_num)

/-- **051k**: 24 rays, assumptions 1 and 2, only the search `degree_four.cpp` as hypothesis. -/
theorem degree_four_24 (hS : CoverSearch 24) {V : Type} [Fintype V] {x : V → E} {u : V} (hx : IsRays x) (hn : Fintype.card V = 24)
    (hu : LeastOne x u) (hd : MatesAtMost x u 4) :
    (Cutting.through x u).card ≤ 2 ∨ (Cutting.through x u).card = 3 ∧ doublyCount x u = 0 := degree_four hS hx hn hu hd

/-- **Both together**: under the assumptions of 051k, if the 24 rays have a colouring, some mate has degree exactly four. -/
theorem degree_four_mate (h : Enumeration) (h16 : OnlyOne16) (h17 : TwoZeros.Search17With graphs17) (hP : PairsSearch 23)
    {V : Type} [Fintype V] {x : V → E} {u : V} (hx : IsRays x) (hn : Fintype.card V = 24) (hc : ∃ c, IsColouring x Set.univ c)
    (hu : LeastOne x u) (hd : MatesAtMost x u 4) : ∃ a b, Mates x u a b ∧ (horizontal x a).ncard = 4 := by
  by_contra hno
  push Not at hno
  have := lowMates_25 h h16 h17 hP V x u hx hc hu.one fun a b ha hb ab => by
    have h1 := hd a b ⟨ha, hb, ab⟩; have h2 := hno a b ⟨ha, hb, ab⟩; omega
  omega

end LowMates
