import OneSide.Main
import OneSide.Boards

/-! # Main theorems (math-model 051b) -/

open TriangleRules BowTies OneCut FifteenActive SeventeenActive

namespace OneSide

variable {V : Type} [Fintype V] {x : V → E}

/-- **At least 23 rays on one side** (math-model 051b), given the searches for 15 and 16 active rays and "a forced 1 needs
23 rays".  In a ray-critical real KS set with at most 31 rays delete a ray `v` and its neighbours.  Then some component
`K` has at least 15 rays, and with `v` and its neighbours at least 23; at most `n - 23` rays are outside (6, 7, 8 for 29,
30, 31 rays); every component contains three mutually orthogonal rays; there are at most three components. -/
theorem twenty_three_on_one_side' (h : Enumeration) (h16 : OnlyOne16) (h1 : ForcedOne.OneNeeds 23) (hx : RayCritical x)
    (hn : Fintype.card V ≤ 31) (v : V) :
    (∃ K : (outside x v).ConnectedComponent, 15 ≤ (part K).ncard ∧
      23 ≤ 1 + (horizontal x v).ncard + (part K).ncard ∧ (rest K).ncard + 23 ≤ Fintype.card V) ∧
    (∀ K : (outside x v).ConnectedComponent, HasTriangle x (part K)) ∧
    Nat.card (outside x v).ConnectedComponent ≤ 3 :=
  twenty_three_on_one_side_of h h16 h1 smallSides hx hn v

/-- **The same from the three searches** at 15, 16 and 17 active rays. -/
theorem twenty_three_on_one_side (h : Enumeration) (h16 : OnlyOne16) (h17 : ForcedOne.PrescribedAt17)
    (hx : RayCritical x) (hn : Fintype.card V ≤ 31) (v : V) :
    (∃ K : (outside x v).ConnectedComponent, 15 ≤ (part K).ncard ∧
      23 ≤ 1 + (horizontal x v).ncard + (part K).ncard ∧ (rest K).ncard + 23 ≤ Fintype.card V) ∧
    (∀ K : (outside x v).ConnectedComponent, HasTriangle x (part K)) ∧
    Nat.card (outside x v).ConnectedComponent ≤ 3 :=
  twenty_three_on_one_side' h h16 (ForcedOne.oneNeeds_23 h h16 h17) hx hn v

/-- **Every side that forces `v` to 0 is that large**, and there is exactly one: two would need 31 active rays. -/
theorem forcing_unique (h : Enumeration) (h16 : OnlyOne16) (h1 : ForcedOne.OneNeeds 23) (hx : RayCritical x)
    (hn : Fintype.card V ≤ 31) (v : V) :
    ∃! K : (outside x v).ConnectedComponent, AllZero x (side x v (part K)) v := by
  obtain ⟨K, hK⟩ := exists_forcing hx v
  refine ⟨K, hK, fun L hL => ?_⟩
  by_contra hne
  have h2 := side_ge h h16 h1 smallSides hx hn hK
  have h3 := side_ge h h16 h1 smallSides hx hn hL
  have h4 := card_rest hx.ks.isRays K
  have sp := split_parts (v := v) hx.ks.isRays
  have : part L ⊆ rest K := fun a ha => ⟨sp.sub L ha, fun k => hne (sp.disj ha k)⟩
  have := Set.ncard_le_ncard this (Set.toFinite _)
  omega

end OneSide
