import OrdinaryStars.Main

/-!
# Consequences and room

* `no_stars_caps`: how much larger the two centre costs of 056q may be here;
* `twofold29`: at 29 rays at least three rays are in exactly two bases;
* `ineq_link`: at `s = p = 1` the sharpened (1) gives `E ≤ 31` (the text: 32).
Lemmas that need neither 29 rays nor these stars: `CostAny.lean` (the cost of a centre in any number of bases, with a centre among
the mates), `Band.lean` (the price of replacing a factor 1/1.05 by 1).
-/

open Classical TriangleRules

namespace OrdinaryStars

open EndPrices

variable {V : Type} [Fintype V] {x : V → E} {h : V}

/-- **Room in the centre costs**: `3 c₂ < 1674575`, `2 c₂ + c₃ < 1853410` suffice. -/
theorem no_stars_caps (h29 : Fintype.card V = 29) {c₂ c₃ : ℝ} (h2 : ThreeStars.CheckedBound 2 c₂) (h3 : ThreeStars.CheckedBound 3 c₃)
    (b2 : 3 * c₂ < 1674575) (b3 : 2 * c₂ + c₃ < 1853410) : ¬Stars x h := fun S =>
  S.absurd_caps h29 AngleTables.localBounds h2.all h3.all b2 b3

/-- **At least three rays are in exactly two bases**, for 29 rays and twelve bases. -/
theorem twofold29 (H : AtMostTwo29) (h : TwoThreefold.Twelve x) (h29 : Fintype.card V = 29) :
    3 ≤ (Finset.univ.filter fun v => numBases (orthGraph x) v = 2).card := by
  have := H x h h29; have := incidences h; omega

/-- **(1) sharpened at `s = p = 1`.** -/
theorem ineq_link (S : Stars x h) (hs : zc x h = 1) (hp : pp x h = 1) : ThreeLoose.numExtra (orthGraph x) ≤ 31 := by
  have a := S.ineq
  have b : mm (orthGraph x) h = 1 := by rcases S.sp with k | k | k <;> omega
  unfold QQ at a
  rw [if_neg (by omega), hs, hp, b] at a
  omega

end OrdinaryStars
