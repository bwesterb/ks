import ThreeStars.Total
import AngleTables.Main

/-!
# Three threefold stars at twelve bases (math-model 056q): the theorem, with the centre costs at all positions

Hypotheses that are not proved in Lean: `FourteenInterior` (047c), `SevenSearch` (056e), `HighSearch` (056n), all three only through
`TwoThreefold.Twelve.threefold_apart` (056n: rays in three bases are never at a right angle), and the two centre costs of section 5.
The bounds of 042c for the private rays are a theorem (`AngleTables.localBounds`).
-/

open Classical TriangleRules

namespace ThreeStars

variable {V : Type} [Fintype V] {x : V → E}

/-- Three rays in three bases, none two of them at a right angle, are impossible.  Only the centre costs are used. -/
theorem no_stars (h2 : CentreBound 2 530000) (h3 : CentreBound 3 715000) : ¬Stars x := fun S =>
  S.absurd AngleTables.localBounds.priv h2 h3

/-- **056q**, with 056n as a hypothesis on the family and the centre costs at all positions. -/
theorem at_most_two_of (h2 : CentreBound 2 530000) (h3 : CentreBound 3 715000) (h : TwoThreefold.Twelve x)
    (h30 : Fintype.card V = 30)
    (hap : ∀ v w, EndPrices.numBases (orthGraph x) v = 3 → EndPrices.numBases (orthGraph x) w = 3 → ¬(orthGraph x).Adj v w) :
    (Finset.univ.filter fun v => EndPrices.numBases (orthGraph x) v = 3).card ≤ 2 := by
  by_contra hn
  exact no_stars h2 h3 (x := x) { twelve := h, apart := hap, thirty := h30, three := by omega }

/-- **The theorem of 056q**, with the centre costs at all positions. -/
theorem atMostTwo_all (H : SevenApart30.FourteenInterior) (S₇ : SevenApart30.SevenSearch) (S : TwoThreefold.HighSearch)
    (h2 : CentreBound 2 530000) (h3 : CentreBound 3 715000) : AtMostTwo := fun _ h h30 =>
  at_most_two_of h2 h3 h h30 fun _ _ hv hw o => h.threefold_apart H S₇ S hv hw o.2

end ThreeStars
