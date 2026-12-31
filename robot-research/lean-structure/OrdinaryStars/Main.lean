import OrdinaryStars.Total
import OrdinaryStars.Statement
import ThreeStars.Checked

/-!
# Three threefold stars and one twofold star (math-model 056s): the theorem

Hypotheses that are not proved in Lean: `FourteenInterior` (047c), `SevenSearch` (056e), `HighSearch` (056n), all three only through
`TwoThreefold.Twelve.threefold_apart` (rays in three bases are never at a right angle), and `ThreeStars.CentreTable`, the two centre
costs of 056q.  The bounds of 042c and 040c for private rays and for the ordinary centre are a theorem (`AngleTables.localBounds`).
-/

open Classical TriangleRules

namespace OrdinaryStars

open EndPrices

variable {V : Type} [Fintype V] {x : V → E}

/-- The incidences: twelve bases, `∑ r = 36`; `n₂`, `n₃` the numbers of rays in two and in three bases. -/
theorem incidences (h : TwoThreefold.Twelve x) : Fintype.card V + (Finset.univ.filter fun v => numBases (orthGraph x) v = 2).card
    + 2 * (Finset.univ.filter fun v => numBases (orthGraph x) v = 3).card = 36 := by
  have one := h.one_le
  have three := h.le_three
  have h12 : (bases (orthGraph x)).card = 12 := h.twelve
  have h36 : ∑ v, numBases (orthGraph x) v = 36 := by
    rw [sum_numBases, Finset.sum_congr rfl (g := fun _ => 3) fun t ht => by
      simp [(mem_bases.1 ht).card_eq], Finset.sum_const, h12]; rfl
  have key : ∀ v, numBases (orthGraph x) v = 1 + (if numBases (orthGraph x) v = 2 then 1 else 0)
      + 2 * if numBases (orthGraph x) v = 3 then 1 else 0 := fun v => by
    have a : 1 ≤ numBases (orthGraph x) v := one v
    have b : numBases (orthGraph x) v ≤ 3 := three v
    split_ifs <;> omega
  rw [Finset.sum_congr rfl fun v _ => key v, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.card_filter, ← Finset.card_filter, Finset.sum_const, Finset.card_univ] at h36
  simp only [smul_eq_mul] at h36
  omega

/-- **Three high centres in 29 rays**: then exactly three, one ordinary centre, and 25 private rays. -/
theorem exists_stars (h : TwoThreefold.Twelve x) (h29 : Fintype.card V = 29)
    (hap : ∀ v w, numBases (orthGraph x) v = 3 → numBases (orthGraph x) w = 3 → ¬(orthGraph x).Adj v w)
    (h3 : 3 ≤ (Finset.univ.filter fun v => numBases (orthGraph x) v = 3).card) : ∃ c, Stars x c := by
  have hi := incidences h
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (show (Finset.univ.filter fun v => numBases (orthGraph x) v = 2).card = 1 by omega)
  have mem : ∀ v, numBases (orthGraph x) v = 2 ↔ v = c := fun v => by
    simpa using Finset.ext_iff.1 hc v
  refine ⟨c, { twelve := h, apart := hap, three := ?_, two := (mem c).2 rfl, rest := fun v => ?_ }⟩
  · unfold OrdinaryStars.hi; omega
  · have a : 1 ≤ numBases (orthGraph x) v := h.one_le v
    have b : numBases (orthGraph x) v ≤ 3 := h.le_three v
    rcases (by omega : numBases (orthGraph x) v = 2 ∨ numBases (orthGraph x) v = 1 ∨ numBases (orthGraph x) v = 3) with e | e
    exacts [Or.inl ((mem v).1 e), Or.inr e]

/-- **056s**, with 056n as a hypothesis on the family. -/
theorem at_most_two_of (T : ThreeStars.CentreTable) (h : TwoThreefold.Twelve x) (h29 : Fintype.card V = 29)
    (hap : ∀ v w, numBases (orthGraph x) v = 3 → numBases (orthGraph x) w = 3 → ¬(orthGraph x).Adj v w) :
    (Finset.univ.filter fun v => numBases (orthGraph x) v = 3).card ≤ 2 := by
  by_contra hn
  obtain ⟨c, S⟩ := exists_stars h h29 hap (by omega)
  exact S.absurd h29 AngleTables.localBounds T.two.all T.three.all

/-- **The theorem of 056s.** -/
theorem atMostTwo29 (H : SevenApart30.FourteenInterior) (S₇ : SevenApart30.SevenSearch) (S : TwoThreefold.HighSearch)
    (T : ThreeStars.CentreTable) : AtMostTwo29 := fun _ h h29 =>
  at_most_two_of T h h29 fun _ _ hv hw o => h.threefold_apart H S₇ S hv hw o.2

/-- **056q and 056s together**: at 29 or 30 rays at most two rays are in three bases. -/
theorem atMostTwoBoth (H : SevenApart30.FourteenInterior) (S₇ : SevenApart30.SevenSearch) (S : TwoThreefold.HighSearch)
    (T : ThreeStars.CentreTable) : AtMostTwoBoth := by
  intro V _ x h h29
  have := h.order
  rcases (by omega : Fintype.card V = 29 ∨ Fintype.card V = 30) with e | e
  exacts [atMostTwo29 H S₇ S T x h e, ThreeStars.atMostTwo H S₇ S T x h e]

end OrdinaryStars
