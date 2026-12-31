import ThreeWings.Frame
import TwoHighStars.Main

/-!
# Three ordinary mates of a threefold ray in three different bases (math-model 056ad): the theorems

* `not_three_wings`: the theorem of the text;  `Star.form` (in `Frame.lean`): the hand part;
* `no_star`: the same for one, two or three wings, from the search for that number.

Hypotheses that are not proved in Lean: `WingSearch` (the search of 056ad), and four results of earlier texts:
`AtMostOne` (056v: at most one ray in three bases), `NoExtraThreeTwo` (056z), `Interiors 15` (047f), `EightBound` (057k, which 056ab needs).
-/

open Classical
open TriangleRules hiding sg sg_sq sg_ne
open TwoThreefold CommonMate
open TwoHighStars (AtMostOne Interiors sharedMates)
open ActiveProblem (NoExtraThreeTwo)

namespace ThreeWings

variable {V : Type} [Fintype V] {x : V → E} {o : V} {H m : ℕ}

local notation "𝔾" => orthGraph x

/-- **No system with `H ≥ 1` wings**, if the search for this `H` leaves nothing. -/
theorem no_star (I : Interiors m) (B : LastPattern.EightBound) (N : NoForm H m) (h1 : 1 ≤ H) : ¬Star x o H := fun S => by
  obtain ⟨place, p, l, F⟩ := S.form h1 I B
  exact N _ _ _ _ F

/-- **From the words of the text to the situation**, with 056v and 056z: exactly one mate in two bases in each base at `o`. -/
theorem star_of (A : AtMostOne) (Z : NoExtraThreeTwo) (h : Twelve x) (h29 : 29 ≤ Fintype.card V) (h3 : mul 𝔾 o = 3)
    (hw : ∀ t ∈ bases 𝔾, o ∈ t → ∃! y, y ∈ t ∧ mul 𝔾 y = 2) : Star x o 3 := by
  have sq := noSquare h.ks
  have low : ∀ v, v ≠ o → mul 𝔾 v ≤ 2 := fun v n => by
    have a := h.le_three v
    by_contra k
    exact n (Finset.card_le_one.1 (A x h h29) v (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩) o (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩))
  refine ⟨h, h29, h3, low, fun y oy y2 => by_contra fun n => Z x h h29 o y ⟨oy, n⟩ h3 y2,
    fun t ht ot y yt z zt my mz => (hw t ht ot).unique ⟨yt, my⟩ ⟨zt, mz⟩, ?_⟩
  have : Nonempty V := ⟨o⟩
  choose! f hf hu using hw
  rw [← h3]
  symm
  refine Finset.card_bij (fun t _ => f t) (fun t ht => ?_) (fun t ht t' ht' e => ?_) fun y hy => ?_
  · obtain ⟨tb, ot⟩ := Finset.mem_filter.1 ht
    obtain ⟨ft, m2⟩ := hf t tb ot
    have n : o ≠ f t := fun q => by rw [← q] at m2; omega
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_bases.1 tb).1 o ot _ ft n, ⟨t, tb, ot, ft⟩, m2.ge⟩
  · obtain ⟨tb, ot⟩ := Finset.mem_filter.1 ht
    obtain ⟨tb', ot'⟩ := Finset.mem_filter.1 ht'
    obtain ⟨ft, m2⟩ := hf t tb ot
    have n : o ≠ f t := fun q => by rw [← q] at m2; omega
    exact base_eq sq tb tb' n ot ft ot' (e ▸ (hf t' tb' ot').1)
  · obtain ⟨-, a, ⟨t, tb, ot, yt⟩, m2⟩ := Finset.mem_filter.1 hy
    exact ⟨t, Finset.mem_filter.2 ⟨tb, ot⟩, (hu t tb ot y ⟨yt, le_antisymm (low y a.ne') m2⟩).symm⟩

/-- **The theorem of 056ad.** -/
theorem not_three_wings (A : AtMostOne) (Z : NoExtraThreeTwo) (I : Interiors 15) (B : LastPattern.EightBound) (S : WingSearch) : NotThreeWings :=
  fun _ h h29 _ h3 hw => no_star I B S (by norm_num) (star_of A Z h h29 h3 hw)

/-- The same with the inputs of 056v written out. -/
theorem not_three_wings' (I : Interiors 15) (S₇ : SevenApart30.SevenSearch) (S₃ : TwoThreefold.HighSearch) (T : ThreeStars.CentreTable)
    (D : TwoHighStars.DoubleSearch) (Z : NoExtraThreeTwo) (B : LastPattern.EightBound) (S : WingSearch) : NotThreeWings :=
  not_three_wings (TwoHighStars.atMostOne I S₇ S₃ T D) Z I B S

end ThreeWings
