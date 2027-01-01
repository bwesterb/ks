import ThirdWitness.Main
import PathTwoInteriors.Main
import CycleOfBlockers.Exclude
import ConicBlockers.Exclude
import RepeatedInterior.Exclude
import SameBlocker.Fourth
import BothInteriors.Exclude
import SecondReturn.Like
import SamePairTwice.Like
import ReturnTypes.EightType
import ChainOfThree.Choice
import SameInteriors.Sectors
import PairTypes.FiveEnd
import MissThree.Main

/-! # 064zzh: six pairwise non-perpendicular rays are needed to miss just one base

The case table, with what has been proved so far.  Three cases are still open in Lean; they are the three named hypotheses. -/

open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools

namespace SixForOneMiss

/-- **Open 1** (064zk, section 7, with 064zzk): type 4 with its coordinates in the range `ThirdWitness.Rest`. -/
def FourRest : Prop := ∀ B K V l m : ℝ, ThirdWitness.Sf B K V l (-m) → ThirdWitness.Rest B K V l m → False

/-- **Open 2** (064zq): type 17. -/
def Seventeen : Prop := ∀ (V : Type) (x : V → E) F t₀ z ax, Five x F t₀ single z ax → R x (z 0) (z 1) (z 3) → R x (z 1) (z 3) (z 4) → R x (z 2) (z 3) (z 4) → False

/-- **Open 3** (064t, 064v): one axis of the missed base has two blockers. -/
def DoubleBlocker : Prop := ∀ (V : Type) (x : V → E) F t₀ z ax, Five x F t₀ double z ax → False

/-- **The table of 064zzh**: all nineteen types, from open cases 1 and 2. -/
theorem no_type (h4 : FourRest) (h17 : Seventeen) (V : Type) (x : V → E) (F : Finset (Finset V)) (t₀ : Finset V) (z : Fin 5 → V) (ax : Fin 3 → V) (n : Fin 19) (n11 : n ≠ 11)
    (k : Five x F t₀ single z ax) : ¬∀ i, R x (z (up i)) (z (table n i).1) (z (table n i).2) := by
  intro r
  have a := r 0; have b := r 1; have c := r 2
  clear r
  fin_cases n
  · exact FirstTypes.type_zero k a b c
  · exact FirstTypes.type_one k a b c
  · exact PointsBack.type_two k a b c
  · exact SecondInterior.type_three k a b c
  · exact ThirdWitness.type_four k a b c h4
  · exact PairTypes.type_five k a b c
  · exact ChainOfThree.type_six k a b c
  · exact SameInteriors.type_seven k a b c
  · exact ReturnTypes.type_eight k a b c
  · exact SecondReturn.type_nine k a b c
  · exact BothInteriors.type_ten k a b c
  · exact n11 rfl
  · exact CycleOfBlockers.type_twelve k a b c
  · exact RepeatedInterior.type_thirteen k a b c
  · refine PathTwoInteriors.type_fourteen k a b c fun no => ?_
    have k2 := k.perm (pat' := single) (σ := ![1, 0, 2, 3, 4]) (τ := ![1, 0, 2]) (by decide) (by decide) (by decide) (by decide)
    exact ThirdWitness.type_four k2 no a c h4
  · exact SamePairTwice.type_fifteen k a b c
  · exact SameBlocker.type_sixteen k a b c
  · exact h17 V x F t₀ z ax k a b c
  · exact ConicBlockers.type_eighteen k a b c

/-- **064zzh from the three open cases**: five rays without a right angle miss at least two bases. -/
theorem five_miss_two (h4 : FourRest) (h17 : Seventeen) (hd : DoubleBlocker) : FiveMissTwo := by
  intro V x F hs S hS c5
  have p := (hs.miss hS).card_pos
  by_contra c
  obtain ⟨t₀, ht⟩ := Finset.card_eq_one.1 (by omega : (missed F S).card = 1)
  exact five_from_types hd (fun V x F t₀ z ax n n11 k => no_type h4 h17 V x F t₀ z ax n n11 k) V x F hs S hS c5 t₀ ht

/-- **096 from the same three cases**: four such rays miss at least three bases, three miss at least four. -/
theorem fewer (h4 : FourRest) (h17 : Seventeen) (hd : DoubleBlocker) : FourMissThree ∧ ThreeMissFour :=
  ⟨MissThree.four_miss_three (five_miss_two h4 h17 hd), MissThree.three_miss_four (five_miss_two h4 h17 hd)⟩

end SixForOneMiss
