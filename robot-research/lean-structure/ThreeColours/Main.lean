import ThreeColours.Coord

/-!
# Main theorems

The only hypotheses are the three searches: `Search16`, `Search17` (073, section 2) and `Search18` (073c, section 1).  For `SphericalMixtures`: `threeColours16 : Search16 → ThreeColours16` is in `Search.lean`,
which needs only `Statement.lean`.
-/

namespace ThreeColours

theorem repeatedMark_of {n : ℕ} (h : FiveMarks n) : RepeatedMark n := fun V _ _ x hx hV m hm hd => (h V x hx hV m hm).2 fun ⟨f, _, hf, _, e⟩ => hd (by
  rw [e]; exact Multiset.Nodup.map hf (by decide))

/-- **073**, what needs no search. -/
theorem main073 : AllChoices ∧ SixShapes ∧ Rigid ∧ MissingPair ∧ PolesFail ∧ TextColourings ∧ OneLabel :=
  ⟨allChoices, sixShapes, rigid, missingPair, polesFail, textColourings, oneLabel⟩

/-- **073**, at most 16 rays in each family. -/
theorem main073_16 (h16 : Search16) : ThreeColours16 ∧ NineCrossings16 := ⟨threeColours16 h16, nineCrossings16 h16⟩

/-- **073**, 17 rays. -/
theorem main073_17 (h16 : Search16) (h17 : Search17) : Seventeen ∧ NineCrossings := ⟨seventeen h17, nineCrossings h16 h17⟩

/-- **073b.** -/
theorem main073b (h16 : Search16) (h17 : Search17) : TwoFifths 17 ∧ ThreeEighths ∧ Sharp ∧ Weights 17 ∧ FiveMarks 17 ∧ RepeatedMark 17 ∧ EightCrossings :=
  ⟨twoFifths17 h16 h17, threeEighths h16 h17, sharp, weights_of (twoFifths17 h16 h17), fiveMarks17 h16 h17, repeatedMark_of (fiveMarks17 h16 h17), eightCrossings h16 h17⟩

/-- **073c**, what needs no search: the 35 graphs. -/
theorem main073c_rows : ThirtyFive ∧ WithPoles ∧ TwentyFour ∧ SevenTurning ∧ FourRigid := ⟨thirtyFive, withPoles, twentyFour, sevenTurning, fourRigid⟩

/-- **073c**, the classification. -/
theorem main073c (h18 : Search18) : Eighteen := eighteen h18

/-- **073c**, the weighted form and five marks. -/
theorem main073c_weights (h16 : Search16) (h17 : Search17) (h18 : Search18) : TwoFifths 18 ∧ Weights 18 ∧ FiveMarks 18 ∧ RepeatedMark 18 :=
  ⟨twoFifths18 h16 h17 h18, weights_of (twoFifths18 h16 h17 h18), fiveMarks18 h16 h17 h18, repeatedMark_of (fiveMarks18 h16 h17 h18)⟩

end ThreeColours
