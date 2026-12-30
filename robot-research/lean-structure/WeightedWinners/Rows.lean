import WeightedWinners.Angle

/-! # The 49 lines of the certificate for two bases, one kernel computation each -/

namespace WeightedWinners

theorem ok0 : rowOK 0 c0 = true := by decide +kernel
theorem ok1 : rowOK 1 c1 = true := by decide +kernel
theorem ok2 : rowOK 2 c2 = true := by decide +kernel
theorem ok3 : rowOK 3 c3 = true := by decide +kernel
theorem ok4 : rowOK 4 c4 = true := by decide +kernel
theorem ok5 : rowOK 5 c5 = true := by decide +kernel
theorem ok6 : rowOK 6 c6 = true := by decide +kernel
theorem ok7 : rowOK 7 c7 = true := by decide +kernel
theorem ok8 : rowOK 8 c8 = true := by decide +kernel
theorem ok9 : rowOK 9 c9 = true := by decide +kernel
theorem ok10 : rowOK 10 c10 = true := by decide +kernel
theorem ok11 : rowOK 11 c11 = true := by decide +kernel
theorem ok12 : rowOK 12 c12 = true := by decide +kernel
theorem ok13 : rowOK 13 c13 = true := by decide +kernel
theorem ok14 : rowOK 14 c14 = true := by decide +kernel
theorem ok15 : rowOK 15 c15 = true := by decide +kernel
theorem ok16 : rowOK 16 c16 = true := by decide +kernel
theorem ok17 : rowOK 17 c17 = true := by decide +kernel
theorem ok18 : rowOK 18 c18 = true := by decide +kernel
theorem ok19 : rowOK 19 c19 = true := by decide +kernel
theorem ok20 : rowOK 20 c20 = true := by decide +kernel
theorem ok21 : rowOK 21 c21 = true := by decide +kernel
theorem ok22 : rowOK 22 c22 = true := by decide +kernel
theorem ok23 : rowOK 23 c23 = true := by decide +kernel
theorem ok24 : rowOK 24 c24 = true := by decide +kernel
theorem ok25 : rowOK 25 c25 = true := by decide +kernel
theorem ok26 : rowOK 26 c26 = true := by decide +kernel
theorem ok27 : rowOK 27 c27 = true := by decide +kernel
theorem ok28 : rowOK 28 c28 = true := by decide +kernel
theorem ok29 : rowOK 29 c29 = true := by decide +kernel
theorem ok30 : rowOK 30 c30 = true := by decide +kernel
theorem ok31 : rowOK 31 c31 = true := by decide +kernel
theorem ok32 : rowOK 32 c32 = true := by decide +kernel
theorem ok33 : rowOK 33 c33 = true := by decide +kernel
theorem ok34 : rowOK 34 c34 = true := by decide +kernel
theorem ok35 : rowOK 35 c35 = true := by decide +kernel
theorem ok36 : rowOK 36 c36 = true := by decide +kernel
theorem ok37 : rowOK 37 c37 = true := by decide +kernel
theorem ok38 : rowOK 38 c38 = true := by decide +kernel
theorem ok39 : rowOK 39 c39 = true := by decide +kernel
theorem ok40 : rowOK 40 c40 = true := by decide +kernel
theorem ok41 : rowOK 41 c41 = true := by decide +kernel
theorem ok42 : rowOK 42 c42 = true := by decide +kernel
theorem ok43 : rowOK 43 c43 = true := by decide +kernel
theorem ok44 : rowOK 44 c44 = true := by decide +kernel
theorem ok45 : rowOK 45 c45 = true := by decide +kernel
theorem ok46 : rowOK 46 c46 = true := by decide +kernel
theorem ok47 : rowOK 47 c47 = true := by decide +kernel
theorem ok48 : rowOK 48 c48 = true := by decide +kernel

/-- All distances `d ≤ 48`. -/
theorem rows_checked : ∀ d ≤ 48, ∃ r, rowOK d r = true := by
  intro d hd
  interval_cases d
  · exact ⟨_, ok0⟩
  · exact ⟨_, ok1⟩
  · exact ⟨_, ok2⟩
  · exact ⟨_, ok3⟩
  · exact ⟨_, ok4⟩
  · exact ⟨_, ok5⟩
  · exact ⟨_, ok6⟩
  · exact ⟨_, ok7⟩
  · exact ⟨_, ok8⟩
  · exact ⟨_, ok9⟩
  · exact ⟨_, ok10⟩
  · exact ⟨_, ok11⟩
  · exact ⟨_, ok12⟩
  · exact ⟨_, ok13⟩
  · exact ⟨_, ok14⟩
  · exact ⟨_, ok15⟩
  · exact ⟨_, ok16⟩
  · exact ⟨_, ok17⟩
  · exact ⟨_, ok18⟩
  · exact ⟨_, ok19⟩
  · exact ⟨_, ok20⟩
  · exact ⟨_, ok21⟩
  · exact ⟨_, ok22⟩
  · exact ⟨_, ok23⟩
  · exact ⟨_, ok24⟩
  · exact ⟨_, ok25⟩
  · exact ⟨_, ok26⟩
  · exact ⟨_, ok27⟩
  · exact ⟨_, ok28⟩
  · exact ⟨_, ok29⟩
  · exact ⟨_, ok30⟩
  · exact ⟨_, ok31⟩
  · exact ⟨_, ok32⟩
  · exact ⟨_, ok33⟩
  · exact ⟨_, ok34⟩
  · exact ⟨_, ok35⟩
  · exact ⟨_, ok36⟩
  · exact ⟨_, ok37⟩
  · exact ⟨_, ok38⟩
  · exact ⟨_, ok39⟩
  · exact ⟨_, ok40⟩
  · exact ⟨_, ok41⟩
  · exact ⟨_, ok42⟩
  · exact ⟨_, ok43⟩
  · exact ⟨_, ok44⟩
  · exact ⟨_, ok45⟩
  · exact ⟨_, ok46⟩
  · exact ⟨_, ok47⟩
  · exact ⟨_, ok48⟩

end WeightedWinners
