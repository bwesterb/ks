import CentreDegrees.Data

/-! # The lines of the certificates for two bases, one kernel computation each -/

namespace CentreDegrees

open WeightedWinners

theorem mk0 : mixOK 0 m0 = true := by decide +kernel
theorem mk1 : mixOK 1 m1 = true := by decide +kernel
theorem mk2 : mixOK 2 m2 = true := by decide +kernel
theorem mk3 : mixOK 3 m3 = true := by decide +kernel
theorem mk4 : mixOK 4 m4 = true := by decide +kernel
theorem mk5 : mixOK 5 m5 = true := by decide +kernel
theorem mk6 : mixOK 6 m6 = true := by decide +kernel
theorem mk7 : mixOK 7 m7 = true := by decide +kernel
theorem mk8 : mixOK 8 m8 = true := by decide +kernel
theorem mk9 : mixOK 9 m9 = true := by decide +kernel
theorem mk10 : mixOK 10 m10 = true := by decide +kernel
theorem mk11 : mixOK 11 m11 = true := by decide +kernel
theorem mk12 : mixOK 12 m12 = true := by decide +kernel
theorem mk13 : mixOK 13 m13 = true := by decide +kernel
theorem mk14 : mixOK 14 m14 = true := by decide +kernel
theorem mk15 : mixOK 15 m15 = true := by decide +kernel
theorem mk16 : mixOK 16 m16 = true := by decide +kernel
theorem mk17 : mixOK 17 m17 = true := by decide +kernel
theorem mk18 : mixOK 18 m18 = true := by decide +kernel
theorem mk19 : mixOK 19 m19 = true := by decide +kernel
theorem mk20 : mixOK 20 m20 = true := by decide +kernel
theorem mk21 : mixOK 21 m21 = true := by decide +kernel
theorem mk22 : mixOK 22 m22 = true := by decide +kernel
theorem mk23 : mixOK 23 m23 = true := by decide +kernel
theorem mk24 : mixOK 24 m24 = true := by decide +kernel
theorem mk25 : mixOK 25 m25 = true := by decide +kernel
theorem mk26 : mixOK 26 m26 = true := by decide +kernel
theorem mk27 : mixOK 27 m27 = true := by decide +kernel
theorem mk28 : mixOK 28 m28 = true := by decide +kernel
theorem mk29 : mixOK 29 m29 = true := by decide +kernel
theorem mk30 : mixOK 30 m30 = true := by decide +kernel
theorem mk31 : mixOK 31 m31 = true := by decide +kernel
theorem mk32 : mixOK 32 m32 = true := by decide +kernel
theorem mk33 : mixOK 33 m33 = true := by decide +kernel
theorem mk34 : mixOK 34 m34 = true := by decide +kernel
theorem mk35 : mixOK 35 m35 = true := by decide +kernel
theorem mk36 : mixOK 36 m36 = true := by decide +kernel
theorem mk37 : mixOK 37 m37 = true := by decide +kernel
theorem mk38 : mixOK 38 m38 = true := by decide +kernel
theorem mk39 : mixOK 39 m39 = true := by decide +kernel
theorem mk40 : mixOK 40 m40 = true := by decide +kernel
theorem mk41 : mixOK 41 m41 = true := by decide +kernel
theorem mk42 : mixOK 42 m42 = true := by decide +kernel
theorem mk43 : mixOK 43 m43 = true := by decide +kernel
theorem mk44 : mixOK 44 m44 = true := by decide +kernel
theorem mk45 : mixOK 45 m45 = true := by decide +kernel
theorem mk46 : mixOK 46 m46 = true := by decide +kernel
theorem mk47 : mixOK 47 m47 = true := by decide +kernel
theorem mk48 : mixOK 48 m48 = true := by decide +kernel

theorem mix_checked : ∀ d ≤ 48, ∃ r, mixOK d r = true := by
  intro d hd
  interval_cases d
  · exact ⟨_, mk0⟩
  · exact ⟨_, mk1⟩
  · exact ⟨_, mk2⟩
  · exact ⟨_, mk3⟩
  · exact ⟨_, mk4⟩
  · exact ⟨_, mk5⟩
  · exact ⟨_, mk6⟩
  · exact ⟨_, mk7⟩
  · exact ⟨_, mk8⟩
  · exact ⟨_, mk9⟩
  · exact ⟨_, mk10⟩
  · exact ⟨_, mk11⟩
  · exact ⟨_, mk12⟩
  · exact ⟨_, mk13⟩
  · exact ⟨_, mk14⟩
  · exact ⟨_, mk15⟩
  · exact ⟨_, mk16⟩
  · exact ⟨_, mk17⟩
  · exact ⟨_, mk18⟩
  · exact ⟨_, mk19⟩
  · exact ⟨_, mk20⟩
  · exact ⟨_, mk21⟩
  · exact ⟨_, mk22⟩
  · exact ⟨_, mk23⟩
  · exact ⟨_, mk24⟩
  · exact ⟨_, mk25⟩
  · exact ⟨_, mk26⟩
  · exact ⟨_, mk27⟩
  · exact ⟨_, mk28⟩
  · exact ⟨_, mk29⟩
  · exact ⟨_, mk30⟩
  · exact ⟨_, mk31⟩
  · exact ⟨_, mk32⟩
  · exact ⟨_, mk33⟩
  · exact ⟨_, mk34⟩
  · exact ⟨_, mk35⟩
  · exact ⟨_, mk36⟩
  · exact ⟨_, mk37⟩
  · exact ⟨_, mk38⟩
  · exact ⟨_, mk39⟩
  · exact ⟨_, mk40⟩
  · exact ⟨_, mk41⟩
  · exact ⟨_, mk42⟩
  · exact ⟨_, mk43⟩
  · exact ⟨_, mk44⟩
  · exact ⟨_, mk45⟩
  · exact ⟨_, mk46⟩
  · exact ⟨_, mk47⟩
  · exact ⟨_, mk48⟩

theorem f0 : ((List.range 7).all fun i => oneOK fullF 189868 (0 + i)) = true := by decide +kernel
theorem f1 : ((List.range 7).all fun i => oneOK fullF 189868 (7 + i)) = true := by decide +kernel
theorem f2 : ((List.range 7).all fun i => oneOK fullF 189868 (14 + i)) = true := by decide +kernel
theorem f3 : ((List.range 7).all fun i => oneOK fullF 189868 (21 + i)) = true := by decide +kernel
theorem f4 : ((List.range 7).all fun i => oneOK fullF 189868 (28 + i)) = true := by decide +kernel
theorem f5 : ((List.range 7).all fun i => oneOK fullF 189868 (35 + i)) = true := by decide +kernel
theorem f6 : ((List.range 7).all fun i => oneOK fullF 189868 (42 + i)) = true := by decide +kernel

theorem one_checked : ∀ d ≤ 48, oneOK fullF 189868 d = true := by
  intro d hd
  have h := fun a (h : ((List.range 7).all fun i => oneOK fullF 189868 (a + i)) = true) i (hi : i < 7) =>
    List.all_eq_true.1 h i (List.mem_range.2 hi)
  rcases (by omega : d / 7 = 0 ∨ d / 7 = 1 ∨ d / 7 = 2 ∨ d / 7 = 3 ∨ d / 7 = 4 ∨ d / 7 = 5 ∨ d / 7 = 6) with e | e | e | e | e | e | e
  · have := h _ f0 (d % 7) (by omega); rwa [show 0 + d % 7 = d by omega] at this
  · have := h _ f1 (d % 7) (by omega); rwa [show 7 + d % 7 = d by omega] at this
  · have := h _ f2 (d % 7) (by omega); rwa [show 14 + d % 7 = d by omega] at this
  · have := h _ f3 (d % 7) (by omega); rwa [show 21 + d % 7 = d by omega] at this
  · have := h _ f4 (d % 7) (by omega); rwa [show 28 + d % 7 = d by omega] at this
  · have := h _ f5 (d % 7) (by omega); rwa [show 35 + d % 7 = d by omega] at this
  · have := h _ f6 (d % 7) (by omega); rwa [show 42 + d % 7 = d by omega] at this

end CentreDegrees
