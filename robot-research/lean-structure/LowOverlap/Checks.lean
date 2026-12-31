import LowOverlap.Gap

/-!
# The numerical checks (each one a run of `pos` in the kernel)
-/

namespace LowOverlap

-- a middle gap
theorem m1 : pos (below [39000, 2172194] F7) 0 (1 / 50) 80 = true := by decide +kernel
theorem m2 : pos (below [71500, 2132754] F7) 0 (1 / 50) 80 = true := by decide +kernel
-- an outer gap with its blocker
theorem o1 : pos (below [38200, 2172194] (add F7 Jq)) 0 (1 / 80) 63 = true := by decide +kernel
theorem o1' : pos (below [38200, 2172194] (add F7 (add Jq Dq))) 0 (1 / 80) 63 = true := by decide +kernel
theorem o2 : pos (below [66000, 2132754] (add F7 (smul 2 Jq))) 0 (1 / 80) 63 = true := by decide +kernel
theorem o2' : pos (below [66000, 2132754] (add F7 (smul 2 (add Jq Dq)))) 0 (1 / 80) 63 = true := by decide +kernel

/-- One blocker at `π/4 ± w`: the two gaps, `cos² 2β`, the harmonic term, the penalty. -/
def G2 : List ℚ := add [-10000000 / 3] (add (comp F7 [0.785398165, 1]) (comp F7 [0.785398165, -1]))
def Jw : List ℚ := comp jl (smul (1 / 2) (below [1] (comp c6 [0, 4])))
def Dw : List ℚ := comp Dq [0.7853981625, -1]

theorem q1 : pos (below [148330, 0, -150000] (add G2 (smul 2 Jw))) 0 (1 / 100) 17 = true := by decide +kernel
theorem q1' : pos (below [148330, 0, -150000] (add G2 (smul 2 (add Jw Dw)))) 0 (1 / 100) 17 = true := by decide +kernel
theorem q2 : pos (below [145900] (add G2 (smul 2 Jw))) 0.17 (1 / 100) 62 = true := by decide +kernel
theorem q2' : pos (below [145900] (add G2 (smul 2 (add Jw Dw)))) 0.17 (1 / 100) 62 = true := by decide +kernel
theorem raw1 : pos (below [155560] G2) 0 (1 / 50) 40 = true := by decide +kernel

/-- `10⁷ (F t + F (π/4 - t) - F (π/4))`. -/
def I1 : List ℚ := add (comp (smul (-10000000) Fl) [0.7853981625]) (add F7 (comp F7 [0.785398165, -1]))
theorem i1 : pos (below [33000] (add I1 Jq)) 0 (1 / 80) 63 = true := by decide +kernel
theorem i1' : pos (below [33000] (add I1 (add Jq Dq))) 0 (1 / 80) 63 = true := by decide +kernel

/-- `10⁷ (F β + F (π/2 - β) - 1/3)`. -/
def R1 : List ℚ := add [-10000000 / 3] (add F7 (comp F7 [1.57079633, -1]))
theorem r1 : pos (below [100, 430000] R1) 0 (1 / 50) 15 = true := by decide +kernel

end LowOverlap
