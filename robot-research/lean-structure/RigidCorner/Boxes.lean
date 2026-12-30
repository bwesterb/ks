import RigidCorner.Enclose

/-! # The three kernel computations -/

namespace RigidCorner.Enclose

theorem runAG : chk AG 24 0 [⟨0, sc⟩, ⟨0, sc⟩] = true := by decide +kernel
theorem runBC : chk BC 18 0 [⟨0, 10370000⟩] = true := by decide +kernel
theorem runBG : chk BG 20 0 [⟨0, sc⟩] = true := by decide +kernel

end RigidCorner.Enclose
