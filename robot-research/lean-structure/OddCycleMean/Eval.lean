import OddCycleMean.Data

/-! # The certificate is correct (kernel computation) -/

namespace OddCycleMean

theorem cells_eq : cells = (List.range 144).map fun t => mo (t / 6) (t % 6) := by decide +kernel

theorem check1 : chk cells root1 ⟨0, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩ 0 1024 0 1024 1024 1024 (-1024) 1024 0 2048 = true := by decide +kernel

theorem check2 : chk cells root2 ⟨0, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩ 1024 1024 0 1024 0 1024 (-1024) 1024 0 2048 = true := by decide +kernel

end OddCycleMean
