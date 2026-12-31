import FiveMoreRays.Pairs
import FiveMoreRays.Data

/-! # The finite facts about the four starting systems -/

set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 4000
set_option maxRecDepth 100000

namespace FiveMoreRays.Machine

/-! ### The system A -/

/-- The exact data of the system A. -/
def daA : Data := ⟨2, coA, axA, rtA⟩

theorem dataOKA : DataOK syA daA := by constructor <;> decide +kernel
theorem syOKA : SyOK syA daA.adj := by constructor <;> decide +kernel
theorem startOKA : StartOK syA daA startA openPairsA firstPairsA sameA := by constructor <;> decide +kernel
theorem pairsOKA : PairsOK syA := by constructor <;> decide +kernel

/-! ### The system B -/

/-- The exact data of the system B. -/
def daB : Data := ⟨2, coB, axB, rtB⟩

theorem dataOKB : DataOK syB daB := by constructor <;> decide +kernel
theorem syOKB : SyOK syB daB.adj := by constructor <;> decide +kernel
theorem startOKB : StartOK syB daB startB openPairsB firstPairsB sameB := by constructor <;> decide +kernel
theorem pairsOKB : PairsOK syB := by constructor <;> decide +kernel

/-! ### The system C -/

/-- The exact data of the system C. -/
def daC : Data := ⟨5, coC, axC, rtC⟩

theorem dataOKC : DataOK syC daC := by constructor <;> decide +kernel
theorem syOKC : SyOK syC daC.adj := by constructor <;> decide +kernel
theorem startOKC : StartOK syC daC startC openPairsC firstPairsC sameC := by constructor <;> decide +kernel
theorem pairsOKC : PairsOK syC := by constructor <;> decide +kernel

/-! ### The system D -/

/-- The exact data of the system D. -/
def daD : Data := ⟨13, coD, axD, rtD⟩

theorem dataOKD : DataOK syD daD := by constructor <;> decide +kernel
theorem syOKD : SyOK syD daD.adj := by constructor <;> decide +kernel
theorem startOKD : StartOK syD daD startD openPairsD firstPairsD sameD := by constructor <;> decide +kernel
theorem pairsOKD : PairsOK syD := by constructor <;> decide +kernel

end FiveMoreRays.Machine
