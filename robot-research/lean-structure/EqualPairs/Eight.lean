import EqualPairs.Rigid
import EqualPairs.Chart5
import EqualPairs.Chart6
import EqualPairs.Chart7
import EqualPairs.Chart8
import EqualPairs.Chart9
import EqualPairs.Chart10
import EqualPairs.Chart11
import EqualPairs.Chart16

/-!
# The eight configurations are unique (057zzbd, section 2)

READ THIS.  `good5` … `good16`: the kernel checks the certificates.  `eightRigid`: real rays with the right angles of one of the eight lists are that configuration.
-/

open ParityBlocks

namespace EqualPairs

set_option maxRecDepth 100000

local macro "six_none" : tactic => `(tactic| exact fun _ _ h => by cases h)
local macro "good" p:tactic "end" : tactic => `(tactic| exact ⟨by decide +kernel, by decide +kernel, ⟨rfl, rfl, rfl, rfl, rfl⟩, by { $p:tactic }, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩)

theorem good5 : chart5.Good list5 := by good (intro t b h; cases h; exact ⟨by decide +kernel, by decide +kernel, rfl⟩) end
theorem good6 : chart6.Good list6 := by good six_none end
theorem good7 : chart7.Good list7 := by good six_none end
theorem good8 : chart8.Good list8 := by good (intro t b h; cases h; exact ⟨by decide +kernel, by decide +kernel, rfl⟩) end
theorem good9 : chart9.Good list9 := by good six_none end
theorem good10 : chart10.Good list10 := by good six_none end
theorem good11 : chart11.Good list11 := by good six_none end
theorem good16 : chart16.Good list16 := by good (intro t b h; cases h; exact ⟨by decide +kernel, by decide +kernel, rfl⟩) end

/-- **Uniqueness of all eight**, without hypotheses. -/
theorem eightRigid : ∀ i, Rigid (config i)
  | 0 => rigid good5 (eightExist 0).2 (checked 0).loop
  | 1 => rigid good6 (eightExist 1).2 (checked 1).loop
  | 2 => rigid good7 (eightExist 2).2 (checked 2).loop
  | 3 => rigid good8 (eightExist 3).2 (checked 3).loop
  | 4 => rigid good9 (eightExist 4).2 (checked 4).loop
  | 5 => rigid good10 (eightExist 5).2 (checked 5).loop
  | 6 => rigid good11 (eightExist 6).2 (checked 6).loop
  | 7 => rigid good16 (eightExist 7).2 (checked 7).loop

end EqualPairs
