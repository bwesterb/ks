import CaseTrees.Frame
import CaseTrees.EightATables
import CaseTrees.EightBTables

/-! # The tables of the two old sets: calculations of the kernel -/

set_option maxRecDepth 100000

namespace CaseTrees

theorem tablesA : Tables EightA.pat 24 118 EightA.nb EightA.known := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem tablesB : Tables EightB.pat 24 120 EightB.nb EightB.known := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end CaseTrees
