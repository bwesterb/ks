import FiveUntouched.Cert0
import FiveUntouched.Cert0H
import FiveUntouched.Cert1
import FiveUntouched.Cert1H
import FiveUntouched.Cert2
import FiveUntouched.Cert2H
import FiveUntouched.Cert3
import FiveUntouched.Cert3H
import FiveUntouched.Cert4
import FiveUntouched.Cert4H
import FiveUntouched.Reduce1

/-! # One further pair: ten free rays are needed (math-model 024d) -/

namespace FiveUntouched
namespace Chk

theorem checkB : CheckB := by
  refine checkB_of_dead fun ch hch half => ?_
  interval_cases ch <;> cases half
  exacts [dead0, dead0H, dead1, dead1H, dead2, dead2H, dead3, dead3H, dead4, dead4H]

end Chk
end FiveUntouched
