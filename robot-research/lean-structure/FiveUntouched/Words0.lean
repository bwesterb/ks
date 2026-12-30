import FiveUntouched.BoxB

/-! The list of words in chart 0, written out, with the kernel check that nothing is missing. -/

namespace FiveUntouched
namespace Chk

set_option maxRecDepth 100000 in
def wl0 : List (List (List Wd)) := eval% mkW 0 2
set_option maxRecDepth 100000 in
theorem wl0_eq : wl0 = mkW 0 2 := by kernel_refl

end Chk
end FiveUntouched
