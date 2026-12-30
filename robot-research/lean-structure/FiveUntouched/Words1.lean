import FiveUntouched.BoxB

/-! The list of words in chart 1, written out, with the kernel check that nothing is missing. -/

namespace FiveUntouched
namespace Chk

set_option maxRecDepth 100000 in
def wl1 : List (List (List Wd)) := eval% mkW 1 0
set_option maxRecDepth 100000 in
theorem wl1_eq : wl1 = mkW 1 0 := by kernel_refl

end Chk
end FiveUntouched
