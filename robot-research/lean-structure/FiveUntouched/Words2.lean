import FiveUntouched.BoxB

/-! The list of words in chart 2, written out, with the kernel check that nothing is missing. -/

namespace FiveUntouched
namespace Chk

set_option maxRecDepth 100000 in
def wl2 : List (List (List Wd)) := eval% mkW 2 1
set_option maxRecDepth 100000 in
theorem wl2_eq : wl2 = mkW 2 1 := by kernel_refl

end Chk
end FiveUntouched
