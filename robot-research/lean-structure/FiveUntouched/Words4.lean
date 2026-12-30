import FiveUntouched.BoxB

/-! The list of words in chart 4, written out, with the kernel check that nothing is missing. -/

namespace FiveUntouched
namespace Chk

set_option maxRecDepth 100000 in
def wl4 : List (List (List Wd)) := eval% mkW 4 1
set_option maxRecDepth 100000 in
theorem wl4_eq : wl4 = mkW 4 1 := by kernel_refl

end Chk
end FiveUntouched
