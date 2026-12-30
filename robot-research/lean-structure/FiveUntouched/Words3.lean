import FiveUntouched.BoxB

/-! The list of words in chart 3, written out, with the kernel check that nothing is missing. -/

namespace FiveUntouched
namespace Chk

set_option maxRecDepth 100000 in
def wl3 : List (List (List Wd)) := eval% mkW 3 1
set_option maxRecDepth 100000 in
theorem wl3_eq : wl3 = mkW 3 1 := by kernel_refl

end Chk
end FiveUntouched
