import FiveUntouched.LeafB

/-! Boxes checked by the kernel (written by num/gen.py). -/

namespace FiveUntouched
namespace Chk
set_option maxRecDepth 100000

theorem d3_22 : Dead 3 false (939524096, 1073741824) (402653184, 536870912) (805306368, 1073741824) :=
  runB_sound (by decide) (.s 2 (.s 0 (.s 1 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.s 1 (.l [(1, 0, 4)]) (.l [(1, 0, 4)]))) (.s 0 (.s 1 (.l [(1, 0, 4)]) (.s 2 (.l [(1, 0, 4)]) (.l [(1, 0, 4)]))) (.s 1 (.l [(1, 0, 4)]) (.s 2 (.l [(1, 0, 4)]) (.s 0 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])))))) (by kernel_refl)

theorem d3_23 : Dead 3 false (536870912, 805306368) (536870912, 1073741824) (0, 536870912) :=
  runB_sound (by decide) (.s 1 (.s 2 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.s 2 (.l [(1, 0, 4)]) (.s 0 (.l [(1, 0, 4)]) (.l [(1, 1, 4)])))) (by kernel_refl)

theorem d3_24 : Dead 3 false (805306368, 1073741824) (536870912, 1073741824) (0, 536870912) :=
  runB_sound (by decide) (.s 1 (.s 2 (.l [(1, 0, 4)]) (.s 0 (.l [(1, 0, 4)]) (.l [(1, 1, 4)]))) (.s 2 (.l [(1, 0, 4)]) (.s 0 (.l [(1, 1, 4)]) (.s 1 (.s 2 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.s 2 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])))))) (by kernel_refl)

theorem d3_25 : Dead 3 false (536870912, 805306368) (536870912, 805306368) (536870912, 805306368) :=
  runB_sound (by decide) (.s 0 (.s 1 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.s 1 (.s 2 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.s 2 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])))) (by kernel_refl)

theorem d3_26 : Dead 3 false (536870912, 671088640) (536870912, 805306368) (805306368, 1073741824) :=
  runB_sound (by decide) (.s 1 (.s 2 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.s 2 (.l [(1, 0, 4)]) (.l [(1, 0, 4)]))) (by kernel_refl)

end Chk
end FiveUntouched
