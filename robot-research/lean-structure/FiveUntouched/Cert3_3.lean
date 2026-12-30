import FiveUntouched.LeafB

/-! Boxes checked by the kernel (written by num/gen.py). -/

namespace FiveUntouched
namespace Chk
set_option maxRecDepth 100000

theorem d3_27 : Dead 3 false (671088640, 805306368) (536870912, 805306368) (805306368, 1073741824) :=
  runB_sound (by decide) (.s 1 (.s 2 (.l [(1, 0, 4)]) (.s 0 (.l [(1, 0, 4)]) (.l [(1, 0, 4)]))) (.s 2 (.s 0 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.s 0 (.l [(1, 0, 4)]) (.s 1 (.l [(1, 0, 4)]) (.s 2 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])))))) (by kernel_refl)

theorem d3_28 : Dead 3 false (536870912, 805306368) (805306368, 1073741824) (536870912, 805306368) :=
  runB_sound (by decide) (.s 0 (.s 1 (.l [(1, 0, 4)]) (.s 2 (.l [(1, 0, 4)]) (.l [(1, 0, 4)]))) (.s 1 (.s 2 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.s 2 (.l [(1, 0, 4)]) (.s 0 (.l [(1, 0, 4)]) (.l [(1, 0, 4)]))))) (by kernel_refl)

theorem d3_29 : Dead 3 false (536870912, 671088640) (805306368, 939524096) (805306368, 1073741824) :=
  runB_sound (by decide) (.s 2 (.l [(1, 0, 4)]) (.s 0 (.s 1 (.l [(1, 0, 4)]) (.l [(2, 0, 4)])) (.s 1 (.l [(1, 0, 4)]) (.l [(0, 0, 4)])))) (by kernel_refl)

theorem d3_30 : Dead 3 false (536870912, 671088640) (939524096, 1073741824) (805306368, 1073741824) :=
  runB_sound (by decide) (.s 2 (.l [(1, 0, 4)]) (.s 0 (.l [(0, 0, 4)]) (.s 1 (.l [(0, 0, 4)]) (.l [(0, 0, 4)])))) (by kernel_refl)

theorem d3_31 : Dead 3 false (671088640, 805306368) (805306368, 939524096) (805306368, 939524096) :=
  runB_sound (by decide) (.s 0 (.l [(1, 0, 4)]) (.s 1 (.l [(1, 0, 4)]) (.l [(1, 0, 4)]))) (by kernel_refl)

end Chk
end FiveUntouched
