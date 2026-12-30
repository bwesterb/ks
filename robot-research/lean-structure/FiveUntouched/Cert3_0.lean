import FiveUntouched.LeafB

/-! Boxes checked by the kernel (written by num/gen.py). -/

namespace FiveUntouched
namespace Chk
set_option maxRecDepth 100000

theorem d3_0 : Dead 3 false (0, 536870912) (0, 536870912) (0, 536870912) :=
  runB_sound (by decide) (.l [(1, 1, 4)]) (by kernel_refl)

theorem d3_1 : Dead 3 false (0, 268435456) (0, 536870912) (536870912, 1073741824) :=
  runB_sound (by decide) (.s 1 (.l [(1, 1, 4)]) (.s 2 (.l [(1, 1, 4)]) (.l [(1, 0, 4)]))) (by kernel_refl)

theorem d3_2 : Dead 3 false (268435456, 536870912) (0, 536870912) (536870912, 1073741824) :=
  runB_sound (by decide) (.s 1 (.l [(1, 1, 4)]) (.s 2 (.l [(1, 0, 4)]) (.s 0 (.l [(1, 0, 4)]) (.s 1 (.l [(1, 0, 4)]) (.l [(1, 0, 4)]))))) (by kernel_refl)

theorem d3_3 : Dead 3 false (0, 536870912) (536870912, 1073741824) (0, 536870912) :=
  runB_sound (by decide) (.s 0 (.s 1 (.l [(1, 1, 4)]) (.l [(1, 0, 4)])) (.s 1 (.l [(1, 0, 4)]) (.l [(1, 0, 4)]))) (by kernel_refl)

theorem d3_4 : Dead 3 false (0, 268435456) (536870912, 1073741824) (536870912, 1073741824) :=
  runB_sound (by decide) (.s 1 (.s 2 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.s 2 (.l [(1, 0, 4)]) (.s 0 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])))) (by kernel_refl)

theorem d3_5 : Dead 3 false (268435456, 536870912) (536870912, 805306368) (536870912, 1073741824) :=
  runB_sound (by decide) (.s 2 (.l [(1, 0, 4)]) (.s 0 (.l [(1, 0, 4)]) (.s 1 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])))) (by kernel_refl)

theorem d3_6 : Dead 3 false (268435456, 536870912) (805306368, 1073741824) (536870912, 805306368) :=
  runB_sound (by decide) (.s 0 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (by kernel_refl)

theorem d3_7 : Dead 3 false (268435456, 402653184) (805306368, 939524096) (805306368, 1073741824) :=
  runB_sound (by decide) (.s 2 (.l [(1, 0, 4)]) (.s 0 (.l [(1, 0, 4)]) (.l [(1, 0, 4)]))) (by kernel_refl)

theorem d3_8 : Dead 3 false (268435456, 402653184) (939524096, 1073741824) (805306368, 939524096) :=
  runB_sound (by decide) (.l [(1, 0, 4)]) (by kernel_refl)

theorem d3_9 : Dead 3 false (268435456, 335544320) (939524096, 1073741824) (939524096, 1073741824) :=
  runB_sound (by decide) (.l [(1, 0, 4)]) (by kernel_refl)

theorem d3_10 : Dead 3 false (335544320, 402653184) (939524096, 1073741824) (939524096, 1073741824) :=
  runB_sound (by decide) (.l [(0, 0, 4)]) (by kernel_refl)

theorem d3_11 : Dead 3 false (402653184, 536870912) (805306368, 939524096) (805306368, 1073741824) :=
  runB_sound (by decide) (.s 2 (.l [(1, 0, 4)]) (.s 0 (.s 1 (.l [(1, 0, 4)]) (.l [(2, 0, 4)])) (.s 1 (.l [(1, 0, 4)]) (.l [(2, 0, 4)])))) (by kernel_refl)

theorem d3_12 : Dead 3 false (402653184, 536870912) (939524096, 1073741824) (805306368, 939524096) :=
  runB_sound (by decide) (.l [(1, 0, 4)]) (by kernel_refl)

theorem d3_13 : Dead 3 false (402653184, 536870912) (939524096, 1073741824) (939524096, 1073741824) :=
  runB_sound (by decide) (.l [(0, 0, 4)]) (by kernel_refl)

theorem d3_14 : Dead 3 false (536870912, 1073741824) (0, 536870912) (0, 536870912) :=
  runB_sound (by decide) (.s 0 (.l [(1, 1, 4)]) (.l [(1, 1, 4)])) (by kernel_refl)

theorem d3_15 : Dead 3 false (536870912, 805306368) (0, 268435456) (536870912, 1073741824) :=
  runB_sound (by decide) (.s 2 (.l [(1, 1, 4)]) (.s 0 (.l [(1, 1, 4)]) (.s 1 (.l [(1, 1, 4)]) (.l [(1, 1, 4)])))) (by kernel_refl)

end Chk
end FiveUntouched
