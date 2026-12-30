import FiveUntouched.LeafB

/-! Boxes checked by the kernel (written by num/gen.py). -/

namespace FiveUntouched
namespace Chk
set_option maxRecDepth 100000

theorem d2_0 : Dead 2 false (0, 536870912) (0, 536870912) (0, 536870912) :=
  runB_sound (by decide) (.s 0 (.s 1 (.l [(1, 1, 4)]) (.s 2 (.l [(1, 1, 4)]) (.s 0 (.l [(1, 1, 4)]) (.l [(1, 1, 4)])))) (.s 1 (.l [(1, 1, 4)]) (.s 2 (.l [(1, 1, 4)]) (.s 0 (.l [(1, 1, 4)]) (.s 1 (.l [(1, 1, 4)]) (.s 2 (.l [(1, 1, 4)]) (.l [(1, 1, 4)]))))))) (by kernel_refl)

theorem d2_1 : Dead 2 false (0, 268435456) (0, 536870912) (536870912, 1073741824) :=
  runB_sound (by decide) (.s 1 (.l [(1, 1, 4)]) (.s 2 (.s 0 (.l [(1, 1, 4)]) (.l [(1, 1, 4)])) (.l [(1, 0, 4)]))) (by kernel_refl)

theorem d2_2 : Dead 2 false (268435456, 536870912) (0, 536870912) (536870912, 1073741824) :=
  runB_sound (by decide) (.s 1 (.l [(1, 1, 4)]) (.s 2 (.s 0 (.s 1 (.l [(1, 1, 4)]) (.s 2 (.l [(1, 1, 4)]) (.l [(1, 0, 4)]))) (.s 1 (.l [(1, 1, 4)]) (.s 2 (.l [(2, 0, 4)]) (.s 0 (.l [(1, 0, 4)]) (.l [(2, 0, 4)]))))) (.s 0 (.l [(1, 0, 4)]) (.s 1 (.l [(1, 0, 4)]) (.l [(1, 0, 4)]))))) (by kernel_refl)

theorem d2_3 : Dead 2 false (0, 268435456) (536870912, 805306368) (0, 268435456) :=
  runB_sound (by decide) (.s 0 (.l [(1, 1, 4)]) (.l [(1, 1, 4)])) (by kernel_refl)

theorem d2_4 : Dead 2 false (0, 134217728) (536870912, 805306368) (268435456, 536870912) :=
  runB_sound (by decide) (.l [(1, 1, 4)]) (by kernel_refl)

theorem d2_5 : Dead 2 false (134217728, 268435456) (536870912, 805306368) (268435456, 536870912) :=
  runB_sound (by decide) (.l [(0, 0, 4)]) (by kernel_refl)

theorem d2_6 : Dead 2 false (0, 134217728) (805306368, 1073741824) (0, 268435456) :=
  runB_sound (by decide) (.l [(1, 1, 4)]) (by kernel_refl)

theorem d2_7 : Dead 2 false (134217728, 268435456) (805306368, 1073741824) (0, 268435456) :=
  runB_sound (by decide) (.l [(0, 0, 4)]) (by kernel_refl)

theorem d2_8 : Dead 2 false (0, 268435456) (805306368, 1073741824) (268435456, 536870912) :=
  runB_sound (by decide) (.l [(0, 0, 4)]) (by kernel_refl)

theorem d2_9 : Dead 2 false (268435456, 536870912) (536870912, 805306368) (0, 268435456) :=
  runB_sound (by decide) (.s 0 (.s 1 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.s 1 (.l [(1, 1, 4)]) (.s 2 (.l [(1, 1, 4)]) (.l [(1, 0, 4)])))) (by kernel_refl)

theorem d2_10 : Dead 2 false (268435456, 402653184) (536870912, 671088640) (268435456, 536870912) :=
  runB_sound (by decide) (.s 2 (.s 0 (.l [(1, 1, 4)]) (.l [(1, 1, 4)])) (.l [(1, 1, 4)])) (by kernel_refl)

theorem d2_11 : Dead 2 false (268435456, 402653184) (671088640, 805306368) (268435456, 536870912) :=
  runB_sound (by decide) (.l [(0, 0, 4)]) (by kernel_refl)

theorem d2_12 : Dead 2 false (402653184, 536870912) (536870912, 805306368) (268435456, 536870912) :=
  runB_sound (by decide) (.s 1 (.l [(1, 1, 4)]) (.s 2 (.l [(1, 0, 4)]) (.l [(0, 0, 4)]))) (by kernel_refl)

theorem d2_13 : Dead 2 false (268435456, 536870912) (805306368, 1073741824) (0, 268435456) :=
  runB_sound (by decide) (.s 0 (.l [(1, 0, 4)]) (.s 1 (.s 2 (.s 0 (.l [(1, 0, 4)]) (.s 1 (.l [(1, 0, 4)]) (.s 2 (.s 0 (.l [(0, 0, 4)]) (.l [(0, 0, 4)])) (.l [(1, 0, 4)])))) (.l [(1, 0, 4)])) (.s 2 (.s 0 (.l [(1, 0, 4)]) (.s 1 (.l [(0, 0, 4)]) (.l [(0, 0, 4)]))) (.l [(1, 0, 4)])))) (by kernel_refl)

theorem d2_14 : Dead 2 false (268435456, 402653184) (805306368, 1073741824) (268435456, 536870912) :=
  runB_sound (by decide) (.l [(0, 0, 4)]) (by kernel_refl)

theorem d2_15 : Dead 2 false (402653184, 536870912) (805306368, 1073741824) (268435456, 536870912) :=
  runB_sound (by decide) (.s 1 (.s 2 (.l [(1, 0, 4)]) (.s 0 (.l [(0, 0, 4)]) (.l [(0, 0, 4)]))) (.s 2 (.l [(1, 0, 4)]) (.s 0 (.l [(0, 0, 4)]) (.l [(0, 0, 4)])))) (by kernel_refl)

theorem d2_16 : Dead 2 false (0, 268435456) (536870912, 805306368) (536870912, 805306368) :=
  runB_sound (by decide) (.s 0 (.l [(0, 0, 4)]) (.l [(1, 0, 4)])) (by kernel_refl)

theorem d2_17 : Dead 2 false (0, 268435456) (536870912, 805306368) (805306368, 1073741824) :=
  runB_sound (by decide) (.l [(1, 0, 4)]) (by kernel_refl)

theorem d2_18 : Dead 2 false (0, 134217728) (805306368, 1073741824) (536870912, 805306368) :=
  runB_sound (by decide) (.l [(0, 0, 4)]) (by kernel_refl)

theorem d2_19 : Dead 2 false (134217728, 268435456) (805306368, 1073741824) (536870912, 805306368) :=
  runB_sound (by decide) (.l [(0, 0, 4)]) (by kernel_refl)

end Chk
end FiveUntouched
