import FiveUntouched.LeafB

/-! Boxes checked by the kernel (written by num/gen.py). -/

namespace FiveUntouched
namespace Chk
set_option maxRecDepth 100000

theorem d2_20 : Dead 2 false (0, 268435456) (805306368, 1073741824) (805306368, 1073741824) :=
  runB_sound (by decide) (.s 0 (.l [(0, 0, 4)]) (.l [(1, 0, 4)])) (by kernel_refl)

theorem d2_21 : Dead 2 false (268435456, 402653184) (536870912, 671088640) (536870912, 805306368) :=
  runB_sound (by decide) (.l [(0, 0, 4)]) (by kernel_refl)

theorem d2_22 : Dead 2 false (268435456, 402653184) (671088640, 805306368) (536870912, 805306368) :=
  runB_sound (by decide) (.l [(0, 0, 4)]) (by kernel_refl)

theorem d2_23 : Dead 2 false (402653184, 469762048) (536870912, 671088640) (536870912, 671088640) :=
  runB_sound (by decide) (.l [(0, 0, 4)]) (by kernel_refl)

theorem d2_24 : Dead 2 false (469762048, 536870912) (536870912, 603979776) (536870912, 671088640) :=
  runB_sound (by decide) (.l [(1, 1, 4)]) (by kernel_refl)

theorem d2_25 : Dead 2 false (469762048, 536870912) (603979776, 671088640) (536870912, 671088640) :=
  runB_sound (by decide) (.l [(0, 0, 4)]) (by kernel_refl)

theorem d2_26 : Dead 2 false (402653184, 536870912) (536870912, 671088640) (671088640, 805306368) :=
  runB_sound (by decide) (.s 0 (.l [(1, 0, 4)]) (.s 1 (.l [(1, 0, 4)]) (.s 2 (.l [(2, 0, 4)]) (.l [(1, 0, 4)])))) (by kernel_refl)

theorem d2_27 : Dead 2 false (402653184, 536870912) (671088640, 805306368) (536870912, 805306368) :=
  runB_sound (by decide) (.l [(0, 0, 4)]) (by kernel_refl)

theorem d2_28 : Dead 2 false (268435456, 536870912) (536870912, 805306368) (805306368, 1073741824) :=
  runB_sound (by decide) (.s 0 (.l [(1, 0, 4)]) (.s 1 (.l [(1, 0, 4)]) (.l [(0, 0, 4)]))) (by kernel_refl)

theorem d2_29 : Dead 2 false (268435456, 402653184) (805306368, 1073741824) (536870912, 805306368) :=
  runB_sound (by decide) (.l [(0, 0, 4)]) (by kernel_refl)

theorem d2_30 : Dead 2 false (402653184, 536870912) (805306368, 939524096) (536870912, 805306368) :=
  runB_sound (by decide) (.l [(0, 0, 4)]) (by kernel_refl)

theorem d2_31 : Dead 2 false (402653184, 536870912) (939524096, 1073741824) (536870912, 805306368) :=
  runB_sound (by decide) (.s 2 (.s 0 (.l [(0, 0, 4)]) (.l [(0, 0, 4)])) (.l [(0, 0, 4)])) (by kernel_refl)

theorem d2_32 : Dead 2 false (268435456, 402653184) (805306368, 1073741824) (805306368, 1073741824) :=
  runB_sound (by decide) (.l [(0, 0, 4)]) (by kernel_refl)

theorem d2_33 : Dead 2 false (402653184, 536870912) (805306368, 939524096) (805306368, 1073741824) :=
  runB_sound (by decide) (.l [(0, 0, 4)]) (by kernel_refl)

theorem d2_34 : Dead 2 false (402653184, 536870912) (939524096, 1073741824) (805306368, 1073741824) :=
  runB_sound (by decide) (.l [(0, 0, 4)]) (by kernel_refl)

theorem d2_35 : Dead 2 false (536870912, 805306368) (0, 536870912) (0, 536870912) :=
  runB_sound (by decide) (.s 1 (.l [(1, 1, 4)]) (.s 2 (.s 0 (.s 1 (.l [(1, 0, 4)]) (.l [(1, 1, 4)])) (.s 1 (.l [(1, 1, 4)]) (.l [(1, 1, 4)]))) (.s 0 (.s 1 (.l [(1, 1, 4)]) (.l [(1, 1, 4)])) (.s 1 (.l [(1, 1, 4)]) (.l [(1, 0, 4)]))))) (by kernel_refl)

theorem d2_36 : Dead 2 false (805306368, 1073741824) (0, 268435456) (0, 536870912) :=
  runB_sound (by decide) (.l [(1, 1, 4)]) (by kernel_refl)

theorem d2_37 : Dead 2 false (805306368, 1073741824) (268435456, 536870912) (0, 268435456) :=
  runB_sound (by decide) (.s 0 (.s 1 (.l [(1, 1, 4)]) (.l [(1, 1, 4)])) (.s 1 (.l [(1, 1, 4)]) (.l [(1, 1, 4)]))) (by kernel_refl)

theorem d2_38 : Dead 2 false (805306368, 939524096) (268435456, 536870912) (268435456, 536870912) :=
  runB_sound (by decide) (.s 1 (.l [(1, 1, 4)]) (.s 2 (.s 0 (.l [(1, 1, 4)]) (.l [(1, 1, 4)])) (.s 0 (.l [(1, 0, 4)]) (.l [(1, 1, 4)])))) (by kernel_refl)

theorem d2_39 : Dead 2 false (939524096, 1073741824) (268435456, 536870912) (268435456, 536870912) :=
  runB_sound (by decide) (.s 1 (.l [(1, 1, 4)]) (.s 2 (.s 0 (.l [(1, 1, 4)]) (.l [(1, 1, 4)])) (.l [(1, 1, 4)]))) (by kernel_refl)

end Chk
end FiveUntouched
