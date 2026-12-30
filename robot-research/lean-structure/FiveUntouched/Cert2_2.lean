import FiveUntouched.LeafB

/-! Boxes checked by the kernel (written by num/gen.py). -/

namespace FiveUntouched
namespace Chk
set_option maxRecDepth 100000

theorem d2_40 : Dead 2 false (536870912, 805306368) (0, 268435456) (536870912, 1073741824) :=
  runB_sound (by decide) (.s 2 (.l [(1, 1, 4)]) (.s 0 (.l [(1, 1, 4)]) (.l [(1, 0, 4)]))) (by kernel_refl)

theorem d2_41 : Dead 2 false (536870912, 671088640) (268435456, 536870912) (536870912, 805306368) :=
  runB_sound (by decide) (.s 1 (.l [(1, 1, 4)]) (.s 2 (.s 0 (.l [(1, 1, 4)]) (.l [(1, 1, 4)])) (.l [(1, 1, 4)]))) (by kernel_refl)

theorem d2_42 : Dead 2 false (671088640, 805306368) (268435456, 536870912) (536870912, 805306368) :=
  runB_sound (by decide) (.s 1 (.l [(1, 1, 4)]) (.s 2 (.l [(1, 1, 4)]) (.s 0 (.l [(1, 1, 4)]) (.l [(1, 1, 4)])))) (by kernel_refl)

theorem d2_43 : Dead 2 false (536870912, 671088640) (268435456, 536870912) (805306368, 1073741824) :=
  runB_sound (by decide) (.s 1 (.l [(1, 0, 4)]) (.s 2 (.s 0 (.l [(2, 0, 4)]) (.l [(1, 0, 4)])) (.l [(1, 0, 4)]))) (by kernel_refl)

theorem d2_44 : Dead 2 false (671088640, 805306368) (268435456, 402653184) (805306368, 1073741824) :=
  runB_sound (by decide) (.s 2 (.l [(1, 1, 4)]) (.l [(1, 0, 4)])) (by kernel_refl)

theorem d2_45 : Dead 2 false (671088640, 805306368) (402653184, 536870912) (805306368, 1073741824) :=
  runB_sound (by decide) (.s 2 (.s 0 (.s 1 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.s 1 (.l [(1, 1, 4)]) (.s 2 (.s 0 (.l [(1, 0, 4)]) (.l [(1, 1, 4)])) (.l [(1, 0, 4)])))) (.s 0 (.s 1 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.l [(1, 0, 4)]))) (by kernel_refl)

theorem d2_46 : Dead 2 false (805306368, 1073741824) (0, 268435456) (536870912, 1073741824) :=
  runB_sound (by decide) (.s 2 (.s 0 (.l [(1, 1, 4)]) (.s 1 (.l [(1, 1, 4)]) (.l [(1, 1, 4)]))) (.s 0 (.s 1 (.l [(1, 1, 4)]) (.l [(1, 1, 4)])) (.s 1 (.l [(1, 1, 4)]) (.l [(1, 1, 4)])))) (by kernel_refl)

theorem d2_47 : Dead 2 false (805306368, 939524096) (268435456, 402653184) (536870912, 805306368) :=
  runB_sound (by decide) (.l [(1, 1, 4)]) (by kernel_refl)

end Chk
end FiveUntouched
