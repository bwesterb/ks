import FiveUntouched.LeafB

/-! Boxes checked by the kernel (written by num/gen.py). -/

namespace FiveUntouched
namespace Chk
set_option maxRecDepth 100000

theorem d1_77 : Dead 1 false (872415232, 939524096) (939524096, 1073741824) (805306368, 939524096) :=
  runB_sound (by decide) (.s 1 (.s 2 (.s 0 (.l [(1, 0, 4)]) (.l [(0, 0, 4)])) (.l [(0, 0, 4)])) (.l [(0, 0, 4)])) (by kernel_refl)

theorem d1_78 : Dead 1 false (805306368, 872415232) (939524096, 1006632960) (939524096, 1073741824) :=
  runB_sound (by decide) (.s 2 (.l [(0, 0, 4)]) (.s 0 (.s 1 (.l [(1, 0, 4)]) (.l [(0, 0, 4)])) (.l [(0, 0, 4)]))) (by kernel_refl)

theorem d1_79 : Dead 1 false (805306368, 872415232) (1006632960, 1073741824) (939524096, 1006632960) :=
  runB_sound (by decide) (.s 0 (.l [(0, 0, 4)]) (.l [(0, 0, 4)])) (by kernel_refl)

theorem d1_80 : Dead 1 false (805306368, 838860800) (1006632960, 1040187392) (1006632960, 1073741824) :=
  runB_sound (by decide) (.s 2 (.l [(0, 0, 4)]) (.l [(1, 0, 5), (0, 1, 5)])) (by kernel_refl)

theorem d1_81 : Dead 1 false (805306368, 838860800) (1040187392, 1073741824) (1006632960, 1040187392) :=
  runB_sound (by decide) (.l [(0, 0, 4)]) (by kernel_refl)

theorem d1_82 : Dead 1 false (805306368, 838860800) (1040187392, 1073741824) (1040187392, 1073741824) :=
  runB_sound (by decide) (.l [(1, 0, 5), (0, 1, 5)]) (by kernel_refl)

theorem d1_83 : Dead 1 false (838860800, 872415232) (1006632960, 1073741824) (1006632960, 1073741824) :=
  runB_sound (by decide) (.s 1 (.l [(0, 0, 4)]) (.s 2 (.l [(0, 0, 4)]) (.l [(0, 0, 4)]))) (by kernel_refl)

theorem d1_84 : Dead 1 false (872415232, 939524096) (939524096, 1073741824) (939524096, 1073741824) :=
  runB_sound (by decide) (.s 1 (.s 2 (.s 0 (.l [(0, 0, 4)]) (.l [(0, 0, 4)])) (.s 0 (.l [(0, 0, 4)]) (.l [(0, 1, 4)]))) (.s 2 (.l [(0, 0, 4)]) (.s 0 (.l [(0, 0, 4)]) (.l [(0, 1, 4)])))) (by kernel_refl)

end Chk
end FiveUntouched
