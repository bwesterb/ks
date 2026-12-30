import FiveUntouched.LeafB

/-! Boxes checked by the kernel (written by num/gen.py). -/

namespace FiveUntouched
namespace Chk
set_option maxRecDepth 100000

theorem d4H_0 : Dead 4 true (0, 1073741824) (0, 536870912) (0, 1073741824) :=
  runB_sound (by decide) (.s 2 (.l [(1, 0, 4)]) (.s 1 (.l [(1, 0, 4)]) (.s 2 (.l [(1, 0, 4)]) (.s 1 (.l [(1, 0, 4)]) (.s 2 (.l [(1, 0, 4)]) (.s 1 (.l [(1, 0, 4)]) (.l [(1, 0, 4)]))))))) (by kernel_refl)

theorem d4H_1 : Dead 4 true (0, 1073741824) (536870912, 1073741824) (0, 536870912) :=
  runB_sound (by decide) (.s 1 (.s 2 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.s 2 (.l [(1, 0, 4)]) (.s 1 (.l [(1, 0, 4)]) (.s 2 (.l [(1, 0, 4)]) (.l [(1, 0, 4)]))))) (by kernel_refl)

theorem d4H_2 : Dead 4 true (0, 1073741824) (536870912, 805306368) (536870912, 1073741824) :=
  runB_sound (by decide) (.s 2 (.s 1 (.s 2 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.s 2 (.l [(1, 0, 4)]) (.l [(1, 0, 4)]))) (.s 1 (.s 2 (.s 1 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.l [(1, 0, 4)])) (.s 2 (.l [(1, 0, 4)]) (.s 1 (.l [(1, 0, 4)]) (.s 2 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])))))) (by kernel_refl)

theorem d4H_3 : Dead 4 true (0, 1073741824) (805306368, 1073741824) (536870912, 805306368) :=
  runB_sound (by decide) (.s 1 (.s 2 (.l [(1, 0, 4)]) (.s 1 (.l [(1, 0, 4)]) (.l [(1, 0, 4)]))) (.s 2 (.s 1 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.s 1 (.s 2 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.s 2 (.l [(1, 0, 4)]) (.s 1 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])))))) (by kernel_refl)

theorem d4H_4 : Dead 4 true (0, 1073741824) (805306368, 939524096) (805306368, 1073741824) :=
  runB_sound (by decide) (.s 2 (.s 1 (.s 2 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.s 2 (.l [(1, 0, 4)]) (.l [(1, 0, 5), (0, 0, 6)]))) (.s 1 (.s 2 (.l [(1, 0, 4)]) (.l [(0, 0, 4)])) (.s 2 (.l [(0, 0, 4)]) (.l [(0, 0, 4)])))) (by kernel_refl)

theorem d4H_5 : Dead 4 true (0, 1073741824) (939524096, 1006632960) (805306368, 939524096) :=
  runB_sound (by decide) (.s 2 (.s 1 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.l [(1, 0, 5), (0, 0, 5)])) (by kernel_refl)

theorem d4H_6 : Dead 4 true (0, 1073741824) (1006632960, 1073741824) (805306368, 939524096) :=
  runB_sound (by decide) (.s 2 (.l [(1, 0, 5), (0, 0, 6)]) (.l [(1, 0, 5), (1, 1, 5)])) (by kernel_refl)

theorem d4H_7 : Dead 4 true (0, 1073741824) (939524096, 1073741824) (939524096, 1073741824) :=
  runB_sound (by decide) (.s 1 (.s 2 (.l [(0, 0, 4)]) (.l [(0, 0, 4)])) (.s 2 (.l [(0, 0, 4)]) (.l [(0, 0, 4)]))) (by kernel_refl)

end Chk
end FiveUntouched
