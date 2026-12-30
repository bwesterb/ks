import FiveUntouched.LeafB

/-! Boxes checked by the kernel (written by num/gen.py). -/

namespace FiveUntouched
namespace Chk
set_option maxRecDepth 100000

theorem d1_71 : Dead 1 false (1006632960, 1073741824) (939524096, 1006632960) (671088640, 738197504) :=
  runB_sound (by decide) (.s 0 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (by kernel_refl)

theorem d1_72 : Dead 1 false (1006632960, 1073741824) (939524096, 1006632960) (738197504, 805306368) :=
  runB_sound (by decide) (.s 0 (.l [(1, 0, 4)]) (.l [(2, 0, 4)])) (by kernel_refl)

theorem d1_73 : Dead 1 false (1006632960, 1073741824) (1006632960, 1073741824) (671088640, 805306368) :=
  runB_sound (by decide) (.s 2 (.s 0 (.s 1 (.l [(2, 0, 4)]) (.l [(2, 0, 4)])) (.l [(2, 0, 4)])) (.s 0 (.l [(2, 0, 4)]) (.l [(2, 0, 4)]))) (by kernel_refl)

theorem d1_74 : Dead 1 false (805306368, 939524096) (805306368, 939524096) (805306368, 939524096) :=
  runB_sound (by decide) (.s 0 (.s 1 (.l [(1, 0, 4)]) (.s 2 (.s 0 (.l [(0, 0, 4)]) (.l [(1, 0, 4)])) (.l [(1, 0, 4)]))) (.s 1 (.l [(1, 0, 4)]) (.s 2 (.s 0 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.s 0 (.l [(1, 0, 4)]) (.l [(0, 0, 4)]))))) (by kernel_refl)

theorem d1_75 : Dead 1 false (805306368, 939524096) (805306368, 939524096) (939524096, 1073741824) :=
  runB_sound (by decide) (.s 0 (.s 1 (.l [(1, 0, 4)]) (.s 2 (.l [(1, 0, 4)]) (.l [(0, 0, 4)]))) (.s 1 (.l [(1, 0, 4)]) (.s 2 (.l [(0, 0, 4)]) (.s 0 (.l [(0, 0, 4)]) (.l [(0, 0, 4)]))))) (by kernel_refl)

theorem d1_76 : Dead 1 false (805306368, 872415232) (939524096, 1073741824) (805306368, 939524096) :=
  runB_sound (by decide) (.s 1 (.s 2 (.l [(0, 0, 4)]) (.l [(0, 0, 4)])) (.s 2 (.l [(0, 0, 4)]) (.s 0 (.l [(0, 0, 4)]) (.l [(0, 0, 4)])))) (by kernel_refl)

end Chk
end FiveUntouched
