import FiveUntouched.LeafB

/-! Boxes checked by the kernel (written by num/gen.py). -/

namespace FiveUntouched
namespace Chk
set_option maxRecDepth 100000

theorem d0_50 : Dead 0 false (838860800, 872415232) (872415232, 939524096) (671088640, 738197504) :=
  runB_sound (by decide) (.s 1 (.l [(1, 0, 4)]) (.s 2 (.l [(1, 0, 5), (2, 1, 5)]) (.l [(1, 0, 5), (2, 1, 5)]))) (by kernel_refl)

theorem d0_51 : Dead 0 false (805306368, 838860800) (872415232, 939524096) (738197504, 805306368) :=
  runB_sound (by decide) (.s 1 (.l [(1, 0, 4)]) (.s 2 (.l [(1, 0, 5), (2, 1, 5)]) (.l [(1, 0, 5), (2, 1, 5)]))) (by kernel_refl)

theorem d0_52 : Dead 0 false (838860800, 872415232) (872415232, 939524096) (738197504, 805306368) :=
  runB_sound (by decide) (.s 1 (.l [(1, 0, 4)]) (.s 2 (.l [(1, 0, 5), (2, 1, 5)]) (.l [(1, 0, 5), (2, 1, 5)]))) (by kernel_refl)

theorem d0_53 : Dead 0 false (872415232, 939524096) (805306368, 872415232) (671088640, 805306368) :=
  runB_sound (by decide) (.l [(1, 0, 4)]) (by kernel_refl)

theorem d0_54 : Dead 0 false (872415232, 905969664) (872415232, 939524096) (671088640, 738197504) :=
  runB_sound (by decide) (.s 1 (.s 2 (.l [(0, 0, 5), (2, 1, 5)]) (.l [(0, 0, 5), (2, 1, 5)])) (.s 2 (.l [(0, 0, 5), (2, 1, 5)]) (.l [(1, 0, 5), (2, 1, 5)]))) (by kernel_refl)

theorem d0_55 : Dead 0 false (905969664, 939524096) (872415232, 939524096) (671088640, 738197504) :=
  runB_sound (by decide) (.s 1 (.s 2 (.l [(1, 0, 5), (2, 1, 5)]) (.l [(1, 0, 5), (2, 1, 5)])) (.l [(2, 1, 4)])) (by kernel_refl)

end Chk
end FiveUntouched
