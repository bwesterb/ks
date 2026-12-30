import FiveUntouched.LeafB

/-! Boxes checked by the kernel (written by num/gen.py). -/

namespace FiveUntouched
namespace Chk
set_option maxRecDepth 100000

theorem d3H_56 : Dead 3 true (0, 1073741824) (813694976, 817889280) (872415232, 876609536) :=
  runB_sound (by decide) (.x [(1, 0, 7), (1, 1, 7)]) (by kernel_refl)

theorem d3H_57 : Dead 3 true (0, 1073741824) (813694976, 817889280) (876609536, 880803840) :=
  runB_sound (by decide) (.l [(1, 0, 5), (0, 0, 5)]) (by kernel_refl)

theorem d3H_58 : Dead 3 true (0, 1073741824) (817889280, 822083584) (872415232, 880803840) :=
  runB_sound (by decide) (.l [(1, 0, 5), (0, 0, 6)]) (by kernel_refl)

theorem d3H_59 : Dead 3 true (0, 1073741824) (813694976, 822083584) (880803840, 889192448) :=
  runB_sound (by decide) (.l [(1, 0, 5), (0, 0, 5)]) (by kernel_refl)

theorem d3H_60 : Dead 3 true (0, 1073741824) (805306368, 822083584) (889192448, 905969664) :=
  runB_sound (by decide) (.l [(1, 1, 5), (0, 0, 6)]) (by kernel_refl)

theorem d3H_61 : Dead 3 true (0, 1073741824) (822083584, 838860800) (872415232, 905969664) :=
  runB_sound (by decide) (.s 2 (.l [(1, 1, 5), (0, 0, 6)]) (.l [(1, 1, 4)])) (by kernel_refl)

theorem d3H_62 : Dead 3 true (0, 1073741824) (805306368, 838860800) (905969664, 939524096) :=
  runB_sound (by decide) (.l [(1, 0, 5), (0, 0, 5)]) (by kernel_refl)

theorem d3H_63 : Dead 3 true (0, 1073741824) (838860800, 872415232) (872415232, 939524096) :=
  runB_sound (by decide) (.s 2 (.l [(1, 0, 5), (0, 0, 6)]) (.l [(0, 0, 4)])) (by kernel_refl)

theorem d3H_64 : Dead 3 true (0, 1073741824) (872415232, 939524096) (805306368, 939524096) :=
  runB_sound (by decide) (.s 2 (.s 1 (.s 2 (.s 1 (.s 2 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.s 2 (.l [(1, 0, 4)]) (.l [(1, 0, 4)]))) (.s 1 (.s 2 (.s 1 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.l [(1, 1, 4)])) (.s 2 (.l [(1, 1, 4)]) (.l [(1, 1, 4)])))) (.s 2 (.s 1 (.s 2 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.l [(1, 0, 4)])) (.l [(1, 0, 5), (0, 0, 6)]))) (.s 1 (.s 2 (.l [(1, 0, 5), (0, 0, 5)]) (.l [(0, 0, 4)])) (.s 2 (.l [(0, 0, 4)]) (.l [(0, 0, 4)])))) (by kernel_refl)

theorem d3H_65 : Dead 3 true (0, 1073741824) (805306368, 939524096) (939524096, 1073741824) :=
  runB_sound (by decide) (.s 1 (.s 2 (.s 1 (.s 2 (.l [(0, 0, 4)]) (.l [(1, 0, 4)])) (.l [(0, 0, 4)])) (.l [(0, 0, 4)])) (.s 2 (.l [(0, 0, 4)]) (.l [(0, 0, 4)]))) (by kernel_refl)

theorem d3H_66 : Dead 3 true (0, 1073741824) (939524096, 1073741824) (805306368, 1073741824) :=
  runB_sound (by decide) (.s 2 (.s 1 (.s 2 (.s 1 (.s 2 (.s 1 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.l [(1, 0, 5), (0, 0, 5)])) (.s 2 (.l [(1, 0, 4)]) (.l [(1, 0, 5), (0, 0, 5)]))) (.s 1 (.s 2 (.l [(0, 0, 4)]) (.l [(0, 0, 4)])) (.s 2 (.l [(0, 0, 4)]) (.l [(0, 0, 4)])))) (.s 2 (.s 1 (.s 2 (.l [(1, 0, 4)]) (.l [(0, 0, 4)])) (.s 2 (.l [(1, 0, 4)]) (.l [(1, 1, 4)]))) (.s 1 (.l [(0, 0, 4)]) (.l [(0, 0, 4)])))) (.s 1 (.s 2 (.l [(0, 0, 4)]) (.l [(0, 0, 4)])) (.s 2 (.l [(0, 0, 4)]) (.l [(0, 0, 4)])))) (by kernel_refl)

end Chk
end FiveUntouched
