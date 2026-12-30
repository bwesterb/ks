import FiveUntouched.LeafB

/-! Boxes checked by the kernel (written by num/gen.py). -/

namespace FiveUntouched
namespace Chk
set_option maxRecDepth 100000

theorem d3H_44 : Dead 3 true (0, 1073741824) (826277888, 830472192) (864026624, 868220928) :=
  runB_sound (by decide) (.x [(1, 0, 7), (1, 1, 7)]) (by kernel_refl)

theorem d3H_45 : Dead 3 true (0, 1073741824) (826277888, 830472192) (868220928, 872415232) :=
  runB_sound (by decide) (.l [(1, 1, 4)]) (by kernel_refl)

theorem d3H_46 : Dead 3 true (0, 1073741824) (830472192, 834666496) (855638016, 859832320) :=
  runB_sound (by decide) (.l [(1, 0, 4)]) (by kernel_refl)

theorem d3H_47 : Dead 3 true (0, 1073741824) (830472192, 834666496) (859832320, 864026624) :=
  runB_sound (by decide) (.x [(1, 0, 7), (1, 1, 7)]) (by kernel_refl)

theorem d3H_48 : Dead 3 true (0, 1073741824) (834666496, 838860800) (855638016, 864026624) :=
  runB_sound (by decide) (.s 2 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (by kernel_refl)

theorem d3H_49 : Dead 3 true (0, 1073741824) (830472192, 838860800) (864026624, 872415232) :=
  runB_sound (by decide) (.s 1 (.s 2 (.l [(1, 1, 4)]) (.l [(1, 1, 4)])) (.l [(1, 1, 4)])) (by kernel_refl)

theorem d3H_50 : Dead 3 true (0, 1073741824) (838860800, 872415232) (805306368, 872415232) :=
  runB_sound (by decide) (.s 2 (.s 1 (.l [(1, 0, 5), (0, 0, 6)]) (.s 2 (.l [(0, 0, 4)]) (.l [(1, 0, 4)]))) (.s 1 (.s 2 (.s 1 (.s 2 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.s 2 (.l [(1, 0, 4)]) (.l [(1, 0, 4)]))) (.s 1 (.s 2 (.s 1 (.s 2 (.l [(1, 0, 4)]) (.l [(1, 1, 4)])) (.l [(1, 1, 4)])) (.l [(1, 1, 4)])) (.s 2 (.l [(1, 1, 4)]) (.l [(1, 1, 4)])))) (.s 2 (.s 1 (.s 2 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.s 2 (.l [(1, 0, 4)]) (.l [(1, 1, 4)]))) (.l [(1, 1, 4)])))) (by kernel_refl)

end Chk
end FiveUntouched
