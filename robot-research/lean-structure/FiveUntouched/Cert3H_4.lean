import FiveUntouched.LeafB

/-! Boxes checked by the kernel (written by num/gen.py). -/

namespace FiveUntouched
namespace Chk
set_option maxRecDepth 100000

theorem d3H_37 : Dead 3 true (0, 1073741824) (817889280, 822083584) (868220928, 872415232) :=
  runB_sound (by decide) (.x [(1, 0, 7), (1, 1, 7)]) (by kernel_refl)

theorem d3H_38 : Dead 3 true (0, 1073741824) (822083584, 838860800) (838860800, 855638016) :=
  runB_sound (by decide) (.s 1 (.l [(1, 0, 5), (0, 0, 6)]) (.s 2 (.l [(0, 0, 4)]) (.l [(1, 0, 5), (0, 0, 6)]))) (by kernel_refl)

theorem d3H_39 : Dead 3 true (0, 1073741824) (822083584, 826277888) (855638016, 864026624) :=
  runB_sound (by decide) (.s 2 (.l [(0, 0, 4)]) (.l [(1, 0, 5), (0, 0, 6)])) (by kernel_refl)

theorem d3H_40 : Dead 3 true (0, 1073741824) (826277888, 830472192) (855638016, 859832320) :=
  runB_sound (by decide) (.l [(1, 0, 4)]) (by kernel_refl)

theorem d3H_41 : Dead 3 true (0, 1073741824) (826277888, 830472192) (859832320, 864026624) :=
  runB_sound (by decide) (.x [(1, 0, 7), (1, 1, 7)]) (by kernel_refl)

end Chk
end FiveUntouched
