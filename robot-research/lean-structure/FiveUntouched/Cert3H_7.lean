import FiveUntouched.LeafB

/-! Boxes checked by the kernel (written by num/gen.py). -/

namespace FiveUntouched
namespace Chk
set_option maxRecDepth 100000

theorem d3H_51 : Dead 3 true (0, 1073741824) (805306368, 809500672) (872415232, 876609536) :=
  runB_sound (by decide) (.x [(1, 0, 7), (1, 1, 7)]) (by kernel_refl)

theorem d3H_52 : Dead 3 true (0, 1073741824) (805306368, 809500672) (876609536, 880803840) :=
  runB_sound (by decide) (.l [(1, 0, 4)]) (by kernel_refl)

theorem d3H_53 : Dead 3 true (0, 1073741824) (809500672, 813694976) (872415232, 876609536) :=
  runB_sound (by decide) (.x [(1, 0, 7), (1, 1, 7)]) (by kernel_refl)

theorem d3H_54 : Dead 3 true (0, 1073741824) (809500672, 813694976) (876609536, 880803840) :=
  runB_sound (by decide) (.l [(1, 0, 4)]) (by kernel_refl)

theorem d3H_55 : Dead 3 true (0, 1073741824) (805306368, 813694976) (880803840, 889192448) :=
  runB_sound (by decide) (.l [(1, 0, 5), (0, 0, 6)]) (by kernel_refl)

end Chk
end FiveUntouched
