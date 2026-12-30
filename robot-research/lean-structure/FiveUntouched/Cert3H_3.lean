import FiveUntouched.LeafB

/-! Boxes checked by the kernel (written by num/gen.py). -/

namespace FiveUntouched
namespace Chk
set_option maxRecDepth 100000

theorem d3H_35 : Dead 3 true (0, 1073741824) (813694976, 817889280) (868220928, 872415232) :=
  runB_sound (by decide) (.x [(1, 0, 7), (1, 1, 7)]) (by kernel_refl)

theorem d3H_36 : Dead 3 true (0, 1073741824) (817889280, 822083584) (864026624, 868220928) :=
  runB_sound (by decide) (.x [(1, 0, 7), (1, 1, 7)]) (by kernel_refl)

end Chk
end FiveUntouched
