import FiveUntouched.LeafB

/-! Boxes checked by the kernel (written by num/gen.py). -/

namespace FiveUntouched
namespace Chk
set_option maxRecDepth 100000

theorem d2_48 : Dead 2 false (805306368, 939524096) (402653184, 536870912) (536870912, 671088640) :=
  runB_sound (by decide) (.s 0 (.l [(1, 1, 4)]) (.l [(1, 0, 4)])) (by kernel_refl)

theorem d2_49 : Dead 2 false (805306368, 872415232) (402653184, 536870912) (671088640, 805306368) :=
  runB_sound (by decide) (.s 1 (.l [(1, 1, 4)]) (.l [(1, 1, 4)])) (by kernel_refl)

theorem d2_50 : Dead 2 false (872415232, 939524096) (402653184, 536870912) (671088640, 805306368) :=
  runB_sound (by decide) (.s 1 (.l [(1, 1, 4)]) (.s 2 (.l [(1, 0, 4)]) (.s 0 (.l [(1, 1, 4)]) (.l [(1, 1, 4)])))) (by kernel_refl)

theorem d2_51 : Dead 2 false (939524096, 1073741824) (268435456, 536870912) (536870912, 805306368) :=
  runB_sound (by decide) (.s 1 (.l [(1, 1, 4)]) (.s 2 (.l [(1, 0, 4)]) (.s 0 (.s 1 (.l [(1, 1, 4)]) (.s 2 (.l [(1, 0, 4)]) (.s 0 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])))) (.s 1 (.l [(1, 1, 4)]) (.l [(1, 0, 4)]))))) (by kernel_refl)

theorem d2_52 : Dead 2 false (805306368, 939524096) (268435456, 402653184) (805306368, 1073741824) :=
  runB_sound (by decide) (.l [(1, 1, 4)]) (by kernel_refl)

theorem d2_53 : Dead 2 false (805306368, 872415232) (402653184, 536870912) (805306368, 939524096) :=
  runB_sound (by decide) (.s 1 (.l [(1, 1, 4)]) (.s 2 (.s 0 (.l [(1, 1, 4)]) (.s 1 (.l [(1, 1, 4)]) (.l [(1, 1, 4)]))) (.s 0 (.l [(1, 0, 4)]) (.s 1 (.l [(1, 1, 4)]) (.s 2 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])))))) (by kernel_refl)

end Chk
end FiveUntouched
