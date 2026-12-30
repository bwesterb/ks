import FiveUntouched.LeafB

/-! Boxes checked by the kernel (written by num/gen.py). -/

namespace FiveUntouched
namespace Chk
set_option maxRecDepth 100000

theorem d1_16 : Dead 1 false (805306368, 939524096) (805306368, 939524096) (0, 268435456) :=
  runB_sound (by decide) (.s 2 (.s 0 (.s 1 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.l [(0, 1, 4)])) (.l [(0, 1, 4)])) (by kernel_refl)

theorem d1_17 : Dead 1 false (805306368, 939524096) (939524096, 1073741824) (0, 134217728) :=
  runB_sound (by decide) (.s 0 (.s 1 (.s 2 (.s 0 (.l [(1, 0, 4)]) (.l [(0, 1, 4)])) (.l [(0, 1, 4)])) (.s 2 (.s 0 (.l [(1, 0, 4)]) (.l [(2, 0, 4)])) (.l [(1, 0, 4)]))) (.s 1 (.l [(0, 1, 4)]) (.s 2 (.l [(2, 0, 4)]) (.l [(0, 1, 4)])))) (by kernel_refl)

theorem d1_18 : Dead 1 false (805306368, 939524096) (939524096, 1073741824) (134217728, 268435456) :=
  runB_sound (by decide) (.s 0 (.l [(0, 1, 4)]) (.l [(0, 1, 4)])) (by kernel_refl)

theorem d1_19 : Dead 1 false (939524096, 1073741824) (805306368, 1073741824) (0, 268435456) :=
  runB_sound (by decide) (.s 1 (.s 2 (.l [(0, 1, 4)]) (.s 0 (.l [(0, 1, 4)]) (.l [(0, 1, 4)]))) (.s 2 (.s 0 (.s 1 (.l [(0, 1, 4)]) (.l [(0, 1, 4)])) (.s 1 (.l [(0, 1, 4)]) (.l [(0, 1, 4)]))) (.s 0 (.l [(0, 1, 4)]) (.l [(0, 1, 4)])))) (by kernel_refl)

theorem d1_20 : Dead 1 false (805306368, 939524096) (805306368, 939524096) (268435456, 536870912) :=
  runB_sound (by decide) (.s 2 (.s 0 (.l [(1, 0, 4)]) (.l [(0, 1, 4)])) (.s 0 (.l [(1, 0, 4)]) (.s 1 (.l [(1, 0, 4)]) (.s 2 (.l [(1, 0, 4)]) (.s 0 (.l [(1, 0, 4)]) (.l [(0, 1, 4)])))))) (by kernel_refl)

theorem d1_21 : Dead 1 false (805306368, 939524096) (939524096, 1073741824) (268435456, 402653184) :=
  runB_sound (by decide) (.s 0 (.l [(0, 1, 4)]) (.l [(0, 1, 4)])) (by kernel_refl)

theorem d1_22 : Dead 1 false (805306368, 939524096) (939524096, 1073741824) (402653184, 536870912) :=
  runB_sound (by decide) (.s 0 (.l [(0, 1, 4)]) (.s 1 (.s 2 (.l [(0, 1, 4)]) (.s 0 (.l [(0, 1, 4)]) (.l [(0, 1, 4)]))) (.l [(1, 0, 4)]))) (by kernel_refl)

theorem d1_23 : Dead 1 false (939524096, 1073741824) (805306368, 939524096) (268435456, 402653184) :=
  runB_sound (by decide) (.s 0 (.s 1 (.l [(1, 0, 4)]) (.l [(0, 1, 4)])) (.s 1 (.s 2 (.l [(0, 1, 4)]) (.s 0 (.l [(1, 0, 4)]) (.l [(1, 0, 4)]))) (.s 2 (.l [(0, 1, 4)]) (.s 0 (.l [(0, 1, 4)]) (.l [(0, 1, 4)]))))) (by kernel_refl)

end Chk
end FiveUntouched
