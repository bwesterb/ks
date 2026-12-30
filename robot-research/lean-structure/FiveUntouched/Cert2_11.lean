import FiveUntouched.LeafB

/-! Boxes checked by the kernel (written by num/gen.py). -/

namespace FiveUntouched
namespace Chk
set_option maxRecDepth 100000

theorem d2_106 : Dead 2 false (805306368, 872415232) (805306368, 939524096) (0, 134217728) :=
  runB_sound (by decide) (.s 1 (.s 2 (.s 0 (.l [(1, 1, 4)]) (.l [(1, 1, 4)])) (.s 0 (.l [(1, 1, 4)]) (.l [(1, 0, 4)]))) (.s 2 (.s 0 (.s 1 (.l [(1, 1, 4)]) (.s 2 (.l [(1, 1, 4)]) (.s 0 (.l [(1, 0, 4)]) (.l [(1, 1, 4)])))) (.l [(0, 0, 4)])) (.s 0 (.s 1 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.s 1 (.l [(1, 0, 4)]) (.s 2 (.s 0 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.l [(1, 0, 4)])))))) (by kernel_refl)

theorem d2_107 : Dead 2 false (872415232, 939524096) (805306368, 872415232) (0, 134217728) :=
  runB_sound (by decide) (.s 2 (.l [(0, 0, 4)]) (.s 0 (.l [(0, 0, 4)]) (.l [(0, 0, 4)]))) (by kernel_refl)

theorem d2_108 : Dead 2 false (872415232, 939524096) (872415232, 939524096) (0, 134217728) :=
  runB_sound (by decide) (.s 2 (.s 0 (.l [(0, 0, 4)]) (.l [(0, 0, 4)])) (.s 0 (.s 1 (.l [(0, 0, 4)]) (.s 2 (.l [(0, 0, 4)]) (.s 0 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])))) (.s 1 (.l [(0, 0, 4)]) (.l [(2, 0, 4)])))) (by kernel_refl)

theorem d2_109 : Dead 2 false (805306368, 838860800) (805306368, 838860800) (134217728, 201326592) :=
  runB_sound (by decide) (.l [(1, 1, 4)]) (by kernel_refl)

theorem d2_110 : Dead 2 false (805306368, 838860800) (838860800, 872415232) (134217728, 167772160) :=
  runB_sound (by decide) (.s 0 (.l [(1, 1, 4)]) (.l [(1, 0, 4)])) (by kernel_refl)

theorem d2_111 : Dead 2 false (805306368, 822083584) (838860800, 872415232) (167772160, 201326592) :=
  runB_sound (by decide) (.s 1 (.l [(1, 1, 4)]) (.s 2 (.l [(1, 1, 4)]) (.l [(1, 1, 5), (0, 0, 5)]))) (by kernel_refl)

theorem d2_112 : Dead 2 false (822083584, 838860800) (838860800, 872415232) (167772160, 201326592) :=
  runB_sound (by decide) (.s 1 (.l [(1, 1, 4)]) (.s 2 (.l [(1, 1, 5), (0, 0, 5)]) (.l [(1, 1, 5), (0, 0, 5)]))) (by kernel_refl)

end Chk
end FiveUntouched
