import FiveUntouched.LeafB

/-! Boxes checked by the kernel (written by num/gen.py). -/

namespace FiveUntouched
namespace Chk
set_option maxRecDepth 100000

theorem d1_38 : Dead 1 false (570425344, 603979776) (973078528, 1006632960) (1006632960, 1073741824) :=
  runB_sound (by decide) (.s 2 (.l [(1, 0, 5), (0, 0, 5)]) (.l [(1, 0, 5), (0, 0, 5)])) (by kernel_refl)

theorem d1_39 : Dead 1 false (536870912, 603979776) (1006632960, 1073741824) (939524096, 1006632960) :=
  runB_sound (by decide) (.s 0 (.s 1 (.s 2 (.l [(0, 1, 4)]) (.l [(1, 0, 5), (0, 0, 5)])) (.l [(1, 0, 4)])) (.s 1 (.s 2 (.l [(1, 0, 5), (0, 0, 5)]) (.l [(1, 0, 5), (0, 0, 5)])) (.l [(1, 0, 4)]))) (by kernel_refl)

theorem d1_40 : Dead 1 false (536870912, 603979776) (1006632960, 1073741824) (1006632960, 1073741824) :=
  runB_sound (by decide) (.s 0 (.s 1 (.l [(0, 0, 4)]) (.l [(1, 0, 4)])) (.s 1 (.s 2 (.l [(1, 0, 5), (0, 0, 5)]) (.l [(0, 0, 4)])) (.l [(1, 0, 4)]))) (by kernel_refl)

theorem d1_41 : Dead 1 false (603979776, 671088640) (939524096, 1006632960) (939524096, 1006632960) :=
  runB_sound (by decide) (.s 0 (.s 1 (.s 2 (.l [(1, 0, 5), (0, 0, 5)]) (.l [(1, 0, 5), (0, 0, 5)])) (.s 2 (.l [(1, 0, 5), (0, 0, 5)]) (.l [(1, 0, 5), (0, 0, 5)]))) (.s 1 (.l [(2, 0, 4)]) (.l [(2, 0, 4)]))) (by kernel_refl)

theorem d1_42 : Dead 1 false (603979776, 671088640) (939524096, 1006632960) (1006632960, 1073741824) :=
  runB_sound (by decide) (.s 0 (.s 1 (.s 2 (.l [(1, 0, 5), (0, 0, 5)]) (.l [(1, 0, 5), (0, 0, 5)])) (.s 2 (.l [(1, 0, 5), (0, 0, 5)]) (.l [(1, 0, 5), (0, 0, 5)]))) (.s 1 (.l [(2, 0, 4)]) (.l [(0, 1, 4)]))) (by kernel_refl)

theorem d1_43 : Dead 1 false (603979776, 671088640) (1006632960, 1073741824) (939524096, 1073741824) :=
  runB_sound (by decide) (.s 2 (.s 0 (.s 1 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.l [(1, 0, 4)])) (.s 0 (.s 1 (.l [(1, 0, 4)]) (.l [(1, 0, 4)])) (.l [(1, 0, 4)]))) (by kernel_refl)

end Chk
end FiveUntouched
