import EightPattern.T.U000
import EightPattern.Main

/-!
# One of the 406 parts of the search, checked by the kernel

`T/C000.lean` (181 closed tables with certificates) and `T/U000.lean` (a tree) are written by `dev/gen` and `dev/emit.py`.  The theorem shows that
the way to `Excluded` through `Load.lean` works.  It is not used for `eightUnique`.
-/

namespace EightPattern

/-- Part 0: no family with the missing contacts `0, 5` and `1, 6` contains this table of five bases. -/
theorem part_zero : Root.Good (unit% 0) := unit_good% 0

end EightPattern
