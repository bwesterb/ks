import SixResidual.Solve

/-!
# The pattern with a side base

`no_choice P2` proves `side.none`: no fourteen rays of the pattern `P2` for which every choice is prevented.  Found by the
SAT solver of the Lean distribution, checked by the kernel.
-/

set_option Elab.async false   -- declarations one after the other: much less memory

namespace SixSearch

no_choice P2

end SixSearch
