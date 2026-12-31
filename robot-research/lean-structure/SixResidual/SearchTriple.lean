import SixResidual.Solve

/-!
# The pattern with five triples

`no_choice P3` proves `triple.none`: no fifteen rays of the pattern `P3` for which every choice is prevented.  Found by the
SAT solver of the Lean distribution, checked by the kernel.
-/

set_option Elab.async false   -- declarations one after the other: much less memory

namespace SixSearch

no_choice P3

end SixSearch
