import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem w11_g0 : w11.AllOK [([0], [(0, 0, 9)], 0xa0a00000a0a000a0a0500000000)] :=
  boxes_run w11_good _ (by decide +kernel)

end FourTiesColour
