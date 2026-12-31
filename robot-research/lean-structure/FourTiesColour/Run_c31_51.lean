import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c31_g102 : c31.AllOK [([92, 93, 94, 95, 96], [(0, 256, 8), (1, 256, 8), (1, 0, 9)], 0xa0a020a0a02010a0a020a05020a010a000a0201000201000a010a0002010a0502010002010002010002)] :=
  boxes_run c31_good _ (by decide +kernel)

end FourTiesColour
