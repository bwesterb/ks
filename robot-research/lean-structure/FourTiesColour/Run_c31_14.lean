import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c31_g28 : c31.AllOK [([76, 77, 78, 79, 80], [(0, 0, 7), (1, 0, 7), (1, 256, 8)], 0xa0a05020b010a00020a0a0602010a000a060b07010a0002010a0002010a05020a010a06020a01000a0a020a010a06020a0100020a0a0a0a0502010002010002),
    ([76, 77, 78, 79, 80], [(0, 0, 5), (1, 128, 6), (1, 256, 6)], 0xb07020a060a0002060106000606000201)] :=
  boxes_run c31_good _ (by decide +kernel)

theorem c31_g29 : c31.AllOK [([76, 77, 78, 79, 80], [(0, 32, 5), (1, 128, 5), (1, 256, 6)], 0xd0a0a0b0a0a020a0100020a01060a0a020a01060002060100020601000a0a07000a0207010002)] :=
  boxes_run c31_good _ (by decide +kernel)

end FourTiesColour
