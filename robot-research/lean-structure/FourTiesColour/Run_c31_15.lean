import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c31_g30 : c31.AllOK [([76, 77, 78, 79, 80], [(0, 32, 5), (1, 160, 5), (1, 256, 6)], 0xa0a06000f02010b0a060a0601000206010a0a0a010a00020a060c00020100070b0b0b0201000b020a0a0206010a0a020a0a0201000a0a0a020a0a02010002010a0a0a02010a000a020a0a020a0602010a0601000a0a020a06020107000201000201000a070002)] :=
  boxes_run c31_good _ (by decide +kernel)

theorem c31_g31 : c31.AllOK [([76, 77, 78, 79, 80], [(0, 0, 6), (1, 128, 6), (1, 320, 6)], 0xa060a0a06020100020a0602010a0a06020100),
    ([76, 77, 78, 79, 80], [(0, 0, 6), (1, 192, 6), (1, 256, 7)], 0xa0a0602010a000a060602010a060502010002)] :=
  boxes_run c31_good _ (by decide +kernel)

end FourTiesColour
