import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c31_g32 : c31.AllOK [([76, 77, 78, 79, 80], [(0, 64, 6), (1, 128, 7), (1, 256, 7)], 0x7060600020c010a07020a060201000a0a02060b0201070a020705020100020a06020c010a06020b01000b0b020b010a07000a0207050201000201)] :=
  boxes_run c31_good _ (by decide +kernel)

theorem c31_g33 : c31.AllOK [([76, 77, 78, 79, 80], [(0, 128, 6), (1, 0, 7), (1, 256, 7)], 0xa0a0602010c000c020d0b010b0c020b0b020100070d020a010b070b0106060100070c070700060201000201000201),
    ([76, 77, 78, 79, 80], [(0, 192, 6), (1, 0, 6), (1, 256, 7)], 0xa0a010a06020a01000a060a02050502010002),
    ([76, 77, 78, 79, 80], [(0, 192, 6), (1, 64, 6), (1, 256, 6)], 0xa0a020a010a0a020605020100)] :=
  boxes_run c31_good _ (by decide +kernel)

end FourTiesColour
