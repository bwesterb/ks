import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c31_g73 : c31.AllOK [([88, 89, 90, 91, 92], [(0, 32, 5), (1, 160, 5), (1, 256, 6)], 0x70b0b0b0100100f11010002010a06010a000e020a06060a01000206010a0601000a070006020a060006020107000201000607070602010002)] :=
  boxes_run c31_good _ (by decide +kernel)

theorem c31_g74 : c31.AllOK [([88, 89, 90, 91, 92], [(0, 0, 6), (1, 128, 6), (1, 320, 6)], 0xa0606010a060a0002060100020a0602010a07020a06020100),
    ([88, 89, 90, 91, 92], [(0, 0, 6), (1, 192, 6), (1, 256, 7)], 0xc0a0c06010b0002010b000b0b070106000602010a0a0602010002)] :=
  boxes_run c31_good _ (by decide +kernel)

end FourTiesColour
