import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c31_g58 : c31.AllOK [([84, 85, 86, 87, 88], [(0, 32, 5), (1, 160, 5), (1, 288, 5)], 0x70a060d01001102010a0a0602010b0007020a060a010b0b020a0b0201000206010a0a0a010a00021101000a0a0a02010a06060c0002010007020a0a0207010a06020c0c0201000b0707010002010a0a0a02010a000c020a0a020601060007020100020100)] :=
  boxes_run c31_good _ (by decide +kernel)

theorem c31_g59 : c31.AllOK [([84, 85, 86, 87, 88], [(0, 0, 6), (1, 128, 6), (1, 320, 6)], 0xa060a060a00020a06020100020a0602010a07020a06020100),
    ([84, 85, 86, 87, 88], [(0, 0, 6), (1, 192, 6), (1, 256, 7)], 0xc0a0c06010b0002010b000b0b070106000602010a0a0602010002)] :=
  boxes_run c31_good _ (by decide +kernel)

end FourTiesColour
