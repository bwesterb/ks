import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c31_g20 : c31.AllOK [([72, 73, 74, 75, 76], [(0, 0, 6), (1, 128, 7), (1, 256, 7)], 0x1010020b11011000070a060a0a020a01000a0a0a06010d0d01000a0201000201000a020c0d0b0b0602060100020601000d02010a0a060a0002060106000606000201000201)] :=
  boxes_run c31_good _ (by decide +kernel)

theorem c31_g21 : c31.AllOK [([72, 73, 74, 75, 76], [(0, 64, 6), (1, 128, 7), (1, 256, 7)], 0xa060600020c010a07020a060201000a0a02060a02010a070b020100020a06020c010a06020b01000a0a020b01070a0207050201000201),
    ([72, 73, 74, 75, 76], [(0, 128, 6), (1, 0, 7), (1, 256, 7)], 0xb0b0b020a0a0201000b0d050a020100020a0a010a0a020a0a0201000a0a010a0a000b020a060007060701000201000201)] :=
  boxes_run c31_good _ (by decide +kernel)

end FourTiesColour
