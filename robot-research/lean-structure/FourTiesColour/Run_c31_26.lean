import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c31_g52 : c31.AllOK [([80, 81, 82, 83, 84], [(0, 256, 6), (1, 0, 7), (1, 128, 7)], 0xd0b020a0a06010a0002010a000605020607010a000a06010d0002011000020a06020e010a050f02010007060600020a0602010a07020a070201000201),
    ([80, 81, 82, 83, 84], [(0, 320, 6), (1, 0, 6), (1, 128, 7)], 0xa0a09020d01000c0a0707010006020a0602010002)] :=
  boxes_run c31_good _ (by decide +kernel)

theorem c31_g53 : c31.AllOK [([80, 81, 82, 83, 84], [(0, 320, 6), (1, 64, 6), (1, 128, 7)], 0x711020d01070b010b0b01001007010f060d020100020b0a0a060a10100002011200020601000201000a0a06010b0906000a060002010005020c0e010a0a0a0a02010007020a0a0a020a01000a02010b0a070a0002010009020a0700060201000602010002)] :=
  boxes_run c31_good _ (by decide +kernel)

end FourTiesColour
