import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c31_g24 : c31.AllOK [([72, 73, 74, 75, 76], [(0, 256, 7), (1, 0, 7), (1, 0, 7)], 0xb0a020a060c020c01000c02010a050a02050b0201000a010b0100020a0a02060a02010a070a0201000b050a020a05020100020100),
    ([72, 73, 74, 75, 76], [(0, 256, 6), (1, 0, 7), (1, 128, 7)], 0xa0a020b010a00060d020607010a00060a0002010a05020b0100020a0c010e000a060600020a0602010a07020a060201000201)] :=
  boxes_run c31_good _ (by decide +kernel)

theorem c31_g25 : c31.AllOK [([72, 73, 74, 75, 76], [(0, 320, 6), (1, 0, 7), (1, 128, 7)], 0xa0a0211010a0a000a06000210101007020f01000201000b0a0a060a060002010005020c070b0a070a000201000602070602010006020100020a0a05020b01000b0a070a010006020a060201000201)] :=
  boxes_run c31_good _ (by decide +kernel)

end FourTiesColour
