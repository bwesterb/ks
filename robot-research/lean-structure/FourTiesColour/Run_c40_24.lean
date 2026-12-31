import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c40_g48 : c40.AllOK [([76, 77, 78, 79, 80], [(0, 32, 5), (0, 64, 6), (0, 128, 6), (0, 256, 6)], 0xa070701000a060003070603020a070701000a030706030201),
    ([76, 77, 78, 79, 80], [(0, 0, 6), (0, 64, 6), (0, 128, 6), (0, 320, 6)], 0xa06060a0a0306020100030c020a0a06060100030a02010a0a0b020a0a030a0606000302010a0a0a0603020100030a06060003020a0a0602070106070100030a0603020100)] :=
  boxes_run c40_good _ (by decide +kernel)

theorem c40_g49 : c40.AllOK [([76, 77, 78, 79, 80], [(0, 0, 6), (0, 64, 6), (0, 192, 6), (0, 256, 6)], 0xa0a061903020e0100190307070107060207070201000a070003020b0b0b0702060100120302010a07020a0b02010a06020a060201000d0d010a0d02070100030706000c0606020a0602010003020b0b0a01000b030a0a010a060206010006070003020100)] :=
  boxes_run c40_good _ (by decide +kernel)

end FourTiesColour
