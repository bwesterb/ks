import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c31_g75 : c31.AllOK [([88, 89, 90, 91, 92], [(0, 64, 6), (1, 128, 7), (1, 256, 7)], 0x7060006060002070e020107060b00020f0607000201000a060d02010a0f020f070701000d020100020b0e010a0a0600020b0d020100050b020c010a0700060207050201000201)] :=
  boxes_run c31_good _ (by decide +kernel)

theorem c31_g76 : c31.AllOK [([88, 89, 90, 91, 92], [(0, 128, 6), (1, 0, 7), (1, 256, 7)], 0xe1100160d00020e0e010c11020e0e02010010070012020a070c01001302010a07010e00100600020607020c0a0600020106070100060b0b0b01000d02010c0d020b070a060002010600060201000201000201)] :=
  boxes_run c31_good _ (by decide +kernel)

end FourTiesColour
