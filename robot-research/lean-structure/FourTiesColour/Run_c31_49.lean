import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c31_g98 : c31.AllOK [([92, 93, 94, 95, 96], [(0, 256, 6), (1, 0, 7), (1, 128, 7)], 0xb0a070a00020112000605020b0e000d0d0002011100020a060b00020b0b02010f00070600060600020a0602010606060002070607000201000201)] :=
  boxes_run c31_good _ (by decide +kernel)

theorem c31_g99 : c31.AllOK [([92, 93, 94, 95, 96], [(0, 320, 6), (1, 0, 6), (1, 128, 7)], 0xa0a0a060a010002050d0201000a0a0707010006020a0502010002),
    ([92, 93, 94, 95, 96], [(0, 320, 6), (1, 64, 6), (1, 128, 6)], 0xb0a0a06010010020606010706000c02070602010006020100)] :=
  boxes_run c31_good _ (by decide +kernel)

end FourTiesColour
