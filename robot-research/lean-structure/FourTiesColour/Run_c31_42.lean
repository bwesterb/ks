import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c31_g83 : c31.AllOK [([88, 89, 90, 91, 92], [(0, 320, 6), (1, 0, 6), (1, 128, 7)], 0xa0a0a020a01000b0b06060207010006020a0602010002),
    ([88, 89, 90, 91, 92], [(0, 320, 6), (1, 64, 6), (1, 128, 6)], 0xa0f020b0f02010a0c01060b01000e020b06010a0a000602070106000602070602010006020100)] :=
  boxes_run c31_good _ (by decide +kernel)

theorem c31_g84 : c31.AllOK [([88, 89, 90, 91, 92], [(0, 320, 6), (1, 64, 6), (1, 192, 6)], 0x1207001202061502010a06020a07020107130100060602070a060002010a0a06020100020606000c0b0b0a020b0100020d010c0b07020a0a060002010600020a06020100020100)] :=
  boxes_run c31_good _ (by decide +kernel)

end FourTiesColour
