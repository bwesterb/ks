import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c31_g67 : c31.AllOK [([84, 85, 86, 87, 88], [(0, 256, 6), (1, 0, 7), (1, 128, 7)], 0xb0a0a06010a0002011500060502060c010a000a06010c0002010f00020a06020d01100007060600020a0602010a07020b0606000201000201),
    ([84, 85, 86, 87, 88], [(0, 320, 6), (1, 0, 6), (1, 128, 7)], 0xa0a09020a01000a0a0a060207010006020a0602010002)] :=
  boxes_run c31_good _ (by decide +kernel)

theorem c31_g68 : c31.AllOK [([84, 85, 86, 87, 88], [(0, 320, 6), (1, 64, 6), (1, 128, 6)], 0xa0c0211010a0b0a020106090f0f0002010005020c0e010a0a0a0a02010007020a0a0a020a01000a02010b07010009020a07000602010006020100)] :=
  boxes_run c31_good _ (by decide +kernel)

end FourTiesColour
