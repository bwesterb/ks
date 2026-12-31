import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c30_g35 : c30.AllOK [([84, 85, 86, 87, 88], [(0, 64, 6), (0, 128, 6), (0, 256, 7)], 0xa0d0a00020e0e02010a0606060100020d0d020100060a020a0502010a07000a020a070501000502010002),
    ([84, 85, 86, 87, 88], [(0, 64, 6), (0, 192, 6), (0, 256, 6)], 0xa0a02060a02010b060607010005020100),
    ([84, 85, 86, 87, 88], [(0, 64, 5), (0, 192, 6), (0, 320, 6)], 0x6090d000207060601060601000201),
    ([84, 85, 86, 87, 88], [(0, 96, 5), (0, 192, 5), (0, 320, 6)], 0xa0c000b060a020a010006020c01070a020a010a00060206010002)] :=
  boxes_run c30_good _ (by decide +kernel)

theorem c30_g36 : c30.AllOK [([84, 85, 86, 87, 88], [(0, 96, 5), (0, 224, 5), (0, 320, 5)], 0xa0a0a000a02010a000a020a0a020b0a02010a0a020b0a0201000b0600020a0a0a020a01000602010b0b020b0b0201070a0a0201000a06010c00020a0a020a010a0a020a01000606000201000a0a06010002010f0f0a0a020106000e0e00020c0c02070107000702010a0701000a06010a060100020100)] :=
  boxes_run c30_good _ (by decide +kernel)

end FourTiesColour
