import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c31_g48 : c31.AllOK [([80, 81, 82, 83, 84], [(0, 224, 4), (1, 96, 5), (1, 352, 5)], 0x707010b000a0a0d0a02010b0d0f0201000602010a0a0a0a02010a000610000201000207060b0207010a0d020a0a0a000201000a0a020a0a02010d0a020a06000c02010002070a060a020a010002010a0a020a0a02010a000a0a020a0602010a0a06020100020a0a0a02060107000201000201)] :=
  boxes_run c31_good _ (by decide +kernel)

theorem c31_g49 : c31.AllOK [([80, 81, 82, 83, 84], [(0, 240, 4), (1, 96, 5), (1, 352, 5)], 0x70a060706020100020a0b070a0600020601000201),
    ([80, 81, 82, 83, 84], [(0, 128, 7), (1, 128, 7), (1, 256, 8)], 0xa0a020a060a060a00060201000d02010a070c0201000c02010c0a0707010006020b01000a060a02060a020100020a0a0a0a0502010002010002)] :=
  boxes_run c31_good _ (by decide +kernel)

end FourTiesColour
