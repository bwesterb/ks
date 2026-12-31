import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c31_g63 : c31.AllOK [([84, 85, 86, 87, 88], [(0, 224, 5), (1, 96, 5), (1, 320, 5)], 0xa0b010a0a0b010606010006020100),
    ([84, 85, 86, 87, 88], [(0, 224, 4), (1, 96, 5), (1, 352, 5)], 0x707010a000a060d0b0201060c0c020100060201120b0b0b02010b001102010002070a0a020c010a06020a060a000201000a0a020a0a02010a0a02060b02010002070a060d010002010b0b0207010a000a0a0602010600020701000201)] :=
  boxes_run c31_good _ (by decide +kernel)

theorem c31_g64 : c31.AllOK [([84, 85, 86, 87, 88], [(0, 240, 4), (1, 96, 5), (1, 352, 5)], 0x70a060706020100020a0b070a0600020601000201),
    ([84, 85, 86, 87, 88], [(0, 128, 7), (1, 128, 7), (1, 256, 8)], 0xa0a020a060a060a00060201000c02010b0a0c0201000c02010a0a0a060207010006020b01000a060a02060a020100020a0a0a0a0502010002010002)] :=
  boxes_run c31_good _ (by decide +kernel)

end FourTiesColour
