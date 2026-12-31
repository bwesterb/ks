import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c31_g56 : c31.AllOK [([84, 85, 86, 87, 88], [(0, 0, 7), (1, 0, 7), (1, 256, 8)], 0xb0c020a0a0602010a000a0b02060607010a0002010b0002010b0b05020a010a06020a0100020a0a05020a010a0a0502010002010002),
    ([84, 85, 86, 87, 88], [(0, 0, 5), (1, 128, 6), (1, 256, 6)], 0x60b070a0002010a000c0a00020a060a000206010b000a070106000201),
    ([84, 85, 86, 87, 88], [(0, 32, 5), (1, 128, 5), (1, 256, 6)], 0xa0c020a01060b0a0a00020b010a0602060100020601000a060a0207010002)] :=
  boxes_run c31_good _ (by decide +kernel)

theorem c31_g57 : c31.AllOK [([84, 85, 86, 87, 88], [(0, 32, 5), (1, 160, 5), (1, 256, 5)], 0xb06060100)] :=
  boxes_run c31_good _ (by decide +kernel)

end FourTiesColour
