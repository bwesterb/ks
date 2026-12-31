import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c31_g62 : c31.AllOK [([84, 85, 86, 87, 88], [(0, 192, 6), (1, 0, 6), (1, 256, 7)], 0xc0a010a0c0600020a050201000a060b02050502010002),
    ([84, 85, 86, 87, 88], [(0, 192, 6), (1, 64, 6), (1, 256, 6)], 0xb050a02010a0605020100),
    ([84, 85, 86, 87, 88], [(0, 192, 5), (1, 64, 6), (1, 320, 6)], 0xb0b020a070a0002010a000a060c000c02010e00020707010c0006060106000201),
    ([84, 85, 86, 87, 88], [(0, 224, 5), (1, 64, 5), (1, 320, 6)], 0x6070601000a060a0206010002)] :=
  boxes_run c31_good _ (by decide +kernel)

end FourTiesColour
