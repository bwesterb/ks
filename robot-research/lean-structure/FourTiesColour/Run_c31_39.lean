import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c31_g77 : c31.AllOK [([88, 89, 90, 91, 92], [(0, 192, 6), (1, 0, 6), (1, 256, 7)], 0xa05020a010a060600020a050201000a060b02050502010002),
    ([88, 89, 90, 91, 92], [(0, 192, 6), (1, 64, 6), (1, 256, 6)], 0xb050a02010a0605020100),
    ([88, 89, 90, 91, 92], [(0, 192, 5), (1, 64, 6), (1, 320, 6)], 0x70a070d0002010a00060c010c0002070a0702010c0006060106000201)] :=
  boxes_run c31_good _ (by decide +kernel)

theorem c31_g78 : c31.AllOK [([88, 89, 90, 91, 92], [(0, 224, 5), (1, 64, 6), (1, 320, 6)], 0x70c0c0c0c020100020b1211120212010002010707010a000a060b07010006020106070100020a0a07000a060002060107000201000a0b01060a0e0106000d0201000206070701000b060a020601000201)] :=
  boxes_run c31_good _ (by decide +kernel)

end FourTiesColour
