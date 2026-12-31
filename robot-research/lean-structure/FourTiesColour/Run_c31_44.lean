import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c31_g87 : c31.AllOK [([92, 93, 94, 95, 96], [(0, 128, 7), (1, 0, 8), (1, 0, 8)], 0xa0a020a0a02010a0a020a0a0201000a02010a020100020a0a020b0a06020a120a06020107000201100002010a0a020a0a0a020a0a0601000f0201000f02010010100502010c000d02010e00020d0c070702010a0a060201000a060002010a060b0201000b02010a0a050a0201000a020a0a0a05050201000201000201),
    ([92, 93, 94, 95, 96], [(0, 0, 7), (1, 0, 7), (1, 256, 8)], 0xa0c020a0a0a02010a000a0b0206070a0002010b0002010b0b05020a010a06020a0100020a0a05020a010a0a0502010002010002)] :=
  boxes_run c31_good _ (by decide +kernel)

theorem c31_g88 : c31.AllOK [([92, 93, 94, 95, 96], [(0, 0, 5), (1, 128, 6), (1, 256, 6)], 0x60b0702010a000b0c0002060b000706000201)] :=
  boxes_run c31_good _ (by decide +kernel)

end FourTiesColour
