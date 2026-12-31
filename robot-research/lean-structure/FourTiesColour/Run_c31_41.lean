import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c31_g81 : c31.AllOK [([88, 89, 90, 91, 92], [(0, 256, 7), (1, 0, 7), (1, 0, 7)], 0xb0a010b0a02050b0201000b020b0b0201050a020a010c000a0b0100020a060a02010b0a0206070701000a0201000a050a020505020100020100)] :=
  boxes_run c31_good _ (by decide +kernel)

theorem c31_g82 : c31.AllOK [([88, 89, 90, 91, 92], [(0, 256, 6), (1, 0, 7), (1, 128, 7)], 0xb0a070a0002010e000605020a0d010d00050e010e000201111202120100020a06020f010c05020b11020100070600060600020a06020107060c0002070607000201000201)] :=
  boxes_run c31_good _ (by decide +kernel)

end FourTiesColour
