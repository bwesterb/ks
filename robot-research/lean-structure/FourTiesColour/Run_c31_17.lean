import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c31_g34 : c31.AllOK [([76, 77, 78, 79, 80], [(0, 192, 5), (1, 64, 6), (1, 320, 6)], 0xa0a060a00060201060002070606000201),
    ([76, 77, 78, 79, 80], [(0, 224, 5), (1, 64, 5), (1, 320, 6)], 0xa07000a0a0700070205010002),
    ([76, 77, 78, 79, 80], [(0, 224, 5), (1, 96, 5), (1, 320, 5)], 0xa0c010a0a0a0b0a01000a0201060a0a0106000602010006020100)] :=
  boxes_run c31_good _ (by decide +kernel)

theorem c31_g35 : c31.AllOK [([76, 77, 78, 79, 80], [(0, 224, 5), (1, 96, 5), (1, 352, 5)], 0xb0f01060a000a0a0a0a0a0201000602010a0a0a0a02010a00060e000201000206070c0c020c0c0201000606010a0a020a0a020100020a0a0a0a020a010002010a0a020a0a02010a000a0a020a0602010a0a06020100020a0a0a0206010700020100020100)] :=
  boxes_run c31_good _ (by decide +kernel)

end FourTiesColour
