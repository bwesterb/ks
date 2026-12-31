import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c31_g44 : c31.AllOK [([80, 81, 82, 83, 84], [(0, 0, 6), (1, 128, 6), (1, 320, 6)], 0xa060a060a00020a06020100020a0602010a07020a06020100),
    ([80, 81, 82, 83, 84], [(0, 0, 6), (1, 192, 6), (1, 256, 7)], 0xa0a0a06000a02010a0a0602010002)] :=
  boxes_run c31_good _ (by decide +kernel)

theorem c31_g45 : c31.AllOK [([80, 81, 82, 83, 84], [(0, 64, 6), (1, 128, 7), (1, 256, 7)], 0x7060600020c010a07020a070201000a0a02060a02010b060607010005020100020a06020d010a06020c0100050b020b010a07000a0207050201000201)] :=
  boxes_run c31_good _ (by decide +kernel)

end FourTiesColour
