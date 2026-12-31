import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c31_g60 : c31.AllOK [([84, 85, 86, 87, 88], [(0, 64, 6), (1, 128, 7), (1, 256, 7)], 0x7060600020d010a07020b0606000201000a060e02010a10070701000e020100020a06020e010a0a0600020d0100050b020c010a0700060207050201000201)] :=
  boxes_run c31_good _ (by decide +kernel)

theorem c31_g61 : c31.AllOK [([84, 85, 86, 87, 88], [(0, 128, 6), (1, 0, 7), (1, 256, 7)], 0xa0a060201110011020a061000020c010a0d020a0a0600020100060b0013020a070e01001202010a07010c0011020c07020c070201060701000d070d02010c0c070a050002010600060201000201000201)] :=
  boxes_run c31_good _ (by decide +kernel)

end FourTiesColour
