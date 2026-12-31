import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c31_g91 : c31.AllOK [([92, 93, 94, 95, 96], [(0, 64, 6), (1, 128, 7), (1, 256, 7)], 0x70600100600020a0602010610060002110607000201000a061102010a0a0701000b020a0706020701000d020100020b0e010a0a0600020b0d020100050b020c0b02010a0700060207060201000201)] :=
  boxes_run c31_good _ (by decide +kernel)

theorem c31_g92 : c31.AllOK [([92, 93, 94, 95, 96], [(0, 128, 6), (1, 0, 7), (1, 256, 7)], 0x120e020a060600020a1102010b100211110201000f07000b020e100d020e01001202010a07010e000a06010a070100020d07020c0a06000201060601000707020c0c0d01000f0201060a000702060a0702010600070201000201000201)] :=
  boxes_run c31_good _ (by decide +kernel)

end FourTiesColour
