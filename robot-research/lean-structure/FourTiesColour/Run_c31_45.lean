import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c31_g89 : c31.AllOK [([92, 93, 94, 95, 96], [(0, 32, 5), (1, 128, 6), (1, 256, 6)], 0x70a0600020c0e0201060c000a06010b0002060700060700020100060601070b020706020100020a0a020a010b06020601000b0606020701000201)] :=
  boxes_run c31_good _ (by decide +kernel)

theorem c31_g90 : c31.AllOK [([92, 93, 94, 95, 96], [(0, 0, 6), (1, 128, 6), (1, 320, 6)], 0xa0b0a06020a0100020a0502010a07020a05020100),
    ([92, 93, 94, 95, 96], [(0, 0, 6), (1, 192, 6), (1, 256, 7)], 0xa06020a070a060201070002010e000d0c070702010a0a060201000a060002010a0a0602010002)] :=
  boxes_run c31_good _ (by decide +kernel)

end FourTiesColour
