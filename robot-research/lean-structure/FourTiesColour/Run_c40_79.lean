import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c40_g160 : c40.AllOK [([92, 93, 94, 95, 96], [(0, 64, 5), (0, 192, 5), (0, 256, 6), (0, 320, 6)], 0xa1401061301000a0600030a09000a090003020a0a01091501000917170100030a0a01071401000a0901090a06020100030201090600060600030614000a09000302090b000c030906000a06010a060100030201000a0a060a030201130712121201001203020100030a0b030a0b03020f0f03060a0a01060003020106060306020a0703070201000a0a0602010b060a03060201000302)] :=
  boxes_run c40_good _ (by decide +kernel)

theorem c40_g161 : c40.AllOK [([92, 93, 94, 95, 96], [(0, 64, 5), (0, 224, 5), (0, 256, 6), (0, 320, 6)], 0xa0a06000b030602010a0601000703090600060302)] :=
  boxes_run c40_good _ (by decide +kernel)

end FourTiesColour
