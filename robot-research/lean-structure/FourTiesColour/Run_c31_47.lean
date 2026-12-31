import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c31_g93 : c31.AllOK [([92, 93, 94, 95, 96], [(0, 192, 6), (1, 0, 6), (1, 256, 7)], 0x606020c010c0a000c0600020b01000b060a02060502010002),
    ([92, 93, 94, 95, 96], [(0, 192, 6), (1, 64, 6), (1, 256, 6)], 0xb050a02010a0605020100)] :=
  boxes_run c31_good _ (by decide +kernel)

theorem c31_g94 : c31.AllOK [([92, 93, 94, 95, 96], [(0, 192, 6), (1, 64, 6), (1, 320, 6)], 0x70b020d0e0201060b00060700020a06010b000607000201000a0b0106060c020100020e1207020701000c06060207010002010707010a00060b00020a0b00070600020100)] :=
  boxes_run c31_good _ (by decide +kernel)

end FourTiesColour
