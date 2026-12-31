import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c31_g46 : c31.AllOK [([80, 81, 82, 83, 84], [(0, 128, 6), (1, 0, 7), (1, 256, 7)], 0xa0a060201100010020a07020a0c0a0002010a0f020a0a0600020100070f020a060b01000e02010c0c07020c070201060701000a0a0a060a050002010700060201000201000201),
    ([80, 81, 82, 83, 84], [(0, 192, 6), (1, 0, 6), (1, 256, 7)], 0xa0a010a07020a01000a060a02050502010002),
    ([80, 81, 82, 83, 84], [(0, 192, 6), (1, 64, 6), (1, 256, 6)], 0xa0a0605020100)] :=
  boxes_run c31_good _ (by decide +kernel)

theorem c31_g47 : c31.AllOK [([80, 81, 82, 83, 84], [(0, 192, 5), (1, 64, 6), (1, 320, 6)], 0xb0b020b0b07010a0002010a000a060a00060201060002070a000606000201),
    ([80, 81, 82, 83, 84], [(0, 224, 5), (1, 64, 5), (1, 320, 6)], 0xb070a01000a0a06000a0206010002),
    ([80, 81, 82, 83, 84], [(0, 224, 5), (1, 96, 5), (1, 320, 5)], 0xa0c010a0a0b0b0b01000a0201060a0a0106000602010006020100)] :=
  boxes_run c31_good _ (by decide +kernel)

end FourTiesColour
