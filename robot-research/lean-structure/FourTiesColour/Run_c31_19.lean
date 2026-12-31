import FourTiesColour.Tasks

/-!
# Runs of the checker

The streams were written by `gen/gen.cpp`; nothing about them is assumed.
-/

namespace FourTiesColour

set_option maxRecDepth 100000

theorem c31_g38 : c31.AllOK [([76, 77, 78, 79, 80], [(0, 256, 7), (1, 0, 7), (1, 0, 7)], 0xb0b0a01000a020a060b020b01000b02010a0a0b0201050b020b01000a010b0100020a0a02060b0201070a02070a0201000a050a020a05020100020100),
    ([76, 77, 78, 79, 80], [(0, 256, 6), (1, 0, 7), (1, 128, 7)], 0xa0a020b010a00060d020607010a00060a0002010a05020f0100020a05020d010f0007060600020a0602010a07020a060201000201)] :=
  boxes_run c31_good _ (by decide +kernel)

theorem c31_g39 : c31.AllOK [([76, 77, 78, 79, 80], [(0, 320, 6), (1, 0, 6), (1, 128, 7)], 0xa0a06020b01000c0a0707010006020a0602010002),
    ([76, 77, 78, 79, 80], [(0, 320, 6), (1, 64, 6), (1, 128, 6)], 0xa0a06010b090a060002010005020d0a07000a020b0a0201070a070a000201000a09060100020a07000602010006020100)] :=
  boxes_run c31_good _ (by decide +kernel)

end FourTiesColour
