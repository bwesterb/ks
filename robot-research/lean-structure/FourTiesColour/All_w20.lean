import FourTiesColour.Run_w20_0

namespace FourTiesColour

theorem w20_b0 : w20.BoxOK [0] (box0 9 [0, 0]) :=
  w20_g0.1

theorem w20_ok : w20.OK 0 0 := ok_box w20_b0 (by decide) (by decide)

end FourTiesColour
