import FourTiesColour.Run_w22_0

namespace FourTiesColour

theorem w22_b0 : w22.BoxOK [0] (box0 9 [0, 0]) :=
  w22_g0.1

theorem w22_ok : w22.OK 0 0 := ok_box w22_b0 (by decide) (by decide)

end FourTiesColour
