import FourTiesColour.Run_l22_0

namespace FourTiesColour

theorem l22_b0 : l22.BoxOK [0] (box0 9 [0, 0]) :=
  l22_g0.1

theorem l22_ok : l22.OK 0 0 := ok_box l22_b0 (by decide) (by decide)

end FourTiesColour
