import FourTiesColour.Run_w10_0

namespace FourTiesColour

theorem w10_b0 : w10.BoxOK [0] (box0 9 [0]) :=
  w10_g0.1

theorem w10_ok : w10.OK 0 0 := ok_box w10_b0 (by decide) (by decide)

end FourTiesColour
