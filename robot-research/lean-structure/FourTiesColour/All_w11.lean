import FourTiesColour.Run_w11_0

namespace FourTiesColour

theorem w11_b0 : w11.BoxOK [0] (box0 9 [0]) :=
  w11_g0.1

theorem w11_ok : w11.OK 0 0 := ok_box w11_b0 (by decide) (by decide)

end FourTiesColour
