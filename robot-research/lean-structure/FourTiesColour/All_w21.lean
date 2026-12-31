import FourTiesColour.Run_w21_0

namespace FourTiesColour

theorem w21_b0 : w21.BoxOK [0] (box0 9 [0, 1]) :=
  w21_g0.1

theorem w21_ok : w21.OK 0 0 := ok_box w21_b0 (by decide) (by decide)

end FourTiesColour
