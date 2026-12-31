import FourTiesColour.Run_l21_0

namespace FourTiesColour

theorem l21_b0 : l21.BoxOK [0] (box0 9 [0, 1]) :=
  l21_g0.1

theorem l21_ok : l21.OK 0 0 := ok_box l21_b0 (by decide) (by decide)

end FourTiesColour
