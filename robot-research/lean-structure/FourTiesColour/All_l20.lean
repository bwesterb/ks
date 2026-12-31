import FourTiesColour.Run_l20_0

namespace FourTiesColour

theorem l20_b0 : l20.BoxOK [0] (box0 9 [0, 0]) :=
  l20_g0.1

theorem l20_ok : l20.OK 0 0 := ok_box l20_b0 (by decide) (by decide)

end FourTiesColour
