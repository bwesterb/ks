import FourTiesColour.Run_l11_0

namespace FourTiesColour

theorem l11_b0 : l11.BoxOK [0] (box0 9 [0]) :=
  l11_g0.1

theorem l11_ok : l11.OK 0 0 := ok_box l11_b0 (by decide) (by decide)

end FourTiesColour
