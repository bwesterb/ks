import FourTiesColour.Run_l50_0

namespace FourTiesColour

theorem l50_b0 : l50.BoxOK [0] (box0 9 [0, 0, 0, 0, 0]) :=
  l50_g0.1

theorem l50_ok : l50.OK 0 0 := ok_box l50_b0 (by decide) (by decide)

end FourTiesColour
