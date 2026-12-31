import FourTiesColour.Run_l40_0

namespace FourTiesColour

theorem l40_b0 : l40.BoxOK [0] (box0 9 [0, 0, 0, 0]) :=
  l40_g0.1

theorem l40_ok : l40.OK 0 0 := ok_box l40_b0 (by decide) (by decide)

end FourTiesColour
