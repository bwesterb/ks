import FourTiesColour.Run_l10_0

namespace FourTiesColour

theorem l10_b0 : l10.BoxOK [0] (box0 9 [0]) :=
  l10_g0.1

theorem l10_ok : l10.OK 0 0 := ok_box l10_b0 (by decide) (by decide)

end FourTiesColour
