import FourTiesColour.Run_l32_0

namespace FourTiesColour

theorem l32_b0 : l32.BoxOK [0] (box0 9 [0, 0, 1]) :=
  (box_split 0 (box_split 1 l32_g0.1 l32_g1.1) l32_g1.2.1)

theorem l32_ok : l32.OK 0 0 := ok_box l32_b0 (by decide) (by decide)

end FourTiesColour
