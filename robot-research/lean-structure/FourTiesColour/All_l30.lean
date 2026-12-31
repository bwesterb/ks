import FourTiesColour.Run_l30_0

namespace FourTiesColour

theorem l30_b0 : l30.BoxOK [0] (box0 9 [0, 0, 0]) :=
  (box_split 0 (box_split 1 (box_split 2 l30_g0.1 (box_split 0 (box_split 1 l30_g0.2.1 l30_g1.1) l30_g1.2.1)) l30_g2.1) l30_g2.2.1)

theorem l30_ok : l30.OK 0 0 := ok_box l30_b0 (by decide) (by decide)

end FourTiesColour
