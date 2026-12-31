import FourTiesColour.Run_l41_0

namespace FourTiesColour

theorem l41_b0 : l41.BoxOK [0] (box0 9 [0, 1, 1, 1]) :=
  (box_split 0 (box_split 1 (box_split 2 l41_g0.1 l41_g1.1) l41_g1.2.1) l41_g2.1)

theorem l41_ok : l41.OK 0 0 := ok_box l41_b0 (by decide) (by decide)

end FourTiesColour
