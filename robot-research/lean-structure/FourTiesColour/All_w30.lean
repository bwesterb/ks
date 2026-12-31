import FourTiesColour.Run_w30_0

namespace FourTiesColour

theorem w30_b0 : w30.BoxOK [0] (box0 9 [0, 0, 0]) :=
  (box_split 0 (box_split 1 (box_split 2 w30_g0.1 (box_split 0 (box_split 1 w30_g0.2.1 (box_split 2 (box_split 0 w30_g0.2.2.1 (box_split 1 w30_g0.2.2.2.1 w30_g1.1)) (box_bad (by decide) (by decide)))) w30_g1.2.1)) w30_g1.2.2.1) w30_g1.2.2.2.1)

theorem w30_ok : w30.OK 0 0 := ok_box w30_b0 (by decide) (by decide)

end FourTiesColour
