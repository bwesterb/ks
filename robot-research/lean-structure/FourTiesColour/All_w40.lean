import FourTiesColour.Run_w40_0
import FourTiesColour.Run_w40_1

namespace FourTiesColour

theorem w40_b0 : w40.BoxOK [0] (box0 9 [0, 0, 0, 0]) :=
  (box_split 0 (box_split 1 (box_split 2 (box_split 3 w40_g0.1 (box_split 0 (box_split 1 w40_g0.2.1 w40_g1.1) w40_g1.2.1)) w40_g2.1) w40_g2.2.1) w40_g2.2.2.1)

theorem w40_ok : w40.OK 0 0 := ok_box w40_b0 (by decide) (by decide)

end FourTiesColour
