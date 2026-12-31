import FourTiesColour.Run_w31_0
import FourTiesColour.Run_w31_1
import FourTiesColour.Run_w31_2

namespace FourTiesColour

theorem w31_b0 : w31.BoxOK [0] (box0 9 [0, 1, 1]) :=
  (box_split 0 (box_split 1 (box_split 2 w31_g0.1 (box_split 0 w31_g0.2.1 (box_split 1 (box_split 2 (box_split 0 (box_split 1 w31_g1.1 w31_g2.1) (box_split 1 w31_g2.2.1 (box_split 2 w31_g3.1 w31_g4.1))) (box_bad (by decide) (by decide))) w31_g4.2.1))) w31_g4.2.2.1) w31_g5.1)

theorem w31_ok : w31.OK 0 0 := ok_box w31_b0 (by decide) (by decide)

end FourTiesColour
