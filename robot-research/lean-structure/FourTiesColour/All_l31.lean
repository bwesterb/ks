import FourTiesColour.Run_l31_0
import FourTiesColour.Run_l31_1
import FourTiesColour.Run_l31_2

namespace FourTiesColour

theorem l31_b0 : l31.BoxOK [0] (box0 9 [0, 1, 1]) :=
  (box_split 0 (box_split 1 (box_split 2 l31_g0.1 (box_split 0 (box_split 1 l31_g0.2.1 l31_g1.1) l31_g2.1)) l31_g2.2.1) (box_split 1 (box_split 2 (box_split 0 (box_split 1 (box_split 2 l31_g3.1 l31_g4.1) l31_g4.2.1) (box_bad (by decide) (by decide))) l31_g4.2.2.1) l31_g4.2.2.2.1))

theorem l31_ok : l31.OK 0 0 := ok_box l31_b0 (by decide) (by decide)

end FourTiesColour
