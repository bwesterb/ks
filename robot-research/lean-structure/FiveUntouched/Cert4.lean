import FiveUntouched.Cert4_0
import FiveUntouched.Cert4_1
import FiveUntouched.Cert4_2
import FiveUntouched.Cert4_3
import FiveUntouched.Cert4_4
import FiveUntouched.Cert4_5

namespace FiveUntouched
namespace Chk

theorem dead4 : Dead 4 false (0, 1073741824) (0, 1073741824) (0, 1073741824) :=
  (dead_r 536870912 (dead_y 536870912 d4_0 (dead_z 536870912 d4_1 (dead_r 268435456 d4_2 (dead_y 805306368 d4_3 (dead_z 805306368 d4_4 d4_5))))) (dead_y 536870912 d4_6 (dead_z 536870912 d4_7 (dead_r 805306368 (dead_y 805306368 d4_8 (dead_z 805306368 d4_9 (dead_r 671088640 (dead_y 939524096 d4_10 d4_11) (dead_y 939524096 d4_12 (dead_z 939524096 d4_13 (dead_r 738197504 d4_14 (dead_y 1006632960 d4_15 d4_16))))))) (dead_y 805306368 (dead_z 805306368 d4_17 (dead_r 939524096 d4_18 d4_19)) (dead_z 805306368 (dead_r 939524096 d4_20 d4_21) (dead_r 939524096 (dead_y 939524096 (dead_z 939524096 d4_22 (dead_r 872415232 d4_23 d4_24)) (dead_z 939524096 d4_25 (dead_r 872415232 (dead_y 1006632960 d4_26 (dead_z 1006632960 d4_27 d4_28)) (dead_y 1006632960 d4_29 (dead_z 1006632960 d4_30 d4_31))))) (dead_y 939524096 (dead_z 939524096 d4_32 (dead_r 1006632960 d4_33 d4_34)) (dead_z 939524096 (dead_r 1006632960 d4_35 d4_36) (dead_r 1006632960 d4_37 d4_38))))))))))

end Chk
end FiveUntouched
