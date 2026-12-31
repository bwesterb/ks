import ThreeTerminals.Five
import ThreeTerminals.Data.T1C0
import ThreeTerminals.Data.T2C0
import ThreeTerminals.Data.T3C0
import ThreeTerminals.Data.T4C0
import ThreeTerminals.Data.T5C0
import ThreeTerminals.Data.T6C0
import ThreeTerminals.Data.T7C0
import ThreeTerminals.Data.T8C0
import ThreeTerminals.Data.T9C0
import ThreeTerminals.Data.T10C0
import ThreeTerminals.Data.T11C0
import ThreeTerminals.Data.T12C0
import ThreeTerminals.Data.T12C1
import ThreeTerminals.Data.T13C0
import ThreeTerminals.Data.T13C1
import ThreeTerminals.Data.T13C2
import ThreeTerminals.Data.T13C3
import ThreeTerminals.Data.T13C4
import ThreeTerminals.Data.T13C5
import ThreeTerminals.Data.T14C0
import ThreeTerminals.Data.T14C1
import ThreeTerminals.Data.T14C2
import ThreeTerminals.Data.T14C3
import ThreeTerminals.Data.T14C4
import ThreeTerminals.Data.T14C5
import ThreeTerminals.Data.T14C6
import ThreeTerminals.Data.T14C7
import ThreeTerminals.Data.T14C8
import ThreeTerminals.Data.T14C9
import ThreeTerminals.Data.T14C10
import ThreeTerminals.Data.T14C11
import ThreeTerminals.Data.T14C12
import ThreeTerminals.Data.T14C13
import ThreeTerminals.Data.T14C14
import ThreeTerminals.Data.T14C15
import ThreeTerminals.Data.T14C16
import ThreeTerminals.Data.T14C17
import ThreeTerminals.Data.T14C18
import ThreeTerminals.Data.T14C19
import ThreeTerminals.Data.T14C20
import ThreeTerminals.Data.T14C21
import ThreeTerminals.Data.T14C22
import ThreeTerminals.Data.T14C23
import ThreeTerminals.Data.T14C24
import ThreeTerminals.Data.T14C25
import ThreeTerminals.Data.T14C26
import ThreeTerminals.Data.T14C27
import ThreeTerminals.Data.T14C28
import ThreeTerminals.Data.T14C29
import ThreeTerminals.Data.T14C30
import ThreeTerminals.Data.T14C31
import ThreeTerminals.Data.T14C32
import ThreeTerminals.Data.T15C0
import ThreeTerminals.Data.T15C1
import ThreeTerminals.Data.T15C2
import ThreeTerminals.Data.T15C3
import ThreeTerminals.Data.T15C4
import ThreeTerminals.Data.T15C5
import ThreeTerminals.Data.T15C6
import ThreeTerminals.Data.T15C7
import ThreeTerminals.Data.T15C8
import ThreeTerminals.Data.T15C9
import ThreeTerminals.Data.T15C10
import ThreeTerminals.Data.T15C11

/-! # The search through 14 vertices, and the fifteen vertices in five disjoint triangles

The data are checked by the kernel, a piece at a time, in the files `Data/`; here the pieces are put together. -/

namespace ThreeTerminals

theorem p1 : Piece t1 0 1 1 0 1 :=
  (piece_of c1_0 (by decide +kernel : 1 = _))

theorem p2 : Piece t2 0 1 2 0 1 :=
  (piece_of c2_0 (by decide +kernel : 1 = _))

theorem p3 : Piece t3 1 2 3 0 2 :=
  (piece_of c3_0 (by decide +kernel : 2 = _))

theorem p4 : Piece t4 1 2 4 0 2 :=
  (piece_of c4_0 (by decide +kernel : 2 = _))

theorem p5 : Piece t5 2 3 5 0 3 :=
  (piece_of c5_0 (by decide +kernel : 3 = _))

theorem p6 : Piece t6 3 5 6 0 5 :=
  (piece_of c6_0 (by decide +kernel : 5 = _))

theorem p7 : Piece t7 3 6 7 0 6 :=
  (piece_of c7_0 (by decide +kernel : 6 = _))

theorem p8 : Piece t8 4 10 8 0 10 :=
  (piece_of c8_0 (by decide +kernel : 10 = _))

theorem p9 : Piece t9 5 18 9 0 18 :=
  (piece_of c9_0 (by decide +kernel : 18 = _))

theorem p10 : Piece t10 6 38 10 0 38 :=
  (piece_of c10_0 (by decide +kernel : 38 = _))

theorem p11 : Piece t11 7 85 11 0 85 :=
  (piece_of c11_0 (by decide +kernel : 85 = _))

theorem p12 : Piece t12 9 288 12 0 288 :=
  ((piece_of c12_0 (by decide +kernel : 250 = _)).append
    (piece_of c12_1 (by decide +kernel : 288 = _)))

theorem p13 : Piece t13 11 1314 13 0 1314 :=
  ((((((piece_of c13_0 (by decide +kernel : 98 = _)).append
    (piece_of c13_1 (by decide +kernel : 321 = _))).append
    (piece_of c13_2 (by decide +kernel : 571 = _))).append
    (piece_of c13_3 (by decide +kernel : 821 = _))).append
    (piece_of c13_4 (by decide +kernel : 1071 = _))).append
    (piece_of c13_5 (by decide +kernel : 1314 = _)))

theorem p14 : Piece t14 13 7236 14 0 7236 :=
  (((((((((((((((((((((((((((((((((piece_of c14_0 (by decide +kernel : 76 = _)).append
    (piece_of c14_1 (by decide +kernel : 175 = _))).append
    (piece_of c14_2 (by decide +kernel : 298 = _))).append
    (piece_of c14_3 (by decide +kernel : 423 = _))).append
    (piece_of c14_4 (by decide +kernel : 595 = _))).append
    (piece_of c14_5 (by decide +kernel : 771 = _))).append
    (piece_of c14_6 (by decide +kernel : 950 = _))).append
    (piece_of c14_7 (by decide +kernel : 1157 = _))).append
    (piece_of c14_8 (by decide +kernel : 1407 = _))).append
    (piece_of c14_9 (by decide +kernel : 1652 = _))).append
    (piece_of c14_10 (by decide +kernel : 1901 = _))).append
    (piece_of c14_11 (by decide +kernel : 2151 = _))).append
    (piece_of c14_12 (by decide +kernel : 2401 = _))).append
    (piece_of c14_13 (by decide +kernel : 2651 = _))).append
    (piece_of c14_14 (by decide +kernel : 2901 = _))).append
    (piece_of c14_15 (by decide +kernel : 3151 = _))).append
    (piece_of c14_16 (by decide +kernel : 3401 = _))).append
    (piece_of c14_17 (by decide +kernel : 3651 = _))).append
    (piece_of c14_18 (by decide +kernel : 3901 = _))).append
    (piece_of c14_19 (by decide +kernel : 4151 = _))).append
    (piece_of c14_20 (by decide +kernel : 4401 = _))).append
    (piece_of c14_21 (by decide +kernel : 4651 = _))).append
    (piece_of c14_22 (by decide +kernel : 4901 = _))).append
    (piece_of c14_23 (by decide +kernel : 5151 = _))).append
    (piece_of c14_24 (by decide +kernel : 5401 = _))).append
    (piece_of c14_25 (by decide +kernel : 5651 = _))).append
    (piece_of c14_26 (by decide +kernel : 5901 = _))).append
    (piece_of c14_27 (by decide +kernel : 6151 = _))).append
    (piece_of c14_28 (by decide +kernel : 6401 = _))).append
    (piece_of c14_29 (by decide +kernel : 6651 = _))).append
    (piece_of c14_30 (by decide +kernel : 6901 = _))).append
    (piece_of c14_31 (by decide +kernel : 7151 = _))).append
    (piece_of c14_32 (by decide +kernel : 7236 = _)))

theorem p15 : Piece5 t15 12 2098 15 0 2098 :=
  ((((((((((((piece5_of c15_0 (by decide +kernel : 66 = _)).append
    (piece5_of c15_1 (by decide +kernel : 157 = _))).append
    (piece5_of c15_2 (by decide +kernel : 282 = _))).append
    (piece5_of c15_3 (by decide +kernel : 427 = _))).append
    (piece5_of c15_4 (by decide +kernel : 633 = _))).append
    (piece5_of c15_5 (by decide +kernel : 822 = _))).append
    (piece5_of c15_6 (by decide +kernel : 1072 = _))).append
    (piece5_of c15_7 (by decide +kernel : 1322 = _))).append
    (piece5_of c15_8 (by decide +kernel : 1572 = _))).append
    (piece5_of c15_9 (by decide +kernel : 1822 = _))).append
    (piece5_of c15_10 (by decide +kernel : 2072 = _))).append
    (piece5_of c15_11 (by decide +kernel : 2098 = _)))

/-- **The search through 14 vertices**, by the kernel: 1, 0, 1, 2, 2, 4, 11, 26, 69, 263, 1279, 7176 graphs on 3, ..., 14 vertices. -/
theorem search14 : Search14 := by
  intro n hn G m hsq hcov hp h0
  have pos : 0 < n := (Nat.zero_le _).trans_lt (m 0).2
  interval_cases n
  · exact goal_of (by norm_num) p1 (by norm_num) (by decide +kernel) G hsq hcov m hp h0
  · exact goal_of (by norm_num) p2 (by norm_num) (by decide +kernel) G hsq hcov m hp h0
  · exact goal_of (by norm_num) p3 (by norm_num) (by decide +kernel) G hsq hcov m hp h0
  · exact goal_of (by norm_num) p4 (by norm_num) (by decide +kernel) G hsq hcov m hp h0
  · exact goal_of (by norm_num) p5 (by norm_num) (by decide +kernel) G hsq hcov m hp h0
  · exact goal_of (by norm_num) p6 (by norm_num) (by decide +kernel) G hsq hcov m hp h0
  · exact goal_of (by norm_num) p7 (by norm_num) (by decide +kernel) G hsq hcov m hp h0
  · exact goal_of (by norm_num) p8 (by norm_num) (by decide +kernel) G hsq hcov m hp h0
  · exact goal_of (by norm_num) p9 (by norm_num) (by decide +kernel) G hsq hcov m hp h0
  · exact goal_of (by norm_num) p10 (by norm_num) (by decide +kernel) G hsq hcov m hp h0
  · exact goal_of (by norm_num) p11 (by norm_num) (by decide +kernel) G hsq hcov m hp h0
  · exact goal_of (by norm_num) p12 (by norm_num) (by decide +kernel) G hsq hcov m hp h0
  · exact goal_of (by norm_num) p13 (by norm_num) (by decide +kernel) G hsq hcov m hp h0
  · exact goal_of (by norm_num) p14 (by norm_num) (by decide +kernel) G hsq hcov m hp h0

open Classical in
/-- **Fifteen vertices and at most five triangles**, by the kernel: 2,093 graphs.  A type with full pair projections that lacks 000
contains 111. -/
theorem search15 (G : SimpleGraph (Fin 15)) (hsq : SevenApart.NoSquare G) (hcov : Covered G) (h : (G.cliqueFinset 3).card ≤ 5) : Goal5 G :=
  goal5_of (by norm_num) p15 (by norm_num) (by decide +kernel) G hsq hcov (disj_of_card hcov h)

end ThreeTerminals
