import ThreeTerminals.Search
import SmallCuts.Sep.S3C0
import SmallCuts.Sep.S4C0
import SmallCuts.Sep.S5C0
import SmallCuts.Sep.S6C0
import SmallCuts.Sep.S7C0
import SmallCuts.Sep.S8C0
import SmallCuts.Sep.S9C0
import SmallCuts.Sep.S10C0
import SmallCuts.Sep.S11C0
import SmallCuts.Sep.S12C0
import SmallCuts.Sep.S12C1
import SmallCuts.Sep.S13C0
import SmallCuts.Sep.S13C1
import SmallCuts.Sep.S13C2
import SmallCuts.Sep.S13C3
import SmallCuts.Sep.S13C4
import SmallCuts.Sep.S13C5
import SmallCuts.Sep.S14C0
import SmallCuts.Sep.S14C1
import SmallCuts.Sep.S14C2
import SmallCuts.Sep.S14C3
import SmallCuts.Sep.S14C4
import SmallCuts.Sep.S14C5
import SmallCuts.Sep.S14C6
import SmallCuts.Sep.S14C7
import SmallCuts.Sep.S14C8
import SmallCuts.Sep.S14C9
import SmallCuts.Sep.S14C10
import SmallCuts.Sep.S14C11
import SmallCuts.Sep.S14C12
import SmallCuts.Sep.S14C13
import SmallCuts.Sep.S14C14
import SmallCuts.Sep.S14C15
import SmallCuts.Sep.S14C16
import SmallCuts.Sep.S14C17
import SmallCuts.Sep.S14C18
import SmallCuts.Sep.S14C19
import SmallCuts.Sep.S14C20
import SmallCuts.Sep.S14C21
import SmallCuts.Sep.S14C22
import SmallCuts.Sep.S14C23
import SmallCuts.Sep.S14C24
import SmallCuts.Sep.S14C25
import SmallCuts.Sep.S14C26
import SmallCuts.Sep.S14C27
import SmallCuts.Sep.S14C28

/-! # No two vertices are always equal, through 14 vertices: the pieces of the check put together.  Written by num/sep.py. -/

namespace SmallCuts
open ThreeTerminals

/-- **Through fourteen vertices no two vertices always have the same value** (all graphs without a four-cycle with every vertex in a triangle). -/
theorem equal_search : ∀ n ≤ 14, ∀ G : SimpleGraph (Fin n), SevenApart.NoSquare G → Covered G → Apart2 G := by
  intro n hn G hsq hcov
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · exact fun i => i.elim0
  interval_cases n
  · exact apart_one hcov
  · exact apart_two hcov
  · exact apart_of (by norm_num) p3 (by norm_num) (by decide +kernel) (by norm_num)
      (sepPiece_of s3_0 (by decide +kernel : 2 = _)) hsq hcov
  · exact apart_of (by norm_num) p4 (by norm_num) (by decide +kernel) (by norm_num)
      (sepPiece_of s4_0 (by decide +kernel : 2 = _)) hsq hcov
  · exact apart_of (by norm_num) p5 (by norm_num) (by decide +kernel) (by norm_num)
      (sepPiece_of s5_0 (by decide +kernel : 3 = _)) hsq hcov
  · exact apart_of (by norm_num) p6 (by norm_num) (by decide +kernel) (by norm_num)
      (sepPiece_of s6_0 (by decide +kernel : 5 = _)) hsq hcov
  · exact apart_of (by norm_num) p7 (by norm_num) (by decide +kernel) (by norm_num)
      (sepPiece_of s7_0 (by decide +kernel : 6 = _)) hsq hcov
  · exact apart_of (by norm_num) p8 (by norm_num) (by decide +kernel) (by norm_num)
      (sepPiece_of s8_0 (by decide +kernel : 10 = _)) hsq hcov
  · exact apart_of (by norm_num) p9 (by norm_num) (by decide +kernel) (by norm_num)
      (sepPiece_of s9_0 (by decide +kernel : 18 = _)) hsq hcov
  · exact apart_of (by norm_num) p10 (by norm_num) (by decide +kernel) (by norm_num)
      (sepPiece_of s10_0 (by decide +kernel : 38 = _)) hsq hcov
  · exact apart_of (by norm_num) p11 (by norm_num) (by decide +kernel) (by norm_num)
      (sepPiece_of s11_0 (by decide +kernel : 85 = _)) hsq hcov
  · exact apart_of (by norm_num) p12 (by norm_num) (by decide +kernel) (by norm_num)
      ((sepPiece_of s12_0 (by decide +kernel : 250 = _)).append
      (sepPiece_of s12_1 (by decide +kernel : 288 = _))) hsq hcov
  · exact apart_of (by norm_num) p13 (by norm_num) (by decide +kernel) (by norm_num)
      ((((((sepPiece_of s13_0 (by decide +kernel : 250 = _)).append
      (sepPiece_of s13_1 (by decide +kernel : 500 = _))).append
      (sepPiece_of s13_2 (by decide +kernel : 750 = _))).append
      (sepPiece_of s13_3 (by decide +kernel : 1000 = _))).append
      (sepPiece_of s13_4 (by decide +kernel : 1250 = _))).append
      (sepPiece_of s13_5 (by decide +kernel : 1314 = _))) hsq hcov
  · exact apart_of (by norm_num) p14 (by norm_num) (by decide +kernel) (by norm_num)
      (((((((((((((((((((((((((((((sepPiece_of s14_0 (by decide +kernel : 250 = _)).append
      (sepPiece_of s14_1 (by decide +kernel : 500 = _))).append
      (sepPiece_of s14_2 (by decide +kernel : 750 = _))).append
      (sepPiece_of s14_3 (by decide +kernel : 1000 = _))).append
      (sepPiece_of s14_4 (by decide +kernel : 1250 = _))).append
      (sepPiece_of s14_5 (by decide +kernel : 1500 = _))).append
      (sepPiece_of s14_6 (by decide +kernel : 1750 = _))).append
      (sepPiece_of s14_7 (by decide +kernel : 2000 = _))).append
      (sepPiece_of s14_8 (by decide +kernel : 2250 = _))).append
      (sepPiece_of s14_9 (by decide +kernel : 2500 = _))).append
      (sepPiece_of s14_10 (by decide +kernel : 2750 = _))).append
      (sepPiece_of s14_11 (by decide +kernel : 3000 = _))).append
      (sepPiece_of s14_12 (by decide +kernel : 3250 = _))).append
      (sepPiece_of s14_13 (by decide +kernel : 3500 = _))).append
      (sepPiece_of s14_14 (by decide +kernel : 3750 = _))).append
      (sepPiece_of s14_15 (by decide +kernel : 4000 = _))).append
      (sepPiece_of s14_16 (by decide +kernel : 4250 = _))).append
      (sepPiece_of s14_17 (by decide +kernel : 4500 = _))).append
      (sepPiece_of s14_18 (by decide +kernel : 4750 = _))).append
      (sepPiece_of s14_19 (by decide +kernel : 5000 = _))).append
      (sepPiece_of s14_20 (by decide +kernel : 5250 = _))).append
      (sepPiece_of s14_21 (by decide +kernel : 5500 = _))).append
      (sepPiece_of s14_22 (by decide +kernel : 5750 = _))).append
      (sepPiece_of s14_23 (by decide +kernel : 6000 = _))).append
      (sepPiece_of s14_24 (by decide +kernel : 6250 = _))).append
      (sepPiece_of s14_25 (by decide +kernel : 6500 = _))).append
      (sepPiece_of s14_26 (by decide +kernel : 6750 = _))).append
      (sepPiece_of s14_27 (by decide +kernel : 7000 = _))).append
      (sepPiece_of s14_28 (by decide +kernel : 7236 = _))) hsq hcov

end SmallCuts
