import AngleTables.Prog

/-!
# The problems

`p_…`: a private ray, `q_…`: with the first blocker near a mate; `c0_…`, `c1_…`: a centre without, with a centre mate.  The
letters are the labels of the blockers (`Lab`).  Written by `num/mk.py`; `Task.good` is checked for each of them.
-/

namespace AngleTables

set_option maxRecDepth 20000

def m1 : List (List (ℕ × ℕ) × ℕ) :=
  [([], 0)]
def m2 : List (List (ℕ × ℕ) × ℕ) :=
  [([], 0),
   ([(0, 1)], 13824000)]
def m3 : List (List (ℕ × ℕ) × ℕ) :=
  [([], 0),
   ([(0, 1)], 13824000),
   ([(0, 2)], 13824000),
   ([(1, 2)], 13824000)]
def m3_0_1 : List (List (ℕ × ℕ) × ℕ) :=
  [([], 0),
   ([(0, 1)], 5068800),
   ([(0, 2)], 9446400),
   ([(1, 2)], 9446400)]
def m3_1 : List (List (ℕ × ℕ) × ℕ) :=
  [([], 0),
   ([(0, 1)], 9446400),
   ([(0, 2)], 13824000),
   ([(1, 2)], 9446400)]
def m4 : List (List (ℕ × ℕ) × ℕ) :=
  [([], 0),
   ([(0, 1)], 13824000),
   ([(0, 2)], 13824000),
   ([(0, 3)], 13824000),
   ([(1, 2)], 13824000),
   ([(1, 3)], 13824000),
   ([(2, 3)], 13824000),
   ([(0, 1), (2, 3)], 27648000),
   ([(0, 2), (1, 3)], 27648000),
   ([(0, 3), (1, 2)], 27648000)]
def m4_0 : List (List (ℕ × ℕ) × ℕ) :=
  [([], 0),
   ([(0, 1)], 9446400),
   ([(0, 2)], 9446400),
   ([(0, 3)], 9446400),
   ([(1, 2)], 13824000),
   ([(1, 3)], 13824000),
   ([(2, 3)], 13824000),
   ([(0, 1), (2, 3)], 23270400),
   ([(0, 2), (1, 3)], 23270400),
   ([(0, 3), (1, 2)], 23270400)]
def m4_0_1 : List (List (ℕ × ℕ) × ℕ) :=
  [([], 0),
   ([(0, 1)], 5068800),
   ([(0, 2)], 9446400),
   ([(0, 3)], 9446400),
   ([(1, 2)], 9446400),
   ([(1, 3)], 9446400),
   ([(2, 3)], 13824000),
   ([(0, 1), (2, 3)], 18892800),
   ([(0, 2), (1, 3)], 18892800),
   ([(0, 3), (1, 2)], 18892800)]
def m4_0_1_2 : List (List (ℕ × ℕ) × ℕ) :=
  [([], 0),
   ([(0, 1)], 5068800),
   ([(0, 2)], 5068800),
   ([(0, 3)], 9446400),
   ([(1, 2)], 5068800),
   ([(1, 3)], 9446400),
   ([(2, 3)], 9446400),
   ([(0, 1), (2, 3)], 14515200),
   ([(0, 2), (1, 3)], 14515200),
   ([(0, 3), (1, 2)], 14515200)]
def m4_0_1_2_3 : List (List (ℕ × ℕ) × ℕ) :=
  [([], 0),
   ([(0, 1)], 5068800),
   ([(0, 2)], 5068800),
   ([(0, 3)], 5068800),
   ([(1, 2)], 5068800),
   ([(1, 3)], 5068800),
   ([(2, 3)], 5068800),
   ([(0, 1), (2, 3)], 10137600),
   ([(0, 2), (1, 3)], 10137600),
   ([(0, 3), (1, 2)], 10137600)]
def m5 : List (List (ℕ × ℕ) × ℕ) :=
  [([], 0),
   ([(0, 1)], 13824000),
   ([(0, 2)], 13824000),
   ([(0, 3)], 13824000),
   ([(0, 4)], 13824000),
   ([(1, 2)], 13824000),
   ([(1, 3)], 13824000),
   ([(1, 4)], 13824000),
   ([(2, 3)], 13824000),
   ([(2, 4)], 13824000),
   ([(3, 4)], 13824000),
   ([(0, 1), (2, 3)], 27648000),
   ([(0, 1), (2, 4)], 27648000),
   ([(0, 1), (3, 4)], 27648000),
   ([(0, 2), (1, 3)], 27648000),
   ([(0, 2), (1, 4)], 27648000),
   ([(0, 2), (3, 4)], 27648000),
   ([(0, 3), (1, 2)], 27648000),
   ([(0, 3), (1, 4)], 27648000),
   ([(0, 3), (2, 4)], 27648000),
   ([(0, 4), (1, 2)], 27648000),
   ([(0, 4), (1, 3)], 27648000),
   ([(0, 4), (2, 3)], 27648000),
   ([(1, 2), (3, 4)], 27648000),
   ([(1, 3), (2, 4)], 27648000),
   ([(1, 4), (2, 3)], 27648000)]

def p_nn : Task := ⟨false, false, [.n], [.n, .n],
  [0, 0], [(0, 768, 10), (0, 768, 10)], m2, 227542080⟩
theorem p_nn_good : p_nn.good := by decide +kernel
def p_bn : Task := ⟨false, false, [.b, .n], [.b, .n],
  [0, 1], [(0, 768, 10), (0, 768, 10)], m2, 263645280⟩
theorem p_bn_good : p_bn.good := by decide +kernel
def p_bb : Task := ⟨false, false, [.b], [.b, .b],
  [0, 0], [(0, 768, 10), (0, 768, 10)], m2, 299748480⟩
theorem p_bb_good : p_bb.good := by decide +kernel
def p_an : Task := ⟨false, false, [.a, .n], [.a, .n],
  [0, 1], [(0, 768, 10), (0, 768, 10)], m2, 227933280⟩
theorem p_an_good : p_an.good := by decide +kernel
def p_rn : Task := ⟨false, false, [.r, .n], [.r, .n],
  [0, 1], [(0, 768, 10), (0, 768, 10)], m2, 211687488⟩
theorem p_rn_good : p_rn.good := by decide +kernel
def p_rr : Task := ⟨false, false, [.r], [.r, .r],
  [0, 0], [(0, 768, 10), (0, 768, 10)], m2, 195832896⟩
theorem p_rr_good : p_rr.good := by decide +kernel
def p_ar : Task := ⟨false, false, [.a, .r], [.a, .r],
  [0, 1], [(0, 768, 10), (0, 768, 10)], m2, 212078688⟩
theorem p_ar_good : p_ar.good := by decide +kernel
def p_br : Task := ⟨false, false, [.b, .r], [.b, .r],
  [0, 1], [(0, 768, 10), (0, 768, 10)], m2, 247790688⟩
theorem p_br_good : p_br.good := by decide +kernel
def p_bbn : Task := ⟨false, false, [.b, .n], [.b, .b, .n],
  [0, 0, 1], [(0, 768, 10), (0, 768, 10), (0, 768, 10)], m3, 341412000⟩
theorem p_bbn_good : p_bbn.good := by decide +kernel
def q_bnn : Task := ⟨false, false, [.b, .n], [.b, .n, .n],
  [0, 1, 1], [(0, 36, 6), (0, 768, 10), (0, 768, 10)], m3, 300915840⟩
theorem q_bnn_good : q_bnn.good := by decide +kernel
def q_bnr : Task := ⟨false, false, [.b, .n, .r], [.b, .n, .r],
  [0, 1, 2], [(0, 36, 6), (0, 768, 10), (0, 768, 10)], m3, 285061248⟩
theorem q_bnr_good : q_bnr.good := by decide +kernel
def q_brr : Task := ⟨false, false, [.b, .r], [.b, .r, .r],
  [0, 1, 1], [(0, 36, 6), (0, 768, 10), (0, 768, 10)], m3, 269206656⟩
theorem q_brr_good : q_brr.good := by decide +kernel
def p_ttn : Task := ⟨false, false, [.t, .n], [.t, .t, .n],
  [0, 0, 1], [(0, 384, 9), (0, 384, 9), (0, 768, 10)], m3, 296521824⟩
theorem p_ttn_good : p_ttn.good := by decide +kernel
def p_ttr : Task := ⟨false, false, [.t, .r], [.t, .t, .r],
  [0, 0, 1], [(0, 384, 9), (0, 384, 9), (0, 768, 10)], m3, 280667232⟩
theorem p_ttr_good : p_ttr.good := by decide +kernel
def p_ttb : Task := ⟨false, false, [.t, .b], [.t, .t, .b],
  [0, 0, 1], [(0, 384, 9), (0, 384, 9), (0, 768, 10)], m3, 332625024⟩
theorem p_ttb_good : p_ttb.good := by decide +kernel
def p_tdn : Task := ⟨false, false, [.t, .d, .n], [.t, .d, .n],
  [0, 1, 2], [(0, 384, 9), (0, 384, 9), (0, 768, 10)], m3_1, 280667232⟩
theorem p_tdn_good : p_tdn.good := by decide +kernel
def p_tdr : Task := ⟨false, false, [.t, .d, .r], [.t, .d, .r],
  [0, 1, 2], [(0, 384, 9), (0, 384, 9), (0, 768, 10)], m3_1, 264812640⟩
theorem p_tdr_good : p_tdr.good := by decide +kernel
def p_tdb : Task := ⟨false, false, [.t, .d, .b], [.t, .d, .b],
  [0, 1, 2], [(0, 384, 9), (0, 384, 9), (0, 768, 10)], m3_1, 316770432⟩
theorem p_tdb_good : p_tdb.good := by decide +kernel
def p_ddn : Task := ⟨false, false, [.d, .n], [.d, .d, .n],
  [0, 0, 1], [(0, 384, 9), (0, 384, 9), (0, 768, 10)], m3_0_1, 264812640⟩
theorem p_ddn_good : p_ddn.good := by decide +kernel
def p_ddr : Task := ⟨false, false, [.d, .r], [.d, .d, .r],
  [0, 0, 1], [(0, 384, 9), (0, 384, 9), (0, 768, 10)], m3_0_1, 248958048⟩
theorem p_ddr_good : p_ddr.good := by decide +kernel
def p_ddb : Task := ⟨false, false, [.d, .b], [.d, .d, .b],
  [0, 0, 1], [(0, 384, 9), (0, 384, 9), (0, 768, 10)], m3_0_1, 300915840⟩
theorem p_ddb_good : p_ddb.good := by decide +kernel
def p_btn : Task := ⟨false, false, [.b, .t, .n], [.b, .t, .n],
  [0, 1, 2], [(36, 348, 9), (0, 384, 9), (0, 768, 10)], m3, 316770432⟩
theorem p_btn_good : p_btn.good := by decide +kernel
def p_btr : Task := ⟨false, false, [.b, .t, .r], [.b, .t, .r],
  [0, 1, 2], [(36, 348, 9), (0, 384, 9), (0, 768, 10)], m3, 300915840⟩
theorem p_btr_good : p_btr.good := by decide +kernel
def p_bdn : Task := ⟨false, false, [.b, .d, .n], [.b, .d, .n],
  [0, 1, 2], [(36, 348, 9), (0, 384, 9), (0, 768, 10)], m3_1, 300915840⟩
theorem p_bdn_good : p_bdn.good := by decide +kernel
def p_bdr : Task := ⟨false, false, [.b, .d, .r], [.b, .d, .r],
  [0, 1, 2], [(36, 348, 9), (0, 384, 9), (0, 768, 10)], m3_1, 285061248⟩
theorem p_bdr_good : p_bdr.good := by decide +kernel
def p_bnnn : Task := ⟨false, false, [.b, .n], [.b, .n, .n, .n],
  [0, 1, 1, 1], [(0, 768, 10), (0, 768, 10), (0, 768, 10), (0, 768, 10)], m4, 338186400⟩
theorem p_bnnn_good : p_bnnn.good := by decide +kernel
def p_tttt : Task := ⟨false, false, [.t], [.t, .t, .t, .t],
  [0, 0, 0, 0], [(0, 768, 10), (0, 768, 10), (0, 768, 10), (0, 768, 10)], m4, 365501568⟩
theorem p_tttt_good : p_tttt.good := by decide +kernel
def p_dttt : Task := ⟨false, false, [.d, .t], [.d, .t, .t, .t],
  [0, 1, 1, 1], [(0, 768, 10), (0, 768, 10), (0, 768, 10), (0, 768, 10)], m4_0, 349646976⟩
theorem p_dttt_good : p_dttt.good := by decide +kernel
def p_ddtt : Task := ⟨false, false, [.d, .t], [.d, .d, .t, .t],
  [0, 0, 1, 1], [(0, 768, 10), (0, 768, 10), (0, 768, 10), (0, 768, 10)], m4_0_1, 333792384⟩
theorem p_ddtt_good : p_ddtt.good := by decide +kernel
def p_dddt : Task := ⟨false, false, [.d, .t], [.d, .d, .d, .t],
  [0, 0, 0, 1], [(0, 768, 10), (0, 768, 10), (0, 768, 10), (0, 768, 10)], m4_0_1_2, 317937792⟩
theorem p_dddt_good : p_dddt.good := by decide +kernel
def p_dddd : Task := ⟨false, false, [.d], [.d, .d, .d, .d],
  [0, 0, 0, 0], [(0, 768, 10), (0, 768, 10), (0, 768, 10), (0, 768, 10)], m4_0_1_2_3, 302083200⟩
theorem p_dddd_good : p_dddd.good := by decide +kernel
def p_nnnnn : Task := ⟨false, false, [.n], [.n, .n, .n, .n, .n],
  [0, 0, 0, 0, 0], [(0, 768, 10), (0, 768, 10), (0, 768, 10), (0, 768, 10), (0, 768, 10)], m5, 339353760⟩
theorem p_nnnnn_good : p_nnnnn.good := by decide +kernel
def c0_p : Task := ⟨true, false, [.p], [.p],
  [0], [(0, 768, 10)], m1, 151464000⟩
theorem c0_p_good : c0_p.good := by decide +kernel
def c0_q : Task := ⟨true, false, [.q], [.q],
  [0], [(0, 768, 10)], m1, 200784000⟩
theorem c0_q_good : c0_q.good := by decide +kernel
def c1_p : Task := ⟨true, true, [.p], [.p],
  [0], [(0, 768, 10)], m2, 262524000⟩
theorem c1_p_good : c1_p.good := by decide +kernel
def c1_q : Task := ⟨true, true, [.q], [.q],
  [0], [(0, 768, 10)], m2, 317988000⟩
theorem c1_q_good : c1_q.good := by decide +kernel
def c0_pp : Task := ⟨true, false, [.p], [.p, .p],
  [0, 0], [(0, 768, 10), (0, 768, 10)], m2, 280656000⟩
theorem c0_pp_good : c0_pp.good := by decide +kernel
def c0_qp : Task := ⟨true, false, [.q, .p], [.q, .p],
  [0, 1], [(0, 768, 10), (0, 768, 10)], m2, 328440000⟩
theorem c0_qp_good : c0_qp.good := by decide +kernel
def c0_qq : Task := ⟨true, false, [.q], [.q, .q],
  [0, 0], [(0, 768, 10), (0, 768, 10)], m2, 381216000⟩
theorem c0_qq_good : c0_qq.good := by decide +kernel
def c1_pp : Task := ⟨true, true, [.p], [.p, .p],
  [0, 0], [(0, 768, 10), (0, 768, 10)], m3, 355428000⟩
theorem c1_pp_good : c1_pp.good := by decide +kernel
def c1_qn : Task := ⟨true, true, [.q, .n], [.q, .n],
  [0, 1], [(0, 768, 10), (0, 768, 10)], m3, 453708000⟩
theorem c1_qn_good : c1_qn.good := by decide +kernel
def c0_ppp : Task := ⟨true, false, [.p], [.p, .p, .p],
  [0, 0, 0], [(0, 768, 10), (0, 768, 10), (0, 768, 10)], m3, 334276800⟩
theorem c0_ppp_good : c0_ppp.good := by decide +kernel
def c1_nnn : Task := ⟨true, true, [.n], [.n, .n, .n],
  [0, 0, 0], [(0, 768, 10), (0, 768, 10), (0, 768, 10)], m4, 490956000⟩
theorem c1_nnn_good : c1_nnn.good := by decide +kernel
def c0_qnn : Task := ⟨true, false, [.q, .n], [.q, .n, .n],
  [0, 1, 1], [(0, 768, 10), (0, 768, 10), (0, 768, 10)], m3, 468768000⟩
theorem c0_qnn_good : c0_qnn.good := by decide +kernel
def c0_nnnn : Task := ⟨true, false, [.n], [.n, .n, .n, .n],
  [0, 0, 0, 0], [(0, 768, 10), (0, 768, 10), (0, 768, 10), (0, 768, 10)], m4, 513696000⟩
theorem c0_nnnn_good : c0_nnnn.good := by decide +kernel

end AngleTables
