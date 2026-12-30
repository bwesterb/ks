import EndPrices.Statement

/-!
# The certificates: rows of whole numbers, and their check

Written by `gen_rows.py` from `prices.py` of math-model 021.  Everything is checked here by the kernel
(`decide +kernel`, whole-number arithmetic).
-/

namespace EndPrices

/-- A row of `prices.py` (`h, α, β`, the prices `PP, PS, SS` for `k = 1, 2, …, T - 5`), the weights it
gives (`wP` for `z = 0, 1, 2, 3`, `wS` for `z = 0, …, 4`), and the numbers that share them out: a shared
ray hands `toBase d` to each of its bases, `d` the number of shared rays there, and keeps `perShared`;
then each base has at most `perBase`. -/
structure Row where
  (h α β : ℤ)
  (PP PS SS : List ℤ)
  (wP wS : List ℤ)
  (perBase perShared : ℤ)
  (toBase : List ℤ)

/-- The prices: those from S to P are the negative reverse of those from P to S. -/
def Row.price (R : Row) (T : ℕ) : Bool → Bool → ℕ → ℤ
  | false, false, k => R.PP.getD (k - 1) 0
  | false, true, k => R.PS.getD (k - 1) 0
  | true, false, k => -R.PS.getD (T - 5 - k) 0
  | true, true, k => R.SS.getD (k - 1) 0

/-- The weights of the row. -/
def Row.weight (R : Row) : Bool → ℕ → ℤ
  | false, z => R.wP.getD z 0
  | true, z => R.wS.getD z 0

/-- The largest number of shared mates when a base has at most `D ≤ 3` shared rays (a private ray is not
in a base with three). -/
def maxz (D : ℕ) : Bool → ℕ
  | false => min D 2
  | true => 2 * (D - 1)

/-- The prices satisfy (2) for `T` bases; at a type `(A, z, m, q)` the weight is at least the value and
`gain A z m q`; and the weights are shared out.  `D`: at most `D` shared rays in a base. -/
def Row.Valid (R : Row) (T D : ℕ) (gain : Bool → ℕ → ℕ → ℕ → ℤ) : Prop :=
  0 ≤ R.α ∧ 0 ≤ R.β ∧
  (∀ A B, ∀ k < T, ∀ l < T, k + l + 6 ≤ T → R.price T A B (k + 1) + R.price T B A (l + 1) ≤ 0) ∧
  (∀ A, ∀ z < maxz D A + 1, ∀ m < T, ∀ q < m + 1, (m = 0 ∨ z + m + q + 5 ≤ T) →
    value R.h R.α R.β (R.price T) A z m q + gain A z m q ≤ R.weight A z) ∧
  (∀ d < D + 1, (3 - d) * R.weight false d + d * R.toBase.getD d 0 ≤ R.perBase) ∧
  ∀ i < D, ∀ j < D, R.weight true (i + j) ≤
    R.perShared + R.toBase.getD (i + 1) 0 + R.toBase.getD (j + 1) 0

set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 400000 in
instance (R : Row) (T D : ℕ) (gain : Bool → ℕ → ℕ → ℕ → ℤ) : Decidable (R.Valid T D gain) := by
  unfold Row.Valid; infer_instance

/-- What a ray falls short of its weight, 13 bases on 29 rays: 170 for a private ray with one extra
neighbour, 420 with none; 382, 278, 194, 130, 86 for a shared ray with none. -/
def gainThirteen : Bool → ℕ → ℕ → ℕ → ℤ
  | false, _, 0, _ => 420
  | false, _, 1, _ => 170
  | true, 0, 0, _ => 382
  | true, 1, 0, _ => 278
  | true, 2, 0, _ => 194
  | true, 3, 0, _ => 130
  | true, 4, 0, _ => 86
  | _, _, _, _ => 0

/-- Bow-ties and loose bases: 8 for a shared ray (centre) without a shared extra neighbour. -/
def gainBowTies : Bool → ℕ → ℕ → ℕ → ℤ
  | true, _, _, 0 => 8
  | _, _, _, _ => 0

theorem gainThirteen_nonneg (A : Bool) (z m q : ℕ) : 0 ≤ gainThirteen A z m q := by
  unfold gainThirteen
  split <;> norm_num

theorem gainBowTies_nonneg (A : Bool) (z m q : ℕ) : 0 ≤ gainBowTies A z m q := by
  unfold gainBowTies
  split <;> norm_num

/-- 29 rays, 11 bases: `756 E ≤ 720 + 3888·11 + (-3252)·4 = 30480`, so `E ≤ 40`. -/
def row29_11 : Row where
  h := 378
  α := 60
  β := 0
  PP := [-216, -162, -54, 54, 162, 216]
  PS := [-378, -378, -324, -270, -222, -168]
  SS := [-44, -27, -27, 27, 27, 44]
  wP := [1296, 972, 528]
  wS := [462, 225, -12, -306, -720]
  perBase := 3888
  perShared := -3252
  toBase := [0, 1944, 1680, 1296]

theorem row29_11_valid : row29_11.Valid 11 3 (fun _ _ _ _ => 0) := by decide +kernel

/-- 29 rays, 12 bases: `1650 E ≤ 10080 + 8370·12 + (-6390)·7 = 65790`, so `E ≤ 39`. -/
def row29_12 : Row where
  h := 825
  α := 75
  β := 15
  PP := [-414, -345, -220, 0, 220, 345, 414]
  PS := [-825, -825, -825, -525, -395, -15, -15]
  SS := [-180, -150, -120, 0, 120, 150, 180]
  wP := [2790, 2250, 1530]
  wS := [1170, 720, 270, -180, -900]
  perBase := 8370
  perShared := -6390
  toBase := [0, 3870, 3420, 2790]

theorem row29_12_valid : row29_12.Valid 12 3 (fun _ _ _ _ => 0) := by decide +kernel

/-- 29 rays, 13 bases: `348 E ≤ 2664 + 1614·13 + (-1026)·10 = 13386`, so `E ≤ 38`. -/
def row29_13 : Row where
  h := 174
  α := 3
  β := 7
  PP := [-82, -64, -41, -13, 13, 41, 64, 82]
  PS := [-150, -150, -124, -88, -42, -14, 9, 27]
  SS := [-101, -85, -61, -23, 23, 61, 85, 101]
  wP := [538, 476, 414]
  wS := [298, 236, 174, 112, 50]
  perBase := 1614
  perShared := -1026
  toBase := [0, 662, 600, 538]

theorem row29_13_valid : row29_13.Valid 13 3 (gainThirteen) := by decide +kernel

/-- 29 rays, 14 bases: `300 E ≤ 1440 + 1548·14 + (-936)·13 = 10944`, so `E ≤ 36`. -/
def row29_14 : Row where
  h := 150
  α := 0
  β := 6
  PP := [-72, -54, -52, -27, 0, 27, 52, 54, 72]
  PS := [-120, -120, -120, -96, -54, -24, -2, 42, 42]
  SS := [-117, -102, -84, -54, 0, 54, 84, 102, 117]
  wP := [516, 456, 396]
  wS := [336, 264, 210, 156, 96]
  perBase := 1548
  perShared := -936
  toBase := [0, 636, 576, 516]

theorem row29_14_valid : row29_14.Valid 14 3 (fun _ _ _ _ => 0) := by decide +kernel

/-- 30 rays, 11 bases: `14 E ≤ 24 + 72·11 + (-66)·3 = 618`, so `E ≤ 44`. -/
def row30_11 : Row where
  h := 7
  α := 4
  β := 0
  PP := [-4, -3, -1, 1, 3, 4]
  PS := [-17, -17, -9, -5, -4, -4]
  SS := [-1, -1, -1, 1, 1, 1]
  wP := [24, 18, 4]
  wS := [6, 4, -6, -24, -48]
  perBase := 72
  perShared := -66
  toBase := [0, 36, 34, 24]

theorem row30_11_valid : row30_11.Valid 11 3 (fun _ _ _ _ => 0) := by decide +kernel

/-- 30 rays, 12 bases: `570 E ≤ 2826 + 3114·12 + (-2526)·6 = 25038`, so `E ≤ 43`. -/
def row30_12 : Row where
  h := 285
  α := 39
  β := 3
  PP := [-255, -255, -84, 0, 84, 255, 255]
  PS := [-273, -273, -267, -225, -183, -141, -136]
  SS := [-30, -30, -6, 0, 6, 30, 30]
  wP := [1038, 810, 498]
  wS := [378, 228, 6, -180, -450]
  perBase := 3114
  perShared := -2526
  toBase := [0, 1494, 1308, 1038]

theorem row30_12_valid : row30_12.Valid 12 3 (fun _ _ _ _ => 0) := by decide +kernel

/-- 30 rays, 13 bases: `3700 E ≤ 31080 + 19500·13 + (-14080)·9 = 157860`, so `E ≤ 42`. -/
def row30_13 : Row where
  h := 1850
  α := 140
  β := 50
  PP := [-896, -700, -525, -200, 200, 525, 700, 896]
  PS := [-1550, -1550, -1500, -1250, -850, -565, -210, -194]
  SS := [-845, -845, -845, -150, 150, 845, 845, 845]
  wP := [6500, 5400, 4220]
  wS := [2840, 1980, 1120, 60, -1080]
  perBase := 19500
  perShared := -14080
  toBase := [0, 8700, 7640, 6500]

theorem row30_13_valid : row30_13.Valid 13 3 (fun _ _ _ _ => 0) := by decide +kernel

/-- 30 rays, 14 bases: `3500 E ≤ 21420 + 18060·14 + (-10920)·12 = 143220`, so `E ≤ 40`. -/
def row30_14 : Row where
  h := 1750
  α := 0
  β := 70
  PP := [-600, -560, -476, -315, 0, 315, 476, 560, 600]
  PS := [-1540, -1540, -1540, -1120, -630, -210, 322, 770, 3570]
  SS := [-1295, -1190, -840, -630, 0, 630, 840, 1190, 1295]
  wP := [6020, 5320, 4620]
  wS := [3920, 3080, 2450, 1820, 1120]
  perBase := 18060
  perShared := -10920
  toBase := [0, 7420, 6720, 6020]

theorem row30_14_valid : row30_14.Valid 14 3 (fun _ _ _ _ => 0) := by decide +kernel

/-- Three loose bases and four bow-ties: `30 E ≤ 60 + 162·11 - 170·4 = 1162`, so `E ≤ 38`.  Gain 8 for a
shared ray without a shared extra neighbour. -/
def rowBowTies : Row where
  h := 15
  α := 5
  β := 0
  PP := [-39, -11, -3, 3, 11, 39]
  PS := [-15, -15, -15, -15, -15, -13]
  SS := [0, 0, 0, 0, 0, 0]
  wP := [54, 36]
  wS := [10]
  perBase := 162
  perShared := -170
  toBase := [0, 90]

theorem rowBowTies_valid : rowBowTies.Valid 11 1 (gainBowTies) := by decide +kernel

end EndPrices
