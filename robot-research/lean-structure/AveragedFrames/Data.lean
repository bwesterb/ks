import OverlapIslands.Energy
import AveragedFrames.Triangle

/-!
# The table of 085 and the polynomial tests, checked by the kernel

The whole numbers are those at the top of `check_three.py`, in units of `10⁻¹¹`.  `rows` lists `(h, U, R)` for the degrees `2, 4, …, 40`; `row m` is the row of degree `2m`, the last one for `m > 20`.
-/

namespace AveragedFrames

open OverlapIslands

def ZT : ℤ := -33168174084
def ZF0 : ℤ := -4917322530
def ZJ : ℤ := 1661336398
def ZCHI : ℤ := 207508758080
def ZA2 : ℤ := 251491081
def ZA0 : ℤ := 140739828
def Zu : ℤ := 5249286422
def Zr : ℤ := -862892871
def ZF1 : ℤ := ZF0 + ZJ - Zr

def rows : List (ℤ × ℤ × ℤ) := [
  (16533187187, -33066374375, 16533186187), (21915303946, -13509562685, 19456321217), (-3650939561, 7301879121, -3650940561),
  (7068545399, 12268804497, 4581045966), (-11460313289, 24955359777, -19307882742), (7922537991, 30808536711, -229210996),
  (-12070382192, 20634518113, -13189679550), (10886667123, 40400486958, -3948650122), (-1999772354, 10267127738, -2796634665),
  (-2238232877, 37496979601, -8156463943), (4297204664, 3726191759, 1882147081), (-6574010570, 21976529328, -7125793332),
  (6244913464, -317378183, 3646855222), (-4053563154, 7406893679, -4060456623), (1031411780, 1721470343, 511134522),
  (922706355, -779337394, 913592369), (-1172183923, 3912074251, -1310972608), (1732844677, 889486639, 1593589519),
  (-1831177209, 5646168783, -2032659355), (682733151, 4194360812, 447792190)]

/-- The row of degree `2m`. -/
def row (m : ℕ) : ℤ × ℤ × ℤ := rows.getD (m - 1) (0, Zu, Zr)

/-- `2²ᵐ P_{2m+1}(x) / x` as a polynomial in the square. -/
def lgo (m : ℕ) : List ℤ :=
  (List.range (m + 1)).map fun i => (-1) ^ (m - i) * (((2 * m + 1).choose (m - i) * (2 * m + 2 * i + 2).choose (2 * m + 1) / 2 : ℕ) : ℤ)

/-- The recurrence for the two lists. -/
lemma leg_link : ∀ m : ℕ, m < 21 → sm (2 * m + 2) (leg (m + 1)) = add (sm (4 * (4 * m + 3)) (0 :: lgo m)) (sm (-4 * (2 * m + 1)) (leg m)) ∧
    sm (2 * m + 3) (lgo (m + 1)) = add (sm (4 * m + 5) (leg (m + 1))) (sm (-4 * (2 * m + 2)) (lgo m)) := by decide +kernel

/-- `∑ cᵢ 2ᵐ⁻ⁱ`. -/
def half : List ℤ → ℤ
  | [] => 0
  | c :: cs => c * 2 ^ cs.length + half cs

/-- `8ᵐ √2 P_{2m+1}(1/√2)`. -/
def od (m : ℕ) : ℤ := half (lgo m)
/-- `8ᵐ √2 (4m+1) λ_{2m}`. -/
def del (m : ℕ) : ℤ := 8 * od (m - 1) - od m

/-- `∑ f(m) leg m` over a list of `m`. -/
def comb (f : ℕ → ℤ) : List ℕ → List ℤ
  | [] => []
  | m :: l => add (sm (f m) (leg m)) (comb f l)

/-- The degrees `2, …, 40`, halved. -/
def I1 : List ℕ := (List.range 20).map (· + 1)
/-- The degrees `4, …, 40`, halved. -/
def I2 : List ℕ := (List.range 19).map (· + 2)

/-! ### 1. Two excess poles -/

/-- `4²⁰ (χ - ∑ (2l+1) h_l P_l)`. -/
def WL : List ℤ := add [ZCHI * 4 ^ 20] (comb (fun m => -((row m).1 * (4 * m + 1) * 4 ^ (20 - m))) I1)
lemma chk_W : pos 12 1 1 WL = true := by decide +kernel

/-! ### 2. An excess pole and a base -/

/-- `32²⁰ √2 L`. -/
def LL : List ℤ := comb (fun m => ((row m).2.1 - Zu) * del m * 32 ^ (20 - m)) I2
/-- A bit more than `√2 f₁` and `√2 f₀`, in the same units. -/
def t1 : ℤ := -3384344945
def t0 : ℤ := -6954144212
lemma chk_t : 2 * ZF1 ^ 2 ≥ t1 ^ 2 ∧ 2 * ZF0 ^ 2 ≥ t0 ^ 2 := by decide +kernel
/-! ### 3. Two rays -/

/-- The common multiple of the numbers `4m+1`. -/
def ZZ : ℤ := (I2.map fun m => ((4 * m + 1 : ℕ) : ℤ)).foldl (fun a b => a * b / Int.gcd a b) 1
/-- The unit. -/
def SK : ℤ := 256 ^ 20 * 2 * ZZ
/-- The coefficients of `K`. -/
def kc (m : ℕ) : ℤ := ((row m).2.1 + (row m).2.2 - Zu - Zr) * del m ^ 2 * 256 ^ (20 - m) * (ZZ / (4 * m + 1))
/-- `SK · K`. -/
def KL : List ℤ := comb kc I2
/-- `SK · (a₀ + a₂ P₂ - K)`. -/
def QL : List ℤ := add [ZA0 * SK] (add (sm (ZA2 * (SK / 4)) (leg 1)) (sm (-1) KL))
lemma chk_Z : (∀ m ∈ I2, (ZZ / (4 * m + 1)) * (4 * m + 1) = ZZ) ∧ 0 < ZZ ∧ SK / 4 * 4 = SK := by decide +kernel
lemma chk_x : pos 24 5 7 (add (0 :: 0 :: 0 :: dbl (sm (ZJ * SK) Rx)) (sm (-10 ^ 12) (dbl (dbl QL)))) = true := by decide +kernel
lemma chk_y : pos 24 5 7 (add (add [292893218813 * (ZJ * SK)] (sm (-(ZJ * SK)) (0 :: dbl Ry))) (sm (-10 ^ 12) (dbl (flip (dbl QL))))) = true := by decide +kernel

/-- `K(1)` in the units of the table, rounded down. -/
def K1 : ℤ := (KL.sum) / SK

end AveragedFrames
