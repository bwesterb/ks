import SavingsProof.Poly

/-!
# The polynomials

In `T = tan (η/2)`, `η` the distance of the angle from 45 degrees; all values times 1000.  `pL`, `pC` bound `LL`, `CC` at both angles `π/4 ± η`, `pN` bounds `JJ` at `π/4 - η`,
`pF` at `π/4 + η`.  `rN`, `rF` (times `10⁶`): bounds of `1/√(1 + 6T² + T⁴)` from below and from above.  `wL`, `wC` (times `10¹²`): denominators.  Found by `num/gen.py`.
-/

namespace SavingsProof

def pL : List ℤ := [155524000, 5000, -965409948, -1243, 377850546, -233497, -117249717, -4026254, 30030626, -3572200]
def pC : List ℤ := [122963000, 5000, -659525618, -54976, -273299944, -10370171, -97953964, -188198962, 244917301, -304122207]
def pN : List ℤ := [0, 160000, -283945, 8695484122, 8870987767, 4850735110, -270649528595, 510149113658, -258018183184, -27618989356]
def pF : List ℤ := [0, 40000, 6739081, 8334284363, -9745366410, -59429604904, 249886767034, -465441749240, 471072005710, -210904089563]
def rN : List ℤ := [999688, 0, -2994743, 0, 12605061, 0, -51518414, 0, 152215638, 0, -215346937]
def rF : List ℤ := [1000288, 0, -2994743, 0, 12605061, 0, -51518414, 0, 152215638, 0, -215346937]
def wL : List ℤ := [12655014829891, 0, 9905433750000, 0, 3091867920109]
def wC : List ℤ := [10579469747500, 0, -8801875000000, 0, -173844747500]
def eX : List ℤ := [1, 0, 6, 0, 1]
def e1 : List ℤ := [1, 0, 1]
def dN : List ℤ := [1, -2, 3]
def dF : List ℤ := [1, 2, 3]

/-! The inequalities on `[0, 107/256]`, which contains `[0, √2 - 1]`. -/

abbrev Good (l : List ℤ) : Prop := (List.range 107).all (tayOK 256 l) = true

theorem ok_rN : Good (padd [1000000000000] (psm (-1) (pmul (pmul rN rN) eX))) := by decide +kernel
theorem ok_rF : Good (padd (pmul (pmul rF rF) eX) [-1000000000000]) := by decide +kernel
theorem ok_N : Good (padd (psm 1000000 (pmul (der pN) (pmul e1 dN)))
    (psm (-25464792000) (pmul [0, 1] (padd [1000000, -1000000] (psm (-1) (pmul rN dN)))))) := by decide +kernel
theorem ok_F : Good (padd (psm 1000000 (pmul (der pF) (pmul e1 dF)))
    (psm (-25464792000) (pmul [0, 1] (padd (pmul rF dF) [-1000000, -1000000])))) := by decide +kernel
theorem ok_L : Good (padd [0, 24434555048447496000000] (pmul (der pL) wL)) := by decide +kernel
theorem ok_C : Good (padd [0, 13954885897234200000000] (pmul (der pC) wC)) := by decide +kernel
theorem ok_dN : Good (der pN) := by decide +kernel
theorem ok_dF : Good (der pF) := by decide +kernel

end SavingsProof
