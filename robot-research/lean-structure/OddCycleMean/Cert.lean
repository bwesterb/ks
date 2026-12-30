import Mathlib.Data.List.Basic
import Mathlib.Data.Int.Notation

/-!
# The certificate checker (integers only)

A box is a product of five intervals for `(a, b, g, d, e)`: `Z` is a multiple of `(a, b, g)` and `W` of `(1024, d, -e)`, in the coordinates `X, Y, K`.
A certificate is a tree that halves boxes.  A leaf is a box without positions, or a box near the basis (`near`), or a box on which one fixed
choice of a ray on each of the 144 cells gives the bound.
-/

namespace OddCycleMean

/-- A symmetric 3×3 matrix. -/
structure Sym where
  xx : ℤ
  yy : ℤ
  zz : ℤ
  xy : ℤ
  xz : ℤ
  yz : ℤ
deriving DecidableEq

/-- `10⁸ sin(15° k)`, rounded. -/
def sn (k : ℕ) : ℤ :=
  (if k / 12 % 2 = 0 then 1 else -1) *
    [0, 25881905, 50000000, 70710678, 86602540, 96592583, 100000000, 96592583, 86602540, 70710678, 50000000, 25881905].getD (k % 12) 0

/-- `10⁸ π/12`, rounded. -/
def dl : ℤ := 26179939

/-- `2²⁰ (36 - j²)^(3/2)`, rounded. -/
def ro (j : ℕ) : ℤ := [226492416, 217121075, 189812531, 147111140, 93787489, 38255065, 0].getD j 0

def j0 (j : ℕ) : ℤ := (j + 1) ^ 3 - j ^ 3 - 36
def j1 (j : ℕ) : ℤ := 108 - ((j + 1) ^ 3 - j ^ 3)

/-- The moments of `p pᵀ - 1/3` on the cell `(i, j)`, times `4 · 10⁸ · 648 · 2²⁰`, rounded. -/
def mo (i j : ℕ) : Sym :=
  let s := sn (2 * i + 2) - sn (2 * i)
  let c := sn (2 * i + 8) - sn (2 * i + 6)
  let P := 4 * (ro j - ro (j + 1))
  ⟨1048576 * (-2 * dl * j0 j + j1 j * s), 1048576 * (-2 * dl * j0 j - j1 j * s), 1048576 * (4 * dl * j0 j), -(1048576 * (j1 j * c)),
    -(P * (sn (i + 1) - sn i)), P * (sn (i + 7) - sn (i + 6))⟩

/-- `k + Zᵀ b Z + Wᵀ c W`. -/
structure Mom where
  k : ℤ
  b : Sym
  c : Sym
deriving DecidableEq

def Sym.add (s t : Sym) : Sym := ⟨s.xx + t.xx, s.yy + t.yy, s.zz + t.zz, s.xy + t.xy, s.xz + t.xz, s.yz + t.yz⟩

/-- The sum of the moments with the choice `n` (digits in base 4: 0 = X, 1 = Y, 2 = Z, 3 = W). -/
def mom : List Sym → ℕ → Mom
  | [], _ => ⟨0, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩
  | t :: l, n =>
    let r := mom l (n / 4)
    let d := n % 4
    if d = 0 then ⟨r.k + t.xx, r.b, r.c⟩ else if d = 1 then ⟨r.k + t.yy, r.b, r.c⟩ else if d = 2 then ⟨r.k, r.b.add t, r.c⟩ else ⟨r.k, r.b, r.c.add t⟩

/-- Absolute value. -/
def ab (x : ℤ) : ℤ := if 0 ≤ x then x else -x

/-- `4 vᵀ M v ≤ 0` for all `v` in a box, `M = b - l`, by the value at the centre, the gradient and the second order. -/
def qt (b : Sym) (l : ℤ) (l1 h1 l2 h2 l3 h3 : ℤ) : Bool :=
  let z1 := l1 + h1
  let z2 := l2 + h2
  let z3 := l3 + h3
  let r1 := h1 - l1
  let r2 := h2 - l2
  let r3 := h3 - l3
  let g1 := (b.xx - l) * z1 + b.xy * z2 + b.xz * z3
  let g2 := b.xy * z1 + (b.yy - l) * z2 + b.yz * z3
  let g3 := b.xz * z1 + b.yz * z2 + (b.zz - l) * z3
  decide (g1 * z1 + g2 * z2 + g3 * z3 + 2 * (ab (g1) * r1 + ab (g2) * r2 + ab (g3) * r3) +
    (ab (b.xx - l) * r1 * r1 + ab (b.yy - l) * r2 * r2 + ab (b.zz - l) * r3 * r3 + 2 * (ab (b.xy) * r1 * r2 + ab (b.xz) * r1 * r3 + ab (b.yz) * r2 * r3)) ≤ 0)

/-- The certificate. -/
inductive Tree where
  | sa (m : ℤ) (l r : Tree)
  | sb (m : ℤ) (l r : Tree)
  | sg (m : ℤ) (l r : Tree)
  | sd (m : ℤ) (l r : Tree)
  | se (m : ℤ) (l r : Tree)
  | po
  | pr
  | pc
  | hd
  | gd (l : ℤ)
  | ch (n : ℕ) (M : Mom) (t : Tree)

/-- The number that `k + λ + μ` may not exceed. -/
def LIM : ℤ := -459516580624278233

def chk (cells : List Sym) : Tree → Mom → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool
  | .sa m l r, M, a, a', b, b', g, g', d, d', e, e' => chk cells l M a m b b' g g' d d' e e' && chk cells r M m a' b b' g g' d d' e e'
  | .sb m l r, M, a, a', b, b', g, g', d, d', e, e' => chk cells l M a a' b m g g' d d' e e' && chk cells r M a a' m b' g g' d d' e e'
  | .sg m l r, M, a, a', b, b', g, g', d, d', e, e' => chk cells l M a a' b b' g m d d' e e' && chk cells r M a a' b b' m g' d d' e e'
  | .sd m l r, M, a, a', b, b', g, g', d, d', e, e' => chk cells l M a a' b b' g g' d m e e' && chk cells r M a a' b b' g g' m d' e e'
  | .se m l r, M, a, a', b, b', g, g', d, d', e, e' => chk cells l M a a' b b' g g' d d' e m && chk cells r M a a' b b' g g' d d' m e'
  | .po, _, _, a', b, _, _, _, _, _, _, _ => decide (a' < b)
  | .pr, _, a, a', b, b', g, g', d, d', e, e' =>
    decide (g' * e' < a * 1024 + min (b * d) (b' * d)) || (decide (0 ≤ g) && decide (0 ≤ e) && decide (a' * 1024 + max (b * d') (b' * d') < g * e))
  | .pc, _, a, _, _, b', _, g', d, d', e, _ =>
    decide (0 ≤ a) && decide (0 ≤ e) &&
      decide ((b' * b' + g' * g') * 1048576 < a * a * ((if 0 < d then d * d else if d' < 0 then d' * d' else 0) + e * e))
  | .hd, _, _, a', _, _, g, g', d, d', _, _ => decide (g = 1024) && decide (g' = 1024) && decide (10 * a' ≤ 1024) && decide (5 * d' ≤ 2048) && decide (-2048 ≤ 5 * d)
  | .gd l, M, a, a', b, b', g, g', d, d', e, e' => qt M.b l a a' b b' g g' && qt M.c (LIM - M.k - l) 1024 1024 d d' (-e') (-e)
  | .ch n M' t, _, a, a', b, b', g, g', d, d', e, e' => decide (mom cells n = M') && chk cells t M' a a' b b' g g' d d' e e'

end OddCycleMean
