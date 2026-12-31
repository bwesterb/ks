import FiveOnAPlane.Quintic

/-! # The system on 24 rays with seven marked rays: definitions (math-model 053c)

`X7` (the positive root of the quintic, 1.0872...) and `Y7` (1.337...) are in `Quintic.lean`. -/

open TriangleRules FifteenActive

namespace FiveOnAPlane

/-- The table of right angles of section 1, row `i`, bit `j`: 0 to 16 the active rays, 17 to 23 the marked rays, 24 the
normal. -/
def rows7 : List ℕ :=
  [131094, 135489, 262169, 279556, 524325, 573456, 1048962, 1146944, 2099778, 2162944, 4220936, 4195584, 8396802, 8393728,
    33832, 82080, 33408, 16777219, 16777228, 16777264, 16777408, 16777984, 16780288, 16789504, 16646144]

/-- The vector with the coordinates `p, q, r` of the text, along orthogonal axes of squared lengths `1`, `y²`, `x² y²`. (The
axes are listed in the order first, third, second.) -/
noncomputable def tv (x y p q r : ℝ) : E := vec p (x * y * r) (y * q)

/-- **The coordinates of section 2**, with `X = x²`, `Y = y²`, and `12 = (1, 0, w)`. -/
noncomputable def vec7 (x y w : ℝ) (i : ℕ) : E :=
  let X := x ^ 2; let Y := y ^ 2; let A := (1 + X) ^ 3; let B := X * Y + 2 * X + 2; let C := A ^ 2 + X * Y * B ^ 2
  let u := -Y * (1 + X); let s := 1 - X ^ 2 - X * Y; let t := 2 * X + Y + 2
  match i with
  | 0 => tv x y 1 0 0
  | 1 => tv x y 0 1 0
  | 2 => tv x y 0 1 1
  | 3 => tv x y (1 + X) X (-1)
  | 4 => tv x y 0 (-X) 1
  | 5 => tv x y (1 + X) 1 1
  | 6 => tv x y A 0 (-B)
  | 7 => tv x y (X * Y * B ^ 2) C (A * B)
  | 8 => tv x y (X * Y * B) 0 A
  | 9 => tv x y (A ^ 2) C (-(A * B))
  | 10 => tv x y (X * (1 + X) * Y) (1 - X ^ 2 + X * Y) B
  | 11 => tv x y (-A) (-(X * (X ^ 2 + X * Y + 4 * X + 3))) B
  | 12 => tv x y 1 0 w
  | 13 => tv x y (X * Y * w ^ 2) (1 + X * Y * w ^ 2) (-w)
  | 14 => tv x y (X * Y) (-(2 * X)) (1 - X)
  | 15 => tv x y u s t
  | 16 => tv x y (X * Y * (C * t - A * B * s)) (X * (A * B * u - X * Y * B ^ 2 * t)) (X * Y * B ^ 2 * s - C * u)
  | 17 => tv x y 0 0 1
  | 18 => tv x y (X * Y) (-X) 1
  | 19 => tv x y Y (-1) (-1)
  | 20 => tv x y (-(X * Y * B)) (X * B) (-A)
  | 21 => tv x y (Y * A) (-A) (-(Y * B))
  | 22 => tv x y (X * Y * B) (-(X * B)) (1 - X ^ 2 + X * Y - X * (1 + X) * Y)
  | 23 => tv x y (X * Y * w) (-(X * w)) (-1)
  | _ => tv x y 1 1 0

/-- The coefficients of the quadratic equation of section 4, and its discriminant. -/
noncomputable def qa : ℝ := (1 + X7 + X7 * Y7) * (X7 * Y7)
/-- See `qa`. -/
noncomputable def qb : ℝ := -(X7 * (X7 * Y7 + 2 * X7 + 2))
/-- See `qa`. -/
noncomputable def qc : ℝ := 1 - X7 ^ 2 + X7 * Y7
/-- See `qa`. -/
noncomputable def disc7 : ℝ := qb ^ 2 - 4 * qa * qc

/-- **The two roots of the quadratic equation**: the larger for `true`, the smaller for `false`. -/
noncomputable def w7 (e : Bool) : ℝ := (-qb + (if e then 1 else -1) * Real.sqrt disc7) / (2 * qa)

/-- **The two placements** of the 24 rays and the normal 24. -/
noncomputable def ex7 (e : Bool) (i : ℕ) : E := vec7 (Real.sqrt X7) (Real.sqrt Y7) (w7 e) i

/-- The 24 rays of each placement; 17, ..., 23 are marked. -/
noncomputable def raysSeven (e : Bool) (i : Fin 24) : E := ex7 e i

end FiveOnAPlane
