import RealEmbeddings.Statement

/-!
# A rigid system of 39 rays over `ℚ(∛2)`: definitions  (math-model 056c)

From the other libraries: `E` (Euclidean 3-space), `IsKS x` (nonzero vectors on different lines without a colouring),
`Critical G` (no colouring, every vertex needed), `MinimalList x T` (every base of the list `T` is needed; the right angles
between all rays are kept), `cosSq`, `cosField x` (field of the squared cosines), `Congruent x y` (an isometry takes every
line of `x` to that of `y`), `Rigid x` (every placement with the same right angles is congruent to `x`).
-/

open scoped InnerProductSpace
open TriangleRules CosineField RealEmbeddings

namespace CubicSystem

/-! ### Numbers `a + b t + c t²` with `t³ = 2` -/

/-- `(a, b, c)` stands for `a + b t + c t²`. -/
abbrev Cub := ℤ × ℤ × ℤ

/-- The product, with `t³ = 2`. -/
def Cub.mul (x y : Cub) : Cub :=
  (x.1 * y.1 + 2 * (x.2.1 * y.2.2 + x.2.2 * y.2.1), x.1 * y.2.1 + x.2.1 * y.1 + 2 * (x.2.2 * y.2.2),
    x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1)

/-- The value of `(a, b, c)` at `s`. -/
def val {K : Type*} [Field K] (s : K) (x : Cub) : K := x.1 + x.2.1 * s + x.2.2 * s ^ 2

/-- The cube root of 2. -/
noncomputable def t : ℝ := 2 ^ (1 / 3 : ℝ)

/-! ### The rays -/

/-- 39 names: a letter (0 to 12 for `e A B C D E p P q Q r R s`) and an index modulo 3. -/
abbrev Ray := Fin 13 × Fin 3

/-- The thirteen seeds; `(0,1,0)` is `t`, `(0,0,1)` is `t²`, `(-1,1,0)` is `t - 1`. -/
def seed : Fin 13 → Fin 3 → Cub :=
  ![![(1, 0, 0), 0, 0],                      -- e  (1, 0, 0)
    ![(0, 0, 1), (0, 1, 0), (1, 0, 0)],      -- A  (t², t, 1)
    ![(0, 0, -1), (1, 0, 0), (0, 1, 0)],     -- B  (-t², 1, t)
    ![(0, 0, -1), (0, 0, 1), (-1, 1, 0)],    -- C  (-t², t², t-1)
    ![(-1, 0, 0), (0, 1, 0), (1, 0, 0)],     -- D  (-1, t, 1)
    ![(-1, 0, 0), (1, 0, 0), (0, 0, 1)],     -- E  (-1, 1, t²)
    ![0, (1, 0, 0), (0, -1, 0)],             -- p  (0, 1, -t)
    ![0, (0, 1, 0), (1, 0, 0)],              -- P  (0, t, 1)
    ![0, (0, 0, 1), (-1, 0, 0)],             -- q  (0, t², -1)
    ![0, (1, 0, 0), (0, 0, 1)],              -- Q  (0, 1, t²)
    ![0, (-1, 1, 0), (0, 0, -1)],            -- r  (0, t-1, -t²)
    ![0, (0, 0, 1), (-1, 1, 0)],             -- R  (0, t², t-1)
    ![0, (1, 0, 0), (1, 0, 0)]]              -- s  (0, 1, 1)

/-- The coordinates of ray `(k, i)`: the seed shifted `i` places to the right, `S(x,y,z) = (z,x,y)`. -/
def coef (v : Ray) (j : Fin 3) : Cub := seed v.1 (j - v.2)

/-- The 39 vectors with `s` in the place of `t`. -/
def model {K : Type*} [Field K] (s : K) (v : Ray) (j : Fin 3) : K := val s (coef v j)

/-- **The system**: 39 vectors of Euclidean 3-space. -/
noncomputable def ray (v : Ray) : E := Fields.toE (model t v)

abbrev e (i : Fin 3) : Ray := (0, i)
abbrev A (i : Fin 3) : Ray := (1, i)
abbrev B (i : Fin 3) : Ray := (2, i)
abbrev C (i : Fin 3) : Ray := (3, i)
abbrev D (i : Fin 3) : Ray := (4, i)
abbrev E' (i : Fin 3) : Ray := (5, i)
abbrev p (i : Fin 3) : Ray := (6, i)
abbrev P (i : Fin 3) : Ray := (7, i)
abbrev q (i : Fin 3) : Ray := (8, i)
abbrev Q (i : Fin 3) : Ray := (9, i)
abbrev r (i : Fin 3) : Ray := (10, i)
abbrev R (i : Fin 3) : Ray := (11, i)
abbrev s (i : Fin 3) : Ray := (12, i)

/-! ### The list of right angles -/

/-- The sixteen bases. -/
def bases : List (Fin 3 → Ray) :=
  ![e 0, e 1, e 2] :: [0, 1, 2].flatMap fun i =>
    [![e i, p i, P i], ![e i, q i, Q i], ![e i, r i, R i], ![A i, B i, C (i + 1)], ![D i, E' (i - 1), s (i + 1)]]

/-- The 39 right angles outside bases. -/
def extra : List (Ray × Ray) :=
  [0, 1, 2].flatMap fun i =>
    [(e i, s i), (A i, p i), (A i, q (i + 1)), (A i, p (i + 2)), (B i, P (i + 1)), (B i, Q (i + 2)),
      (C i, r i), (C i, R (i + 1)), (C i, s (i + 2)), (D i, p i), (D i, P (i + 2)), (E' i, q i), (E' i, Q (i + 1))]

/-- The three pairs of a base. -/
def pairsOf (b : Fin 3 → Ray) : List (Ray × Ray) := [(b 0, b 1), (b 0, b 2), (b 1, b 2)]

/-- All 87 listed right angles, each once. -/
def pairs : List (Ray × Ray) := bases.flatMap pairsOf ++ extra

/-- `v` and `w` are a listed right angle. -/
def Listed (v w : Ray) : Prop := (v, w) ∈ pairs ∨ (w, v) ∈ pairs

/-- 75 of the 87 right angles.  They already fix the system (`rigid_core`).  Left out: `C₂R₀`, `E₁s₀` and ten of the twelve
right angles `A_iB_i`, `A_iC_{i+1}`, `B_iC_{i+1}`, `D_iE_{i-1}`. -/
def core : List (Ray × Ray) :=
  [(e 0, e 1), (e 0, e 2), (e 1, e 2), (A 0, C 1), (D 0, E' 2), (C 0, R 1), (C 1, R 2), (E' 0, s 2), (E' 2, s 1)] ++
  [0, 1, 2].flatMap fun i =>
    [(e i, p i), (e i, P i), (e i, q i), (e i, Q i), (e i, r i), (e i, R i), (e i, s i), (p i, P i), (q i, Q i), (r i, R i),
      (A i, p i), (A i, q (i + 1)), (A i, p (i + 2)), (B i, P (i + 1)), (B i, Q (i + 2)), (C i, r i), (C i, s (i + 2)),
      (D i, p i), (D i, s (i + 1)), (D i, P (i + 2)), (E' i, q i), (E' i, Q (i + 1))]

/-- `c` (the rays with value 1) is a colouring for the list `T` of bases: no two members at a listed right angle, one member
in every base of `T`. -/
structure Colours (T : List (Fin 3 → Ray)) (c : Set Ray) : Prop where
  indep : ∀ v ∈ c, ∀ w ∈ c, ¬Listed v w
  hit : ∀ b ∈ T, ∃ i, b i ∈ c

/-- `X` places the 39 names in `K³` with the coordinate axes at `e₀, e₁, e₂`: different lines, right angles (for the usual
dot product) at least at the 75 pairs `core`. -/
structure Places {K : Type*} [Field K] (X : Ray → Fin 3 → K) : Prop where
  axes : ∀ i j, j ≠ i → X (e i) j = 0
  not_parallel : ∀ v w, v ≠ w → ∀ a : K, X w ≠ a • X v
  orth : ∀ a ∈ core, ∑ j, X a.1 j * X a.2 j = 0

end CubicSystem
