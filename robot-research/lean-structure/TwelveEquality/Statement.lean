import TwelveInterior.Main

/-!
# Exactly twelve rays off the coordinate planes (math-model 047b): definitions

Only definitions.  From other libraries: `E` (Euclidean 3-space), `Realizes`, `VectorUncolourable`, `IsKS`,
`orthGraph` (`lean-rules`), `FrameForest.Interior`; from `TwelveInterior` (math-model 047): `Vec`, `dot`,
`vec`, `oct`, `val`, `octs`, `Fits`, `Side`.
-/

open scoped InnerProductSpace
open TriangleRules TwelveInterior

namespace TwelveEquality

/-! ### The two systems -/

/-- The pair `(a, b)` stands for the number `a + b √2`. -/
abbrev Num := ℤ × ℤ

/-- Three coordinates `a + b √2`. -/
abbrev Ray := Num × Num × Num

/-- The number `a + b √2`. -/
noncomputable def num (z : Num) : ℝ := z.1 + z.2 * Real.sqrt 2

/-- The coordinates of a ray. -/
noncomputable def ray (z : Ray) : Vec := ![num z.1, num z.2.1, num z.2.2]

/-- **The 31 rays of Conway and Kochen** (`experiments/local-minimality/ck31.txt`). -/
def ck31 : List Ray := ([
  (0, 0, 1), (0, 1, -2), (0, 1, -1), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 2, -1), (0, 2, 1), (1, -1, -2), (1, -1,
    -1), (1, -1, 0), (1, -1, 1), (1, -1, 2), (1, 0, -2), (1, 0, -1), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, -2), (1,
    1, -1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 2, -1), (1, 2, 0), (1, 2, 1), (2, -1, -1), (2, -1, 0), (2, -1, 1),
    (2, 0, -1), (2, 0, 1)] : List (ℤ × ℤ × ℤ)).map fun r => ((r.1, 0), (r.2.1, 0), (r.2.2, 0))

namespace Symbols

/-- `0` -/
def o : Num := (0, 0)
/-- `1` -/
def e : Num := (1, 0)
/-- `-1` -/
def f : Num := (-1, 0)
/-- `√2` -/
def s : Num := (0, 1)
/-- `-√2` -/
def t : Num := (0, -1)

end Symbols

open Symbols in
/-- **The 33 rays of Peres** (`experiments/local-minimality/peres33.txt`): `o = 0`, `e = 1`, `f = -1`, `s = √2`,
`t = -√2`. -/
def peres33 : List Ray :=
  [(o, o, e), (o, s, f), (o, s, e), (o, e, f), (o, e, t), (o, e, o), (o, e, s), (o, e, e), (s, f, f), (s, f, o), (s,
    f, e), (s, o, f), (s, o, e), (s, e, f), (s, e, o), (s, e, e), (e, f, t), (e, f, o), (e, f, s), (e, t, f), (e, t,
    o), (e, t, e), (e, o, f), (e, o, t), (e, o, o), (e, o, s), (e, o, e), (e, s, f), (e, s, o), (e, s, e), (e, e, t),
    (e, e, o), (e, e, s)]

/-- `e'` is `e` with the axes permuted and some of them reversed. -/
def SignedPerm (e e' : Fin 3 → E) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i, e' i = ε i • e (σ i)

/-- The vector with coordinates `z` in the frame `e`. -/
noncomputable def place (e : Fin 3 → E) (z : Ray) : E := ray z 0 • e 0 + ray z 1 • e 1 + ray z 2 • e 2

/-- **The rays in the bases of `T` contain a copy of the list `L`**, placed in the frame `e`: every ray of the
list is, up to a factor, a vector `x v` with `v` in a base of `T`. -/
def HasCopy {V : Type*} (x : V → E) (T : Finset (Finset V)) (e : Fin 3 → E) (L : List Ray) : Prop :=
  ∀ z ∈ L, ∃ t ∈ T, ∃ v ∈ t, ∃ c : ℝ, c ≠ 0 ∧ x v = c • place e z

/-! ### Twelve interior rays in standard form -/

/-- **Twelve interior rays, for which every choice `(a, S)` meets an obstacle**, numbered by octant and
within an octant by `v₁`; every ray lies in a base of three of them or on a side edge. -/
structure World (c : ℕ → ℕ) (p : ℕ → ℝ × ℝ) : Prop where
  ne : ∀ k < 12, (p k).1 ≠ 0 ∧ (p k).2 ≠ 0
  oct : ∀ k < 12, oct (p k) = c k
  inj : ∀ j < 12, ∀ k < 12, p j = p k → j = k
  sorted : ∀ j k, j < k → k < 12 → c j = c k → val 1 (p j) ≤ val 1 (p k)
  blocked : ∀ (a : Fin 3) (S : Set (Fin 12)), ¬Fits (fun k : Fin 12 => vec (p k)) a S
  used : ∀ k < 12, (∃ i < 12, ∃ j < 12, dot (vec (p k)) (vec (p i)) = 0 ∧ dot (vec (p k)) (vec (p j)) = 0 ∧
    dot (vec (p i)) (vec (p j)) = 0) ∨ ∃ i : Fin 3, ∃ j < 12, Side i (vec (p k)) (vec (p j))

/-- **The twelve rays are rays of `ck31` or `peres33`** after a signed permutation of the axes. -/
def Known (p : ℕ → ℝ × ℝ) : Prop :=
  ∃ L, (L = ck31 ∨ L = peres33) ∧ ∃ (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
    ∀ k < 12, ∃ z ∈ L, ∃ c : ℝ, c ≠ 0 ∧ ∀ i, ε i * vec (p k) (σ i) = c * ray z i

/-- **The finite search** (sections 1 to 3): twelve such rays are those of Conway and Kochen or of Peres.  The
numbers of rays in the four octants may be taken in increasing order. -/
def Search : Prop := ∀ n₀ n₁ n₂ n₃, n₀ ≤ n₁ → n₁ ≤ n₂ → n₂ ≤ n₃ → n₀ + n₁ + n₂ + n₃ = 12 →
  ∀ p, World (octs n₀ n₁ n₂) p → Known p

end TwelveEquality
