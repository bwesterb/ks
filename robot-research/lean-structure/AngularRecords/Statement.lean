import OneFullTriple.Main

/-!
# Angular records (math-model 056ak): definitions

Definitions only.  Slopes, conflicts, binary pairs (`opp`, `Conflict`, `Blocks`), the full triple (`Triple`), the squared overlap and the
numbers `c_b` (`bound`) are those of `OneFullTriple.Statement`.  The horizontal plane is `ℂ`, with the real inner product
`⟪u, w⟫ = Re (conj u * w)`.
-/

open scoped InnerProductSpace
open OneFullTriple

namespace AngularRecords

/-! ### Lifted angles and records -/

/-- `w` lies at the lifted angle `φ` (any real number), seen from the root `r`: its direction is that of `r` turned by `φ`. -/
def At (r : ℂ) (φ : ℝ) (w : ℂ) : Prop := w = ((‖w‖ / ‖r‖ : ℝ) : ℂ) * Complex.exp (φ * Complex.I) * r

/-- **The records of one sign.**  `T 1, ..., T m` are options from the list `A`, at the lifted angles `s * d 1, ..., s * d m` seen from the root
`r = T 0`, where `s` is `1` (new maxima) or `-1` (new minima).  The absolute angles `0 = d 0 < d 1 < ... < d m` increase by less than `π/2` each time, and
each length is at most the projection of the previous one: `|T (j+1)| ≤ |T j| cos (d (j+1) - d j)`. -/
structure Arm (A : Finset ℂ) (r : ℂ) (s : ℝ) (m : ℕ) (T : ℕ → ℂ) (d : ℕ → ℝ) : Prop where
  root : T 0 = r
  zero : d 0 = 0
  lt : ∀ j < m, d j < d (j + 1)
  turn : ∀ j < m, d (j + 1) - d j < Real.pi / 2
  proj : ∀ j < m, ‖T (j + 1)‖ ≤ ‖T j‖ * Real.cos (d (j + 1) - d j)
  mem : ∀ j, 0 < j → j ≤ m → T j ∈ A
  at_angle : ∀ j ≤ m, At r (s * d j) (T j)

/-- **The records of a root** `r`: `p` records of sign `+`, `q` of sign `-`, no option on both arms, and the last angle `θ = arccos(1/(|P||Q|))`, with which the turns
add up to at least `π`. -/
structure Records (A : Finset ℂ) (r : ℂ) (p q : ℕ) (T S : ℕ → ℂ) (d e : ℕ → ℝ) (θ : ℝ) : Prop where
  plus : Arm A r 1 p T d
  minus : Arm A r (-1) q S e
  disj : ∀ i j, 0 < i → i ≤ p → 0 < j → j ≤ q → T i ≠ S j
  nonneg : 0 ≤ θ
  lt : θ < Real.pi / 2
  sum : Real.pi ≤ d p + e q + θ
  close : 1 ≤ ‖T p‖ * ‖S q‖ * Real.cos θ

/-! ### The numbers -/

/-- `n` equal turns below `π/2` with sum `σ` have product of cosines at least `1/M`.  By concavity of `log cos` this holds as soon as there are ANY
at most `n` turns in `[0, π/2)` with sum at least `σ` and product of cosines at least `1/M` (`fits_of`).
For `M > 1` it says `σ ≤ D(n, M) = n arccos(M^(-1/n))`. -/
def Fits (n : ℕ) (M σ : ℝ) : Prop := 0 < n ∧ σ / n < Real.pi / 2 ∧ 1 ≤ M * Real.cos (σ / n) ^ n

/-- What `k` common records of **opposite** signs need: `n` turns available on the two arms together, `R = |a||b|`, `g` the gap. -/
def OppShare (k n : ℕ) (R g : ℝ) : Prop := k = 0 ∨ (Fits n R g ∧ (k = 1 ∨ Fits n R (g + 2 * Real.pi)))

/-- What `k` common records of **equal** signs need, when the leader, of length `L`, has `p` records of that sign, and the follower has `q` records of
that sign and `m` in all; `g` is the gap by which the leader is ahead. -/
def EqShare (k p q m : ℕ) (L R g : ℝ) : Prop := k = 0 ∨ (k ≤ q ∧ k ≤ p ∧ Fits (p + 1 - k) L g ∧ Fits (p + m + 1 - k) R (Real.pi + g))

/-- The length of a root of squared overlap `h`. -/
noncomputable def len (h : ℝ) : ℝ := √(1 / h - 1)

/-- The positive turn, between `π/2` and `π`, from a root of squared overlap `h` to the next one, of squared overlap `h'`. -/
noncomputable def gap (h h' : ℝ) : ℝ := Real.arccos (-1 / (len h * len h'))

/-- **The bound for one pair of roots** `a, b` (`b` follows `a` in the positive direction), with `p, q` and `p', q'` records and squared overlaps `h, h'`: at most `k` common records,
in six classes. -/
def PairShare (k p q p' q' : ℕ) (h h' : ℝ) : Prop := ∃ k₁ k₂ k₃ k₄ k₅ k₆ : ℕ, k ≤ k₁ + k₂ + k₃ + k₄ + k₅ + k₆ ∧
  OppShare k₁ (p + q') (len h * len h') (gap h h') ∧
  OppShare k₂ (q + p') (len h * len h') (2 * Real.pi - gap h h') ∧
  EqShare k₃ p p' (p' + q') (len h) (len h * len h') (gap h h') ∧
  EqShare k₄ q' q (p + q) (len h') (len h * len h') (gap h h') ∧
  EqShare k₅ p' p (p + q) (len h') (len h * len h') (2 * Real.pi - gap h h') ∧
  EqShare k₆ q q' (p' + q') (len h) (len h * len h') (2 * Real.pi - gap h h')

/-- **The finite check** for at most `B` pairs, a statement about numbers only.  There are no squared overlaps `h 0 ≥ h 1 ≥ h 2 > 0` with sum one, numbers of records `p i`, `q i`, and
numbers `u i` of common records of the roots `i`, `i+1` with
* `h i ≤ c_m`, `m = p i + q i`, and `2 ≤ m`;
* `u i` bounded as in `PairShare`;
* the options marked for one root, for two roots, and for all three, at most `B` in number. -/
def FiniteCheck (B : ℕ) : Prop := ∀ (h : Fin 3 → ℝ) (p q u : Fin 3 → ℕ), (∀ i, 0 < h i) → h 1 ≤ h 0 → h 2 ≤ h 1 → h 0 + h 1 + h 2 = 1 →
  (∀ i, 2 ≤ p i + q i ∧ h i ≤ bound (p i + q i)) →
  (∀ i, p i + q i ≤ B) →
  (∀ i, PairShare (u i) (p i) (q i) (p (i + 1)) (q (i + 1)) (h i) (h (i + 1))) →
  (∀ i, p i + q i + (p (i + 1) + q (i + 1)) ≤ B + u i) →
  p 0 + q 0 + (p 1 + q 1) + (p 2 + q 2) ≤ B + (u 0 + u 1 + u 2) → False

end AngularRecords
