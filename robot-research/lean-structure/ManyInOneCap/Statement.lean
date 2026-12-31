import ManyInOneCap.Law

/-!
# Thirty-four rays put eleven in one open cap: definitions and statements

Source: math-model 039d (`islands/039d-thirty-four-rays.md`).  Definitions and statements (as `Prop`s) only; the proofs of the
statements are in `Main.lean`.

From other libraries: `E` (Euclidean 3-space); `Near p v`: the lines of `p` and `v` are LESS than 45 degrees apart (`StarBases`;
for unit vectors `|p · v| > 1/√2`, see `near_iff`), so the caps are open; `OnCircle p v`: exactly 45 degrees; `sh A`: the share of
the sphere that the cone `A` takes; `c45 = 1/√2`; `Uncolourable x T`, `single x T` (exactly one base has no ray near `p`),
`failing T D` (the bases of `T` without a member in `D`), `Indep` (no two members at a right angle), `rays T` (the rays in
bases).  From `ManyInOneCap.Law`: `P m w`, the Legendre polynomial of degree `2m` at `√w`; `J m = (1/c) ∫_c^1 P_{2m}`.

A list of `W` rays is a map `x : ι → E` with `|ι| = W` and `x i ≠ 0`.  It need not be injective: a ray may occur many times,
also with other lengths and signs.
-/

open scoped InnerProductSpace
open Classical TriangleRules OneMistake Islands OverlapIslands
open StarBases (sh c45 cap)

namespace ManyInOneCap

/-- `Y(p)`: the number of entries of the list less than 45 degrees from `p`. -/
noncomputable def count {ι : Type} [Fintype ι] (x : ι → E) (p : E) : ℕ := (Finset.univ.filter fun i => StarBases.Near p (x i)).card

/-- Every list of at least `W` rays has at least `r` entries in one open cap. -/
def Many (W r : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (x : ι → E), (∀ i, x i ≠ 0) → W ≤ Fintype.card ι → ∃ p : E, ‖p‖ = 1 ∧ r ≤ count x p

/-- **The table of the text.** -/
def Table : Prop := Many 10 4 ∧ Many 17 6 ∧ Many 34 11 ∧ Many 58 18 ∧ Many 75 23 ∧ Many 99 30 ∧ Many 116 35

/-- **The theorem of the title**, in elementary words. -/
def ThirtyFour : Prop :=
  ∀ x : Fin 34 → E, (∀ i, ‖x i‖ = 1) → ∃ (p : E) (S : Finset (Fin 34)), ‖p‖ = 1 ∧ 11 ≤ S.card ∧
    (∀ i ∈ S, 1 / √2 < |⟪p, x i⟫_ℝ|) ∧ ∀ i ∈ S, ∀ j ∈ S, ⟪x i, x j⟫_ℝ ≠ 0

/-! ### Section 2: the kernels and the lower bound (2) -/

/-- A kernel: `K = D + ∑ h P_{2m}`, with the constants `a`, `b`. -/
structure Kernel where
  D : ℝ
  a : ℝ
  b : ℝ
  h : List (ℕ × ℤ)

/-- `K(t)`, `w = t²`. -/
noncomputable def Kernel.K (c : Kernel) (w : ℝ) : ℝ := c.D + (c.h.map fun t => (t.2 : ℝ) * P t.1 w).sum
/-- `s(t)`, `w = t²`. -/
noncomputable def Kernel.s (c : Kernel) (w : ℝ) : ℝ := (c.h.map fun t => (t.2 : ℝ) * (J t.1 * P t.1 w)).sum

/-- First row of the text. -/
noncomputable def short : Kernel := ⟨106, 112 / 100, -13, [(1, -19), (2, -163), (3, 49), (4, 36)]⟩
/-- Second row of the text. -/
noncomputable def long : Kernel :=
  ⟨629, 235 / 100, -1168 / 100, [(1, -36), (2, -214), (3, -15), (4, -338), (5, 72), (6, -197), (7, 100)]⟩

/-- **The inequalities (1)**: `K ≥ 0`, `s ≥ a` on `[0, c]`, `s ≥ b` on `[c, 1]`; and only degrees 2 to 14 occur. -/
structure Kernel.Good (c : Kernel) : Prop where
  deg : ∀ t ∈ c.h, 1 ≤ t.1 ∧ t.1 ≤ 7
  D0 : 0 ≤ c.D
  ab : c.b < c.a
  K0 : ∀ w, 0 ≤ w → w ≤ 1 → 0 ≤ c.K w
  sa : ∀ w, 0 ≤ w → w ≤ 1 / 2 → c.a ≤ c.s w
  sb : ∀ w, 1 / 2 ≤ w → w ≤ 1 → c.b ≤ c.s w

/-- **Inequality (2), at every pole** (also when some ray is at exactly 45 degrees from it). -/
def Floor : Prop :=
  ∀ c : Kernel, c.Good → ∀ {ι : Type} [Fintype ι] (x : ι → E), (∀ i, x i ≠ 0) → ∀ m : ℕ, (∀ p, p ≠ 0 → count x p ≤ m) →
    ∀ p, p ≠ 0 → (Fintype.card ι * c.a - c.D * (Fintype.card ι - √2 * (Fintype.card ι - m))) / (c.a - c.b) ≤ count x p

/-- The four values of (2) named in the text. -/
def FloorValues : Prop :=
  ∀ {ι : Type} [Fintype ι] (x : ι → E), (∀ i, x i ≠ 0) →
    (Fintype.card ι = 34 → (∀ p, p ≠ 0 → count x p ≤ 10) → ∀ p, p ≠ 0 → 4 ≤ count x p) ∧
    (Fintype.card ι = 10 → (∀ p, p ≠ 0 → count x p ≤ 3) → ∀ p, p ≠ 0 → 1 ≤ count x p) ∧
    (Fintype.card ι = 30 → (∀ p, p ≠ 0 → count x p ≤ 9) → ∀ p, p ≠ 0 → 1 ≤ count x p) ∧
    (Fintype.card ι = 27 → (∀ p, p ≠ 0 → count x p ≤ 8) → ∀ p, p ≠ 0 → 2 ≤ count x p)

/-! ### Section 3: the variance -/

/-- `E Y²`: the sum of the shares of `cap x ∩ cap y` over all ordered pairs of entries (`mean_sq` in `Variance.lean`). -/
noncomputable def second {ι : Type} [Fintype ι] (x : ι → E) : ℝ := ∑ i, ∑ j, sh (cap (x i) ∩ cap (x j))

/-- `Var Y = E Y² - (Wρ)²`, `ρ = 1 - 1/√2`. -/
noncomputable def var {ι : Type} [Fintype ι] (x : ι → E) : ℝ := second x - (Fintype.card ι * (1 - c45)) ^ 2

/-- `R = ∑ wₓ²`: ordered pairs of entries on the same line. -/
noncomputable def same {ι : Type} [Fintype ι] (x : ι → E) : Finset (ι × ι) :=
  Finset.univ.filter fun q => ∃ r : ℝ, r ≠ 0 ∧ x q.2 = r • x q.1

/-- **(3)**: from `k ≤ Y ≤ m`. -/
def VarUpper : Prop :=
  ∀ {ι : Type} [Fintype ι] (x : ι → E), (∀ i, x i ≠ 0) → ∀ k m : ℕ, (∀ p, p ≠ 0 → k ≤ count x p ∧ count x p ≤ m) →
    var x ≤ (m - Fintype.card ι * (1 - c45)) * (Fintype.card ι * (1 - c45) - k)

/-- A minorant `(q₀ + ∑ a P_{2m})/N`. -/
structure Minorant where
  N : ℕ
  q0 : ℤ
  L : List (ℕ × ℤ)

/-- `Q(t)`, `w = t²`. -/
noncomputable def Minorant.Q (c : Minorant) (w : ℝ) : ℝ := (c.q0 + (c.L.map fun t => (t.2 : ℝ) * P t.1 w).sum) / c.N

/-- `Q ≤ H` and nonnegative coefficients, degrees at most 54. -/
structure Minorant.Good (c : Minorant) : Prop where
  deg : ∀ t ∈ c.L, t.1 ≤ 27 ∧ 0 ≤ t.2
  below : ∀ v w : E, ‖v‖ = 1 → ‖w‖ = 1 → c.Q (⟪v, w⟫_ℝ ^ 2) ≤ sh (cap v ∩ cap w)

/-- **(4)**, for every list. -/
def VarLower : Prop :=
  ∀ c : Minorant, c.Good → ∀ {ι : Type} [Fintype ι] (x : ι → E), (∀ i, x i ≠ 0) →
    (Fintype.card ι : ℝ) ^ 2 * (c.q0 / c.N - (1 - c45) ^ 2) + (same x).card * (1 - c45 - c.Q 1) ≤ var x

/-- One row of the second table: if `Y ≤ m` everywhere, then `Y ≥ k` everywhere and the variance is at once above `lo` and
below `up` (both in millionths). -/
def Row (W m k : ℕ) (lo up : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (x : ι → E), (∀ i, x i ≠ 0) → Fintype.card ι = W →
    lo / 10 ^ 6 < var x ∧ ((∀ p, p ≠ 0 → count x p ≤ m) → (∀ p, p ≠ 0 → k ≤ count x p) ∧ var x < up / 10 ^ 6)

/-- **The second table.** -/
def Rows : Prop :=
  Row 10 3 1 166868 137085 ∧ Row 17 5 2 192714 62013 ∧ Row 34 10 4 276187 248051 ∧ Row 58 17 9 208056 97398 ∧
    Row 75 22 11 397077 362005 ∧ Row 99 29 17 412917 42844 ∧ Row 116 34 18 391509 389592

/-! ### Section 1: prescribed zeros and ones -/

/-- A list of `T` bases, each with its three rays (nonzero, pairwise orthogonal).  Rays and bases may be repeated. -/
structure IsBases {T : ℕ} (b : Fin T → Fin 3 → E) : Prop where
  ne_zero : ∀ j i, b j i ≠ 0
  orth : ∀ j i i', i ≠ i' → ⟪b j i, b j i'⟫_ℝ = 0

/-- The number of bases with a ray less than 45 degrees from `p`. -/
noncomputable def hits {T : ℕ} (b : Fin T → Fin 3 → E) (p : E) : ℕ :=
  (Finset.univ.filter fun j => ∃ i, StarBases.Near p (b j i)).card

/-- `p` is a unit vector on none of the circles of the rays of the bases, nor on those of `z`. -/
def Generic {T : ℕ} (b : Fin T → Fin 3 → E) {κ : Type} (z : κ → E) (p : E) : Prop :=
  ‖p‖ = 1 ∧ (∀ j i, ¬OnCircle p (b j i)) ∧ ∀ k, ¬OnCircle p (z k)

/-- **Twelve bases, two zeros.**  No cap hits all twelve bases.  Then for any two entries `e`, `f` (in one base or not, on the
same line or not, equal or not) some cap contains neither and hits exactly eleven bases.  `z`: circles to be avoided as well. -/
def TwelveTwoZeros : Prop :=
  ∀ b : Fin 12 → Fin 3 → E, IsBases b → (∀ p, p ≠ 0 → hits b p ≤ 11) → ∀ (e f : Fin 12 × Fin 3) {n : ℕ} (z : Fin n → E),
    (∀ k, z k ≠ 0) → ∃ p, Generic b z p ∧ hits b p = 11 ∧ ¬StarBases.Near p (b e.1 e.2) ∧ ¬StarBases.Near p (b f.1 f.2)

/-- **Eleven bases, a one.**  No cap hits all eleven bases.  Then for any ray `v`, in the list or not, some cap contains `v` and
hits exactly ten bases. -/
def ElevenOne : Prop :=
  ∀ b : Fin 11 → Fin 3 → E, IsBases b → (∀ p, p ≠ 0 → hits b p ≤ 10) → ∀ v : E, v ≠ 0 → ∀ {n : ℕ} (z : Fin n → E),
    (∀ k, z k ≠ 0) → ∃ p, Generic b z p ∧ hits b p = 10 ∧ StarBases.Near p v

/-- **Four bases, two zeros**, all four hit. -/
def FourTwoZeros : Prop :=
  ∀ b : Fin 4 → Fin 3 → E, IsBases b → ∀ (e f : Fin 4 × Fin 3) {n : ℕ} (z : Fin n → E), (∀ k, z k ≠ 0) →
    ∃ p, Generic b z p ∧ hits b p = 4 ∧ ¬StarBases.Near p (b e.1 e.2) ∧ ¬StarBases.Near p (b f.1 f.2)

/-- **Six bases, one zero**, all six hit. -/
def SixOneZero : Prop :=
  ∀ b : Fin 6 → Fin 3 → E, IsBases b → ∀ (e : Fin 6 × Fin 3) {n : ℕ} (z : Fin n → E), (∀ k, z k ≠ 0) →
    ∃ p, Generic b z p ∧ hits b p = 6 ∧ ¬StarBases.Near p (b e.1 e.2)

/-- **More bases**: with 25 bases some cap misses at most two, with 33 at most three; with 20 some cap hits 18, and if none
does better, two entries can be prescribed zero; with 39 some cap hits 35, and if none does better, one entry can. -/
def MoreBases : Prop :=
  (∀ b : Fin 25 → Fin 3 → E, IsBases b → ∃ p, ‖p‖ = 1 ∧ 23 ≤ hits b p) ∧
  (∀ b : Fin 33 → Fin 3 → E, IsBases b → ∃ p, ‖p‖ = 1 ∧ 30 ≤ hits b p) ∧
  (∀ b : Fin 20 → Fin 3 → E, IsBases b → (∃ p, ‖p‖ = 1 ∧ 18 ≤ hits b p) ∧ ((∀ p, p ≠ 0 → hits b p ≤ 18) → ∀ e f : Fin 20 × Fin 3,
    ∃ p, ‖p‖ = 1 ∧ hits b p = 18 ∧ ¬StarBases.Near p (b e.1 e.2) ∧ ¬StarBases.Near p (b f.1 f.2))) ∧
  (∀ b : Fin 39 → Fin 3 → E, IsBases b → (∃ p, ‖p‖ = 1 ∧ 35 ≤ hits b p) ∧ ((∀ p, p ≠ 0 → hits b p ≤ 35) → ∀ e : Fin 39 × Fin 3,
    ∃ p, ‖p‖ = 1 ∧ hits b p = 35 ∧ ¬StarBases.Near p (b e.1 e.2)))

/-- **Twelve bases without a colouring**, in the words of `Islands`: for any two rays `u`, `v` in bases there is a set `D` of
rays without two orthogonal members (all rays in one cap) that contains neither and meets all bases but one. -/
def TwelveUncolourable : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Uncolourable x T → T.card = 12 → ∀ u ∈ rays T, ∀ v ∈ rays T,
    ∃ p ∈ single x T, Indep (orthGraph x) (OneMistake.cap x p) ∧ u ∉ OneMistake.cap x p ∧ v ∉ OneMistake.cap x p

/-- For any base `t` and any member `a` of it: some cap misses exactly one base, and it misses `t` or selects `a`. -/
def MissOrSelect : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Uncolourable x T → T.card = 12 → ∀ t ∈ T, ∀ a ∈ t,
    ∃ p ∈ single x T, failing T (OneMistake.cap x p) = {t} ∨ a ∈ OneMistake.cap x p

/-- **Eleven bases without a colouring**: the directions where exactly one base fails come within less than 45 degrees of
every direction. -/
def ElevenUncolourable : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Uncolourable x T → T.card = 11 → ∀ v : E, v ≠ 0 →
    ∃ p ∈ single x T, StarBases.Near p v ∧ Indep (orthGraph x) (OneMistake.cap x p)

end ManyInOneCap
