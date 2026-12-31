import Mathlib

/-!
# Four tests for a frame, sharply at 45 degrees: definitions and statements (math-model 085b)

Definitions and statements (as `Prop`s) only.  Theorems: `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.
Vectors are functions `Fin 3 → ℝ` with the dot product `⬝ᵥ`; the labels 1, 2, 3 of the text are 0, 1, 2 here; the column `i` of the matrix `W` is `W eᵢ`.
-/

open Matrix

namespace FourTests

/-- 3 × 3 matrices. -/
abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

/-- **The frames**: the rotations, `SO(3)`. -/
def SO3 : Set M3 := {R | Rᵀ * R = 1 ∧ R.det = 1}

/-- **The averages of frames**: finite sums with nonnegative weights of sum one. -/
def Averages : Set M3 := convexHull ℝ SO3

/-- The constant `c = 1/√2` (45 degrees). -/
noncomputable def c : ℝ := 1 / √2

/-- **A test**: a vector, a label and a threshold. -/
structure Test where
  x : Fin 3 → ℝ
  label : Fin 3
  t : ℝ

/-- The score `f(W) = x · W eᵢ`. -/
def Test.score (T : Test) (W : M3) : ℝ := T.x ⬝ᵥ W.col T.label

/-- The tests (1) of the text: a unit vector and `c ≤ t < 1`. -/
structure Test.Good (T : Test) : Prop where
  unit : T.x ⬝ᵥ T.x = 1
  low : c ≤ T.t
  high : T.t < 1

/-- `W` passes all the tests, strictly. -/
def Passes {ι : Type} (T : ι → Test) (W : M3) : Prop := ∀ j, (T j).t < (T j).score W

/-- At least two labels occur. -/
def TwoLabels {ι : Type} (T : ι → Test) : Prop := ∃ j k, (T j).label ≠ (T k).label

/-! ### 1 and 2: one frame, an average of frames -/

/-- **An average of frames passes all the tests exactly if one frame does.** -/
def OneFrame : Prop := ∀ (ι : Type) [Fintype ι] (T : ι → Test), (∀ j, (T j).Good) → ((∃ R ∈ SO3, Passes T R) ↔ ∃ W ∈ Averages, Passes T W)

/-- **The lemma of section 1**: if `W` maximises a positive combination of the scores over the averages and every score is above `c`, and at least two labels occur, then `W` is a frame and the only maximiser. -/
def ExposedFace : Prop := ∀ (ι : Type) [Fintype ι] (T : ι → Test) (p : ι → ℝ), (∀ j, (T j).x ⬝ᵥ (T j).x = 1) → TwoLabels T → (∀ j, 0 < p j) → ∀ W ∈ Averages, (∀ j, c < (T j).score W) →
  (∀ U ∈ Averages, ∑ j, p j * (T j).score U ≤ ∑ j, p j * (T j).score W) → W ∈ SO3 ∧ ∀ U ∈ Averages, ∑ j, p j * (T j).score U = ∑ j, p j * (T j).score W → U = W

/-- `W` maximises `∑ aⱼ log (fⱼ - tⱼ)` among the averages that pass all the tests. -/
def LogMax {ι : Type} [Fintype ι] (T : ι → Test) (a : ι → ℝ) (W : M3) : Prop :=
  W ∈ Averages ∧ Passes T W ∧ ∀ U ∈ Averages, Passes T U → ∑ j, a j * Real.log ((T j).score U - (T j).t) ≤ ∑ j, a j * Real.log ((T j).score W - (T j).t)

/-- **Section 2**: with at least two labels and any positive coefficients, if an average passes then the sum of logarithms has exactly one maximiser, and it is a frame. -/
def LogMaximiser : Prop := ∀ (ι : Type) [Fintype ι] (T : ι → Test) (a : ι → ℝ), (∀ j, (T j).Good) → TwoLabels T → (∀ j, 0 < a j) → (∃ W ∈ Averages, Passes T W) → ∃! W, LogMax T a W ∧ W ∈ SO3

/-! ### Certificates -/

/-- The symmetric 4 × 4 matrix of a linear form: `qᵀ (quatForm S) q = tr (Sᵀ R)` times `|q|²`, where `R` is the rotation of the quaternion `q = (x, y, z, w)` (`quatForm_apply`). -/
def quatForm (S : M3) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![S 0 0 - S 1 1 - S 2 2, S 0 1 + S 1 0, S 0 2 + S 2 0, S 2 1 - S 1 2;
     S 0 1 + S 1 0, -S 0 0 + S 1 1 - S 2 2, S 1 2 + S 2 1, S 0 2 - S 2 0;
     S 0 2 + S 2 0, S 1 2 + S 2 1, -S 0 0 - S 1 1 + S 2 2, S 1 0 - S 0 1;
     S 2 1 - S 1 2, S 0 2 - S 2 0, S 1 0 - S 0 1, S 0 0 + S 1 1 + S 2 2]

/-- The matrix `Hⱼ` of a test: `qᵀ H q = x · A(q) - t |q|²`. -/
def Test.H (T : Test) : Matrix (Fin 4) (Fin 4) ℝ := quatForm (vecMulVec T.x (Pi.single T.label 1)) - T.t • 1

/-- **A certificate of failure** (4): weights with `∑ pⱼ Hⱼ ⪯ 0`. -/
def Certificate {ι : Type} [Fintype ι] (T : ι → Test) (p : ι → ℝ) : Prop := (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧ (-∑ j, p j • (T j).H).PosSemidef

/-- The convex test: an average passes exactly if some positive semidefinite `Z` of trace one has `tr (Hⱼ Z) > 0` for all `j`.  Any vectors and thresholds. -/
def ConvexTest : Prop := ∀ (ι : Type) (T : ι → Test), (∃ W ∈ Averages, Passes T W) ↔ ∃ Z : Matrix (Fin 4) (Fin 4) ℝ, Z.PosSemidef ∧ Z.trace = 1 ∧ ∀ j, 0 < ((T j).H * Z).trace

/-- No average passes exactly if there is a certificate.  Any vectors and thresholds. -/
def FailureAverages : Prop := ∀ (ι : Type) [Fintype ι] (T : ι → Test), (¬ ∃ W ∈ Averages, Passes T W) ↔ ∃ p, Certificate T p

/-- For the tests (1), no **frame** passes exactly if there is a certificate. -/
def FailureFrames : Prop := ∀ (ι : Type) [Fintype ι] (T : ι → Test), (∀ j, (T j).Good) → ((¬ ∃ R ∈ SO3, Passes T R) ↔ ∃ p, Certificate T p)

/-! ### 3 and 4: four tests -/

/-- Every sublist of at most `n` tests admits a frame. -/
def Sublists {ι : Type} (n : ℕ) (T : ι → Test) : Prop := ∀ J : Finset ι, J.card ≤ n → ∃ R ∈ SO3, ∀ j ∈ J, (T j).t < (T j).score R

/-- **Four tests suffice** (3 ⇒ 1).  The text proves it with homology; here it is NOT proved in full. -/
def FourSuffice : Prop := ∀ (ι : Type) [Fintype ι] (T : ι → Test), (∀ j, (T j).Good) → Sublists 4 T → ∃ R ∈ SO3, Passes T R

/-- **HYPOTHESIS** where it is used: the special case of `FourSuffice` in which all thresholds are exactly `c` and at least two labels occur. -/
def FourAt45 : Prop := ∀ (ι : Type) [Fintype ι] (T : ι → Test), (∀ j, (T j).x ⬝ᵥ (T j).x = 1 ∧ (T j).t = c) → TwoLabels T → Sublists 4 T → ∃ R ∈ SO3, Passes T R

/-- Four suffice whenever some frame has all scores above `c`. -/
def FourFrom45 : Prop := ∀ (ι : Type) [Fintype ι] (T : ι → Test), (∀ j, (T j).Good) → (∃ R ∈ SO3, ∀ j, c < (T j).score R) → Sublists 4 T → ∃ R ∈ SO3, Passes T R

/-- Ten tests suffice, without any hypothesis. -/
def TenSuffice : Prop := ∀ (ι : Type) [Fintype ι] (T : ι → Test), (∀ j, (T j).Good) → Sublists 10 T → ∃ R ∈ SO3, Passes T R

/-! ### 5: rays without orientation -/

/-- **Signs.**  The tests are oriented so that each vector has a positive product with the vector `b i` of its label, `b` picks one test per label, these three vectors are orthonormal with positive determinant.  Then one
orthonormal triple `P` (determinant `1` or `-1`) passes all the tests with absolute values exactly if a rotation passes the oriented tests. -/
def Unoriented : Prop := ∀ (ι : Type) (T : ι → Test) (b : Fin 3 → ι), (∀ j, (T j).x ⬝ᵥ (T j).x = 1 ∧ c ≤ (T j).t) → (∀ i, (T (b i)).label = i) →
  (Matrix.of fun i => (T (b i)).x) ∈ SO3 → (∀ j, 0 < (T j).x ⬝ᵥ (T (b (T j).label)).x) →
  ((∃ P : M3, Pᵀ * P = 1 ∧ ∀ j, (T j).t < |(T j).score P|) ↔ ∃ R ∈ SO3, Passes T R)

/-- **The scalar test (6)**: unit vectors `a, b, d` within 45 degrees of the columns 1, 2, 3 of a frame. -/
def ScalarTest : Prop := ∀ (a b d : Fin 3 → ℝ), a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 → d ⬝ᵥ d = 1 → (∃ R ∈ SO3, c < a ⬝ᵥ R.col 0 ∧ c < b ⬝ᵥ R.col 1 ∧ c < d ⬝ᵥ R.col 2) →
  4 * ((a ⬝ᵥ b) ^ 2 + (b ⬝ᵥ d) ^ 2 + (d ⬝ᵥ a) ^ 2) - 12 * √2 * (Matrix.of ![a, b, d]).det < 39 / 4

/-! ### 6: sharpness -/

/-- The four tests `(t, m, ±e)` with label 1 and `(m, t, ±e)` with label 2. -/
def square (t m e : ℝ) : Fin 4 → Test := ![⟨![t, m, e], 0, t⟩, ⟨![t, m, -e], 0, t⟩, ⟨![m, t, e], 1, t⟩, ⟨![m, t, -e], 1, t⟩]

/-- The same four and the test `(0, 0, 1)` with label 3. -/
def house (t m e : ℝ) : Fin 5 → Test := ![⟨![t, m, e], 0, t⟩, ⟨![t, m, -e], 0, t⟩, ⟨![m, t, e], 1, t⟩, ⟨![m, t, -e], 1, t⟩, ⟨![0, 0, 1], 2, t⟩]

/-- **Four can be necessary**, for every common threshold `c ≤ t < 1`: every three of the tests `square t h h`, `h = √((1-t²)/2)`, admit a frame, but not even an average passes all four. -/
def FourNeeded : Prop := ∀ t : ℝ, c ≤ t → t < 1 → (∀ j, (square t √((1 - t ^ 2) / 2) √((1 - t ^ 2) / 2) j).Good) ∧
  Sublists 3 (square t √((1 - t ^ 2) / 2) √((1 - t ^ 2) / 2)) ∧ ¬ ∃ W ∈ Averages, Passes (square t √((1 - t ^ 2) / 2) √((1 - t ^ 2) / 2)) W

/-- **Below `c` both conclusions fail together on five tests**, for every common threshold `0 < t < c`. -/
def BelowFails : Prop := ∀ t : ℝ, 0 < t → t < c → ∃ m e : ℝ, (∀ j, (house t m e j).x ⬝ᵥ (house t m e j).x = 1 ∧ (house t m e j).t = t) ∧
  (∃ W ∈ Averages, Passes (house t m e) W) ∧ Sublists 4 (house t m e) ∧ ¬ ∃ R ∈ SO3, Passes (house t m e) R

end FourTests
