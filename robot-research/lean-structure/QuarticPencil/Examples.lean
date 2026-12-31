import QuarticPencil.Five
import QuarticMaximum.Examples
import FrameCubics.Examples

/-!
# The 31 rays of Conway and Kochen, and controls

* `ck_fullRank` : the bases of the 31 rays have full rank in degree four ("rank ten"), from the local test:
  the ray `(0,0,1)` and its neighbours `(0,1,0)`, `(1,0,0)`, `(1,-1,0)`, `(1,1,0)`; eleven bases are used.
  The kernel checks only right angles between whole-number vectors.
* `ck_fullRank_five` : the same from Theorem A (five rays that lie in three bases each).
* `four_possible` : the quartic `s₀⁴ + s₁⁴ + s₂⁴ - (4/9) |s|⁴` has the four special rays `(±1, ±1, 1)` and does
  not sum to zero on the base of the axes: the number four in `at_most_four` cannot be lowered.
* `one_basis` : a family of rank below ten: one base.  The quartic `s₀ s₁³` sums to zero on it and not on
  the base `(2,1,0), (-1,2,0), (0,0,1)`.
* `two_not_enough` : two different bases through one ray with sum zero do not make the ray special
  (quartic `s₀³ s₁ - s₀ s₁³`, ray `(0,0,1)`): the number three in `special_of_three` cannot be lowered.
-/

open scoped InnerProductSpace
open TriangleRules (E)
open FrameCubics (IsFrame Bases allBases)
open Exchange.Examples (ck ck_orth ck_isKS z dot vec inner_vec)
open QuarticMaximum

namespace QuarticPencil.Examples

/-- The conditions of `InThree` for three bases of the 31 rays, as a statement on whole numbers. -/
def Good (v a₁ b₁ a₂ b₂ a₃ b₃ : Fin 31) : Prop :=
  (v ≠ a₁ ∧ v ≠ b₁ ∧ a₁ ≠ b₁ ∧ dot (z v) (z a₁) = 0 ∧ dot (z v) (z b₁) = 0 ∧ dot (z a₁) (z b₁) = 0) ∧
  (v ≠ a₂ ∧ v ≠ b₂ ∧ a₂ ≠ b₂ ∧ dot (z v) (z a₂) = 0 ∧ dot (z v) (z b₂) = 0 ∧ dot (z a₂) (z b₂) = 0) ∧
  (v ≠ a₃ ∧ v ≠ b₃ ∧ a₃ ≠ b₃ ∧ dot (z v) (z a₃) = 0 ∧ dot (z v) (z b₃) = 0 ∧ dot (z a₃) (z b₃) = 0) ∧
  (dot (z a₁) (z a₂) ≠ 0 ∧ dot (z b₁) (z a₂) ≠ 0) ∧ (dot (z a₁) (z a₃) ≠ 0 ∧ dot (z b₁) (z a₃) ≠ 0) ∧
  (dot (z a₂) (z a₃) ≠ 0 ∧ dot (z b₂) (z a₃) ≠ 0)

instance (v a₁ b₁ a₂ b₂ a₃ b₃ : Fin 31) : Decidable (Good v a₁ b₁ a₂ b₂ a₃ b₃) := by unfold Good; infer_instance

theorem ck_three {v a₁ b₁ a₂ b₂ a₃ b₃ : Fin 31} (h : Good v a₁ b₁ a₂ b₂ a₃ b₃) : InThree ck (allBases ck) v := by
  obtain ⟨⟨p1, p2, p3, p4⟩, ⟨q1, q2, q3, q4⟩, ⟨r1, r2, r3, r4⟩, d1, d2, d3⟩ := h
  exact ⟨a₁, b₁, a₂, b₂, a₃, b₃, FrameCubics.Examples.ck_mem p1 p2 p3 p4, FrameCubics.Examples.ck_mem q1 q2 q3 q4,
    FrameCubics.Examples.ck_mem r1 r2 r3 r4, ⟨fun e => d1.1 (ck_orth.1 e), fun e => d1.2 (ck_orth.1 e)⟩,
    ⟨fun e => d2.1 (ck_orth.1 e), fun e => d2.2 (ck_orth.1 e)⟩, ⟨fun e => d3.1 (ck_orth.1 e), fun e => d3.2 (ck_orth.1 e)⟩⟩

/-- **The bases of the 31 rays of Conway and Kochen have full rank in degree four.** -/
theorem ck_fullRank : FullRank ck (allBases ck) := by
  refine fullRank_of_centre (FrameCubics.ks_family ck_isKS).1 (v := 0)
    (ck_three (a₁ := 3) (b₁ := 15) (a₂ := 10) (b₂ := 20) (a₃ := 24) (b₃ := 27) (by decide)) ![3, 15, 10, 20] ?_ ?_ ?_
  · intro i; fin_cases i <;> exact ck_orth.2 (by decide)
  · intro i j ij r
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl ij
      | exact ck_isKS.not_parallel _ _ (by decide) r
  · intro i
    fin_cases i
    · exact ck_three (a₁ := 0) (b₁ := 15) (a₂ := 14) (b₂ := 16) (a₃ := 13) (b₃ := 30) (by decide)
    · exact ck_three (a₁ := 0) (b₁ := 3) (a₂ := 2) (b₂ := 4) (a₃ := 1) (b₃ := 7) (by decide)
    · exact ck_three (a₁ := 0) (b₁ := 20) (a₂ := 21) (b₂ := 18) (a₃ := 19) (b₃ := 22) (by decide)
    · exact ck_three (a₁ := 0) (b₁ := 10) (a₂ := 11) (b₂ := 8) (a₃ := 9) (b₃ := 12) (by decide)

/-- The same from Theorem A: the five rays `(0,0,1)`, `(0,1,0)`, `(1,0,0)`, `(1,-1,0)`, `(1,1,0)` lie in three
bases each. -/
theorem ck_fullRank_five : FullRank ck (allBases ck) := by
  refine fullRank_of_five (FrameCubics.ks_family ck_isKS).1 ![0, 3, 15, 10, 20] ?_ ?_
  · intro i j ij r
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl ij
      | exact ck_isKS.not_parallel _ _ (by decide) r
  · intro i
    fin_cases i
    · exact ck_three (a₁ := 3) (b₁ := 15) (a₂ := 10) (b₂ := 20) (a₃ := 24) (b₃ := 27) (by decide)
    · exact ck_three (a₁ := 0) (b₁ := 15) (a₂ := 14) (b₂ := 16) (a₃ := 13) (b₃ := 30) (by decide)
    · exact ck_three (a₁ := 0) (b₁ := 3) (a₂ := 2) (b₂ := 4) (a₃ := 1) (b₃ := 7) (by decide)
    · exact ck_three (a₁ := 0) (b₁ := 20) (a₂ := 21) (b₂ := 18) (a₃ := 19) (b₃ := 22) (by decide)
    · exact ck_three (a₁ := 0) (b₁ := 10) (a₂ := 11) (b₂ := 8) (a₃ := 9) (b₃ := 12) (by decide)

/-! ### Controls -/

theorem vec_frame {p q r : ℤ × ℤ × ℤ} (hp : dot p p ≠ 0) (hq : dot q q ≠ 0) (hr : dot r r ≠ 0) (pq : dot p q = 0)
    (pr : dot p r = 0) (qr : dot q r = 0) : IsFrame (vec p) (vec q) (vec r) := by
  have ne : ∀ t : ℤ × ℤ × ℤ, dot t t ≠ 0 → vec t ≠ 0 := fun t ht e => by
    have := inner_vec t t
    rw [e, inner_zero_left] at this
    exact ht (by exact_mod_cast this.symm)
  refine ⟨ne p hp, ne q hq, ne r hr, ?_, ?_, ?_⟩ <;> rw [inner_vec] <;> exact_mod_cast ‹_›

/-- The sum over the base `(2,1,0), (-1,2,0), (0,0,1)` is not zero for `s₀ s₁³`. -/
theorem mono_sum : frameSum mono4 (vec (2, 1, 0)) (vec (-1, 2, 0)) (vec (0, 0, 1)) = -6 / 25 := by
  unfold frameSum
  rw [inner_vec, inner_vec, inner_vec]
  simp [mono4, vec, dot]
  norm_num

/-- **A family of rank below ten**: one base. -/
theorem one_basis : ¬FullRank (fun i : Fin 3 => (EuclideanSpace.single i 1 : E)) {Finset.univ} := by
  intro h
  have v : Vanishes mono4 (fun i : Fin 3 => (EuclideanSpace.single i 1 : E)) {Finset.univ} := by
    intro t ht
    rw [Set.mem_singleton_iff.1 ht]
    simp [baseSum, Fin.sum_univ_three, mono4]
  have := h mono4 mono_isQuartic v _ _ _
    (vec_frame (p := (2, 1, 0)) (q := (-1, 2, 0)) (r := (0, 0, 1)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide))
  rw [mono_sum] at this
  norm_num at this

/-- The polarisation of the quartic `s₀³ s₁ - s₀ s₁³` (a quarter of the imaginary part of `(s₀ + i s₁)⁴`). -/
noncomputable def turn4 : E → E → E → E → ℝ := fun x y z w =>
  (x 0 * y 0 * z 0 * w 1 + x 0 * y 0 * z 1 * w 0 + x 0 * y 1 * z 0 * w 0 + x 1 * y 0 * z 0 * w 0) / 4
    - mono4 x y z w

theorem turn_isQuartic : IsQuartic turn4 := by
  refine ⟨fun x x' y z w => ?_, fun r x y z w => ?_, fun x y z w => ?_, fun x y z w => ?_, fun x y z w => ?_⟩
  · simp only [turn4, mono4, PiLp.add_apply]; ring
  · simp only [turn4, mono4, PiLp.smul_apply, smul_eq_mul]; ring
  · simp only [turn4, mono4]; ring
  · simp only [turn4, mono4]; ring
  · simp only [turn4, mono4]; ring

/-- **Two bases are not enough**: the quartic `s₀³ s₁ - s₀ s₁³` sums to zero on the two different bases
`(0,0,1), (1,0,0), (0,1,0)` and `(0,0,1), (1,1,0), (1,-1,0)`, but `(0,0,1)` is not special. -/
theorem two_not_enough :
    frameSum turn4 (vec (0, 0, 1)) (vec (1, 0, 0)) (vec (0, 1, 0)) = 0 ∧
      frameSum turn4 (vec (0, 0, 1)) (vec (1, 1, 0)) (vec (1, -1, 0)) = 0 ∧
        ⟪vec (1, 0, 0), vec (1, 1, 0)⟫_ℝ ≠ 0 ∧ ⟪vec (0, 1, 0), vec (1, 1, 0)⟫_ℝ ≠ 0 ∧ ¬Special turn4 (vec (0, 0, 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold frameSum; simp [turn4, mono4, vec]
  · unfold frameSum; simp [turn4, mono4, vec]
  · rw [inner_vec]; simp [dot]
  · rw [inner_vec]; simp [dot]
  · intro h
    have := h _ _ (vec_frame (p := (0, 0, 1)) (q := (2, 1, 0)) (r := (-1, 2, 0)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    unfold frameSum at this
    rw [inner_vec, inner_vec, inner_vec] at this
    simp [turn4, mono4, vec, dot] at this
    norm_num at this

/-- The polarisation of `s₀⁴ + s₁⁴ + s₂⁴ - (4/9) |s|⁴`. -/
noncomputable def cube4 : E → E → E → E → ℝ := fun x y z w =>
  x 0 * y 0 * z 0 * w 0 + x 1 * y 1 * z 1 * w 1 + x 2 * y 2 * z 2 * w 2
    - 2 / 27 * traceForm (fun u v : E => ⟪u, v⟫_ℝ) x y z w

theorem cube_isQuartic : IsQuartic cube4 := by
  have h := r4_isQuartic
  refine ⟨fun x x' y z w => ?_, fun r x y z w => ?_, fun x y z w => ?_, fun x y z w => ?_, fun x y z w => ?_⟩
  · simp only [cube4, PiLp.add_apply, h.add]; ring
  · simp only [cube4, PiLp.smul_apply, smul_eq_mul, h.smul]; ring
  · simp only [cube4]; rw [h.swap12]; ring
  · simp only [cube4]; rw [h.swap23]; ring
  · simp only [cube4]; rw [h.swap34]; ring

/-- The fourth powers of the coordinates. -/
def s4 (p : ℤ × ℤ × ℤ) : ℤ := p.1 ^ 4 + p.2.1 ^ 4 + p.2.2 ^ 4

theorem cube_term (p : ℤ × ℤ × ℤ) (hp : dot p p ≠ 0) :
    cube4 (vec p) (vec p) (vec p) (vec p) / ⟪vec p, vec p⟫_ℝ ^ 2 = (s4 p : ℝ) / (dot p p : ℝ) ^ 2 - 4 / 9 := by
  have n : (dot p p : ℝ) ≠ 0 := by exact_mod_cast hp
  have e : cube4 (vec p) (vec p) (vec p) (vec p) = (s4 p : ℝ) - 4 / 9 * (dot p p : ℝ) ^ 2 := by
    simp only [cube4, traceForm, inner_vec]
    simp [vec, s4]
    ring
  rw [e, inner_vec]
  field_simp

/-- A base of whole-number vectors on which `cube4` sums to zero. -/
def ZeroBase (v a b : ℤ × ℤ × ℤ) : Prop :=
  dot v v ≠ 0 ∧ dot a a ≠ 0 ∧ dot b b ≠ 0 ∧ dot v a = 0 ∧ dot v b = 0 ∧ dot a b = 0 ∧
    3 * (s4 v * (dot a a) ^ 2 * (dot b b) ^ 2 + s4 a * (dot v v) ^ 2 * (dot b b) ^ 2 + s4 b * (dot v v) ^ 2 * (dot a a) ^ 2) =
      4 * ((dot v v) ^ 2 * (dot a a) ^ 2 * (dot b b) ^ 2)

instance (v a b : ℤ × ℤ × ℤ) : Decidable (ZeroBase v a b) := by unfold ZeroBase; infer_instance

theorem zeroBase {v a b : ℤ × ℤ × ℤ} (h : ZeroBase v a b) :
    IsFrame (vec v) (vec a) (vec b) ∧ frameSum cube4 (vec v) (vec a) (vec b) = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨vec_frame h1 h2 h3 h4 h5 h6, ?_⟩
  unfold frameSum
  rw [cube_term v h1, cube_term a h2, cube_term b h3]
  have n1 : (dot v v : ℝ) ≠ 0 := by exact_mod_cast h1
  have n2 : (dot a a : ℝ) ≠ 0 := by exact_mod_cast h2
  have n3 : (dot b b : ℝ) ≠ 0 := by exact_mod_cast h3
  have e : (3 : ℝ) * (s4 v * (dot a a : ℝ) ^ 2 * (dot b b : ℝ) ^ 2 + s4 a * (dot v v : ℝ) ^ 2 * (dot b b : ℝ) ^ 2
      + s4 b * (dot v v : ℝ) ^ 2 * (dot a a : ℝ) ^ 2) = 4 * ((dot v v : ℝ) ^ 2 * (dot a a : ℝ) ^ 2 * (dot b b : ℝ) ^ 2) := by
    exact_mod_cast h7
  field_simp
  linear_combination 3 * e

theorem cube_special {v a₁ b₁ a₂ b₂ a₃ b₃ : ℤ × ℤ × ℤ} (h₁ : ZeroBase v a₁ b₁) (h₂ : ZeroBase v a₂ b₂)
    (h₃ : ZeroBase v a₃ b₃) (d : (dot a₁ a₂ ≠ 0 ∧ dot b₁ a₂ ≠ 0) ∧ (dot a₁ a₃ ≠ 0 ∧ dot b₁ a₃ ≠ 0) ∧
      (dot a₂ a₃ ≠ 0 ∧ dot b₂ a₃ ≠ 0)) : Special cube4 (vec v) := by
  have ne : ∀ p q : ℤ × ℤ × ℤ, dot p q ≠ 0 → ⟪vec p, vec q⟫_ℝ ≠ 0 := fun p q hpq => by
    rw [inner_vec]; exact_mod_cast hpq
  exact special_of_three cube_isQuartic (zeroBase h₁).1 (zeroBase h₂).1 (zeroBase h₃).1 (zeroBase h₁).2 (zeroBase h₂).2
    (zeroBase h₃).2 ⟨ne _ _ d.1.1, ne _ _ d.1.2⟩ ⟨ne _ _ d.2.1.1, ne _ _ d.2.1.2⟩ ⟨ne _ _ d.2.2.1, ne _ _ d.2.2.2⟩

/-- **Four special rays are possible**: the four diagonals of the cube are special for
`s₀⁴ + s₁⁴ + s₂⁴ - (4/9) |s|⁴`, and this quartic does not sum to zero on the base of the axes. -/
theorem four_possible :
    Special cube4 (vec (1, 1, 1)) ∧ Special cube4 (vec (1, 1, -1)) ∧ Special cube4 (vec (1, -1, 1)) ∧
      Special cube4 (vec (-1, 1, 1)) ∧ ¬SumsToZero cube4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact cube_special (a₁ := (1, -1, 0)) (b₁ := (1, 1, -2)) (a₂ := (1, 0, -1)) (b₂ := (1, -2, 1)) (a₃ := (0, 1, -1))
      (b₃ := (-2, 1, 1)) (by decide) (by decide) (by decide) (by decide)
  · exact cube_special (a₁ := (1, -1, 0)) (b₁ := (1, 1, 2)) (a₂ := (1, 0, 1)) (b₂ := (1, -2, -1)) (a₃ := (0, 1, 1))
      (b₃ := (-2, 1, -1)) (by decide) (by decide) (by decide) (by decide)
  · exact cube_special (a₁ := (1, 1, 0)) (b₁ := (1, -1, -2)) (a₂ := (1, 0, -1)) (b₂ := (1, 2, 1)) (a₃ := (0, -1, -1))
      (b₃ := (-2, -1, 1)) (by decide) (by decide) (by decide) (by decide)
  · exact cube_special (a₁ := (-1, -1, 0)) (b₁ := (-1, 1, -2)) (a₂ := (-1, 0, -1)) (b₂ := (-1, -2, 1)) (a₃ := (0, 1, -1))
      (b₃ := (2, 1, 1)) (by decide) (by decide) (by decide) (by decide)
  · intro h
    have := h _ _ _ (vec_frame (p := (1, 0, 0)) (q := (0, 1, 0)) (r := (0, 0, 1)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    unfold frameSum at this
    rw [cube_term _ (by decide), cube_term _ (by decide), cube_term _ (by decide)] at this
    simp [s4, dot] at this
    norm_num at this

end QuarticPencil.Examples
