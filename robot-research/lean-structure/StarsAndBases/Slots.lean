import StarsAndBases.Closure
import StarsAndBases.Numbers
import Mathlib.Analysis.Convex.Combination

/-! # A full base cannot be blocked (091j, sections 1 to 4) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles MissedAngles

namespace StarsAndBases

/-- `U`, `V` are the unit vectors at a right angle to `X` in the planes of the two stars, `p = U·V`; `f` is the prescribed ray, scaled to `X·f = 1`. -/
structure Setup (X U V f : E) : Prop where
  nX : ‖X‖ = 1
  nU : ‖U‖ = 1
  nV : ‖V‖ = 1
  XU : ⟪X, U⟫_ℝ = 0
  XV : ⟪X, V⟫_ℝ = 0
  p0 : 0 ≤ ⟪U, V⟫_ℝ
  p1 : ⟪U, V⟫_ℝ < 1
  Xf : ⟪X, f⟫_ℝ = 1
  ff : ⟪f, f⟫_ℝ ≤ 3

variable {X U V f g : E}

/-- **The six vectors of (1)**: `X, f, a, b, a', b'`. -/
noncomputable def gen (X U V f : E) : Fin 6 → E :=
  ![X, f, X + ⟪U, f⟫_ℝ • U, X + ⟪V, f⟫_ℝ • V, X + (⟪U, V⟫_ℝ * ⟪U, f⟫_ℝ) • V, X + (⟪U, V⟫_ℝ * ⟪V, f⟫_ℝ) • U]

/-- Inner products in the plane at a right angle to `X`. -/
theorem plane_inner (nX : ‖X‖ = 1) (nU : ‖U‖ = 1) (nV : ‖V‖ = 1) (XU : ⟪X, U⟫_ℝ = 0) (XV : ⟪X, V⟫_ℝ = 0) (y w : E) :
    ⟪U, y⟫_ℝ * ⟪U, w⟫_ℝ + ⟪V, y⟫_ℝ * ⟪V, w⟫_ℝ - ⟪U, V⟫_ℝ * (⟪U, y⟫_ℝ * ⟪V, w⟫_ℝ + ⟪V, y⟫_ℝ * ⟪U, w⟫_ℝ) =
      (1 - ⟪U, V⟫_ℝ ^ 2) * (⟪y, w⟫_ℝ - ⟪X, y⟫_ℝ * ⟪X, w⟫_ℝ) := by
  have F := frame_cr nX nU XU
  generalize cr X U = N at *
  have k := unit_sq F nV
  have a := F.inner V y; have b := F.inner V w; have c := F.inner y w
  rw [sy XV] at k a b
  rw [real_inner_comm X y, real_inner_comm U y, real_inner_comm N y] at a c
  rw [real_inner_comm X w, real_inner_comm U w, real_inner_comm N w] at b c
  rw [real_inner_comm U V] at k a b
  rw [a, b, c]
  linear_combination ⟪N, y⟫_ℝ * ⟪N, w⟫_ℝ * k

theorem Setup.rel (S : Setup X U V f) : Rel ⟪U, V⟫_ℝ ⟪U, f⟫_ℝ ⟪V, f⟫_ℝ (⟪f, f⟫_ℝ - 1) := by
  refine ⟨S.p0, S.p1, ?_, by linarith [S.ff]⟩
  have := plane_inner S.nX S.nU S.nV S.XU S.XV f f
  rw [S.Xf] at this; linarith

/-- The products of the six vectors. -/
theorem Setup.table (S : Setup X U V f) (i j : Fin 6) : ⟪gen X U V f i, gen X U V f j⟫_ℝ =
    (let p := ⟪U, V⟫_ℝ; let s := ⟪U, f⟫_ℝ; let t := ⟪V, f⟫_ℝ; let z := ⟪f, f⟫_ℝ
     ![![1, 1, 1, 1, 1, 1], ![1, z, 1 + s ^ 2, 1 + t ^ 2, 1 + p * (s * t), 1 + p * (s * t)], ![1, 1 + s ^ 2, 1 + s ^ 2, 1 + p * (s * t), 1 + p ^ 2 * s ^ 2, 1 + p * (s * t)],
       ![1, 1 + t ^ 2, 1 + p * (s * t), 1 + t ^ 2, 1 + p * (s * t), 1 + p ^ 2 * t ^ 2], ![1, 1 + p * (s * t), 1 + p ^ 2 * s ^ 2, 1 + p * (s * t), 1 + p ^ 2 * s ^ 2, 1 + p ^ 3 * (s * t)],
       ![1, 1 + p * (s * t), 1 + p * (s * t), 1 + p ^ 2 * t ^ 2, 1 + p ^ 3 * (s * t), 1 + p ^ 2 * t ^ 2]] i j) := by
  have XX := inner_self_one S.nX; have UU := inner_self_one S.nU; have VV := inner_self_one S.nV
  have UX := sy S.XU; have VX := sy S.XV
  have fX : ⟪f, X⟫_ℝ = 1 := by rw [real_inner_comm]; exact S.Xf
  have fU := real_inner_comm U f; have fV := real_inner_comm V f
  have VU := real_inner_comm U V
  fin_cases i <;> fin_cases j <;>
    simp [gen, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, XX, UU, VV, S.nX, S.nU, S.nV, S.XU, S.XV, UX, VX, fX, S.Xf, fU, fV, VU, -real_inner_self_eq_norm_sq, -inner_self_eq_norm_sq_to_K] <;> ring

/-- Lower bounds of the normalised products (section 3; 0.577 < 1/√3). -/
def lo : Fin 6 → Fin 6 → ℚ :=
  ![![1, 577/1000, 577/1000, 577/1000, 577/1000, 577/1000], ![577/1000, 1, 577/1000, 577/1000, 2/5, 2/5], ![577/1000, 577/1000, 1, 9/20, 577/1000, 21/40],
    ![577/1000, 577/1000, 9/20, 1, 21/40, 577/1000], ![577/1000, 2/5, 577/1000, 21/40, 1, 3/4], ![577/1000, 2/5, 21/40, 577/1000, 3/4, 1]]

theorem lo_sum : ∀ i j k, 3 / 2 < lo i j + lo j k + lo i k := by decide +kernel

theorem low_self {A : ℝ} (h : 1 ≤ A) : Low 1 A A A := ⟨by linarith, by nlinarith⟩

theorem Setup.low (S : Setup X U V f) (i j : Fin 6) : Low (lo i j) ⟪gen X U V f i, gen X U V f i⟫_ℝ ⟪gen X U V f j, gen X U V f j⟫_ℝ ⟪gen X U V f i, gen X U V f j⟫_ℝ := by
  rw [S.table i i, S.table j j, S.table i j]
  have R := S.rel
  have ff := S.ff
  have f1 : 1 ≤ ⟪f, f⟫_ℝ := by have := R.s2; nlinarith [sq_nonneg ⟪U, f⟫_ℝ]
  have R' := R.symm
  have p0 := R.p0; have p1 := R.p1
  have s2 := R.s2; have t2 := R'.s2; have Z2 := R.Z2
  have p2 : ⟪U, V⟫_ℝ ^ 2 ≤ 1 := by nlinarith
  have ps : ⟪U, V⟫_ℝ ^ 2 * ⟪U, f⟫_ℝ ^ 2 ≤ 1 * ⟪U, f⟫_ℝ ^ 2 := mul_le_mul_of_nonneg_right p2 (sq_nonneg _)
  have pt : ⟪U, V⟫_ℝ ^ 2 * ⟪V, f⟫_ℝ ^ 2 ≤ 1 * ⟪V, f⟫_ℝ ^ 2 := mul_le_mul_of_nonneg_right p2 (sq_nonneg _)
  have a1 := R.fa; have a2 := R'.fa; have a3 := R.aa'; have a4 := R'.aa'; have a5 := R.fa'; have a6 := R'.fa'; have a7 := R.ba'; have a8 := R'.ba'
  have a9 := R.ab; have b1 := R.a'b'
  rw [show (1:ℝ) + (⟪f, f⟫_ℝ - 1) = ⟪f, f⟫_ℝ by ring] at a1 a2 a5 a6
  generalize ⟪U, V⟫_ℝ = p at *; generalize ⟪U, f⟫_ℝ = s at *; generalize ⟪V, f⟫_ℝ = t at *; generalize ⟪f, f⟫_ℝ = z at *
  rw [show p * s ^ 2 * p = p ^ 2 * s ^ 2 by ring] at a3
  rw [show p * t ^ 2 * p = p ^ 2 * t ^ 2 by ring] at a4
  rw [mul_comm t s] at a6 a8
  have n1 : 0 ≤ p ^ 2 * s ^ 2 := by positivity
  have n2 : 0 ≤ p ^ 2 * t ^ 2 := by positivity
  have n3 := sq_nonneg s; have n4 := sq_nonneg t
  have x1 : Low 0.577 1 z 1 := low_X (by linarith) ff
  have x2 : Low 0.577 1 (1 + s ^ 2) 1 := low_X (by linarith) (by linarith)
  have x3 : Low 0.577 1 (1 + t ^ 2) 1 := low_X (by linarith) (by linarith)
  have x4 : Low 0.577 1 (1 + p ^ 2 * s ^ 2) 1 := low_X (by linarith) (by linarith)
  have x5 : Low 0.577 1 (1 + p ^ 2 * t ^ 2) 1 := low_X (by linarith) (by linarith)
  have e1 : ((577/1000 : ℚ) : ℝ) = 0.577 := by norm_num
  have e2 : ((2/5 : ℚ) : ℝ) = 0.4 := by norm_num
  have e3 : ((9/20 : ℚ) : ℝ) = 0.45 := by norm_num
  have e4 : ((21/40 : ℚ) : ℝ) = 0.525 := by norm_num
  have e5 : ((3/4 : ℚ) : ℝ) = 0.75 := by norm_num
  have e6 : ((1 : ℚ) : ℝ) = 1 := by norm_num
  fin_cases i <;> fin_cases j
  · change Low ((1 : ℚ) : ℝ) 1 1 1; rw [e6]; exact low_self le_rfl
  · change Low ((577/1000 : ℚ) : ℝ) 1 z 1; rw [e1]; exact x1
  · change Low ((577/1000 : ℚ) : ℝ) 1 (1 + s ^ 2) 1; rw [e1]; exact x2
  · change Low ((577/1000 : ℚ) : ℝ) 1 (1 + t ^ 2) 1; rw [e1]; exact x3
  · change Low ((577/1000 : ℚ) : ℝ) 1 (1 + p ^ 2 * s ^ 2) 1; rw [e1]; exact x4
  · change Low ((577/1000 : ℚ) : ℝ) 1 (1 + p ^ 2 * t ^ 2) 1; rw [e1]; exact x5
  · change Low ((577/1000 : ℚ) : ℝ) z 1 1; rw [e1]; exact x1.symm
  · change Low ((1 : ℚ) : ℝ) z z z; rw [e6]; exact low_self f1
  · change Low ((577/1000 : ℚ) : ℝ) z (1 + s ^ 2) (1 + s ^ 2); rw [e1]; exact a1
  · change Low ((577/1000 : ℚ) : ℝ) z (1 + t ^ 2) (1 + t ^ 2); rw [e1]; exact a2
  · change Low ((2/5 : ℚ) : ℝ) z (1 + p ^ 2 * s ^ 2) (1 + p * (s * t)); rw [e2]; exact a5
  · change Low ((2/5 : ℚ) : ℝ) z (1 + p ^ 2 * t ^ 2) (1 + p * (s * t)); rw [e2]; exact a6
  · change Low ((577/1000 : ℚ) : ℝ) (1 + s ^ 2) 1 1; rw [e1]; exact x2.symm
  · change Low ((577/1000 : ℚ) : ℝ) (1 + s ^ 2) z (1 + s ^ 2); rw [e1]; exact a1.symm
  · change Low ((1 : ℚ) : ℝ) (1 + s ^ 2) (1 + s ^ 2) (1 + s ^ 2); rw [e6]; exact low_self (by linarith)
  · change Low ((9/20 : ℚ) : ℝ) (1 + s ^ 2) (1 + t ^ 2) (1 + p * (s * t)); rw [e3]; exact a9
  · change Low ((577/1000 : ℚ) : ℝ) (1 + s ^ 2) (1 + p ^ 2 * s ^ 2) (1 + p ^ 2 * s ^ 2); rw [e1]; exact a3
  · change Low ((21/40 : ℚ) : ℝ) (1 + s ^ 2) (1 + p ^ 2 * t ^ 2) (1 + p * (s * t)); rw [e4]; exact a8
  · change Low ((577/1000 : ℚ) : ℝ) (1 + t ^ 2) 1 1; rw [e1]; exact x3.symm
  · change Low ((577/1000 : ℚ) : ℝ) (1 + t ^ 2) z (1 + t ^ 2); rw [e1]; exact a2.symm
  · change Low ((9/20 : ℚ) : ℝ) (1 + t ^ 2) (1 + s ^ 2) (1 + p * (s * t)); rw [e3]; exact a9.symm
  · change Low ((1 : ℚ) : ℝ) (1 + t ^ 2) (1 + t ^ 2) (1 + t ^ 2); rw [e6]; exact low_self (by linarith)
  · change Low ((21/40 : ℚ) : ℝ) (1 + t ^ 2) (1 + p ^ 2 * s ^ 2) (1 + p * (s * t)); rw [e4]; exact a7
  · change Low ((577/1000 : ℚ) : ℝ) (1 + t ^ 2) (1 + p ^ 2 * t ^ 2) (1 + p ^ 2 * t ^ 2); rw [e1]; exact a4
  · change Low ((577/1000 : ℚ) : ℝ) (1 + p ^ 2 * s ^ 2) 1 1; rw [e1]; exact x4.symm
  · change Low ((2/5 : ℚ) : ℝ) (1 + p ^ 2 * s ^ 2) z (1 + p * (s * t)); rw [e2]; exact a5.symm
  · change Low ((577/1000 : ℚ) : ℝ) (1 + p ^ 2 * s ^ 2) (1 + s ^ 2) (1 + p ^ 2 * s ^ 2); rw [e1]; exact a3.symm
  · change Low ((21/40 : ℚ) : ℝ) (1 + p ^ 2 * s ^ 2) (1 + t ^ 2) (1 + p * (s * t)); rw [e4]; exact a7.symm
  · change Low ((1 : ℚ) : ℝ) (1 + p ^ 2 * s ^ 2) (1 + p ^ 2 * s ^ 2) (1 + p ^ 2 * s ^ 2); rw [e6]; exact low_self (by linarith)
  · change Low ((3/4 : ℚ) : ℝ) (1 + p ^ 2 * s ^ 2) (1 + p ^ 2 * t ^ 2) (1 + p ^ 3 * (s * t)); rw [e5]; exact b1
  · change Low ((577/1000 : ℚ) : ℝ) (1 + p ^ 2 * t ^ 2) 1 1; rw [e1]; exact x5.symm
  · change Low ((2/5 : ℚ) : ℝ) (1 + p ^ 2 * t ^ 2) z (1 + p * (s * t)); rw [e2]; exact a6.symm
  · change Low ((21/40 : ℚ) : ℝ) (1 + p ^ 2 * t ^ 2) (1 + s ^ 2) (1 + p * (s * t)); rw [e4]; exact a8.symm
  · change Low ((577/1000 : ℚ) : ℝ) (1 + p ^ 2 * t ^ 2) (1 + t ^ 2) (1 + p ^ 2 * t ^ 2); rw [e1]; exact a4.symm
  · change Low ((3/4 : ℚ) : ℝ) (1 + p ^ 2 * t ^ 2) (1 + p ^ 2 * s ^ 2) (1 + p ^ 3 * (s * t)); rw [e5]; exact b1.symm
  · change Low ((1 : ℚ) : ℝ) (1 + p ^ 2 * t ^ 2) (1 + p ^ 2 * t ^ 2) (1 + p ^ 2 * t ^ 2); rw [e6]; exact low_self (by linarith)

/-! ### Section 3: three contacts -/

/-- Three vectors at right angles to successive members of an orthonormal basis: (2). -/
theorem three_contacts {G : Fin 3 → E} (hG : Orthonormal ℝ G) {a b c : E} (h0 : ⟪a, G 0⟫_ℝ = 0) (h1 : ⟪b, G 1⟫_ℝ = 0) (h2 : ⟪c, G 2⟫_ℝ = 0) :
    ⟪a, b⟫_ℝ + ⟪b, c⟫_ℝ + ⟪a, c⟫_ℝ ≤ (⟪a, a⟫_ℝ + ⟪b, b⟫_ℝ + ⟪c, c⟫_ℝ) / 2 := by
  have F := frame_of hG
  rw [F.inner a b, F.inner b c, F.inner a c, F.inner a a, F.inner b b, F.inner c c, h0, h1, h2]
  nlinarith [sq_nonneg (⟪a, G 2⟫_ℝ - ⟪b, G 2⟫_ℝ), sq_nonneg (⟪b, G 0⟫_ℝ - ⟪c, G 0⟫_ℝ), sq_nonneg (⟪a, G 1⟫_ℝ - ⟪c, G 1⟫_ℝ)]

theorem conv_gt {a b P Q K r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ab : a + b = 1) (h1 : r < P + K) (h2 : r < Q + K) : r < a * P + b * Q + K := by
  obtain rfl : b = 1 - a := by linarith
  rcases ha.eq_or_lt with rfl | a0
  · linarith
  · have := mul_pos a0 (sub_pos.2 h1); have := mul_nonneg hb (sub_nonneg.2 h2.le); nlinarith

/-- Unit vectors with the lower bounds: the same for their convex hull, so three contacts are impossible. -/
theorem no_three {n : Fin 6 → E} (un : ∀ i, ‖n i‖ = 1) (low : ∀ i j, (lo i j : ℝ) ≤ ⟪n i, n j⟫_ℝ) {G : Fin 3 → E} (hG : Orthonormal ℝ G) {a b c : E}
    (ha : a ∈ convexHull ℝ (Set.range n)) (hb : b ∈ convexHull ℝ (Set.range n)) (hc : c ∈ convexHull ℝ (Set.range n)) (h0 : ⟪a, G 0⟫_ℝ = 0) (h1 : ⟪b, G 1⟫_ℝ = 0)
    (h2 : ⟪c, G 2⟫_ℝ = 0) : False := by
  have ball : convexHull ℝ (Set.range n) ⊆ Metric.closedBall 0 1 := convexHull_min (by rintro _ ⟨i, rfl⟩; simp [un i]) (convex_closedBall 0 1)
  have sq1 : ∀ y ∈ convexHull ℝ (Set.range n), ⟪y, y⟫_ℝ ≤ 1 := fun y hy => by
    have := ball hy
    rw [mem_closedBall_zero_iff] at this
    rw [real_inner_self_eq_norm_sq]; exact pow_le_one₀ (norm_nonneg _) this
  have s0 : ∀ i j k, 3 / 2 < ⟪n i, n j⟫_ℝ + ⟪n j, n k⟫_ℝ + ⟪n i, n k⟫_ℝ := fun i j k => by
    have := lo_sum i j k
    have : ((3 / 2 : ℚ) : ℝ) < ((lo i j + lo j k + lo i k : ℚ) : ℝ) := Rat.cast_lt.2 this
    push_cast at this
    linarith [low i j, low j k, low i k]
  have s1 : ∀ i j, ∀ c ∈ convexHull ℝ (Set.range n), 3 / 2 < ⟪n i, n j⟫_ℝ + ⟪n j, c⟫_ℝ + ⟪n i, c⟫_ℝ := by
    intro i j
    refine convexHull_min (t := {c | 3 / 2 < ⟪n i, n j⟫_ℝ + ⟪n j, c⟫_ℝ + ⟪n i, c⟫_ℝ}) (by rintro _ ⟨k, rfl⟩; exact s0 i j k) ?_
    intro v hv w hw α β h1 h2 h3
    simp only [Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right] at *
    have := conv_gt h1 h2 h3 (r := 3 / 2) (P := ⟪n j, v⟫_ℝ + ⟪n i, v⟫_ℝ) (Q := ⟪n j, w⟫_ℝ + ⟪n i, w⟫_ℝ) (K := ⟪n i, n j⟫_ℝ) (by linarith) (by linarith)
    linarith
  have s2 : ∀ i, ∀ c ∈ convexHull ℝ (Set.range n), ∀ b ∈ convexHull ℝ (Set.range n), 3 / 2 < ⟪n i, b⟫_ℝ + ⟪b, c⟫_ℝ + ⟪n i, c⟫_ℝ := by
    intro i c hc
    refine convexHull_min (t := {b | 3 / 2 < ⟪n i, b⟫_ℝ + ⟪b, c⟫_ℝ + ⟪n i, c⟫_ℝ}) (by rintro _ ⟨k, rfl⟩; exact s1 i k c hc) ?_
    intro v hv w hw α β h1 h2 h3
    simp only [Set.mem_ofPred_eq, inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_left] at *
    have := conv_gt h1 h2 h3 (r := 3 / 2) (P := ⟪n i, v⟫_ℝ + ⟪v, c⟫_ℝ) (Q := ⟪n i, w⟫_ℝ + ⟪w, c⟫_ℝ) (K := ⟪n i, c⟫_ℝ) (by linarith) (by linarith)
    linarith
  have s3 : ∀ a ∈ convexHull ℝ (Set.range n), 3 / 2 < ⟪a, b⟫_ℝ + ⟪b, c⟫_ℝ + ⟪a, c⟫_ℝ := by
    refine convexHull_min (t := {a | 3 / 2 < ⟪a, b⟫_ℝ + ⟪b, c⟫_ℝ + ⟪a, c⟫_ℝ}) (by rintro _ ⟨k, rfl⟩; exact s2 k c hc b hb) ?_
    intro v hv w hw α β h1 h2 h3
    simp only [Set.mem_ofPred_eq, inner_add_left, real_inner_smul_left] at *
    have := conv_gt h1 h2 h3 (r := 3 / 2) (P := ⟪v, b⟫_ℝ + ⟪v, c⟫_ℝ) (Q := ⟪w, b⟫_ℝ + ⟪w, c⟫_ℝ) (K := ⟪b, c⟫_ℝ) (by linarith) (by linarith)
    linarith
  have := s3 a ha
  have := three_contacts hG h0 h1 h2
  linarith [sq1 a ha, sq1 b hb, sq1 c hc]

/-- A point between `X` and one of the six vectors. -/
def Seg (X U V f y : E) : Prop := ∃ (j : Fin 6) (q : ℝ), 0 ≤ q ∧ q ≤ 1 ∧ y = (1 - q) • X + q • gen X U V f j

theorem Setup.gen0 (S : Setup X U V f) (i : Fin 6) : gen X U V f i ≠ 0 := fun e => by
  have := (S.low i i).1; rw [e, inner_zero_left] at this; exact lt_irrefl _ this

theorem Setup.no_three (S : Setup X U V f) {G : Fin 3 → E} (hG : Orthonormal ℝ G) {y : Fin 3 → E} (hy : ∀ i, Seg X U V f (y i)) (o : ∀ i, ⟪y i, G i⟫_ℝ = 0) : False := by
  have n0 := S.gen0
  have un : ∀ i, ‖nz (gen X U V f i)‖ = 1 := fun i => norm_nz (n0 i)
  have low : ∀ i j, (lo i j : ℝ) ≤ ⟪nz (gen X U V f i), nz (gen X U V f j)⟫_ℝ := fun i j => by
    obtain ⟨c0, c1⟩ := S.low i j
    have a0 := norm_pos_iff.2 (n0 i); have b0 := norm_pos_iff.2 (n0 j)
    rw [inner_nz, ← mul_assoc, ← mul_inv, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_pow, ← mul_pow] at c1
    exact le_of_abs_le (abs_le_of_sq_le_sq c1 c0.le)
  have hull : ∀ i, ∃ c : ℝ, c • y i ∈ convexHull ℝ (Set.range fun i => nz (gen X U V f i)) := by
    intro i
    obtain ⟨j, q, q0, q1, e⟩ := hy i
    have m : ∀ j, nz (gen X U V f j) ∈ convexHull ℝ (Set.range fun i => nz (gen X U V f i)) := fun j => subset_convexHull ℝ _ ⟨j, rfl⟩
    have a0 := norm_pos_iff.2 (n0 j)
    have pos : 0 < (1 - q) + q * ‖gen X U V f j‖ := by
      rcases q1.eq_or_lt with rfl | q1
      · linarith
      · have := mul_nonneg q0 a0.le; linarith
    refine ⟨((1 - q) + q * ‖gen X U V f j‖)⁻¹, ?_⟩
    have := (convex_convexHull ℝ (Set.range fun i => nz (gen X U V f i))) (m 0) (m j) (a := ((1 - q) + q * ‖gen X U V f j‖)⁻¹ * (1 - q)) (b := ((1 - q) + q * ‖gen X U V f j‖)⁻¹ * (q * ‖gen X U V f j‖))
      (mul_nonneg (inv_nonneg.2 pos.le) (by linarith)) (mul_nonneg (inv_nonneg.2 pos.le) (mul_nonneg q0 a0.le)) (by rw [← mul_add, inv_mul_cancel₀ pos.ne'])
    convert this using 1
    rw [e, smul_add, smul_smul, smul_smul, mul_smul _ (q * _), mul_smul q, nz, nz, smul_smul ‖gen X U V f j‖, mul_inv_cancel₀ a0.ne', one_smul, smul_smul _ q]
    congr 2
    change X = ‖X‖⁻¹ • X
    rw [S.nX, inv_one, one_smul]
  choose c hc using hull
  exact StarsAndBases.no_three un low hG (hc 0) (hc 1) (hc 2) (by rw [real_inner_smul_left, o, mul_zero]) (by rw [real_inner_smul_left, o, mul_zero]) (by rw [real_inner_smul_left, o, mul_zero])

end StarsAndBases
