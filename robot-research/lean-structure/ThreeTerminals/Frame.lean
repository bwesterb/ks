import ThreeTerminals.Table
import BowTies.Space
import CosineField.Core

/-! # Coordinates for a graph of required right angles

`Fits rows y`: the vectors `y` are rays with (at least) the right angles of the table.  After an orthogonal map a base becomes the
coordinate frame, and a ray at a right angle to two known rays is known. -/

open scoped InnerProductSpace
open TriangleRules Cutting

namespace ThreeTerminals

/-- `y` are different rays with the right angles of the table `rows`; more right angles are allowed. -/
structure Fits {n : ℕ} (rows : List ℕ) (y : Fin n → E) : Prop where
  rays : IsRays y
  orth : ∀ i j : Fin n, bit rows i j = true → ⟪y i, y j⟫_ℝ = 0

/-- The vector `(a, b, c)`. -/
noncomputable def v3 (a b c : ℝ) : E := !₂[a, b, c]

theorem inner_v3 (a b c a' b' c' : ℝ) : ⟪v3 a b c, v3 a' b' c'⟫_ℝ = a * a' + b * b' + c * c' := by
  simp [v3, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem v3_eta (w : E) : w = v3 (w 0) (w 1) (w 2) := by ext i; fin_cases i <;> rfl

theorem v3_zero {a b c : ℝ} : v3 a b c = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    have k := fun i => congrArg (fun w : E => w i) h
    exact ⟨by simpa [v3] using k 0, by simpa [v3] using k 1, by simpa [v3] using k 2⟩
  · rintro ⟨rfl, rfl, rfl⟩; ext i; fin_cases i <;> rfl

theorem smul_v3 (r a b c : ℝ) : r • v3 a b c = v3 (r * a) (r * b) (r * c) := by ext i; fin_cases i <;> rfl

/-- `w` is a nonzero multiple of `m`. -/
def Dir (w m : E) : Prop := ∃ r : ℝ, r ≠ 0 ∧ w = r • m

theorem Dir.inner {u v m m' : E} (h : Dir u m) (h' : Dir v m') : ⟪u, v⟫_ℝ = 0 ↔ ⟪m, m'⟫_ℝ = 0 := by
  obtain ⟨r, hr, rfl⟩ := h
  obtain ⟨s, hs, rfl⟩ := h'
  rw [real_inner_smul_left, real_inner_smul_right]; simp [hr, hs]

variable {n : ℕ} {rows : List ℕ} {y : Fin n → E}

theorem Fits.map (h : Fits rows y) (L : E ≃ₗᵢ[ℝ] E) : Fits rows fun i => L (y i) where
  rays := ⟨fun i => (map_ne_zero_iff L L.injective).2 (h.rays.ne_zero i),
    fun i j hij r e => h.rays.not_parallel i j hij r (L.injective (by rw [e, map_smul]))⟩
  orth i j hb := by rw [L.inner_map_map]; exact h.orth i j hb

/-- **A base becomes the coordinate frame.** -/
theorem Fits.frame (h : Fits rows y) (i j k : Fin n) (hij : bit rows i j = true) (hik : bit rows i k = true)
    (hjk : bit rows j k = true) :
    ∃ L : E ≃ₗᵢ[ℝ] E, Dir (L (y i)) (v3 1 0 0) ∧ Dir (L (y j)) (v3 0 1 0) ∧ Dir (L (y k)) (v3 0 0 1) := by
  have ha : CosineField.IsAxes ![y i, y j, y k] := by
    constructor
    · intro a; fin_cases a <;> exact h.rays.ne_zero _
    · intro a b hab
      fin_cases a <;> fin_cases b <;> first
        | exact absurd rfl hab
        | exact h.orth _ _ hij
        | exact h.orth _ _ hik
        | exact h.orth _ _ hjk
        | exact BowTies.sym0 (h.orth _ _ hij)
        | exact BowTies.sym0 (h.orth _ _ hik)
        | exact BowTies.sym0 (h.orth _ _ hjk)
  obtain ⟨b, hb⟩ := ha.basis
  have key : ∀ a : Fin 3, b.repr (![y i, y j, y k] a) = ‖![y i, y j, y k] a‖ • EuclideanSpace.single a 1 := by
    intro a
    have n0 : ‖![y i, y j, y k] a‖ ≠ 0 := norm_ne_zero_iff.2 (ha.ne_zero a)
    have : ![y i, y j, y k] a = ‖![y i, y j, y k] a‖ • b a := by
      rw [hb a, smul_smul, mul_inv_cancel₀ n0, one_smul]
    conv_lhs => rw [this]
    rw [map_smul, b.repr_self]
  have e0 : (EuclideanSpace.single 0 1 : E) = v3 1 0 0 := by ext a; fin_cases a <;> simp [v3]
  have e1 : (EuclideanSpace.single 1 1 : E) = v3 0 1 0 := by ext a; fin_cases a <;> simp [v3]
  have e2 : (EuclideanSpace.single 2 1 : E) = v3 0 0 1 := by ext a; fin_cases a <;> simp [v3]
  refine ⟨b.repr, ⟨_, norm_ne_zero_iff.2 (ha.ne_zero 0), e0 ▸ key 0⟩, ⟨_, norm_ne_zero_iff.2 (ha.ne_zero 1), e1 ▸ key 1⟩,
    ⟨_, norm_ne_zero_iff.2 (ha.ne_zero 2), e2 ▸ key 2⟩⟩

/-- **A ray at a right angle to two known rays is known.** -/
theorem Fits.step (h : Fits rows y) {i j k : Fin n} {m1 m2 m : E} (hi : Dir (y i) m1) (hj : Dir (y j) m2) (hij : i ≠ j)
    (bi : bit rows k i = true) (bj : bit rows k j = true) (hm : m ≠ 0) (e1 : ⟪m, m1⟫_ℝ = 0) (e2 : ⟪m, m2⟫_ℝ = 0) : Dir (y k) m := by
  have r : Dir m m := ⟨1, one_ne_zero, by rw [one_smul]⟩
  obtain ⟨r, e⟩ := BowTies.perp_unique (h.rays.ne_zero i) hm (h.rays.not_parallel i j hij) ((r.inner hi).2 e1) ((r.inner hj).2 e2)
    (h.orth k i bi) (h.orth k j bj)
  exact ⟨r, by rintro rfl; exact h.rays.ne_zero k (by rw [e, zero_smul]), e⟩

theorem Fits.dot (h : Fits rows y) {i j : Fin n} {a b c a' b' c' : ℝ} (hi : Dir (y i) (v3 a b c)) (hj : Dir (y j) (v3 a' b' c'))
    (hb : bit rows i j = true) : a * a' + b * b' + c * c' = 0 := by
  rw [← inner_v3]; exact (hi.inner hj).1 (h.orth i j hb)

theorem Fits.not_dir (h : Fits rows y) {i j : Fin n} (hij : i ≠ j) {m : E} (hi : Dir (y i) m) (hj : Dir (y j) m) : False := by
  obtain ⟨r, hr, e⟩ := hi
  obtain ⟨s, hs, e'⟩ := hj
  refine h.rays.not_parallel i j hij (s / r) ?_
  rw [e, e', smul_smul, div_mul_cancel₀ _ hr]

/-- A ray in the plane of the axes 1, 2 that is neither of them: `(0, 1, a)`. -/
theorem Fits.plane0 (h : Fits rows y) {i0 i1 i2 k : Fin n} (h0 : Dir (y i0) (v3 1 0 0)) (h1 : Dir (y i1) (v3 0 1 0))
    (h2 : Dir (y i2) (v3 0 0 1)) (k1 : k ≠ i1) (k2 : k ≠ i2) (hb : bit rows k i0 = true) :
    ∃ a : ℝ, a ≠ 0 ∧ Dir (y k) (v3 0 1 a) := by
  have r : Dir (y k) (y k) := ⟨1, one_ne_zero, by rw [one_smul]⟩
  have o := (r.inner h0).1 (h.orth k i0 hb)
  have e := v3_eta (y k)
  rw [e, inner_v3] at o
  have o : y k 0 = 0 := by linarith
  have n1 : y k 1 ≠ 0 := fun h' => h.not_dir k2 ⟨y k 2, fun h'' => h.rays.ne_zero k (by rw [e, v3_zero]; exact ⟨o, h', h''⟩), by
    rw [smul_v3]; conv_lhs => rw [e, o, h']
    simp⟩ h2
  have n2 : y k 2 ≠ 0 := fun h' => h.not_dir k1 ⟨y k 1, n1, by
    rw [smul_v3]; conv_lhs => rw [e, o, h']
    simp⟩ h1
  exact ⟨y k 2 / y k 1, div_ne_zero n2 n1, y k 1, n1, by
    rw [smul_v3, mul_div_cancel₀ _ n1]; conv_lhs => rw [e, o]
    simp⟩

theorem Fits.plane1 (h : Fits rows y) {i0 i1 i2 k : Fin n} (h0 : Dir (y i0) (v3 1 0 0)) (h1 : Dir (y i1) (v3 0 1 0))
    (h2 : Dir (y i2) (v3 0 0 1)) (k1 : k ≠ i0) (k2 : k ≠ i2) (hb : bit rows k i1 = true) :
    ∃ a : ℝ, a ≠ 0 ∧ Dir (y k) (v3 a 0 1) := by
  have r : Dir (y k) (y k) := ⟨1, one_ne_zero, by rw [one_smul]⟩
  have o := (r.inner h1).1 (h.orth k i1 hb)
  have e := v3_eta (y k)
  rw [e, inner_v3] at o
  have o : y k 1 = 0 := by linarith
  have n1 : y k 0 ≠ 0 := fun h' => h.not_dir k2 ⟨y k 2, fun h'' => h.rays.ne_zero k (by rw [e, v3_zero]; exact ⟨h', o, h''⟩), by
    rw [smul_v3]; conv_lhs => rw [e, o, h']
    simp⟩ h2
  have n2 : y k 2 ≠ 0 := fun h' => h.not_dir k1 ⟨y k 0, n1, by
    rw [smul_v3]; conv_lhs => rw [e, o, h']
    simp⟩ h0
  exact ⟨y k 0 / y k 2, div_ne_zero n1 n2, y k 2, n2, by
    rw [smul_v3, mul_div_cancel₀ _ n2]; conv_lhs => rw [e, o]
    simp⟩

theorem Fits.plane2 (h : Fits rows y) {i0 i1 i2 k : Fin n} (h0 : Dir (y i0) (v3 1 0 0)) (h1 : Dir (y i1) (v3 0 1 0))
    (h2 : Dir (y i2) (v3 0 0 1)) (k1 : k ≠ i0) (k2 : k ≠ i1) (hb : bit rows k i2 = true) :
    ∃ a : ℝ, a ≠ 0 ∧ Dir (y k) (v3 1 a 0) := by
  have r : Dir (y k) (y k) := ⟨1, one_ne_zero, by rw [one_smul]⟩
  have o := (r.inner h2).1 (h.orth k i2 hb)
  have e := v3_eta (y k)
  rw [e, inner_v3] at o
  have o : y k 2 = 0 := by linarith
  have n1 : y k 0 ≠ 0 := fun h' => h.not_dir k2 ⟨y k 1, fun h'' => h.rays.ne_zero k (by rw [e, v3_zero]; exact ⟨h', h'', o⟩), by
    rw [smul_v3]; conv_lhs => rw [e, o, h']
    simp⟩ h1
  have n2 : y k 1 ≠ 0 := fun h' => h.not_dir k1 ⟨y k 0, n1, by
    rw [smul_v3]; conv_lhs => rw [e, o, h']
    simp⟩ h0
  exact ⟨y k 1 / y k 0, div_ne_zero n2 n1, y k 0, n1, by
    rw [smul_v3, mul_div_cancel₀ _ n1]; conv_lhs => rw [e, o]
    simp⟩

/-- A ray whose first coordinate is not 0: `(1, u, v)`. -/
theorem Fits.general {k : Fin n} (h0 : y k 0 ≠ 0) : ∃ u v : ℝ, Dir (y k) (v3 1 u v) :=
  ⟨y k 1 / y k 0, y k 2 / y k 0, y k 0, h0, by
    rw [smul_v3, mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h0, mul_one]; exact v3_eta _⟩

end ThreeTerminals
