import Mathlib.Data.Sign.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# Vectors of ℝ³ in coordinates: dot and cross product, small perturbations, extreme positions
-/

open Finset Filter Topology
namespace SeventyTwo

/-- Vectors in coordinates. -/
abbrev V3 := Fin 3 → ℝ
/-- Dot product. -/
def D (a b : V3) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2
/-- Cross product. -/
def X (a b : V3) : V3 :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

theorem D_add (a x y : V3) : D a (x + y) = D a x + D a y := by simp [D]; ring
theorem D_smul (a : V3) (c : ℝ) (x : V3) : D a (c • x) = c * D a x := by simp [D]; ring
theorem D_neg (a x : V3) : D a (-x) = -D a x := by simp [D]; ring
theorem D_zero (a : V3) : D a 0 = 0 := by simp [D]
theorem D_comm (a b : V3) : D a b = D b a := by simp [D]; ring
theorem D_X_left (a b : V3) : D a (X a b) = 0 := by simp [D, X]; ring
theorem D_X_right (a b : V3) : D b (X a b) = 0 := by simp [D, X]; ring
theorem ext3 {a b : V3} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) : a = b := by
  ext i; fin_cases i <;> assumption
theorem D_self_eq {a : V3} (h : D a a = 0) : a = 0 := by
  simp only [D] at h
  have h0 : a 0 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]
  have h1 : a 1 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]
  have h2 : a 2 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]
  exact ext3 h0 h1 h2
theorem D_self_pos {a : V3} (h : a ≠ 0) : 0 < D a a := by
  refine lt_of_le_of_ne ?_ fun e => h (D_self_eq e.symm)
  simp only [D]; nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]

theorem lagrange (a b : V3) : D (X a b) (X a b) = D a a * D b b - D a b ^ 2 := by
  simp [D, X]; ring

/-- `m × x = 0` with `m ≠ 0`: `x` is a multiple of `m`. -/
theorem par_of_X {m x : V3} (hm : m ≠ 0) (h : X m x = 0) : ∃ c : ℝ, x = c • m := by
  have hp := (D_self_pos hm).ne'
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [X] at h0 h1 h2
  refine ⟨D m x / D m m, ?_⟩
  have key : ∀ i, D m m * x i = D m x * m i := by
    intro i; fin_cases i <;> simp [D]
    · linear_combination m 2 * h1 - m 1 * h2
    · linear_combination m 0 * h2 - m 2 * h0
    · linear_combination m 1 * h0 - m 0 * h1
  ext i; simp only [Pi.smul_apply, smul_eq_mul]
  field_simp; linarith [key i]

theorem XX (a b x : V3) : X (X a b) x = (D a x) • b + (-D b x) • a := by
  apply ext3 <;> simp [X, D] <;> ring

/-- Two vectors perpendicular to `a` and `b` are parallel. -/
theorem par_of_two {a b x y : V3} (hab : X a b ≠ 0) (hx : x ≠ 0) (ax : D a x = 0) (bx : D b x = 0)
    (ay : D a y = 0) (by' : D b y = 0) : ∃ c : ℝ, y = c • x := by
  obtain ⟨c, hc⟩ := par_of_X hab (x := x) (by rw [XX, ax, bx]; simp)
  obtain ⟨d, hd⟩ := par_of_X hab (x := y) (by rw [XX, ay, by']; simp)
  have hc0 : c ≠ 0 := by rintro rfl; exact hx (by rw [hc]; simp)
  refine ⟨d / c, ?_⟩
  rw [hd, hc, smul_smul]; congr 1; field_simp

theorem cramer (a b c z : V3) : D a (X b c) • z =
    D z (X b c) • a + D a (X z c) • b + D a (X b z) • c := by
  apply ext3 <;> simp [D, X] <;> ring

/-- A vector in the plane of `u`, `w`. -/
theorem in_plane {n u v w : V3} (hn : n ≠ 0) (hu : D n u = 0) (hv : D n v = 0) (hw : D n w = 0)
    (h : X u w ≠ 0) : ∃ α β : ℝ, v = α • u + β • w := by
  obtain ⟨k, hk⟩ := par_of_X hn (x := X u w) (by
    have : X n (X u w) = D n w • u + (-D n u) • w := by apply ext3 <;> simp [X, D] <;> ring
    rw [this, hu, hw]; simp)
  have hk0 : k ≠ 0 := by rintro rfl; exact h (by rw [hk]; simp)
  have hc := cramer u w n v
  have e1 : D u (X w n) = k * D n n := by
    have : D u (X w n) = D n (X u w) := by simp [D, X]; ring
    rw [this, hk, D_smul]
  have e2 : D u (X w v) = 0 := by
    have : D u (X w v) = D v (X u w) := by simp [D, X]; ring
    rw [this, hk, D_smul, D_comm, hv, mul_zero]
  have hd : k * D n n ≠ 0 := mul_ne_zero hk0 (D_self_pos hn).ne'
  rw [e1, e2, zero_smul, add_zero] at hc
  refine ⟨(k * D n n)⁻¹ * D v (X w n), (k * D n n)⁻¹ * D u (X v n), ?_⟩
  have := congrArg (fun y => (k * D n n)⁻¹ • y) hc
  simp only [smul_smul, smul_add, inv_mul_cancel₀ hd, one_smul] at this
  exact this

theorem exists_indep {p : V3} (hp : p ≠ 0) : ∃ e, X p e ≠ 0 := by
  by_contra h; push Not at h
  have h0 := h ![1, 0, 0]
  have h1 := h ![0, 1, 0]
  have a := congrFun h0 1
  have b := congrFun h0 2
  have c := congrFun h1 2
  simp [X] at a b c
  exact hp (ext3 c b a)

/-- Independent vectors: no nontrivial combination vanishes. -/
theorem indep {p e : V3} (h : X p e ≠ 0) {a b : ℝ} (hab : a • p + b • e = 0) : a = 0 ∧ b = 0 := by
  have h1 : a • X p e = 0 := by
    have : a • X p e = X (a • p + b • e) e := by apply ext3 <;> simp [X] <;> ring
    rw [this, hab]; apply ext3 <;> simp [X]
  have h2 : b • X p e = 0 := by
    have : b • X p e = X p (a • p + b • e) := by apply ext3 <;> simp [X] <;> ring
    rw [this, hab]; apply ext3 <;> simp [X]
  exact ⟨(smul_eq_zero.1 h1).resolve_right h, (smul_eq_zero.1 h2).resolve_right h⟩

/-! ### Signs -/

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The signs of `x` at the planes perpendicular to `n i`. -/
noncomputable def sg (n : L → V3) (x : V3) : L → SignType := fun i => SignType.sign (D (n i) x)

theorem sg_zero {n : L → V3} {x : V3} {i : L} : sg n x i = 0 ↔ D (n i) x = 0 := sign_eq_zero_iff
theorem sg_neg (n : L → V3) (x : V3) : sg n (-x) = -sg n x := by
  ext i; simp only [sg, D_neg, Pi.neg_apply]; rw [Left.sign_neg]
theorem sg_smul (n : L → V3) {c : ℝ} (hc : 0 < c) (x : V3) : sg n (c • x) = sg n x := by
  ext i; simp only [sg, D_smul, sign_mul, sign_pos hc, one_mul]

/-- A small step from `x` in the direction of `y`. -/
theorem compose (n : L → V3) (x y : V3) : ∃ z, ∀ i, sg n z i =
    if sg n x i = 0 then sg n y i else sg n x i := by
  have h : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), sg n (x + ε • y) i =
      if sg n x i = 0 then sg n y i else sg n x i := by
    intro i
    by_cases h0 : sg n x i = 0
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [ite_eq_left h0]; rw [sg_zero] at h0
      simp only [sg, D_add, D_smul, h0, zero_add, sign_mul, sign_pos (Set.mem_Ioi.1 hε), one_mul]
    · rw [ite_eq_right h0]
      have hc : Tendsto (fun ε : ℝ => D (n i) x + ε * D (n i) y) (𝓝[>] 0) (𝓝 (D (n i) x)) := by
        have : Continuous fun ε : ℝ => D (n i) x + ε * D (n i) y := by fun_prop
        have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        simpa using this
      rw [sg_zero] at h0
      rcases lt_or_gt_of_ne h0 with h1 | h1
      · filter_upwards [hc.eventually (gt_mem_nhds h1)] with ε hε
        simp only [sg, D_add, D_smul, sign_neg hε, sign_neg h1]
      · filter_upwards [hc.eventually (lt_mem_nhds h1)] with ε hε
        simp only [sg, D_add, D_smul, sign_pos hε, sign_pos h1]
  obtain ⟨ε, hε⟩ := (eventually_all.2 h).exists
  exact ⟨_, hε⟩

/-- Between two points on different sides of plane `a`. -/
theorem between (n : L → V3) {x y : V3} {a : L} (ha : sg n y a = -sg n x a) (h0 : sg n x a ≠ 0) :
    ∃ z, D (n a) z = 0 ∧ ∀ i, sg n x i = sg n y i → sg n z i = sg n x i := by
  have hx : D (n a) x ≠ 0 := fun h => h0 (sg_zero.2 h)
  have hy : D (n a) y ≠ 0 := fun h => h0 (by
    have := sg_zero.2 h; rw [ha] at this; simpa using this)
  refine ⟨|D (n a) y| • x + |D (n a) x| • y, ?_, fun i hi => ?_⟩
  · simp only [D_add, D_smul]
    simp only [sg] at ha
    rcases lt_or_gt_of_ne hx with h1 | h1 <;> rcases lt_or_gt_of_ne hy with h2 | h2
    · rw [sign_neg h1, sign_neg h2] at ha; exact absurd ha (by decide)
    · rw [abs_of_neg h1, abs_of_pos h2]; ring
    · rw [abs_of_pos h1, abs_of_neg h2]; ring
    · rw [sign_pos h1, sign_pos h2] at ha; exact absurd ha (by decide)
  · have p1 := abs_pos.2 hx
    have p2 := abs_pos.2 hy
    simp only [sg, D_add, D_smul] at hi ⊢
    rcases lt_trichotomy (D (n i) x) 0 with h | h | h
    · rw [sign_neg h] at hi ⊢
      have h' := sign_eq_neg_one_iff.1 hi.symm
      exact sign_neg (by nlinarith)
    · rw [h, sign_zero] at hi ⊢
      have h' := sign_eq_zero_iff.1 hi.symm
      simp [h']
    · rw [sign_pos h] at hi ⊢
      have h' := sign_eq_one_iff.1 hi.symm
      exact sign_pos (by positivity)

/-- The extreme position: the first `a • p + e` that stays weakly on the side of `p`. -/
theorem extreme (n : L → V3) (J : Finset L) (hJ : J.Nonempty) (p e : V3)
    (hp : ∀ j ∈ J, D (n j) p ≠ 0) :
    ∃ a : ℝ, (∀ j ∈ J, 0 ≤ D (n j) p * D (n j) (a • p + e)) ∧
      (∃ j ∈ J, D (n j) (a • p + e) = 0) ∧
      ∀ b : ℝ, (∀ j ∈ J, 0 ≤ D (n j) p * D (n j) (b • p + e)) →
        (∃ j ∈ J, D (n j) (b • p + e) = 0) → b = a := by
  obtain ⟨m, hm, hmax⟩ := J.exists_max_image (fun j => -D (n j) e / D (n j) p) hJ
  have hv : ∀ j ∈ J, ∀ b : ℝ, D (n j) (b • p + e) = D (n j) p * (b - -D (n j) e / D (n j) p) := by
    intro j hj b
    have := hp j hj
    rw [D_add, D_smul]; field_simp; ring
  have hpos : ∀ j ∈ J, 0 < D (n j) p * D (n j) p := fun j hj => mul_self_pos.2 (hp j hj)
  refine ⟨-D (n m) e / D (n m) p, fun j hj => ?_, ⟨m, hm, ?_⟩, fun b hb => ?_⟩
  · rw [hv j hj, ← mul_assoc]
    exact mul_nonneg (hpos j hj).le (sub_nonneg.2 (hmax j hj))
  · rw [hv m hm]; ring
  · rintro ⟨j, hj, h0⟩
    rw [hv j hj] at h0
    have h1 : b = -D (n j) e / D (n j) p :=
      sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (hp j hj))
    have h2 := hb m hm
    rw [hv m hm, ← mul_assoc] at h2
    have h3 := (mul_nonneg_iff_of_pos_left (hpos m hm)).1 h2
    have h4 := hmax j hj
    linarith

/-- Weakly on the same side: the sign is that of `p` unless it is zero. -/
theorem sg_of_mul {n : L → V3} {p y : V3} {j : L} (hp : D (n j) p ≠ 0)
    (h : 0 ≤ D (n j) p * D (n j) y)
    (h0 : sg n y j ≠ 0) : sg n y j = sg n p j := by
  have hy : D (n j) y ≠ 0 := fun k => h0 (sg_zero.2 k)
  simp only [sg]
  rcases lt_or_gt_of_ne hy with h1 | h1
  · rcases lt_trichotomy (D (n j) p) 0 with h2 | h2 | h2
    · rw [sign_neg h1, sign_neg h2]
    · exact absurd h2 hp
    · nlinarith
  · rcases lt_trichotomy (D (n j) p) 0 with h2 | h2 | h2
    · nlinarith
    · exact absurd h2 hp
    · rw [sign_pos h1, sign_pos h2]

theorem mul_of_sg {n : L → V3} {p y : V3} {j : L} (h : sg n y j ≠ 0 → sg n y j = sg n p j) :
    0 ≤ D (n j) p * D (n j) y := by
  by_cases h0 : sg n y j = 0
  · rw [sg_zero.1 h0, mul_zero]
  · have := h h0
    simp only [sg] at this h0
    rcases lt_trichotomy (D (n j) y) 0 with h2 | h2 | h2
    · rw [sign_neg h2] at this; have := sign_eq_neg_one_iff.1 this.symm; nlinarith
    · rw [h2, mul_zero]
    · rw [sign_pos h2] at this; have := sign_eq_one_iff.1 this.symm; positivity

end SeventyTwo
