import EssentialBases.PatternData
import EssentialBases.Statement
import CubicSystem.Model

/-!
# From the equalities to the coordinates (math-model 056d section 3, with 056c section 3)

Written by `dev/gencoord.py`.  `al`, `ga` are the logarithms of the ratios of `A₀` and `C₀` in the plane 0; every other
logarithm is a combination of them (each `linear_combination` below is a solution of the linear system `h`, `s`); the right
angles `D₀ ⟂ E₂` and `A₀ ⟂ C₁` give `exp al = ∛2` and `exp ga = t² / (t - 1)`.  For six side bases one number `al` is left and
an edge gives `exp al = √2`.
-/

open TwelveInterior SixSearch

namespace EssentialBases.Srch

variable {p : ℕ → ℝ × ℝ} {C : ℕ}

lemma vp (h : ∀ k, oct (p k) = oc C k) {i x : ℕ} (e : pos (oc C x) i = true) : val i (p x) = lg i (p x) := by
  unfold val; rw [h, e]; rfl
lemma vn (h : ∀ k, oct (p k) = oc C k) {i x : ℕ} (e : pos (oc C x) i = false) : val i (p x) = -lg i (p x) := by
  unfold val; rw [h, e]; rfl

/-- The ray from its octant and two logarithms. -/
lemma pt_eq {q : ℝ × ℝ} (hq : Nz q) {x y : ℝ} (h2 : lg 2 q = y) (h3 : lg 3 q = -x) :
    (oct q = 0 → q = (Real.exp x, Real.exp y)) ∧ (oct q = 1 → q = (-Real.exp x, -Real.exp y)) ∧
      (oct q = 2 → q = (-Real.exp x, Real.exp y)) ∧ (oct q = 3 → q = (Real.exp x, -Real.exp y)) := by
  have e1 : Real.exp x = |q.1| := by
    have : x = Real.log |q.1| := by simp [lg] at h3; simpa using h3.symm
    rw [this, Real.exp_log (abs_pos.2 hq.1)]
  have e2 : Real.exp y = |q.2| := by
    have : y = Real.log |q.2| := by simp [lg] at h2; simpa using h2.symm
    rw [this, Real.exp_log (abs_pos.2 hq.2)]
  rw [e1, e2]
  rcases oct_cases hq with ⟨a, b, h⟩ | ⟨a, b, h⟩ | ⟨a, b, h⟩ | ⟨a, b, h⟩ <;> rw [h] <;>
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> first
      | (exfalso; revert e; norm_num; done)
      | (ext <;> simp [abs_of_pos, abs_of_neg, a, b])

lemma ex1 (al : ℝ) (m : ℤ) : Real.exp (m * al) = Real.exp al ^ m := by
  rw [← Real.rpow_intCast, ← Real.exp_mul, mul_comm]
lemma ex2 (al ga : ℝ) (m n : ℤ) : Real.exp (m * al + n * ga) = Real.exp al ^ m * Real.exp ga ^ n := by
  rw [Real.exp_add, ex1, ex1]

/-- Compare monomials in `a`, `a² / (a - 1)` with the coordinates of the model. -/
macro "cm" : tactic => `(tactic| (refine Prod.ext ?_ ?_ <;>
  simp [CubicSystem.model, CubicSystem.coef, CubicSystem.seed, CubicSystem.val] <;> (try field_simp) <;> first | done | ring1 | grind))
macro "pm" : tactic => `(tactic| (refine Prod.ext ?_ ?_ <;> simp [peresVec, SixResidual.Peres.z, *] <;> (try field_simp) <;> (try linarith)))

/-- The model ray of ray number `x`. -/
def cname0 : ℕ → CubicSystem.Ray
  | 0 => (1, 0)
  | 1 => (2, 0)
  | 2 => (3, 1)
  | 3 => (1, 2)
  | 4 => (3, 0)
  | 5 => (2, 2)
  | 6 => (1, 1)
  | 7 => (2, 1)
  | 8 => (3, 2)
  | 9 => (5, 1)
  | 10 => (4, 2)
  | 11 => (4, 0)
  | 12 => (5, 2)
  | 13 => (5, 0)
  | 14 => (4, 1)
  | _ => (0, 0)

lemma cf0_0 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((a ^ (-1 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ), a ^ (-2 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ)) : ℝ × ℝ) =
    (CubicSystem.model a (1, 0) 1 / CubicSystem.model a (1, 0) 0, CubicSystem.model a (1, 0) 2 / CubicSystem.model a (1, 0) 0) := by cm
lemma cf0_1 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((-(a ^ (-2 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ)), -(a ^ (-1 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ))) : ℝ × ℝ) =
    (CubicSystem.model a (2, 0) 1 / CubicSystem.model a (2, 0) 0, CubicSystem.model a (2, 0) 2 / CubicSystem.model a (2, 0) 0) := by cm
lemma cf0_2 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((-(a ^ (0 : ℤ) * (a ^ 2 / (a - 1)) ^ (1 : ℤ)), a ^ (0 : ℤ) * (a ^ 2 / (a - 1)) ^ (1 : ℤ)) : ℝ × ℝ) =
    (CubicSystem.model a (3, 1) 1 / CubicSystem.model a (3, 1) 0, CubicSystem.model a (3, 1) 2 / CubicSystem.model a (3, 1) 0) := by cm
lemma cf0_3 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((a ^ (-1 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ), a ^ (1 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ)) : ℝ × ℝ) =
    (CubicSystem.model a (1, 2) 1 / CubicSystem.model a (1, 2) 0, CubicSystem.model a (1, 2) 2 / CubicSystem.model a (1, 2) 0) := by cm
lemma cf0_4 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((-(a ^ (0 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ)), -(a ^ (0 : ℤ) * (a ^ 2 / (a - 1)) ^ (-1 : ℤ))) : ℝ × ℝ) =
    (CubicSystem.model a (3, 0) 1 / CubicSystem.model a (3, 0) 0, CubicSystem.model a (3, 0) 2 / CubicSystem.model a (3, 0) 0) := by cm
lemma cf0_5 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((a ^ (1 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ), -(a ^ (2 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ))) : ℝ × ℝ) =
    (CubicSystem.model a (2, 2) 1 / CubicSystem.model a (2, 2) 0, CubicSystem.model a (2, 2) 2 / CubicSystem.model a (2, 2) 0) := by cm
lemma cf0_6 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((a ^ (2 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ), a ^ (1 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ)) : ℝ × ℝ) =
    (CubicSystem.model a (1, 1) 1 / CubicSystem.model a (1, 1) 0, CubicSystem.model a (1, 1) 2 / CubicSystem.model a (1, 1) 0) := by cm
lemma cf0_7 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((-(a ^ (1 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ)), a ^ (-1 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ)) : ℝ × ℝ) =
    (CubicSystem.model a (2, 1) 1 / CubicSystem.model a (2, 1) 0, CubicSystem.model a (2, 1) 2 / CubicSystem.model a (2, 1) 0) := by cm
lemma cf0_8 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((a ^ (0 : ℤ) * (a ^ 2 / (a - 1)) ^ (-1 : ℤ), -(a ^ (0 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ))) : ℝ × ℝ) =
    (CubicSystem.model a (3, 2) 1 / CubicSystem.model a (3, 2) 0, CubicSystem.model a (3, 2) 2 / CubicSystem.model a (3, 2) 0) := by cm
lemma cf0_9 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((-(a ^ (-2 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ)), a ^ (-2 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ)) : ℝ × ℝ) =
    (CubicSystem.model a (5, 1) 1 / CubicSystem.model a (5, 1) 0, CubicSystem.model a (5, 1) 2 / CubicSystem.model a (5, 1) 0) := by cm
lemma cf0_10 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((a ^ (-1 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ), -(a ^ (-1 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ))) : ℝ × ℝ) =
    (CubicSystem.model a (4, 2) 1 / CubicSystem.model a (4, 2) 0, CubicSystem.model a (4, 2) 2 / CubicSystem.model a (4, 2) 0) := by cm
lemma cf0_11 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((-(a ^ (1 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ)), -(a ^ (0 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ))) : ℝ × ℝ) =
    (CubicSystem.model a (4, 0) 1 / CubicSystem.model a (4, 0) 0, CubicSystem.model a (4, 0) 2 / CubicSystem.model a (4, 0) 0) := by cm
lemma cf0_12 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((a ^ (2 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ), -(a ^ (0 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ))) : ℝ × ℝ) =
    (CubicSystem.model a (5, 2) 1 / CubicSystem.model a (5, 2) 0, CubicSystem.model a (5, 2) 2 / CubicSystem.model a (5, 2) 0) := by cm
lemma cf0_13 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((-(a ^ (0 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ)), -(a ^ (2 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ))) : ℝ × ℝ) =
    (CubicSystem.model a (5, 0) 1 / CubicSystem.model a (5, 0) 0, CubicSystem.model a (5, 0) 2 / CubicSystem.model a (5, 0) 0) := by cm
lemma cf0_14 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((-(a ^ (0 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ)), a ^ (1 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ)) : ℝ × ℝ) =
    (CubicSystem.model a (4, 1) 1 / CubicSystem.model a (4, 1) 0, CubicSystem.model a (4, 1) 2 / CubicSystem.model a (4, 1) 0) := by cm

set_option maxHeartbeats 1000000 in
/-- **The first list of equalities gives the coordinates of the cubic system.** -/
theorem cubic_coords0 (hn : ∀ k, Nz (p k)) (ho : ∀ k, oct (p k) = oc cubicP.C k)
    (H : ∀ t ∈ cubicP.G.getD 0 [], Eqv p t.1 t.2.1 t.2.2) (o1 : Perp p 11 12) (o2 : Perp p 0 2) :
    ∀ x < 15, p x = (CubicSystem.model CubicSystem.t (cname0 x) 1 / CubicSystem.model CubicSystem.t (cname0 x) 0,
      CubicSystem.model CubicSystem.t (cname0 x) 2 / CubicSystem.model CubicSystem.t (cname0 x) 0) := by
  have h0 : lg 1 (p 0) = lg 1 (p 6) := by
    have := H (1, 0, 6) (by decide); rwa [Eqv, vp ho (by decide), vp ho (by decide)] at this
  have h1 : lg 1 (p 0) = lg 1 (p 11) := by
    have := H (1, 0, 11) (by decide); rwa [Eqv, vp ho (by decide), vp ho (by decide)] at this
  have h2 : lg 1 (p 0) = -lg 1 (p 5) := by
    have := H (1, 0, 5) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h3 : lg 1 (p 0) = -lg 1 (p 14) := by
    have := H (1, 0, 14) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h4 : lg 1 (p 3) = lg 1 (p 13) := by
    have := H (1, 3, 13) (by decide); rwa [Eqv, vp ho (by decide), vp ho (by decide)] at this
  have h5 : lg 1 (p 3) = -lg 1 (p 7) := by
    have := H (1, 3, 7) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h6 : lg 1 (p 3) = -lg 1 (p 12) := by
    have := H (1, 3, 12) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h7 : lg 1 (p 4) = -lg 1 (p 8) := by
    have := H (1, 4, 8) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h8 : -lg 1 (p 2) = -lg 1 (p 10) := by
    have := H (1, 2, 10) (by decide); rwa [Eqv, vn ho (by decide), vn ho (by decide)] at this
  have h9 : -lg 1 (p 2) = -lg 1 (p 9) := by
    have := H (1, 2, 9) (by decide); rwa [Eqv, vn ho (by decide), vn ho (by decide)] at this
  have h10 : lg 2 (p 6) = lg 2 (p 3) := by
    have := H (2, 6, 3) (by decide); rwa [Eqv, vp ho (by decide), vp ho (by decide)] at this
  have h11 : lg 2 (p 6) = lg 2 (p 14) := by
    have := H (2, 6, 14) (by decide); rwa [Eqv, vp ho (by decide), vp ho (by decide)] at this
  have h12 : lg 2 (p 6) = -lg 2 (p 1) := by
    have := H (2, 6, 1) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h13 : lg 2 (p 6) = -lg 2 (p 10) := by
    have := H (2, 6, 10) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h14 : lg 2 (p 0) = lg 2 (p 9) := by
    have := H (2, 0, 9) (by decide); rwa [Eqv, vp ho (by decide), vp ho (by decide)] at this
  have h15 : lg 2 (p 0) = -lg 2 (p 5) := by
    have := H (2, 0, 5) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h16 : lg 2 (p 0) = -lg 2 (p 13) := by
    have := H (2, 0, 13) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h17 : lg 2 (p 2) = -lg 2 (p 4) := by
    have := H (2, 2, 4) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h18 : -lg 2 (p 8) = -lg 2 (p 11) := by
    have := H (2, 8, 11) (by decide); rwa [Eqv, vn ho (by decide), vn ho (by decide)] at this
  have h19 : -lg 2 (p 8) = -lg 2 (p 12) := by
    have := H (2, 8, 12) (by decide); rwa [Eqv, vn ho (by decide), vn ho (by decide)] at this
  have h20 : lg 3 (p 3) = lg 3 (p 0) := by
    have := H (3, 3, 0) (by decide); rwa [Eqv, vp ho (by decide), vp ho (by decide)] at this
  have h21 : lg 3 (p 3) = lg 3 (p 10) := by
    have := H (3, 3, 10) (by decide); rwa [Eqv, vp ho (by decide), vp ho (by decide)] at this
  have h22 : lg 3 (p 3) = -lg 3 (p 7) := by
    have := H (3, 3, 7) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h23 : lg 3 (p 3) = -lg 3 (p 11) := by
    have := H (3, 3, 11) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h24 : lg 3 (p 6) = lg 3 (p 12) := by
    have := H (3, 6, 12) (by decide); rwa [Eqv, vp ho (by decide), vp ho (by decide)] at this
  have h25 : lg 3 (p 6) = -lg 3 (p 1) := by
    have := H (3, 6, 1) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h26 : lg 3 (p 6) = -lg 3 (p 9) := by
    have := H (3, 6, 9) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h27 : lg 3 (p 8) = -lg 3 (p 2) := by
    have := H (3, 8, 2) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h28 : -lg 3 (p 4) = -lg 3 (p 14) := by
    have := H (3, 4, 14) (by decide); rwa [Eqv, vn ho (by decide), vn ho (by decide)] at this
  have h29 : -lg 3 (p 4) = -lg 3 (p 13) := by
    have := H (3, 4, 13) (by decide); rwa [Eqv, vn ho (by decide), vn ho (by decide)] at this
  have s0 := lg_sum (p 0)
  have s1 := lg_sum (p 1)
  have s2 := lg_sum (p 2)
  have s3 := lg_sum (p 3)
  have s4 := lg_sum (p 4)
  have s5 := lg_sum (p 5)
  have s6 := lg_sum (p 6)
  have s7 := lg_sum (p 7)
  have s8 := lg_sum (p 8)
  have s9 := lg_sum (p 9)
  have s10 := lg_sum (p 10)
  have s11 := lg_sum (p 11)
  have s12 := lg_sum (p 12)
  have s13 := lg_sum (p 13)
  have s14 := lg_sum (p 14)
  obtain ⟨al, hal⟩ : ∃ al, al = lg 1 (p 0) := ⟨_, rfl⟩
  obtain ⟨ga, hga⟩ : ∃ ga, ga = lg 1 (p 4) := ⟨_, rfl⟩
  have e20 : lg 2 (p 0) = ((-2 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination ((1 / 2)) * h0 + ((1 / 2)) * h1 + ((1 / 2)) * h6 + ((-1 / 2)) * h10 + ((-1 / 2)) * h18 + ((1 / 2)) * h19 + (1) * h20 + ((-1 / 2)) * h23 + ((-1 / 2)) * h24 + (1) * s0 + ((-1 / 2)) * s3 + ((1 / 2)) * s6 + ((1 / 2)) * s11 + ((-1 / 2)) * s12 + (2) * hal
  have e30 : lg 3 (p 0) = -(((-1 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination ((-1 / 2)) * h0 + ((-1 / 2)) * h1 + ((-1 / 2)) * h6 + ((1 / 2)) * h10 + ((1 / 2)) * h18 + ((-1 / 2)) * h19 + (-1) * h20 + ((1 / 2)) * h23 + ((1 / 2)) * h24 + ((1 / 2)) * s3 + ((-1 / 2)) * s6 + ((-1 / 2)) * s11 + ((1 / 2)) * s12 + (-1) * hal
  have e21 : lg 2 (p 1) = ((-1 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination ((1 / 2)) * h1 + ((1 / 2)) * h6 + ((-1 / 2)) * h8 + ((1 / 2)) * h9 + ((-1 / 2)) * h10 + (1) * h12 + ((-1 / 2)) * h13 + ((-1 / 2)) * h14 + ((-1 / 2)) * h18 + ((1 / 2)) * h19 + ((1 / 2)) * h20 + ((1 / 2)) * h21 + ((-1 / 2)) * h23 + ((-1 / 2)) * h24 + ((1 / 2)) * h26 + ((1 / 2)) * s0 + ((-1 / 2)) * s3 + ((-1 / 2)) * s9 + ((1 / 2)) * s10 + ((1 / 2)) * s11 + ((-1 / 2)) * s12 + (1) * hal
  have e31 : lg 3 (p 1) = -(((-2 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination (-1) * h0 + ((-1 / 2)) * h1 + ((-1 / 2)) * h6 + ((1 / 2)) * h8 + ((-1 / 2)) * h9 + ((1 / 2)) * h10 + ((1 / 2)) * h13 + ((1 / 2)) * h14 + ((1 / 2)) * h18 + ((-1 / 2)) * h19 + ((-1 / 2)) * h20 + ((-1 / 2)) * h21 + ((1 / 2)) * h23 + ((1 / 2)) * h24 + (1) * h25 + ((-1 / 2)) * h26 + ((-1 / 2)) * s0 + ((1 / 2)) * s3 + (-1) * s6 + ((1 / 2)) * s9 + ((-1 / 2)) * s10 + ((-1 / 2)) * s11 + ((1 / 2)) * s12 + (-2) * hal
  have e22 : lg 2 (p 2) = ((0 : ℤ) : ℝ) * al + ((1 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination ((-1 / 2)) * h1 + ((1 / 2)) * h6 + (-1) * h7 + ((1 / 2)) * h8 + ((1 / 2)) * h9 + ((-1 / 2)) * h10 + ((1 / 2)) * h13 + ((-1 / 2)) * h14 + ((1 / 2)) * h18 + ((1 / 2)) * h19 + ((1 / 2)) * h20 + ((-1 / 2)) * h21 + ((1 / 2)) * h23 + ((-1 / 2)) * h24 + ((1 / 2)) * h26 + (-1) * h27 + ((1 / 2)) * s0 + (1) * s2 + ((-1 / 2)) * s3 + (1) * s8 + ((-1 / 2)) * s9 + ((-1 / 2)) * s10 + ((-1 / 2)) * s11 + ((-1 / 2)) * s12 + (-1) * hga
  have e32 : lg 3 (p 2) = -(((0 : ℤ) : ℝ) * al + ((1 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination ((-1 / 2)) * h0 + ((1 / 2)) * h1 + ((-1 / 2)) * h6 + (1) * h7 + ((1 / 2)) * h10 + ((-1 / 2)) * h18 + ((-1 / 2)) * h19 + ((-1 / 2)) * h23 + ((1 / 2)) * h24 + (1) * h27 + ((1 / 2)) * s3 + ((-1 / 2)) * s6 + (-1) * s8 + ((1 / 2)) * s11 + ((1 / 2)) * s12 + (1) * hga
  have e23 : lg 2 (p 3) = ((1 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination ((-1 / 2)) * h1 + ((-1 / 2)) * h6 + ((1 / 2)) * h8 + ((-1 / 2)) * h9 + ((-1 / 2)) * h10 + ((1 / 2)) * h13 + ((1 / 2)) * h14 + ((1 / 2)) * h18 + ((-1 / 2)) * h19 + ((-1 / 2)) * h20 + ((-1 / 2)) * h21 + ((1 / 2)) * h23 + ((1 / 2)) * h24 + ((-1 / 2)) * h26 + ((-1 / 2)) * s0 + ((1 / 2)) * s3 + ((1 / 2)) * s9 + ((-1 / 2)) * s10 + ((-1 / 2)) * s11 + ((1 / 2)) * s12 + (-1) * hal
  have e33 : lg 3 (p 3) = -(((-1 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination ((-1 / 2)) * h0 + ((-1 / 2)) * h1 + ((-1 / 2)) * h6 + ((1 / 2)) * h10 + ((1 / 2)) * h18 + ((-1 / 2)) * h19 + ((1 / 2)) * h23 + ((1 / 2)) * h24 + ((1 / 2)) * s3 + ((-1 / 2)) * s6 + ((-1 / 2)) * s11 + ((1 / 2)) * s12 + (-1) * hal
  have e24 : lg 2 (p 4) = ((0 : ℤ) : ℝ) * al + ((-1 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination ((1 / 2)) * h1 + ((-1 / 2)) * h6 + (1) * h7 + ((-1 / 2)) * h8 + ((-1 / 2)) * h9 + ((1 / 2)) * h10 + ((-1 / 2)) * h13 + ((1 / 2)) * h14 + (1) * h17 + ((-1 / 2)) * h18 + ((-1 / 2)) * h19 + ((-1 / 2)) * h20 + ((1 / 2)) * h21 + ((-1 / 2)) * h23 + ((1 / 2)) * h24 + ((-1 / 2)) * h26 + (1) * h27 + ((-1 / 2)) * s0 + (-1) * s2 + ((1 / 2)) * s3 + (-1) * s8 + ((1 / 2)) * s9 + ((1 / 2)) * s10 + ((1 / 2)) * s11 + ((1 / 2)) * s12 + (1) * hga
  have e34 : lg 3 (p 4) = -(((0 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination ((-1 / 2)) * h1 + ((1 / 2)) * h6 + (-1) * h7 + ((1 / 2)) * h8 + ((1 / 2)) * h9 + ((-1 / 2)) * h10 + ((1 / 2)) * h13 + ((-1 / 2)) * h14 + (-1) * h17 + ((1 / 2)) * h18 + ((1 / 2)) * h19 + ((1 / 2)) * h20 + ((-1 / 2)) * h21 + ((1 / 2)) * h23 + ((-1 / 2)) * h24 + ((1 / 2)) * h26 + (-1) * h27 + ((1 / 2)) * s0 + (1) * s2 + ((-1 / 2)) * s3 + (1) * s4 + (1) * s8 + ((-1 / 2)) * s9 + ((-1 / 2)) * s10 + ((-1 / 2)) * s11 + ((-1 / 2)) * s12
  have e25 : lg 2 (p 5) = ((2 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination ((-1 / 2)) * h0 + ((-1 / 2)) * h1 + ((-1 / 2)) * h6 + ((1 / 2)) * h10 + (1) * h15 + ((1 / 2)) * h18 + ((-1 / 2)) * h19 + (-1) * h20 + ((1 / 2)) * h23 + ((1 / 2)) * h24 + (-1) * s0 + ((1 / 2)) * s3 + ((-1 / 2)) * s6 + ((-1 / 2)) * s11 + ((1 / 2)) * s12 + (-2) * hal
  have e35 : lg 3 (p 5) = -(((1 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination ((1 / 2)) * h0 + ((1 / 2)) * h1 + (-1) * h2 + ((1 / 2)) * h6 + ((-1 / 2)) * h10 + (-1) * h15 + ((-1 / 2)) * h18 + ((1 / 2)) * h19 + (1) * h20 + ((-1 / 2)) * h23 + ((-1 / 2)) * h24 + (1) * s0 + ((-1 / 2)) * s3 + (1) * s5 + ((1 / 2)) * s6 + ((1 / 2)) * s11 + ((-1 / 2)) * s12 + (1) * hal
  have e26 : lg 2 (p 6) = ((1 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination ((-1 / 2)) * h1 + ((-1 / 2)) * h6 + ((1 / 2)) * h8 + ((-1 / 2)) * h9 + ((1 / 2)) * h10 + ((1 / 2)) * h13 + ((1 / 2)) * h14 + ((1 / 2)) * h18 + ((-1 / 2)) * h19 + ((-1 / 2)) * h20 + ((-1 / 2)) * h21 + ((1 / 2)) * h23 + ((1 / 2)) * h24 + ((-1 / 2)) * h26 + ((-1 / 2)) * s0 + ((1 / 2)) * s3 + ((1 / 2)) * s9 + ((-1 / 2)) * s10 + ((-1 / 2)) * s11 + ((1 / 2)) * s12 + (-1) * hal
  have e36 : lg 3 (p 6) = -(((2 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination (1) * h0 + ((1 / 2)) * h1 + ((1 / 2)) * h6 + ((-1 / 2)) * h8 + ((1 / 2)) * h9 + ((-1 / 2)) * h10 + ((-1 / 2)) * h13 + ((-1 / 2)) * h14 + ((-1 / 2)) * h18 + ((1 / 2)) * h19 + ((1 / 2)) * h20 + ((1 / 2)) * h21 + ((-1 / 2)) * h23 + ((-1 / 2)) * h24 + ((1 / 2)) * h26 + ((1 / 2)) * s0 + ((-1 / 2)) * s3 + (1) * s6 + ((-1 / 2)) * s9 + ((1 / 2)) * s10 + ((1 / 2)) * s11 + ((-1 / 2)) * s12 + (2) * hal
  have e27 : lg 2 (p 7) = ((-1 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination ((1 / 2)) * h1 + (-1) * h5 + ((1 / 2)) * h6 + ((-1 / 2)) * h8 + ((1 / 2)) * h9 + ((1 / 2)) * h10 + ((-1 / 2)) * h13 + ((-1 / 2)) * h14 + ((-1 / 2)) * h18 + ((1 / 2)) * h19 + ((1 / 2)) * h20 + ((1 / 2)) * h21 + (-1) * h22 + ((-1 / 2)) * h23 + ((-1 / 2)) * h24 + ((1 / 2)) * h26 + ((1 / 2)) * s0 + ((1 / 2)) * s3 + (1) * s7 + ((-1 / 2)) * s9 + ((1 / 2)) * s10 + ((1 / 2)) * s11 + ((-1 / 2)) * s12 + (1) * hal
  have e37 : lg 3 (p 7) = -(((1 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination ((1 / 2)) * h0 + ((1 / 2)) * h1 + ((1 / 2)) * h6 + ((-1 / 2)) * h10 + ((-1 / 2)) * h18 + ((1 / 2)) * h19 + (1) * h22 + ((-1 / 2)) * h23 + ((-1 / 2)) * h24 + ((-1 / 2)) * s3 + ((1 / 2)) * s6 + ((1 / 2)) * s11 + ((-1 / 2)) * s12 + (1) * hal
  have e28 : lg 2 (p 8) = ((0 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination ((-1 / 2)) * h0 + ((1 / 2)) * h1 + ((-1 / 2)) * h6 + ((1 / 2)) * h10 + ((-1 / 2)) * h18 + ((-1 / 2)) * h19 + ((-1 / 2)) * h23 + ((1 / 2)) * h24 + ((1 / 2)) * s3 + ((-1 / 2)) * s6 + ((1 / 2)) * s11 + ((1 / 2)) * s12
  have e38 : lg 3 (p 8) = -(((0 : ℤ) : ℝ) * al + ((-1 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination ((1 / 2)) * h0 + ((-1 / 2)) * h1 + ((1 / 2)) * h6 + (-1) * h7 + ((-1 / 2)) * h10 + ((1 / 2)) * h18 + ((1 / 2)) * h19 + ((1 / 2)) * h23 + ((-1 / 2)) * h24 + ((-1 / 2)) * s3 + ((1 / 2)) * s6 + (1) * s8 + ((-1 / 2)) * s11 + ((-1 / 2)) * s12 + (-1) * hga
  have e29 : lg 2 (p 9) = ((-2 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination ((1 / 2)) * h0 + ((1 / 2)) * h1 + ((1 / 2)) * h6 + ((-1 / 2)) * h10 + (-1) * h14 + ((-1 / 2)) * h18 + ((1 / 2)) * h19 + (1) * h20 + ((-1 / 2)) * h23 + ((-1 / 2)) * h24 + (1) * s0 + ((-1 / 2)) * s3 + ((1 / 2)) * s6 + ((1 / 2)) * s11 + ((-1 / 2)) * s12 + (2) * hal
  have e39 : lg 3 (p 9) = -(((-2 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination (-1) * h0 + ((-1 / 2)) * h1 + ((-1 / 2)) * h6 + ((1 / 2)) * h8 + ((-1 / 2)) * h9 + ((1 / 2)) * h10 + ((1 / 2)) * h13 + ((1 / 2)) * h14 + ((1 / 2)) * h18 + ((-1 / 2)) * h19 + ((-1 / 2)) * h20 + ((-1 / 2)) * h21 + ((1 / 2)) * h23 + ((1 / 2)) * h24 + ((1 / 2)) * h26 + ((-1 / 2)) * s0 + ((1 / 2)) * s3 + (-1) * s6 + ((1 / 2)) * s9 + ((-1 / 2)) * s10 + ((-1 / 2)) * s11 + ((1 / 2)) * s12 + (-2) * hal
  have e210 : lg 2 (p 10) = ((-1 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination ((1 / 2)) * h1 + ((1 / 2)) * h6 + ((-1 / 2)) * h8 + ((1 / 2)) * h9 + ((-1 / 2)) * h10 + ((1 / 2)) * h13 + ((-1 / 2)) * h14 + ((-1 / 2)) * h18 + ((1 / 2)) * h19 + ((1 / 2)) * h20 + ((1 / 2)) * h21 + ((-1 / 2)) * h23 + ((-1 / 2)) * h24 + ((1 / 2)) * h26 + ((1 / 2)) * s0 + ((-1 / 2)) * s3 + ((-1 / 2)) * s9 + ((1 / 2)) * s10 + ((1 / 2)) * s11 + ((-1 / 2)) * s12 + (1) * hal
  have e310 : lg 3 (p 10) = -(((-1 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination ((-1 / 2)) * h0 + ((-1 / 2)) * h1 + ((-1 / 2)) * h6 + ((1 / 2)) * h10 + ((1 / 2)) * h18 + ((-1 / 2)) * h19 + (-1) * h21 + ((1 / 2)) * h23 + ((1 / 2)) * h24 + ((1 / 2)) * s3 + ((-1 / 2)) * s6 + ((-1 / 2)) * s11 + ((1 / 2)) * s12 + (-1) * hal
  have e211 : lg 2 (p 11) = ((0 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination ((-1 / 2)) * h0 + ((1 / 2)) * h1 + ((-1 / 2)) * h6 + ((1 / 2)) * h10 + ((1 / 2)) * h18 + ((-1 / 2)) * h19 + ((-1 / 2)) * h23 + ((1 / 2)) * h24 + ((1 / 2)) * s3 + ((-1 / 2)) * s6 + ((1 / 2)) * s11 + ((1 / 2)) * s12
  have e311 : lg 3 (p 11) = -(((1 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination ((1 / 2)) * h0 + ((1 / 2)) * h1 + ((1 / 2)) * h6 + ((-1 / 2)) * h10 + ((-1 / 2)) * h18 + ((1 / 2)) * h19 + ((1 / 2)) * h23 + ((-1 / 2)) * h24 + ((-1 / 2)) * s3 + ((1 / 2)) * s6 + ((1 / 2)) * s11 + ((-1 / 2)) * s12 + (1) * hal
  have e212 : lg 2 (p 12) = ((0 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination ((-1 / 2)) * h0 + ((1 / 2)) * h1 + ((-1 / 2)) * h6 + ((1 / 2)) * h10 + ((-1 / 2)) * h18 + ((1 / 2)) * h19 + ((-1 / 2)) * h23 + ((1 / 2)) * h24 + ((1 / 2)) * s3 + ((-1 / 2)) * s6 + ((1 / 2)) * s11 + ((1 / 2)) * s12
  have e312 : lg 3 (p 12) = -(((2 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination (1) * h0 + ((1 / 2)) * h1 + ((1 / 2)) * h6 + ((-1 / 2)) * h8 + ((1 / 2)) * h9 + ((-1 / 2)) * h10 + ((-1 / 2)) * h13 + ((-1 / 2)) * h14 + ((-1 / 2)) * h18 + ((1 / 2)) * h19 + ((1 / 2)) * h20 + ((1 / 2)) * h21 + ((-1 / 2)) * h23 + ((-3 / 2)) * h24 + ((1 / 2)) * h26 + ((1 / 2)) * s0 + ((-1 / 2)) * s3 + (1) * s6 + ((-1 / 2)) * s9 + ((1 / 2)) * s10 + ((1 / 2)) * s11 + ((-1 / 2)) * s12 + (2) * hal
  have e213 : lg 2 (p 13) = ((2 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination ((-1 / 2)) * h0 + ((-1 / 2)) * h1 + ((-1 / 2)) * h6 + ((1 / 2)) * h10 + (1) * h16 + ((1 / 2)) * h18 + ((-1 / 2)) * h19 + (-1) * h20 + ((1 / 2)) * h23 + ((1 / 2)) * h24 + (-1) * s0 + ((1 / 2)) * s3 + ((-1 / 2)) * s6 + ((-1 / 2)) * s11 + ((1 / 2)) * s12 + (-2) * hal
  have e313 : lg 3 (p 13) = -(((0 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination ((-1 / 2)) * h1 + ((1 / 2)) * h6 + (-1) * h7 + ((1 / 2)) * h8 + ((1 / 2)) * h9 + ((-1 / 2)) * h10 + ((1 / 2)) * h13 + ((-1 / 2)) * h14 + (-1) * h17 + ((1 / 2)) * h18 + ((1 / 2)) * h19 + ((1 / 2)) * h20 + ((-1 / 2)) * h21 + ((1 / 2)) * h23 + ((-1 / 2)) * h24 + ((1 / 2)) * h26 + (-1) * h27 + (1) * h29 + ((1 / 2)) * s0 + (1) * s2 + ((-1 / 2)) * s3 + (1) * s4 + (1) * s8 + ((-1 / 2)) * s9 + ((-1 / 2)) * s10 + ((-1 / 2)) * s11 + ((-1 / 2)) * s12
  have e214 : lg 2 (p 14) = ((1 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination ((-1 / 2)) * h1 + ((-1 / 2)) * h6 + ((1 / 2)) * h8 + ((-1 / 2)) * h9 + ((1 / 2)) * h10 + (-1) * h11 + ((1 / 2)) * h13 + ((1 / 2)) * h14 + ((1 / 2)) * h18 + ((-1 / 2)) * h19 + ((-1 / 2)) * h20 + ((-1 / 2)) * h21 + ((1 / 2)) * h23 + ((1 / 2)) * h24 + ((-1 / 2)) * h26 + ((-1 / 2)) * s0 + ((1 / 2)) * s3 + ((1 / 2)) * s9 + ((-1 / 2)) * s10 + ((-1 / 2)) * s11 + ((1 / 2)) * s12 + (-1) * hal
  have e314 : lg 3 (p 14) = -(((0 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination ((-1 / 2)) * h1 + ((1 / 2)) * h6 + (-1) * h7 + ((1 / 2)) * h8 + ((1 / 2)) * h9 + ((-1 / 2)) * h10 + ((1 / 2)) * h13 + ((-1 / 2)) * h14 + (-1) * h17 + ((1 / 2)) * h18 + ((1 / 2)) * h19 + ((1 / 2)) * h20 + ((-1 / 2)) * h21 + ((1 / 2)) * h23 + ((-1 / 2)) * h24 + ((1 / 2)) * h26 + (-1) * h27 + (1) * h28 + ((1 / 2)) * s0 + (1) * s2 + ((-1 / 2)) * s3 + (1) * s4 + (1) * s8 + ((-1 / 2)) * s9 + ((-1 / 2)) * s10 + ((-1 / 2)) * s11 + ((-1 / 2)) * s12
  have q0 := (pt_eq (hn 0) e20 e30).1 (ho 0)
  have q1 := (pt_eq (hn 1) e21 e31).2.1 (ho 1)
  have q2 := (pt_eq (hn 2) e22 e32).2.2.1 (ho 2)
  have q3 := (pt_eq (hn 3) e23 e33).1 (ho 3)
  have q4 := (pt_eq (hn 4) e24 e34).2.1 (ho 4)
  have q5 := (pt_eq (hn 5) e25 e35).2.2.2 (ho 5)
  have q6 := (pt_eq (hn 6) e26 e36).1 (ho 6)
  have q7 := (pt_eq (hn 7) e27 e37).2.2.1 (ho 7)
  have q8 := (pt_eq (hn 8) e28 e38).2.2.2 (ho 8)
  have q9 := (pt_eq (hn 9) e29 e39).2.2.1 (ho 9)
  have q10 := (pt_eq (hn 10) e210 e310).2.2.2 (ho 10)
  have q11 := (pt_eq (hn 11) e211 e311).2.1 (ho 11)
  have q12 := (pt_eq (hn 12) e212 e312).2.2.2 (ho 12)
  have q13 := (pt_eq (hn 13) e213 e313).2.1 (ho 13)
  have q14 := (pt_eq (hn 14) e214 e314).2.2.1 (ho 14)
  have a0 := Real.exp_pos al
  have g0 := Real.exp_pos ga
  simp only [ex2] at q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14
  generalize Real.exp al = a at *
  generalize Real.exp ga = g at *
  have c1 : a ^ 3 = 2 := by
    rw [Perp, dot_vec, q11, q12] at o1; simp only [zpow_neg, zpow_zero, zpow_one, zpow_ofNat, Int.reduceNeg] at o1; field_simp at o1; linarith
  have c2 : g * (a - 1) = a ^ 2 := by
    rw [Perp, dot_vec, q0, q2] at o2; simp only [zpow_neg, zpow_zero, zpow_one, zpow_ofNat, Int.reduceNeg] at o2; field_simp at o2
    first | linear_combination o2 | linear_combination -o2 | linear_combination g * o2 | linear_combination -g * o2 | (exfalso; clear * - o2; trace_state; done)
  have ea : a = CubicSystem.t := CubicSystem.eq_t c1
  have a1 : a - 1 ≠ 0 := by intro h; rw [h, mul_zero] at c2; exact (pow_pos a0 2).ne c2
  have eg : g = a ^ 2 / (a - 1) := by rw [eq_div_iff a1, c2]
  rw [← ea]
  subst eg
  clear H
  intro x hx
  interval_cases x
  · exact q0.trans (cf0_0 a0.ne' a1)
  · exact q1.trans (cf0_1 a0.ne' a1)
  · exact q2.trans (cf0_2 a0.ne' a1)
  · exact q3.trans (cf0_3 a0.ne' a1)
  · exact q4.trans (cf0_4 a0.ne' a1)
  · exact q5.trans (cf0_5 a0.ne' a1)
  · exact q6.trans (cf0_6 a0.ne' a1)
  · exact q7.trans (cf0_7 a0.ne' a1)
  · exact q8.trans (cf0_8 a0.ne' a1)
  · exact q9.trans (cf0_9 a0.ne' a1)
  · exact q10.trans (cf0_10 a0.ne' a1)
  · exact q11.trans (cf0_11 a0.ne' a1)
  · exact q12.trans (cf0_12 a0.ne' a1)
  · exact q13.trans (cf0_13 a0.ne' a1)
  · exact q14.trans (cf0_14 a0.ne' a1)

/-- The model ray of ray number `x` for the mirror image. -/
def cname1 : ℕ → CubicSystem.Ray
  | 0 => (1, 2)
  | 1 => (3, 0)
  | 2 => (2, 2)
  | 3 => (1, 0)
  | 4 => (2, 0)
  | 5 => (3, 1)
  | 6 => (1, 1)
  | 7 => (3, 2)
  | 8 => (2, 1)
  | 9 => (4, 2)
  | 10 => (5, 1)
  | 11 => (5, 0)
  | 12 => (4, 1)
  | 13 => (4, 0)
  | 14 => (5, 2)
  | _ => (0, 0)

lemma cf1_0 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((a ^ (1 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ), a ^ (-1 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ)) : ℝ × ℝ) =
    (CubicSystem.model a (1, 2) 2 / CubicSystem.model a (1, 2) 0, CubicSystem.model a (1, 2) 1 / CubicSystem.model a (1, 2) 0) := by cm
lemma cf1_1 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((-(a ^ (0 : ℤ) * (a ^ 2 / (a - 1)) ^ (-1 : ℤ)), -(a ^ (0 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ))) : ℝ × ℝ) =
    (CubicSystem.model a (3, 0) 2 / CubicSystem.model a (3, 0) 0, CubicSystem.model a (3, 0) 1 / CubicSystem.model a (3, 0) 0) := by cm
lemma cf1_2 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((-(a ^ (2 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ)), a ^ (1 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ)) : ℝ × ℝ) =
    (CubicSystem.model a (2, 2) 2 / CubicSystem.model a (2, 2) 0, CubicSystem.model a (2, 2) 1 / CubicSystem.model a (2, 2) 0) := by cm
lemma cf1_3 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((a ^ (-2 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ), a ^ (-1 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ)) : ℝ × ℝ) =
    (CubicSystem.model a (1, 0) 2 / CubicSystem.model a (1, 0) 0, CubicSystem.model a (1, 0) 1 / CubicSystem.model a (1, 0) 0) := by cm
lemma cf1_4 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((-(a ^ (-1 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ)), -(a ^ (-2 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ))) : ℝ × ℝ) =
    (CubicSystem.model a (2, 0) 2 / CubicSystem.model a (2, 0) 0, CubicSystem.model a (2, 0) 1 / CubicSystem.model a (2, 0) 0) := by cm
lemma cf1_5 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((a ^ (0 : ℤ) * (a ^ 2 / (a - 1)) ^ (1 : ℤ), -(a ^ (0 : ℤ) * (a ^ 2 / (a - 1)) ^ (1 : ℤ))) : ℝ × ℝ) =
    (CubicSystem.model a (3, 1) 2 / CubicSystem.model a (3, 1) 0, CubicSystem.model a (3, 1) 1 / CubicSystem.model a (3, 1) 0) := by cm
lemma cf1_6 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((a ^ (1 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ), a ^ (2 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ)) : ℝ × ℝ) =
    (CubicSystem.model a (1, 1) 2 / CubicSystem.model a (1, 1) 0, CubicSystem.model a (1, 1) 1 / CubicSystem.model a (1, 1) 0) := by cm
lemma cf1_7 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((-(a ^ (0 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ)), a ^ (0 : ℤ) * (a ^ 2 / (a - 1)) ^ (-1 : ℤ)) : ℝ × ℝ) =
    (CubicSystem.model a (3, 2) 2 / CubicSystem.model a (3, 2) 0, CubicSystem.model a (3, 2) 1 / CubicSystem.model a (3, 2) 0) := by cm
lemma cf1_8 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((a ^ (-1 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ), -(a ^ (1 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ))) : ℝ × ℝ) =
    (CubicSystem.model a (2, 1) 2 / CubicSystem.model a (2, 1) 0, CubicSystem.model a (2, 1) 1 / CubicSystem.model a (2, 1) 0) := by cm
lemma cf1_9 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((-(a ^ (-1 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ)), a ^ (-1 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ)) : ℝ × ℝ) =
    (CubicSystem.model a (4, 2) 2 / CubicSystem.model a (4, 2) 0, CubicSystem.model a (4, 2) 1 / CubicSystem.model a (4, 2) 0) := by cm
lemma cf1_10 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((a ^ (-2 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ), -(a ^ (-2 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ))) : ℝ × ℝ) =
    (CubicSystem.model a (5, 1) 2 / CubicSystem.model a (5, 1) 0, CubicSystem.model a (5, 1) 1 / CubicSystem.model a (5, 1) 0) := by cm
lemma cf1_11 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((-(a ^ (2 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ)), -(a ^ (0 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ))) : ℝ × ℝ) =
    (CubicSystem.model a (5, 0) 2 / CubicSystem.model a (5, 0) 0, CubicSystem.model a (5, 0) 1 / CubicSystem.model a (5, 0) 0) := by cm
lemma cf1_12 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((a ^ (1 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ), -(a ^ (0 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ))) : ℝ × ℝ) =
    (CubicSystem.model a (4, 1) 2 / CubicSystem.model a (4, 1) 0, CubicSystem.model a (4, 1) 1 / CubicSystem.model a (4, 1) 0) := by cm
lemma cf1_13 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((-(a ^ (0 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ)), -(a ^ (1 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ))) : ℝ × ℝ) =
    (CubicSystem.model a (4, 0) 2 / CubicSystem.model a (4, 0) 0, CubicSystem.model a (4, 0) 1 / CubicSystem.model a (4, 0) 0) := by cm
lemma cf1_14 {a : ℝ} (a0 : a ≠ 0) (a1 : a - 1 ≠ 0) : ((-(a ^ (0 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ)), a ^ (2 : ℤ) * (a ^ 2 / (a - 1)) ^ (0 : ℤ)) : ℝ × ℝ) =
    (CubicSystem.model a (5, 2) 2 / CubicSystem.model a (5, 2) 0, CubicSystem.model a (5, 2) 1 / CubicSystem.model a (5, 2) 0) := by cm

set_option maxHeartbeats 1000000 in
/-- **The second list of equalities gives the coordinates of the cubic system.** -/
theorem cubic_coords1 (hn : ∀ k, Nz (p k)) (ho : ∀ k, oct (p k) = oc cubicP.C k)
    (H : ∀ t ∈ cubicP.G.getD 1 [], Eqv p t.1 t.2.1 t.2.2) (o1 : Perp p 13 14) (o2 : Perp p 3 5) :
    ∀ x < 15, p x = (CubicSystem.model CubicSystem.t (cname1 x) 2 / CubicSystem.model CubicSystem.t (cname1 x) 0,
      CubicSystem.model CubicSystem.t (cname1 x) 1 / CubicSystem.model CubicSystem.t (cname1 x) 0) := by
  have h0 : lg 1 (p 3) = lg 1 (p 6) := by
    have := H (1, 3, 6) (by decide); rwa [Eqv, vp ho (by decide), vp ho (by decide)] at this
  have h1 : lg 1 (p 3) = lg 1 (p 13) := by
    have := H (1, 3, 13) (by decide); rwa [Eqv, vp ho (by decide), vp ho (by decide)] at this
  have h2 : lg 1 (p 3) = -lg 1 (p 2) := by
    have := H (1, 3, 2) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h3 : lg 1 (p 3) = -lg 1 (p 12) := by
    have := H (1, 3, 12) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h4 : lg 1 (p 0) = lg 1 (p 11) := by
    have := H (1, 0, 11) (by decide); rwa [Eqv, vp ho (by decide), vp ho (by decide)] at this
  have h5 : lg 1 (p 0) = -lg 1 (p 8) := by
    have := H (1, 0, 8) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h6 : lg 1 (p 0) = -lg 1 (p 14) := by
    have := H (1, 0, 14) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h7 : lg 1 (p 1) = -lg 1 (p 7) := by
    have := H (1, 1, 7) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h8 : -lg 1 (p 5) = -lg 1 (p 9) := by
    have := H (1, 5, 9) (by decide); rwa [Eqv, vn ho (by decide), vn ho (by decide)] at this
  have h9 : -lg 1 (p 5) = -lg 1 (p 10) := by
    have := H (1, 5, 10) (by decide); rwa [Eqv, vn ho (by decide), vn ho (by decide)] at this
  have h10 : lg 3 (p 6) = lg 3 (p 0) := by
    have := H (3, 6, 0) (by decide); rwa [Eqv, vp ho (by decide), vp ho (by decide)] at this
  have h11 : lg 3 (p 6) = lg 3 (p 12) := by
    have := H (3, 6, 12) (by decide); rwa [Eqv, vp ho (by decide), vp ho (by decide)] at this
  have h12 : lg 3 (p 6) = -lg 3 (p 4) := by
    have := H (3, 6, 4) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h13 : lg 3 (p 6) = -lg 3 (p 9) := by
    have := H (3, 6, 9) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h14 : lg 3 (p 3) = lg 3 (p 10) := by
    have := H (3, 3, 10) (by decide); rwa [Eqv, vp ho (by decide), vp ho (by decide)] at this
  have h15 : lg 3 (p 3) = -lg 3 (p 2) := by
    have := H (3, 3, 2) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h16 : lg 3 (p 3) = -lg 3 (p 11) := by
    have := H (3, 3, 11) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h17 : lg 3 (p 5) = -lg 3 (p 1) := by
    have := H (3, 5, 1) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h18 : -lg 3 (p 7) = -lg 3 (p 13) := by
    have := H (3, 7, 13) (by decide); rwa [Eqv, vn ho (by decide), vn ho (by decide)] at this
  have h19 : -lg 3 (p 7) = -lg 3 (p 14) := by
    have := H (3, 7, 14) (by decide); rwa [Eqv, vn ho (by decide), vn ho (by decide)] at this
  have h20 : lg 2 (p 0) = lg 2 (p 3) := by
    have := H (2, 0, 3) (by decide); rwa [Eqv, vp ho (by decide), vp ho (by decide)] at this
  have h21 : lg 2 (p 0) = lg 2 (p 9) := by
    have := H (2, 0, 9) (by decide); rwa [Eqv, vp ho (by decide), vp ho (by decide)] at this
  have h22 : lg 2 (p 0) = -lg 2 (p 8) := by
    have := H (2, 0, 8) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h23 : lg 2 (p 0) = -lg 2 (p 13) := by
    have := H (2, 0, 13) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h24 : lg 2 (p 6) = lg 2 (p 14) := by
    have := H (2, 6, 14) (by decide); rwa [Eqv, vp ho (by decide), vp ho (by decide)] at this
  have h25 : lg 2 (p 6) = -lg 2 (p 4) := by
    have := H (2, 6, 4) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h26 : lg 2 (p 6) = -lg 2 (p 10) := by
    have := H (2, 6, 10) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h27 : lg 2 (p 7) = -lg 2 (p 5) := by
    have := H (2, 7, 5) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h28 : -lg 2 (p 1) = -lg 2 (p 12) := by
    have := H (2, 1, 12) (by decide); rwa [Eqv, vn ho (by decide), vn ho (by decide)] at this
  have h29 : -lg 2 (p 1) = -lg 2 (p 11) := by
    have := H (2, 1, 11) (by decide); rwa [Eqv, vn ho (by decide), vn ho (by decide)] at this
  have s0 := lg_sum (p 0)
  have s1 := lg_sum (p 1)
  have s2 := lg_sum (p 2)
  have s3 := lg_sum (p 3)
  have s4 := lg_sum (p 4)
  have s5 := lg_sum (p 5)
  have s6 := lg_sum (p 6)
  have s7 := lg_sum (p 7)
  have s8 := lg_sum (p 8)
  have s9 := lg_sum (p 9)
  have s10 := lg_sum (p 10)
  have s11 := lg_sum (p 11)
  have s12 := lg_sum (p 12)
  have s13 := lg_sum (p 13)
  have s14 := lg_sum (p 14)
  obtain ⟨al, hal⟩ : ∃ al, -al = lg 1 (p 3) := ⟨-lg 1 (p 3), neg_neg _⟩
  obtain ⟨ga, hga⟩ : ∃ ga, -ga = lg 1 (p 1) := ⟨-lg 1 (p 1), neg_neg _⟩
  have e20 : lg 2 (p 0) = ((-1 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination ((-1 / 2)) * h0 + ((-1 / 2)) * h3 + ((-1 / 2)) * h4 + ((-1 / 2)) * h8 + ((1 / 2)) * h9 + ((1 / 2)) * h10 + ((1 / 2)) * h11 + ((-1 / 2)) * h13 + ((-1 / 2)) * h14 + ((1 / 2)) * h16 + ((1 / 2)) * h21 + ((1 / 2)) * h26 + ((-1 / 2)) * h28 + ((1 / 2)) * h29 + ((1 / 2)) * s0 + ((-1 / 2)) * s6 + ((1 / 2)) * s9 + ((-1 / 2)) * s10 + ((-1 / 2)) * s11 + ((1 / 2)) * s12 + (-1) * hal
  have e30 : lg 3 (p 0) = -(((1 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination ((-1 / 2)) * h3 + ((-1 / 2)) * h4 + ((-1 / 2)) * h10 + ((1 / 2)) * h11 + ((1 / 2)) * h16 + ((-1 / 2)) * h20 + ((-1 / 2)) * h28 + ((1 / 2)) * h29 + ((1 / 2)) * s0 + ((-1 / 2)) * s3 + ((-1 / 2)) * s11 + ((1 / 2)) * s12 + (-1) * hal
  have e21 : lg 2 (p 1) = ((0 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination ((-1 / 2)) * h3 + ((1 / 2)) * h4 + ((-1 / 2)) * h10 + ((1 / 2)) * h11 + ((-1 / 2)) * h16 + ((1 / 2)) * h20 + ((-1 / 2)) * h28 + ((-1 / 2)) * h29 + ((-1 / 2)) * s0 + ((1 / 2)) * s3 + ((1 / 2)) * s11 + ((1 / 2)) * s12
  have e31 : lg 3 (p 1) = -(((0 : ℤ) : ℝ) * al + ((-1 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination ((1 / 2)) * h3 + ((-1 / 2)) * h4 + ((1 / 2)) * h10 + ((-1 / 2)) * h11 + ((1 / 2)) * h16 + ((-1 / 2)) * h20 + ((1 / 2)) * h28 + ((1 / 2)) * h29 + ((1 / 2)) * s0 + (1) * s1 + ((-1 / 2)) * s3 + ((-1 / 2)) * s11 + ((-1 / 2)) * s12 + (1) * hga
  have e22 : lg 2 (p 2) = ((1 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination ((1 / 2)) * h0 + (-1) * h2 + ((1 / 2)) * h3 + ((1 / 2)) * h4 + ((1 / 2)) * h8 + ((-1 / 2)) * h9 + ((-1 / 2)) * h10 + ((-1 / 2)) * h11 + ((1 / 2)) * h13 + ((1 / 2)) * h14 + (-1) * h15 + ((-1 / 2)) * h16 + (1) * h20 + ((-1 / 2)) * h21 + ((-1 / 2)) * h26 + ((1 / 2)) * h28 + ((-1 / 2)) * h29 + ((-1 / 2)) * s0 + (1) * s2 + (1) * s3 + ((1 / 2)) * s6 + ((-1 / 2)) * s9 + ((1 / 2)) * s10 + ((1 / 2)) * s11 + ((-1 / 2)) * s12 + (1) * hal
  have e32 : lg 3 (p 2) = -(((2 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination ((-1 / 2)) * h0 + ((-1 / 2)) * h3 + ((-1 / 2)) * h4 + ((-1 / 2)) * h8 + ((1 / 2)) * h9 + ((1 / 2)) * h10 + ((1 / 2)) * h11 + ((-1 / 2)) * h13 + ((-1 / 2)) * h14 + (1) * h15 + ((1 / 2)) * h16 + (-1) * h20 + ((1 / 2)) * h21 + ((1 / 2)) * h26 + ((-1 / 2)) * h28 + ((1 / 2)) * h29 + ((1 / 2)) * s0 + (-1) * s3 + ((-1 / 2)) * s6 + ((1 / 2)) * s9 + ((-1 / 2)) * s10 + ((-1 / 2)) * s11 + ((1 / 2)) * s12 + (-2) * hal
  have e23 : lg 2 (p 3) = ((-1 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination ((-1 / 2)) * h0 + ((-1 / 2)) * h3 + ((-1 / 2)) * h4 + ((-1 / 2)) * h8 + ((1 / 2)) * h9 + ((1 / 2)) * h10 + ((1 / 2)) * h11 + ((-1 / 2)) * h13 + ((-1 / 2)) * h14 + ((1 / 2)) * h16 + (-1) * h20 + ((1 / 2)) * h21 + ((1 / 2)) * h26 + ((-1 / 2)) * h28 + ((1 / 2)) * h29 + ((1 / 2)) * s0 + ((-1 / 2)) * s6 + ((1 / 2)) * s9 + ((-1 / 2)) * s10 + ((-1 / 2)) * s11 + ((1 / 2)) * s12 + (-1) * hal
  have e33 : lg 3 (p 3) = -(((-2 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination ((1 / 2)) * h0 + ((1 / 2)) * h3 + ((1 / 2)) * h4 + ((1 / 2)) * h8 + ((-1 / 2)) * h9 + ((-1 / 2)) * h10 + ((-1 / 2)) * h11 + ((1 / 2)) * h13 + ((1 / 2)) * h14 + ((-1 / 2)) * h16 + (1) * h20 + ((-1 / 2)) * h21 + ((-1 / 2)) * h26 + ((1 / 2)) * h28 + ((-1 / 2)) * h29 + ((-1 / 2)) * s0 + (1) * s3 + ((1 / 2)) * s6 + ((-1 / 2)) * s9 + ((1 / 2)) * s10 + ((1 / 2)) * s11 + ((-1 / 2)) * s12 + (2) * hal
  have e24 : lg 2 (p 4) = ((-2 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination (-1) * h0 + ((-1 / 2)) * h3 + ((-1 / 2)) * h4 + ((1 / 2)) * h10 + ((1 / 2)) * h11 + ((1 / 2)) * h16 + ((-1 / 2)) * h20 + (1) * h25 + ((-1 / 2)) * h28 + ((1 / 2)) * h29 + ((1 / 2)) * s0 + ((-1 / 2)) * s3 + (-1) * s6 + ((-1 / 2)) * s11 + ((1 / 2)) * s12 + (-2) * hal
  have e34 : lg 3 (p 4) = -(((-1 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination ((1 / 2)) * h3 + ((1 / 2)) * h4 + ((-1 / 2)) * h10 + ((-1 / 2)) * h11 + (1) * h12 + ((-1 / 2)) * h16 + ((1 / 2)) * h20 + ((1 / 2)) * h28 + ((-1 / 2)) * h29 + ((-1 / 2)) * s0 + ((1 / 2)) * s3 + ((1 / 2)) * s11 + ((-1 / 2)) * s12 + (1) * hal
  have e25 : lg 2 (p 5) = ((0 : ℤ) : ℝ) * al + ((1 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination ((-1 / 2)) * h0 + ((1 / 2)) * h3 + ((-1 / 2)) * h4 + ((1 / 2)) * h8 + ((1 / 2)) * h9 + ((1 / 2)) * h10 + ((-1 / 2)) * h11 + ((1 / 2)) * h13 + ((-1 / 2)) * h14 + ((1 / 2)) * h16 + (-1) * h17 + ((-1 / 2)) * h21 + ((1 / 2)) * h26 + ((1 / 2)) * h28 + ((1 / 2)) * h29 + ((1 / 2)) * s0 + (1) * s1 + (1) * s5 + ((-1 / 2)) * s6 + ((-1 / 2)) * s9 + ((-1 / 2)) * s10 + ((-1 / 2)) * s11 + ((-1 / 2)) * s12 + (1) * hga
  have e35 : lg 3 (p 5) = -(((0 : ℤ) : ℝ) * al + ((1 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination ((-1 / 2)) * h3 + ((1 / 2)) * h4 + ((-1 / 2)) * h10 + ((1 / 2)) * h11 + ((-1 / 2)) * h16 + (1) * h17 + ((1 / 2)) * h20 + ((-1 / 2)) * h28 + ((-1 / 2)) * h29 + ((-1 / 2)) * s0 + (-1) * s1 + ((1 / 2)) * s3 + ((1 / 2)) * s11 + ((1 / 2)) * s12 + (-1) * hga
  have e26 : lg 2 (p 6) = ((2 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination (1) * h0 + ((1 / 2)) * h3 + ((1 / 2)) * h4 + ((-1 / 2)) * h10 + ((-1 / 2)) * h11 + ((-1 / 2)) * h16 + ((1 / 2)) * h20 + ((1 / 2)) * h28 + ((-1 / 2)) * h29 + ((-1 / 2)) * s0 + ((1 / 2)) * s3 + (1) * s6 + ((1 / 2)) * s11 + ((-1 / 2)) * s12 + (2) * hal
  have e36 : lg 3 (p 6) = -(((1 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination ((-1 / 2)) * h3 + ((-1 / 2)) * h4 + ((1 / 2)) * h10 + ((1 / 2)) * h11 + ((1 / 2)) * h16 + ((-1 / 2)) * h20 + ((-1 / 2)) * h28 + ((1 / 2)) * h29 + ((1 / 2)) * s0 + ((-1 / 2)) * s3 + ((-1 / 2)) * s11 + ((1 / 2)) * s12 + (-1) * hal
  have e27 : lg 2 (p 7) = ((0 : ℤ) : ℝ) * al + ((-1 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination ((1 / 2)) * h0 + ((-1 / 2)) * h3 + ((1 / 2)) * h4 + ((-1 / 2)) * h8 + ((-1 / 2)) * h9 + ((-1 / 2)) * h10 + ((1 / 2)) * h11 + ((-1 / 2)) * h13 + ((1 / 2)) * h14 + ((-1 / 2)) * h16 + (1) * h17 + ((1 / 2)) * h21 + ((-1 / 2)) * h26 + (1) * h27 + ((-1 / 2)) * h28 + ((-1 / 2)) * h29 + ((-1 / 2)) * s0 + (-1) * s1 + (-1) * s5 + ((1 / 2)) * s6 + ((1 / 2)) * s9 + ((1 / 2)) * s10 + ((1 / 2)) * s11 + ((1 / 2)) * s12 + (-1) * hga
  have e37 : lg 3 (p 7) = -(((0 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination ((-1 / 2)) * h0 + ((1 / 2)) * h3 + ((-1 / 2)) * h4 + (-1) * h7 + ((1 / 2)) * h8 + ((1 / 2)) * h9 + ((1 / 2)) * h10 + ((-1 / 2)) * h11 + ((1 / 2)) * h13 + ((-1 / 2)) * h14 + ((1 / 2)) * h16 + (-1) * h17 + ((-1 / 2)) * h21 + ((1 / 2)) * h26 + (-1) * h27 + ((1 / 2)) * h28 + ((1 / 2)) * h29 + ((1 / 2)) * s0 + (1) * s1 + (1) * s5 + ((-1 / 2)) * s6 + (1) * s7 + ((-1 / 2)) * s9 + ((-1 / 2)) * s10 + ((-1 / 2)) * s11 + ((-1 / 2)) * s12
  have e28 : lg 2 (p 8) = ((1 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination ((1 / 2)) * h0 + ((1 / 2)) * h3 + ((1 / 2)) * h4 + ((1 / 2)) * h8 + ((-1 / 2)) * h9 + ((-1 / 2)) * h10 + ((-1 / 2)) * h11 + ((1 / 2)) * h13 + ((1 / 2)) * h14 + ((-1 / 2)) * h16 + ((-1 / 2)) * h21 + (1) * h22 + ((-1 / 2)) * h26 + ((1 / 2)) * h28 + ((-1 / 2)) * h29 + ((-1 / 2)) * s0 + ((1 / 2)) * s6 + ((-1 / 2)) * s9 + ((1 / 2)) * s10 + ((1 / 2)) * s11 + ((-1 / 2)) * s12 + (1) * hal
  have e38 : lg 3 (p 8) = -(((-1 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination ((1 / 2)) * h3 + ((1 / 2)) * h4 + (-1) * h5 + ((1 / 2)) * h10 + ((-1 / 2)) * h11 + ((-1 / 2)) * h16 + ((1 / 2)) * h20 + (-1) * h22 + ((1 / 2)) * h28 + ((-1 / 2)) * h29 + ((1 / 2)) * s0 + ((1 / 2)) * s3 + (1) * s8 + ((1 / 2)) * s11 + ((-1 / 2)) * s12 + (1) * hal
  have e29 : lg 2 (p 9) = ((-1 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination ((-1 / 2)) * h0 + ((-1 / 2)) * h3 + ((-1 / 2)) * h4 + ((-1 / 2)) * h8 + ((1 / 2)) * h9 + ((1 / 2)) * h10 + ((1 / 2)) * h11 + ((-1 / 2)) * h13 + ((-1 / 2)) * h14 + ((1 / 2)) * h16 + ((-1 / 2)) * h21 + ((1 / 2)) * h26 + ((-1 / 2)) * h28 + ((1 / 2)) * h29 + ((1 / 2)) * s0 + ((-1 / 2)) * s6 + ((1 / 2)) * s9 + ((-1 / 2)) * s10 + ((-1 / 2)) * s11 + ((1 / 2)) * s12 + (-1) * hal
  have e39 : lg 3 (p 9) = -(((-1 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination ((1 / 2)) * h3 + ((1 / 2)) * h4 + ((-1 / 2)) * h10 + ((-1 / 2)) * h11 + (1) * h13 + ((-1 / 2)) * h16 + ((1 / 2)) * h20 + ((1 / 2)) * h28 + ((-1 / 2)) * h29 + ((-1 / 2)) * s0 + ((1 / 2)) * s3 + ((1 / 2)) * s11 + ((-1 / 2)) * s12 + (1) * hal
  have e210 : lg 2 (p 10) = ((-2 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination (-1) * h0 + ((-1 / 2)) * h3 + ((-1 / 2)) * h4 + ((1 / 2)) * h10 + ((1 / 2)) * h11 + ((1 / 2)) * h16 + ((-1 / 2)) * h20 + (1) * h26 + ((-1 / 2)) * h28 + ((1 / 2)) * h29 + ((1 / 2)) * s0 + ((-1 / 2)) * s3 + (-1) * s6 + ((-1 / 2)) * s11 + ((1 / 2)) * s12 + (-2) * hal
  have e310 : lg 3 (p 10) = -(((-2 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination ((1 / 2)) * h0 + ((1 / 2)) * h3 + ((1 / 2)) * h4 + ((1 / 2)) * h8 + ((-1 / 2)) * h9 + ((-1 / 2)) * h10 + ((-1 / 2)) * h11 + ((1 / 2)) * h13 + ((-1 / 2)) * h14 + ((-1 / 2)) * h16 + (1) * h20 + ((-1 / 2)) * h21 + ((-1 / 2)) * h26 + ((1 / 2)) * h28 + ((-1 / 2)) * h29 + ((-1 / 2)) * s0 + (1) * s3 + ((1 / 2)) * s6 + ((-1 / 2)) * s9 + ((1 / 2)) * s10 + ((1 / 2)) * s11 + ((-1 / 2)) * s12 + (2) * hal
  have e211 : lg 2 (p 11) = ((0 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination ((-1 / 2)) * h3 + ((1 / 2)) * h4 + ((-1 / 2)) * h10 + ((1 / 2)) * h11 + ((-1 / 2)) * h16 + ((1 / 2)) * h20 + ((-1 / 2)) * h28 + ((1 / 2)) * h29 + ((-1 / 2)) * s0 + ((1 / 2)) * s3 + ((1 / 2)) * s11 + ((1 / 2)) * s12
  have e311 : lg 3 (p 11) = -(((2 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination ((-1 / 2)) * h0 + ((-1 / 2)) * h3 + ((-1 / 2)) * h4 + ((-1 / 2)) * h8 + ((1 / 2)) * h9 + ((1 / 2)) * h10 + ((1 / 2)) * h11 + ((-1 / 2)) * h13 + ((-1 / 2)) * h14 + ((3 / 2)) * h16 + (-1) * h20 + ((1 / 2)) * h21 + ((1 / 2)) * h26 + ((-1 / 2)) * h28 + ((1 / 2)) * h29 + ((1 / 2)) * s0 + (-1) * s3 + ((-1 / 2)) * s6 + ((1 / 2)) * s9 + ((-1 / 2)) * s10 + ((-1 / 2)) * s11 + ((1 / 2)) * s12 + (-2) * hal
  have e212 : lg 2 (p 12) = ((0 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination ((-1 / 2)) * h3 + ((1 / 2)) * h4 + ((-1 / 2)) * h10 + ((1 / 2)) * h11 + ((-1 / 2)) * h16 + ((1 / 2)) * h20 + ((1 / 2)) * h28 + ((-1 / 2)) * h29 + ((-1 / 2)) * s0 + ((1 / 2)) * s3 + ((1 / 2)) * s11 + ((1 / 2)) * s12
  have e312 : lg 3 (p 12) = -(((1 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination ((-1 / 2)) * h3 + ((-1 / 2)) * h4 + ((1 / 2)) * h10 + ((-1 / 2)) * h11 + ((1 / 2)) * h16 + ((-1 / 2)) * h20 + ((-1 / 2)) * h28 + ((1 / 2)) * h29 + ((1 / 2)) * s0 + ((-1 / 2)) * s3 + ((-1 / 2)) * s11 + ((1 / 2)) * s12 + (-1) * hal
  have e213 : lg 2 (p 13) = ((1 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination ((1 / 2)) * h0 + ((1 / 2)) * h3 + ((1 / 2)) * h4 + ((1 / 2)) * h8 + ((-1 / 2)) * h9 + ((-1 / 2)) * h10 + ((-1 / 2)) * h11 + ((1 / 2)) * h13 + ((1 / 2)) * h14 + ((-1 / 2)) * h16 + ((-1 / 2)) * h21 + (1) * h23 + ((-1 / 2)) * h26 + ((1 / 2)) * h28 + ((-1 / 2)) * h29 + ((-1 / 2)) * s0 + ((1 / 2)) * s6 + ((-1 / 2)) * s9 + ((1 / 2)) * s10 + ((1 / 2)) * s11 + ((-1 / 2)) * s12 + (1) * hal
  have e313 : lg 3 (p 13) = -(((0 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination ((-1 / 2)) * h0 + ((1 / 2)) * h3 + ((-1 / 2)) * h4 + (-1) * h7 + ((1 / 2)) * h8 + ((1 / 2)) * h9 + ((1 / 2)) * h10 + ((-1 / 2)) * h11 + ((1 / 2)) * h13 + ((-1 / 2)) * h14 + ((1 / 2)) * h16 + (-1) * h17 + (1) * h18 + ((-1 / 2)) * h21 + ((1 / 2)) * h26 + (-1) * h27 + ((1 / 2)) * h28 + ((1 / 2)) * h29 + ((1 / 2)) * s0 + (1) * s1 + (1) * s5 + ((-1 / 2)) * s6 + (1) * s7 + ((-1 / 2)) * s9 + ((-1 / 2)) * s10 + ((-1 / 2)) * s11 + ((-1 / 2)) * s12
  have e214 : lg 2 (p 14) = ((2 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga := by
    push_cast; linear_combination (1) * h0 + ((1 / 2)) * h3 + ((1 / 2)) * h4 + ((-1 / 2)) * h10 + ((-1 / 2)) * h11 + ((-1 / 2)) * h16 + ((1 / 2)) * h20 + (-1) * h24 + ((1 / 2)) * h28 + ((-1 / 2)) * h29 + ((-1 / 2)) * s0 + ((1 / 2)) * s3 + (1) * s6 + ((1 / 2)) * s11 + ((-1 / 2)) * s12 + (2) * hal
  have e314 : lg 3 (p 14) = -(((0 : ℤ) : ℝ) * al + ((0 : ℤ) : ℝ) * ga) := by
    push_cast; linear_combination ((-1 / 2)) * h0 + ((1 / 2)) * h3 + ((-1 / 2)) * h4 + (-1) * h7 + ((1 / 2)) * h8 + ((1 / 2)) * h9 + ((1 / 2)) * h10 + ((-1 / 2)) * h11 + ((1 / 2)) * h13 + ((-1 / 2)) * h14 + ((1 / 2)) * h16 + (-1) * h17 + (1) * h19 + ((-1 / 2)) * h21 + ((1 / 2)) * h26 + (-1) * h27 + ((1 / 2)) * h28 + ((1 / 2)) * h29 + ((1 / 2)) * s0 + (1) * s1 + (1) * s5 + ((-1 / 2)) * s6 + (1) * s7 + ((-1 / 2)) * s9 + ((-1 / 2)) * s10 + ((-1 / 2)) * s11 + ((-1 / 2)) * s12
  have q0 := (pt_eq (hn 0) e20 e30).1 (ho 0)
  have q1 := (pt_eq (hn 1) e21 e31).2.1 (ho 1)
  have q2 := (pt_eq (hn 2) e22 e32).2.2.1 (ho 2)
  have q3 := (pt_eq (hn 3) e23 e33).1 (ho 3)
  have q4 := (pt_eq (hn 4) e24 e34).2.1 (ho 4)
  have q5 := (pt_eq (hn 5) e25 e35).2.2.2 (ho 5)
  have q6 := (pt_eq (hn 6) e26 e36).1 (ho 6)
  have q7 := (pt_eq (hn 7) e27 e37).2.2.1 (ho 7)
  have q8 := (pt_eq (hn 8) e28 e38).2.2.2 (ho 8)
  have q9 := (pt_eq (hn 9) e29 e39).2.2.1 (ho 9)
  have q10 := (pt_eq (hn 10) e210 e310).2.2.2 (ho 10)
  have q11 := (pt_eq (hn 11) e211 e311).2.1 (ho 11)
  have q12 := (pt_eq (hn 12) e212 e312).2.2.2 (ho 12)
  have q13 := (pt_eq (hn 13) e213 e313).2.1 (ho 13)
  have q14 := (pt_eq (hn 14) e214 e314).2.2.1 (ho 14)
  have a0 := Real.exp_pos al
  have g0 := Real.exp_pos ga
  simp only [ex2] at q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14
  generalize Real.exp al = a at *
  generalize Real.exp ga = g at *
  have c1 : a ^ 3 = 2 := by
    rw [Perp, dot_vec, q13, q14] at o1; simp only [zpow_neg, zpow_zero, zpow_one, zpow_ofNat, Int.reduceNeg] at o1; field_simp at o1; linarith
  have c2 : g * (a - 1) = a ^ 2 := by
    rw [Perp, dot_vec, q3, q5] at o2; simp only [zpow_neg, zpow_zero, zpow_one, zpow_ofNat, Int.reduceNeg] at o2; field_simp at o2
    first | linear_combination o2 | linear_combination -o2 | linear_combination g * o2 | linear_combination -g * o2 | (exfalso; clear * - o2; trace_state; done)
  have ea : a = CubicSystem.t := CubicSystem.eq_t c1
  have a1 : a - 1 ≠ 0 := by intro h; rw [h, mul_zero] at c2; exact (pow_pos a0 2).ne c2
  have eg : g = a ^ 2 / (a - 1) := by rw [eq_div_iff a1, c2]
  rw [← ea]
  subst eg
  clear H
  intro x hx
  interval_cases x
  · exact q0.trans (cf1_0 a0.ne' a1)
  · exact q1.trans (cf1_1 a0.ne' a1)
  · exact q2.trans (cf1_2 a0.ne' a1)
  · exact q3.trans (cf1_3 a0.ne' a1)
  · exact q4.trans (cf1_4 a0.ne' a1)
  · exact q5.trans (cf1_5 a0.ne' a1)
  · exact q6.trans (cf1_6 a0.ne' a1)
  · exact q7.trans (cf1_7 a0.ne' a1)
  · exact q8.trans (cf1_8 a0.ne' a1)
  · exact q9.trans (cf1_9 a0.ne' a1)
  · exact q10.trans (cf1_10 a0.ne' a1)
  · exact q11.trans (cf1_11 a0.ne' a1)
  · exact q12.trans (cf1_12 a0.ne' a1)
  · exact q13.trans (cf1_13 a0.ne' a1)
  · exact q14.trans (cf1_14 a0.ne' a1)

/-- The ray of Peres of ray number `x`. -/
def pname : ℕ → Fin 33
  | 0 => 15
  | 1 => 8
  | 2 => 10
  | 3 => 13
  | 4 => 29
  | 5 => 21
  | 6 => 19
  | 7 => 27
  | 8 => 32
  | 9 => 30
  | 10 => 16
  | 11 => 18
  | _ => 0

lemma pf_0 {a : ℝ} (a0 : a ≠ 0) (c1 : a ^ 2 = 2) (ea : √2 = a) : ((a ^ (-1 : ℤ), a ^ (-1 : ℤ)) : ℝ × ℝ) =
    (peresVec 15 1 / peresVec 15 0, peresVec 15 2 / peresVec 15 0) := by pm
lemma pf_1 {a : ℝ} (a0 : a ≠ 0) (c1 : a ^ 2 = 2) (ea : √2 = a) : ((-(a ^ (-1 : ℤ)), -(a ^ (-1 : ℤ))) : ℝ × ℝ) =
    (peresVec 8 1 / peresVec 8 0, peresVec 8 2 / peresVec 8 0) := by pm
lemma pf_2 {a : ℝ} (a0 : a ≠ 0) (c1 : a ^ 2 = 2) (ea : √2 = a) : ((-(a ^ (-1 : ℤ)), a ^ (-1 : ℤ)) : ℝ × ℝ) =
    (peresVec 10 1 / peresVec 10 0, peresVec 10 2 / peresVec 10 0) := by pm
lemma pf_3 {a : ℝ} (a0 : a ≠ 0) (c1 : a ^ 2 = 2) (ea : √2 = a) : ((a ^ (-1 : ℤ), -(a ^ (-1 : ℤ))) : ℝ × ℝ) =
    (peresVec 13 1 / peresVec 13 0, peresVec 13 2 / peresVec 13 0) := by pm
lemma pf_4 {a : ℝ} (a0 : a ≠ 0) (c1 : a ^ 2 = 2) (ea : √2 = a) : ((a ^ (1 : ℤ), a ^ (0 : ℤ)) : ℝ × ℝ) =
    (peresVec 29 1 / peresVec 29 0, peresVec 29 2 / peresVec 29 0) := by pm
lemma pf_5 {a : ℝ} (a0 : a ≠ 0) (c1 : a ^ 2 = 2) (ea : √2 = a) : ((-(a ^ (1 : ℤ)), a ^ (0 : ℤ)) : ℝ × ℝ) =
    (peresVec 21 1 / peresVec 21 0, peresVec 21 2 / peresVec 21 0) := by pm
lemma pf_6 {a : ℝ} (a0 : a ≠ 0) (c1 : a ^ 2 = 2) (ea : √2 = a) : ((-(a ^ (1 : ℤ)), -(a ^ (0 : ℤ))) : ℝ × ℝ) =
    (peresVec 19 1 / peresVec 19 0, peresVec 19 2 / peresVec 19 0) := by pm
lemma pf_7 {a : ℝ} (a0 : a ≠ 0) (c1 : a ^ 2 = 2) (ea : √2 = a) : ((a ^ (1 : ℤ), -(a ^ (0 : ℤ))) : ℝ × ℝ) =
    (peresVec 27 1 / peresVec 27 0, peresVec 27 2 / peresVec 27 0) := by pm
lemma pf_8 {a : ℝ} (a0 : a ≠ 0) (c1 : a ^ 2 = 2) (ea : √2 = a) : ((a ^ (0 : ℤ), a ^ (1 : ℤ)) : ℝ × ℝ) =
    (peresVec 32 1 / peresVec 32 0, peresVec 32 2 / peresVec 32 0) := by pm
lemma pf_9 {a : ℝ} (a0 : a ≠ 0) (c1 : a ^ 2 = 2) (ea : √2 = a) : ((a ^ (0 : ℤ), -(a ^ (1 : ℤ))) : ℝ × ℝ) =
    (peresVec 30 1 / peresVec 30 0, peresVec 30 2 / peresVec 30 0) := by pm
lemma pf_10 {a : ℝ} (a0 : a ≠ 0) (c1 : a ^ 2 = 2) (ea : √2 = a) : ((-(a ^ (0 : ℤ)), -(a ^ (1 : ℤ))) : ℝ × ℝ) =
    (peresVec 16 1 / peresVec 16 0, peresVec 16 2 / peresVec 16 0) := by pm
lemma pf_11 {a : ℝ} (a0 : a ≠ 0) (c1 : a ^ 2 = 2) (ea : √2 = a) : ((-(a ^ (0 : ℤ)), a ^ (1 : ℤ)) : ℝ × ℝ) =
    (peresVec 18 1 / peresVec 18 0, peresVec 18 2 / peresVec 18 0) := by pm

set_option maxHeartbeats 1000000 in
/-- **The list of equalities for six side bases gives the coordinates of Peres.** -/
theorem peres_coords (hn : ∀ k, Nz (p k)) (ho : ∀ k, oct (p k) = oc peresP.C k)
    (H : ∀ t ∈ peresP.G.getD 0 [], Eqv p t.1 t.2.1 t.2.2) (o1 : Perp p 0 1) :
    ∀ x < 12, p x = (peresVec (pname x) 1 / peresVec (pname x) 0, peresVec (pname x) 2 / peresVec (pname x) 0) := by
  have h0 : lg 1 (p 0) = lg 1 (p 1) := by
    have := H (1, 0, 1) (by decide); rwa [Eqv, vp ho (by decide), vp ho (by decide)] at this
  have h1 : lg 1 (p 0) = -lg 1 (p 2) := by
    have := H (1, 0, 2) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h2 : lg 1 (p 0) = -lg 1 (p 3) := by
    have := H (1, 0, 3) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h3 : lg 1 (p 8) = lg 1 (p 10) := by
    have := H (1, 8, 10) (by decide); rwa [Eqv, vp ho (by decide), vp ho (by decide)] at this
  have h4 : lg 1 (p 8) = -lg 1 (p 5) := by
    have := H (1, 8, 5) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h5 : lg 1 (p 8) = -lg 1 (p 7) := by
    have := H (1, 8, 7) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h6 : lg 1 (p 4) = lg 1 (p 6) := by
    have := H (1, 4, 6) (by decide); rwa [Eqv, vp ho (by decide), vp ho (by decide)] at this
  have h7 : lg 1 (p 4) = -lg 1 (p 11) := by
    have := H (1, 4, 11) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h8 : lg 1 (p 4) = -lg 1 (p 9) := by
    have := H (1, 4, 9) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h9 : lg 2 (p 4) = -lg 2 (p 6) := by
    have := H (2, 4, 6) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h10 : lg 2 (p 4) = lg 2 (p 5) := by
    have := H (2, 4, 5) (by decide); rwa [Eqv, vp ho (by decide), vp ho (by decide)] at this
  have h11 : lg 2 (p 4) = -lg 2 (p 7) := by
    have := H (2, 4, 7) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h12 : lg 2 (p 0) = -lg 2 (p 10) := by
    have := H (2, 0, 10) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h13 : lg 2 (p 0) = lg 2 (p 2) := by
    have := H (2, 0, 2) (by decide); rwa [Eqv, vp ho (by decide), vp ho (by decide)] at this
  have h14 : lg 2 (p 0) = -lg 2 (p 9) := by
    have := H (2, 0, 9) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h15 : lg 2 (p 8) = -lg 2 (p 1) := by
    have := H (2, 8, 1) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h16 : lg 2 (p 8) = lg 2 (p 11) := by
    have := H (2, 8, 11) (by decide); rwa [Eqv, vp ho (by decide), vp ho (by decide)] at this
  have h17 : lg 2 (p 8) = -lg 2 (p 3) := by
    have := H (2, 8, 3) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h18 : lg 3 (p 8) = -lg 3 (p 10) := by
    have := H (3, 8, 10) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h19 : lg 3 (p 8) = -lg 3 (p 11) := by
    have := H (3, 8, 11) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h20 : lg 3 (p 8) = lg 3 (p 9) := by
    have := H (3, 8, 9) (by decide); rwa [Eqv, vp ho (by decide), vp ho (by decide)] at this
  have h21 : lg 3 (p 4) = -lg 3 (p 1) := by
    have := H (3, 4, 1) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h22 : lg 3 (p 4) = -lg 3 (p 2) := by
    have := H (3, 4, 2) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h23 : lg 3 (p 4) = lg 3 (p 7) := by
    have := H (3, 4, 7) (by decide); rwa [Eqv, vp ho (by decide), vp ho (by decide)] at this
  have h24 : lg 3 (p 0) = -lg 3 (p 6) := by
    have := H (3, 0, 6) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h25 : lg 3 (p 0) = -lg 3 (p 5) := by
    have := H (3, 0, 5) (by decide); rwa [Eqv, vp ho (by decide), vn ho (by decide)] at this
  have h26 : lg 3 (p 0) = lg 3 (p 3) := by
    have := H (3, 0, 3) (by decide); rwa [Eqv, vp ho (by decide), vp ho (by decide)] at this
  have s0 := lg_sum (p 0)
  have s1 := lg_sum (p 1)
  have s2 := lg_sum (p 2)
  have s3 := lg_sum (p 3)
  have s4 := lg_sum (p 4)
  have s5 := lg_sum (p 5)
  have s6 := lg_sum (p 6)
  have s7 := lg_sum (p 7)
  have s8 := lg_sum (p 8)
  have s9 := lg_sum (p 9)
  have s10 := lg_sum (p 10)
  have s11 := lg_sum (p 11)
  obtain ⟨al, hal⟩ : ∃ al, -al = lg 1 (p 8) := ⟨-lg 1 (p 8), neg_neg _⟩
  have e20 : lg 2 (p 0) = ((-1 : ℤ) : ℝ) * al := by
    push_cast; linear_combination ((-1 / 2)) * h0 + ((-1 / 2)) * h2 + (-1) * h4 + ((1 / 2)) * h6 + ((-1 / 2)) * h9 + (1) * h10 + ((1 / 2)) * h15 + ((-1 / 2)) * h17 + ((1 / 2)) * h21 + ((-1 / 2)) * h24 + (-1) * h25 + ((1 / 2)) * h26 + (1) * s0 + ((-1 / 2)) * s1 + ((1 / 2)) * s3 + ((-1 / 2)) * s4 + (1) * s5 + ((1 / 2)) * s6 + (-1) * hal
  have e30 : lg 3 (p 0) = -(((-1 : ℤ) : ℝ) * al) := by
    push_cast; linear_combination ((1 / 4)) * h0 + ((-1 / 4)) * h1 + ((1 / 4)) * h2 + (1) * h4 + ((-1 / 2)) * h6 + ((1 / 2)) * h9 + (-1) * h10 + ((1 / 4)) * h13 + ((-1 / 4)) * h15 + ((1 / 4)) * h17 + ((-1 / 4)) * h21 + ((-1 / 4)) * h22 + ((1 / 2)) * h24 + (1) * h25 + ((-1 / 4)) * h26 + ((-1 / 4)) * s0 + ((1 / 4)) * s1 + ((1 / 4)) * s2 + ((-1 / 4)) * s3 + ((1 / 2)) * s4 + (-1) * s5 + ((-1 / 2)) * s6 + (1) * hal
  have e21 : lg 2 (p 1) = ((-1 : ℤ) : ℝ) * al := by
    push_cast; linear_combination ((1 / 2)) * h1 + (-1) * h2 + (-1) * h4 + ((1 / 2)) * h6 + ((-1 / 2)) * h9 + (1) * h10 + ((-1 / 2)) * h13 + (1) * h15 + (-1) * h17 + ((1 / 2)) * h22 + ((-1 / 2)) * h24 + (-1) * h25 + (1) * h26 + ((1 / 2)) * s0 + ((-1 / 2)) * s2 + (1) * s3 + ((-1 / 2)) * s4 + (1) * s5 + ((1 / 2)) * s6 + (-1) * hal
  have e31 : lg 3 (p 1) = -(((-1 : ℤ) : ℝ) * al) := by
    push_cast; linear_combination ((3 / 4)) * h0 + ((-3 / 4)) * h1 + ((3 / 4)) * h2 + (1) * h4 + ((-1 / 2)) * h6 + ((1 / 2)) * h9 + (-1) * h10 + ((3 / 4)) * h13 + ((-3 / 4)) * h15 + ((3 / 4)) * h17 + ((1 / 4)) * h21 + ((-3 / 4)) * h22 + ((1 / 2)) * h24 + (1) * h25 + ((-3 / 4)) * h26 + ((-3 / 4)) * s0 + ((3 / 4)) * s1 + ((3 / 4)) * s2 + ((-3 / 4)) * s3 + ((1 / 2)) * s4 + (-1) * s5 + ((-1 / 2)) * s6 + (1) * hal
  have e22 : lg 2 (p 2) = ((-1 : ℤ) : ℝ) * al := by
    push_cast; linear_combination ((-1 / 2)) * h0 + ((-1 / 2)) * h2 + (-1) * h4 + ((1 / 2)) * h6 + ((-1 / 2)) * h9 + (1) * h10 + (-1) * h13 + ((1 / 2)) * h15 + ((-1 / 2)) * h17 + ((1 / 2)) * h21 + ((-1 / 2)) * h24 + (-1) * h25 + ((1 / 2)) * h26 + (1) * s0 + ((-1 / 2)) * s1 + ((1 / 2)) * s3 + ((-1 / 2)) * s4 + (1) * s5 + ((1 / 2)) * s6 + (-1) * hal
  have e32 : lg 3 (p 2) = -(((-1 : ℤ) : ℝ) * al) := by
    push_cast; linear_combination ((3 / 4)) * h0 + ((-3 / 4)) * h1 + ((3 / 4)) * h2 + (1) * h4 + ((-1 / 2)) * h6 + ((1 / 2)) * h9 + (-1) * h10 + ((3 / 4)) * h13 + ((-3 / 4)) * h15 + ((3 / 4)) * h17 + ((-3 / 4)) * h21 + ((1 / 4)) * h22 + ((1 / 2)) * h24 + (1) * h25 + ((-3 / 4)) * h26 + ((-3 / 4)) * s0 + ((3 / 4)) * s1 + ((3 / 4)) * s2 + ((-3 / 4)) * s3 + ((1 / 2)) * s4 + (-1) * s5 + ((-1 / 2)) * s6 + (1) * hal
  have e23 : lg 2 (p 3) = ((-1 : ℤ) : ℝ) * al := by
    push_cast; linear_combination ((1 / 2)) * h1 + (-1) * h2 + (-1) * h4 + ((1 / 2)) * h6 + ((-1 / 2)) * h9 + (1) * h10 + ((-1 / 2)) * h13 + ((1 / 2)) * h22 + ((-1 / 2)) * h24 + (-1) * h25 + (1) * h26 + ((1 / 2)) * s0 + ((-1 / 2)) * s2 + (1) * s3 + ((-1 / 2)) * s4 + (1) * s5 + ((1 / 2)) * s6 + (-1) * hal
  have e33 : lg 3 (p 3) = -(((-1 : ℤ) : ℝ) * al) := by
    push_cast; linear_combination ((1 / 4)) * h0 + ((-1 / 4)) * h1 + ((1 / 4)) * h2 + (1) * h4 + ((-1 / 2)) * h6 + ((1 / 2)) * h9 + (-1) * h10 + ((1 / 4)) * h13 + ((-1 / 4)) * h15 + ((1 / 4)) * h17 + ((-1 / 4)) * h21 + ((-1 / 4)) * h22 + ((1 / 2)) * h24 + (1) * h25 + ((-5 / 4)) * h26 + ((-1 / 4)) * s0 + ((1 / 4)) * s1 + ((1 / 4)) * s2 + ((-1 / 4)) * s3 + ((1 / 2)) * s4 + (-1) * s5 + ((-1 / 2)) * s6 + (1) * hal
  have e24 : lg 2 (p 4) = ((0 : ℤ) : ℝ) * al := by
    push_cast; linear_combination ((1 / 4)) * h0 + ((-1 / 4)) * h1 + ((1 / 4)) * h2 + ((-1 / 2)) * h6 + ((1 / 2)) * h9 + ((1 / 4)) * h13 + ((-1 / 4)) * h15 + ((1 / 4)) * h17 + ((-1 / 4)) * h21 + ((-1 / 4)) * h22 + ((1 / 2)) * h24 + ((-1 / 4)) * h26 + ((-1 / 4)) * s0 + ((1 / 4)) * s1 + ((1 / 4)) * s2 + ((-1 / 4)) * s3 + ((1 / 2)) * s4 + ((-1 / 2)) * s6
  have e34 : lg 3 (p 4) = -(((1 : ℤ) : ℝ) * al) := by
    push_cast; linear_combination ((-3 / 4)) * h0 + ((3 / 4)) * h1 + ((-3 / 4)) * h2 + (-1) * h4 + ((1 / 2)) * h6 + ((-1 / 2)) * h9 + (1) * h10 + ((-3 / 4)) * h13 + ((3 / 4)) * h15 + ((-3 / 4)) * h17 + ((3 / 4)) * h21 + ((3 / 4)) * h22 + ((-1 / 2)) * h24 + (-1) * h25 + ((3 / 4)) * h26 + ((3 / 4)) * s0 + ((-3 / 4)) * s1 + ((-3 / 4)) * s2 + ((3 / 4)) * s3 + ((-1 / 2)) * s4 + (1) * s5 + ((1 / 2)) * s6 + (-1) * hal
  have e25 : lg 2 (p 5) = ((0 : ℤ) : ℝ) * al := by
    push_cast; linear_combination ((1 / 4)) * h0 + ((-1 / 4)) * h1 + ((1 / 4)) * h2 + ((-1 / 2)) * h6 + ((1 / 2)) * h9 + (-1) * h10 + ((1 / 4)) * h13 + ((-1 / 4)) * h15 + ((1 / 4)) * h17 + ((-1 / 4)) * h21 + ((-1 / 4)) * h22 + ((1 / 2)) * h24 + ((-1 / 4)) * h26 + ((-1 / 4)) * s0 + ((1 / 4)) * s1 + ((1 / 4)) * s2 + ((-1 / 4)) * s3 + ((1 / 2)) * s4 + ((-1 / 2)) * s6
  have e35 : lg 3 (p 5) = -(((1 : ℤ) : ℝ) * al) := by
    push_cast; linear_combination ((-1 / 4)) * h0 + ((1 / 4)) * h1 + ((-1 / 4)) * h2 + (-1) * h4 + ((1 / 2)) * h6 + ((-1 / 2)) * h9 + (1) * h10 + ((-1 / 4)) * h13 + ((1 / 4)) * h15 + ((-1 / 4)) * h17 + ((1 / 4)) * h21 + ((1 / 4)) * h22 + ((-1 / 2)) * h24 + ((1 / 4)) * h26 + ((1 / 4)) * s0 + ((-1 / 4)) * s1 + ((-1 / 4)) * s2 + ((1 / 4)) * s3 + ((-1 / 2)) * s4 + (1) * s5 + ((1 / 2)) * s6 + (-1) * hal
  have e26 : lg 2 (p 6) = ((0 : ℤ) : ℝ) * al := by
    push_cast; linear_combination ((-1 / 4)) * h0 + ((1 / 4)) * h1 + ((-1 / 4)) * h2 + ((1 / 2)) * h6 + ((1 / 2)) * h9 + ((-1 / 4)) * h13 + ((1 / 4)) * h15 + ((-1 / 4)) * h17 + ((1 / 4)) * h21 + ((1 / 4)) * h22 + ((-1 / 2)) * h24 + ((1 / 4)) * h26 + ((1 / 4)) * s0 + ((-1 / 4)) * s1 + ((-1 / 4)) * s2 + ((1 / 4)) * s3 + ((-1 / 2)) * s4 + ((1 / 2)) * s6
  have e36 : lg 3 (p 6) = -(((1 : ℤ) : ℝ) * al) := by
    push_cast; linear_combination ((-1 / 4)) * h0 + ((1 / 4)) * h1 + ((-1 / 4)) * h2 + (-1) * h4 + ((1 / 2)) * h6 + ((-1 / 2)) * h9 + (1) * h10 + ((-1 / 4)) * h13 + ((1 / 4)) * h15 + ((-1 / 4)) * h17 + ((1 / 4)) * h21 + ((1 / 4)) * h22 + ((1 / 2)) * h24 + (-1) * h25 + ((1 / 4)) * h26 + ((1 / 4)) * s0 + ((-1 / 4)) * s1 + ((-1 / 4)) * s2 + ((1 / 4)) * s3 + ((-1 / 2)) * s4 + (1) * s5 + ((1 / 2)) * s6 + (-1) * hal
  have e27 : lg 2 (p 7) = ((0 : ℤ) : ℝ) * al := by
    push_cast; linear_combination ((-1 / 4)) * h0 + ((1 / 4)) * h1 + ((-1 / 4)) * h2 + ((1 / 2)) * h6 + ((-1 / 2)) * h9 + (1) * h11 + ((-1 / 4)) * h13 + ((1 / 4)) * h15 + ((-1 / 4)) * h17 + ((1 / 4)) * h21 + ((1 / 4)) * h22 + ((-1 / 2)) * h24 + ((1 / 4)) * h26 + ((1 / 4)) * s0 + ((-1 / 4)) * s1 + ((-1 / 4)) * s2 + ((1 / 4)) * s3 + ((-1 / 2)) * s4 + ((1 / 2)) * s6
  have e37 : lg 3 (p 7) = -(((1 : ℤ) : ℝ) * al) := by
    push_cast; linear_combination ((-3 / 4)) * h0 + ((3 / 4)) * h1 + ((-3 / 4)) * h2 + (-1) * h4 + ((1 / 2)) * h6 + ((-1 / 2)) * h9 + (1) * h10 + ((-3 / 4)) * h13 + ((3 / 4)) * h15 + ((-3 / 4)) * h17 + ((3 / 4)) * h21 + ((3 / 4)) * h22 + (-1) * h23 + ((-1 / 2)) * h24 + (-1) * h25 + ((3 / 4)) * h26 + ((3 / 4)) * s0 + ((-3 / 4)) * s1 + ((-3 / 4)) * s2 + ((3 / 4)) * s3 + ((-1 / 2)) * s4 + (1) * s5 + ((1 / 2)) * s6 + (-1) * hal
  have e28 : lg 2 (p 8) = ((1 : ℤ) : ℝ) * al := by
    push_cast; linear_combination ((-1 / 2)) * h1 + (1) * h2 + (1) * h4 + ((-1 / 2)) * h6 + ((1 / 2)) * h9 + (-1) * h10 + ((1 / 2)) * h13 + (1) * h17 + ((-1 / 2)) * h22 + ((1 / 2)) * h24 + (1) * h25 + (-1) * h26 + ((-1 / 2)) * s0 + ((1 / 2)) * s2 + (-1) * s3 + ((1 / 2)) * s4 + (-1) * s5 + ((-1 / 2)) * s6 + (1) * hal
  have e38 : lg 3 (p 8) = -(((0 : ℤ) : ℝ) * al) := by
    push_cast; linear_combination ((1 / 2)) * h1 + (-1) * h2 + (-1) * h4 + ((1 / 2)) * h6 + ((-1 / 2)) * h9 + (1) * h10 + ((-1 / 2)) * h13 + (-1) * h17 + ((1 / 2)) * h22 + ((-1 / 2)) * h24 + (-1) * h25 + (1) * h26 + ((1 / 2)) * s0 + ((-1 / 2)) * s2 + (1) * s3 + ((-1 / 2)) * s4 + (1) * s5 + ((1 / 2)) * s6 + (1) * s8
  have e29 : lg 2 (p 9) = ((1 : ℤ) : ℝ) * al := by
    push_cast; linear_combination ((1 / 2)) * h0 + ((1 / 2)) * h2 + (1) * h4 + ((-1 / 2)) * h6 + ((1 / 2)) * h9 + (-1) * h10 + (1) * h14 + ((-1 / 2)) * h15 + ((1 / 2)) * h17 + ((-1 / 2)) * h21 + ((1 / 2)) * h24 + (1) * h25 + ((-1 / 2)) * h26 + (-1) * s0 + ((1 / 2)) * s1 + ((-1 / 2)) * s3 + ((1 / 2)) * s4 + (-1) * s5 + ((-1 / 2)) * s6 + (1) * hal
  have e39 : lg 3 (p 9) = -(((0 : ℤ) : ℝ) * al) := by
    push_cast; linear_combination ((1 / 2)) * h1 + (-1) * h2 + (-1) * h4 + ((1 / 2)) * h6 + ((-1 / 2)) * h9 + (1) * h10 + ((-1 / 2)) * h13 + (-1) * h17 + (-1) * h20 + ((1 / 2)) * h22 + ((-1 / 2)) * h24 + (-1) * h25 + (1) * h26 + ((1 / 2)) * s0 + ((-1 / 2)) * s2 + (1) * s3 + ((-1 / 2)) * s4 + (1) * s5 + ((1 / 2)) * s6 + (1) * s8
  have e210 : lg 2 (p 10) = ((1 : ℤ) : ℝ) * al := by
    push_cast; linear_combination ((1 / 2)) * h0 + ((1 / 2)) * h2 + (1) * h4 + ((-1 / 2)) * h6 + ((1 / 2)) * h9 + (-1) * h10 + (1) * h12 + ((-1 / 2)) * h15 + ((1 / 2)) * h17 + ((-1 / 2)) * h21 + ((1 / 2)) * h24 + (1) * h25 + ((-1 / 2)) * h26 + (-1) * s0 + ((1 / 2)) * s1 + ((-1 / 2)) * s3 + ((1 / 2)) * s4 + (-1) * s5 + ((-1 / 2)) * s6 + (1) * hal
  have e310 : lg 3 (p 10) = -(((0 : ℤ) : ℝ) * al) := by
    push_cast; linear_combination ((-1 / 2)) * h1 + (1) * h2 + (1) * h4 + ((-1 / 2)) * h6 + ((1 / 2)) * h9 + (-1) * h10 + ((1 / 2)) * h13 + (1) * h17 + (1) * h18 + ((-1 / 2)) * h22 + ((1 / 2)) * h24 + (1) * h25 + (-1) * h26 + ((-1 / 2)) * s0 + ((1 / 2)) * s2 + (-1) * s3 + ((1 / 2)) * s4 + (-1) * s5 + ((-1 / 2)) * s6 + (-1) * s8
  have e211 : lg 2 (p 11) = ((1 : ℤ) : ℝ) * al := by
    push_cast; linear_combination ((-1 / 2)) * h1 + (1) * h2 + (1) * h4 + ((-1 / 2)) * h6 + ((1 / 2)) * h9 + (-1) * h10 + ((1 / 2)) * h13 + (-1) * h16 + (1) * h17 + ((-1 / 2)) * h22 + ((1 / 2)) * h24 + (1) * h25 + (-1) * h26 + ((-1 / 2)) * s0 + ((1 / 2)) * s2 + (-1) * s3 + ((1 / 2)) * s4 + (-1) * s5 + ((-1 / 2)) * s6 + (1) * hal
  have e311 : lg 3 (p 11) = -(((0 : ℤ) : ℝ) * al) := by
    push_cast; linear_combination ((-1 / 2)) * h1 + (1) * h2 + (1) * h4 + ((-1 / 2)) * h6 + ((1 / 2)) * h9 + (-1) * h10 + ((1 / 2)) * h13 + (1) * h17 + (1) * h19 + ((-1 / 2)) * h22 + ((1 / 2)) * h24 + (1) * h25 + (-1) * h26 + ((-1 / 2)) * s0 + ((1 / 2)) * s2 + (-1) * s3 + ((1 / 2)) * s4 + (-1) * s5 + ((-1 / 2)) * s6 + (-1) * s8
  have q0 := (pt_eq (hn 0) e20 e30).1 (ho 0)
  have q1 := (pt_eq (hn 1) e21 e31).2.1 (ho 1)
  have q2 := (pt_eq (hn 2) e22 e32).2.2.1 (ho 2)
  have q3 := (pt_eq (hn 3) e23 e33).2.2.2 (ho 3)
  have q4 := (pt_eq (hn 4) e24 e34).1 (ho 4)
  have q5 := (pt_eq (hn 5) e25 e35).2.2.1 (ho 5)
  have q6 := (pt_eq (hn 6) e26 e36).2.1 (ho 6)
  have q7 := (pt_eq (hn 7) e27 e37).2.2.2 (ho 7)
  have q8 := (pt_eq (hn 8) e28 e38).1 (ho 8)
  have q9 := (pt_eq (hn 9) e29 e39).2.2.2 (ho 9)
  have q10 := (pt_eq (hn 10) e210 e310).2.1 (ho 10)
  have q11 := (pt_eq (hn 11) e211 e311).2.2.1 (ho 11)
  have a0 := Real.exp_pos al
  simp only [ex1] at q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11
  generalize Real.exp al = a at *
  have c1 : a ^ 2 = 2 := by
    rw [Perp, dot_vec, q0, q1] at o1; simp only [zpow_neg, zpow_zero, zpow_one, zpow_ofNat, Int.reduceNeg] at o1; field_simp at o1; linarith
  have ea : √2 = a := by rw [← c1]; exact Real.sqrt_sq a0.le
  intro x hx
  interval_cases x
  · exact q0.trans (pf_0 a0.ne' c1 ea)
  · exact q1.trans (pf_1 a0.ne' c1 ea)
  · exact q2.trans (pf_2 a0.ne' c1 ea)
  · exact q3.trans (pf_3 a0.ne' c1 ea)
  · exact q4.trans (pf_4 a0.ne' c1 ea)
  · exact q5.trans (pf_5 a0.ne' c1 ea)
  · exact q6.trans (pf_6 a0.ne' c1 ea)
  · exact q7.trans (pf_7 a0.ne' c1 ea)
  · exact q8.trans (pf_8 a0.ne' c1 ea)
  · exact q9.trans (pf_9 a0.ne' c1 ea)
  · exact q10.trans (pf_10 a0.ne' c1 ea)
  · exact q11.trans (pf_11 a0.ne' c1 ea)

end EssentialBases.Srch
