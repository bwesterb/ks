import CubicSelections.Potential
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.Bounded

/-!
# A special ray exists (067g, section 1), and it has a special neighbour (section 3)

New proof, by a maximum instead of a winding number.  Over all orthonormal triples `(x, a, b)` take the
maximum of `C(a,a,a) - 3 C(a,b,b)`, the real part of `C(m,m,m)` for `m = a + i b`.  Small rotations in the
planes of `x, a` and of `x, b` show that `C(x,a,a) = C(x,b,b)` and `C(x,a,b) = 0`: `x` is special.
-/

open scoped InnerProductSpace
open TriangleRules (E)
open FrameCubics Real

namespace CubicSelections

variable {C : E → E → E → ℝ}

theorem cubic_continuous (hC : IsCubic C) : Continuous fun q : E × E × E => C q.1 q.2.1 q.2.2 := by
  set u : OrthonormalBasis (Fin 3) ℝ E := EuclideanSpace.basisFun (Fin 3) ℝ
  have : (fun q : E × E × E => C q.1 q.2.1 q.2.2) = fun q => ∑ i, ∑ j, ∑ k,
      ⟪u i, q.1⟫_ℝ * ⟪u j, q.2.1⟫_ℝ * ⟪u k, q.2.2⟫_ℝ * C (u i) (u j) (u k) := by
    funext q
    conv_lhs => rw [exp3 u q.1, exp3 u q.2.1, exp3 u q.2.2]
    simp only [hC.add, hC.add2, hC.add3, hC.smul, hC.smul2, hC.smul3, Fin.sum_univ_three]
    ring
  rw [this]
  fun_prop

/-- Orthonormal triples. -/
def triples : Set (E × E × E) :=
  {q | ⟪q.1, q.1⟫_ℝ = 1 ∧ ⟪q.2.1, q.2.1⟫_ℝ = 1 ∧ ⟪q.2.2, q.2.2⟫_ℝ = 1 ∧ ⟪q.1, q.2.1⟫_ℝ = 0 ∧ ⟪q.1, q.2.2⟫_ℝ = 0 ∧ ⟪q.2.1, q.2.2⟫_ℝ = 0}

theorem triples_compact : IsCompact triples := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have : triples = {q : E × E × E | ⟪q.1, q.1⟫_ℝ = 1} ∩ ({q | ⟪q.2.1, q.2.1⟫_ℝ = 1} ∩ ({q | ⟪q.2.2, q.2.2⟫_ℝ = 1} ∩
        ({q | ⟪q.1, q.2.1⟫_ℝ = 0} ∩ ({q | ⟪q.1, q.2.2⟫_ℝ = 0} ∩ {q | ⟪q.2.1, q.2.2⟫_ℝ = 0})))) := rfl
    rw [this]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))) <;>
      exact isClosed_eq (by fun_prop) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : E × E × E)) (r := 1)).subset fun q hq => ?_
    have n : ∀ x : E, ⟪x, x⟫_ℝ = 1 → ‖x‖ ≤ 1 := fun x hx => by
      rw [real_inner_self_eq_norm_sq] at hx
      nlinarith [norm_nonneg x]
    rw [mem_closedBall_zero_iff]
    exact max_le (n _ hq.1) (max_le (n _ hq.2.1) (n _ hq.2.2.1))

/-- An orthonormal triple as a basis. -/
theorem triples_onb {x a b : E} (h : (x, a, b) ∈ triples) : ∃ u : OrthonormalBasis (Fin 3) ℝ E, u 0 = x ∧ u 1 = a ∧ u 2 = b := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only at h1 h2 h3 h4 h5 h6
  have ne : ∀ y : E, ⟪y, y⟫_ℝ = 1 → y ≠ 0 := fun y hy e => by rw [e, inner_zero_left] at hy; exact zero_ne_one hy
  have no : ∀ y : E, ⟪y, y⟫_ℝ = 1 → ‖y‖ = 1 := fun y hy => by
    rw [real_inner_self_eq_norm_sq] at hy
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg y) two_ne_zero).1 hy
  obtain ⟨u, k1, k2, k3⟩ := (⟨ne x h1, ne a h2, ne b h3, h4, h5, h6⟩ : IsFrame x a b).onb
  rw [no x h1, one_smul] at k1
  rw [no a h2, one_smul] at k2
  rw [no b h3, one_smul] at k3
  exact ⟨u, k1.symm, k2.symm, k3.symm⟩

/-- **A special ray exists**, for every cubic (harmonic or not). -/
theorem exists_special (hC : IsCubic C) : ∃ u : OrthonormalBasis (Fin 3) ℝ E, Special C (u 0) := by
  have hc := cubic_continuous hC
  set g : E × E × E → ℝ := fun q => C q.2.1 q.2.1 q.2.1 - 3 * C q.2.1 q.2.2 q.2.2 with hg
  have gc : Continuous g := by
    have c1 : Continuous fun q : E × E × E => C q.2.1 q.2.1 q.2.1 :=
      hc.comp (f := fun q : E × E × E => (q.2.1, q.2.1, q.2.1)) (by fun_prop)
    have c2 : Continuous fun q : E × E × E => C q.2.1 q.2.2 q.2.2 :=
      hc.comp (f := fun q : E × E × E => (q.2.1, q.2.2, q.2.2)) (by fun_prop)
    exact c1.sub (continuous_const.mul c2)
  have ne : triples.Nonempty := by
    set u : OrthonormalBasis (Fin 3) ℝ E := EuclideanSpace.basisFun (Fin 3) ℝ
    exact ⟨(u 0, u 1, u 2), onb_self u 0, onb_self u 1, onb_self u 2, onb_ne u (by decide), onb_ne u (by decide), onb_ne u (by decide)⟩
  obtain ⟨⟨x, a, b⟩, hq, hmax⟩ := triples_compact.exists_isMaxOn ne gc.continuousOn
  obtain ⟨u, rfl, rfl, rfl⟩ := triples_onb hq
  have n01 := onb_ne u (show (0 : Fin 3) ≠ 1 by decide)
  have n02 := onb_ne u (show (0 : Fin 3) ≠ 2 by decide)
  have n12 := onb_ne u (show (1 : Fin 3) ≠ 2 by decide)
  have n10 := onb_ne u (show (1 : Fin 3) ≠ 0 by decide)
  have n20 := onb_ne u (show (2 : Fin 3) ≠ 0 by decide)
  have n21 := onb_ne u (show (2 : Fin 3) ≠ 1 by decide)
  have s : ∀ i, ⟪u i, u i⟫_ℝ = 1 := onb_self u
  -- rotation in the plane of `x, a`
  have r1 : ∀ θ : ℝ, (cos θ • u 0 + sin θ • u 1, cos θ • u 1 + (-sin θ) • u 0, u 2) ∈ triples := by
    intro θ
    have k := sin_sq_add_cos_sq θ
    refine ⟨?_, ?_, s 2, ?_, ?_, ?_⟩ <;>
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, n01, n02, n12, n10, s, conj_trivial] <;>
      first | ring1 | linear_combination k
  have r2 : ∀ θ : ℝ, (cos θ • u 0 + sin θ • u 2, u 1, cos θ • u 2 + (-sin θ) • u 0) ∈ triples := by
    intro θ
    have k := sin_sq_add_cos_sq θ
    refine ⟨?_, s 1, ?_, ?_, ?_, ?_⟩ <;>
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, n01, n02, n12, n10, n20, n21, s, conj_trivial] <;>
      first | ring1 | linear_combination k
  have loc : ∀ γ : ℝ → E × E × E, (∀ θ, γ θ ∈ triples) → γ 0 = (u 0, u 1, u 2) → IsLocalMax (fun θ => g (γ θ)) 0 := by
    intro γ h h'
    refine Filter.Eventually.of_forall fun θ => ?_
    simp only [h']
    exact hmax (h θ)
  have dc : HasDerivAt cos 0 0 := by simpa using hasDerivAt_cos 0
  have ds : HasDerivAt sin 1 0 := by simpa using hasDerivAt_sin 0
  have p1 : ∀ i j, C (u j) (u i) (u i) = C (u i) (u i) (u j) := fun i j => by rw [hC.swap, hC.swap']
  have p2 : ∀ i j, C (u i) (u j) (u i) = C (u i) (u i) (u j) := fun i j => hC.swap' _ _ _
  refine ⟨u, (special_iff hC u).2 ⟨?_, ?_⟩⟩
  · have e : (fun θ => g ((fun θ => (cos θ • u 0 + sin θ • u 2, u 1, cos θ • u 2 + (-sin θ) • u 0)) θ)) = fun θ =>
        C (u 1) (u 1) (u 1) - 3 * (cos θ * cos θ * C (u 1) (u 2) (u 2) - 2 * (cos θ * sin θ) * C (u 0) (u 1) (u 2)
          + sin θ * sin θ * C (u 1) (u 0) (u 0)) := by
      funext θ
      simp only [hg, hC.add2, hC.add3, hC.smul2, hC.smul3]
      rw [hC.swap' (u 1) (u 2) (u 0), hC.swap (u 1) (u 0) (u 2)]; ring
    have m := loc _ r2 (by simp)
    rw [e] at m
    have d := (((((dc.mul dc).mul_const (C (u 1) (u 2) (u 2))).sub
      (((dc.mul ds).const_mul 2).mul_const (C (u 0) (u 1) (u 2)))).add
      ((ds.mul ds).mul_const (C (u 1) (u 0) (u 0)))).const_mul 3).const_sub (C (u 1) (u 1) (u 1))
    have z := m.hasDerivAt_eq_zero d
    simp only [cos_zero, sin_zero] at z
    linarith
  · have e : (fun θ => g ((fun θ => (cos θ • u 0 + sin θ • u 1, cos θ • u 1 + (-sin θ) • u 0, u 2)) θ)) = fun θ =>
        (cos θ * cos θ * cos θ * C (u 1) (u 1) (u 1) - 3 * (cos θ * cos θ * sin θ) * C (u 0) (u 1) (u 1)
          + 3 * (cos θ * (sin θ * sin θ)) * C (u 1) (u 0) (u 0) - sin θ * sin θ * sin θ * C (u 0) (u 0) (u 0))
          - 3 * (cos θ * C (u 1) (u 2) (u 2) - sin θ * C (u 0) (u 2) (u 2)) := by
      funext θ
      simp only [hg, hC.add, hC.add2, hC.add3, hC.smul, hC.smul2, hC.smul3]
      rw [p1 1 0, p2 1 0, p1 0 1, p2 0 1]; ring
    have m := loc _ r1 (by simp)
    rw [e] at m
    have d := (((((((dc.mul dc).mul dc).mul_const (C (u 1) (u 1) (u 1))).sub
      ((((dc.mul dc).mul ds).const_mul 3).mul_const (C (u 0) (u 1) (u 1)))).add
      (((dc.mul (ds.mul ds)).const_mul 3).mul_const (C (u 1) (u 0) (u 0)))).sub
      (((ds.mul ds).mul ds).mul_const (C (u 0) (u 0) (u 0))))).sub
      (((dc.mul_const (C (u 1) (u 2) (u 2))).sub (ds.mul_const (C (u 0) (u 2) (u 2)))).const_mul 3)
    have z := m.hasDerivAt_eq_zero d
    simp only [Pi.mul_apply, cos_zero, sin_zero] at z
    linarith

/-- A special ray has a special neighbour. -/
theorem exists_edge (hC : IsCubic C) : ∃ u : OrthonormalBasis (Fin 3) ℝ E, Special C (u 0) ∧ Special C (u 1) := by
  obtain ⟨u, h0⟩ := exists_special hC
  have hc := cubic_continuous hC
  set y : ℝ → E := fun θ => cos θ • u 1 + sin θ • u 2 with hy
  set z : ℝ → E := fun θ => cos θ • u 2 + (-sin θ) • u 1 with hz
  have cy : Continuous y := by fun_prop
  have cz : Continuous z := by fun_prop
  set h : ℝ → ℝ := fun θ => C (y θ) (u 0) (u 0) - C (y θ) (z θ) (z θ) with hh
  have ch : Continuous h := by
    have c1 : Continuous fun θ => C (y θ) (u 0) (u 0) := hc.comp (f := fun θ => (y θ, u 0, u 0)) (by fun_prop)
    have c2 : Continuous fun θ => C (y θ) (z θ) (z θ) := hc.comp (f := fun θ => (y θ, z θ, z θ)) (by fun_prop)
    exact c1.sub c2
  have per : h π = -h 0 := by
    have e1 : y π = (-1 : ℝ) • y 0 := by simp [hy]
    have e2 : z π = (-1 : ℝ) • z 0 := by simp [hz]
    simp only [hh, e1, e2, hC.smul, hC.smul2, hC.smul3]; ring
  obtain ⟨θ, hθ⟩ : ∃ θ, h θ = 0 := by
    rcases le_total (h 0) 0 with l | l
    · obtain ⟨θ, -, e⟩ := intermediate_value_Icc pi_pos.le ch.continuousOn ⟨l, by linarith⟩
      exact ⟨θ, e⟩
    · obtain ⟨θ, -, e⟩ := intermediate_value_Icc' pi_pos.le ch.continuousOn ⟨by linarith, l⟩
      exact ⟨θ, e⟩
  have n01 := onb_ne u (show (0 : Fin 3) ≠ 1 by decide)
  have n02 := onb_ne u (show (0 : Fin 3) ≠ 2 by decide)
  have n12 := onb_ne u (show (1 : Fin 3) ≠ 2 by decide)
  have n21 := onb_ne u (show (2 : Fin 3) ≠ 1 by decide)
  have s : ∀ i, ⟪u i, u i⟫_ℝ = 1 := onb_self u
  have k := sin_sq_add_cos_sq θ
  have mem : (y θ, z θ, u 0) ∈ triples := by
    refine ⟨?_, ?_, s 0, ?_, ?_, ?_⟩ <;>
      simp only [hy, hz, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, n12, n21,
        real_inner_comm (u 0) (u 1), real_inner_comm (u 0) (u 2), n01, n02, s, conj_trivial] <;>
      first | ring1 | linear_combination k
  obtain ⟨w, w0, w1, w2⟩ := triples_onb mem
  have sy : Special C (w 0) := by
    refine (special_iff hC w).2 ⟨?_, ?_⟩
    · rw [w0, w1, w2, hC.swap', hC.swap]
      have m := mem
      exact h0 _ _ (by rw [real_inner_comm]; exact m.2.2.2.2.1) (by rw [real_inner_comm]; exact m.2.2.2.2.2) m.2.2.2.1
    · rw [w0, w1, w2]; simp only [hh] at hθ; linarith
  obtain ⟨r0, r1, r2⟩ := rot_apply w
  obtain ⟨q0, q1, q2⟩ := rot_apply (rot w)
  exact ⟨rot (rot w), by rw [q0, r1, w2]; exact h0, by rw [q1, r2]; exact sy⟩

end CubicSelections
