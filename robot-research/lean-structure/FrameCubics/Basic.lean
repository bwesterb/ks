import FrameCubics.Statement
import Mathlib.Tactic

/-! # Cubics in orthonormal coordinates; special directions -/

open scoped InnerProductSpace
open TriangleRules (E)

namespace FrameCubics

variable {C : E → E → E → ℝ}

namespace IsCubic

theorem add2 (h : IsCubic C) (x y y' z : E) : C x (y + y') z = C x y z + C x y' z := by
  rw [h.swap, h.add, h.swap y, h.swap y']
theorem add3 (h : IsCubic C) (x y z z' : E) : C x y (z + z') = C x y z + C x y z' := by
  rw [h.swap', h.add2, h.swap' x z, h.swap' x z']
theorem smul2 (h : IsCubic C) (r : ℝ) (x y z : E) : C x (r • y) z = r * C x y z := by
  rw [h.swap, h.smul, h.swap y]
theorem smul3 (h : IsCubic C) (r : ℝ) (x y z : E) : C x y (r • z) = r * C x y z := by
  rw [h.swap', h.smul2, h.swap' x z]

end IsCubic

/-! ### Orthonormal coordinates -/

theorem exp3 (u : OrthonormalBasis (Fin 3) ℝ E) (x : E) :
    x = ⟪u 0, x⟫_ℝ • u 0 + ⟪u 1, x⟫_ℝ • u 1 + ⟪u 2, x⟫_ℝ • u 2 := by
  have := u.sum_repr x
  rw [Fin.sum_univ_three] at this
  simpa only [u.repr_apply_apply] using this.symm

theorem ip3 (u : OrthonormalBasis (Fin 3) ℝ E) (x y : E) :
    ⟪x, y⟫_ℝ = ⟪u 0, x⟫_ℝ * ⟪u 0, y⟫_ℝ + ⟪u 1, x⟫_ℝ * ⟪u 1, y⟫_ℝ + ⟪u 2, x⟫_ℝ * ⟪u 2, y⟫_ℝ := by
  have := u.sum_inner_mul_inner x y
  rw [Fin.sum_univ_three] at this
  rw [← this, real_inner_comm x, real_inner_comm x, real_inner_comm x]

theorem onb_self (u : OrthonormalBasis (Fin 3) ℝ E) (i : Fin 3) : ⟪u i, u i⟫_ℝ = 1 := by
  simp
theorem onb_ne (u : OrthonormalBasis (Fin 3) ℝ E) {i j : Fin 3} (h : i ≠ j) : ⟪u i, u j⟫_ℝ = 0 := by
  simp [u.inner_eq_ite, h]

/-- The trace is 0 in every orthonormal basis. -/
theorem IsHarmonic.trace (hC : IsCubic C) (hh : IsHarmonic C) (u : OrthonormalBasis (Fin 3) ℝ E)
    (z : E) : C (u 0) (u 0) z + C (u 1) (u 1) z + C (u 2) (u 2) z = 0 := by
  set e : OrthonormalBasis (Fin 3) ℝ E := EuclideanSpace.basisFun (Fin 3) ℝ with he
  have h := hh z
  simp only [Fin.sum_univ_three] at h
  have h' : C (e 0) (e 0) z + C (e 1) (e 1) z + C (e 2) (e 2) z = 0 := by
    simpa [he, EuclideanSpace.basisFun_apply] using h
  have o : ∀ i j, ⟪e i, e j⟫_ℝ = _ := fun i j => ip3 u (e i) (e j)
  have o00 := o 0 0
  have o11 := o 1 1
  have o22 := o 2 2
  have o01 := o 0 1
  have o02 := o 0 2
  have o12 := o 1 2
  rw [onb_self] at o00 o11 o22
  rw [onb_ne e (by decide)] at o01 o02 o12
  have ex : ∀ k, u k = ⟪u k, e 0⟫_ℝ • e 0 + ⟪u k, e 1⟫_ℝ • e 1 + ⟪u k, e 2⟫_ℝ • e 2 := fun k => by
    rw [real_inner_comm (e 0), real_inner_comm (e 1), real_inner_comm (e 2)]
    exact exp3 e (u k)
  have t : ∀ k, C (u k) (u k) z = _ := fun k => congrArg₂ (fun a b => C a b z) (ex k) (ex k)
  rw [t 0, t 1, t 2]
  simp only [hC.add, hC.add2, hC.smul, hC.smul2]
  rw [hC.swap (e 1) (e 0), hC.swap (e 2) (e 0), hC.swap (e 2) (e 1)]
  linear_combination h' - C (e 0) (e 0) z * o00 - C (e 1) (e 1) z * o11 - C (e 2) (e 2) z * o22
    - 2 * C (e 0) (e 1) z * o01 - 2 * C (e 0) (e 2) z * o02 - 2 * C (e 1) (e 2) z * o12

/-! ### Frames -/

theorem IsFrame.rotate {a b c : E} (h : IsFrame a b c) : IsFrame b c a :=
  ⟨h.ne_b, h.ne_c, h.ne_a, h.bc, by rw [real_inner_comm]; exact h.ab, by rw [real_inner_comm]; exact h.ac⟩

theorem IsFrame.swap {a b c : E} (h : IsFrame a b c) : IsFrame b a c :=
  ⟨h.ne_b, h.ne_a, h.ne_c, by rw [real_inner_comm]; exact h.ab, h.bc, h.ac⟩

/-- An orthogonal frame is an orthonormal basis up to positive factors. -/
theorem IsFrame.onb {a b c : E} (h : IsFrame a b c) :
    ∃ u : OrthonormalBasis (Fin 3) ℝ E, a = ‖a‖ • u 0 ∧ b = ‖b‖ • u 1 ∧ c = ‖c‖ • u 2 := by
  have na := norm_ne_zero_iff.2 h.ne_a
  have nb := norm_ne_zero_iff.2 h.ne_b
  have nc := norm_ne_zero_iff.2 h.ne_c
  have ho : Orthonormal ℝ ![‖a‖⁻¹ • a, ‖b‖⁻¹ • b, ‖c‖⁻¹ • c] := by
    constructor
    · intro i; fin_cases i <;> simp [norm_smul, na, nb, nc]
    · intro i j hij
      have h1 := h.ab
      have h2 := h.ac
      have h3 := h.bc
      have h1' : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h1
      have h2' : ⟪c, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h2
      have h3' : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact h3
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | simp [inner_smul_left, inner_smul_right, h1, h2, h3, h1', h2', h3']
  refine ⟨(basisOfOrthonormalOfCardEqFinrank ho (by simp)).toOrthonormalBasis (by simpa using ho), ?_, ?_, ?_⟩
  all_goals simp [smul_smul, na, nb, nc]

theorem onb_frame (u : OrthonormalBasis (Fin 3) ℝ E) : IsFrame (u 0) (u 1) (u 2) :=
  ⟨u.orthonormal.ne_zero 0, u.orthonormal.ne_zero 1, u.orthonormal.ne_zero 2, onb_ne u (by decide),
    onb_ne u (by decide), onb_ne u (by decide)⟩

theorem Special.smul (hC : IsCubic C) {a : E} {r : ℝ} (hr : r ≠ 0) (h : Special C (r • a)) :
    Special C a := by
  intro b c h1 h2 h3
  have := h b c (by rw [inner_smul_left, h1, mul_zero]) (by rw [inner_smul_left, h2, mul_zero]) h3
  rw [hC.smul] at this
  exact (mul_eq_zero.1 this).resolve_left hr

/-- `u 0` is special if and only if the two remaining conditions hold. -/
theorem special_iff (hC : IsCubic C) (u : OrthonormalBasis (Fin 3) ℝ E) :
    Special C (u 0) ↔ C (u 0) (u 1) (u 2) = 0 ∧ C (u 0) (u 1) (u 1) = C (u 0) (u 2) (u 2) := by
  have n01 := onb_ne u (show (0 : Fin 3) ≠ 1 by decide)
  have n02 := onb_ne u (show (0 : Fin 3) ≠ 2 by decide)
  have n12 := onb_ne u (show (1 : Fin 3) ≠ 2 by decide)
  constructor
  · intro h
    refine ⟨h _ _ n01 n02 n12, ?_⟩
    have := h (u 1 + u 2) (u 1 + (-1 : ℝ) • u 2) (by simp [inner_add_right, n01, n02])
      (by simp [inner_add_right, n01, n02])
      (by simp [inner_add_left, inner_add_right, n12, real_inner_comm (u 1) (u 2)])
    simp only [hC.add2, hC.add3, hC.smul3] at this
    rw [hC.swap' (u 0) (u 2) (u 1)] at this
    linarith
  · rintro ⟨h1, h2⟩ b c hb hc hbc
    rw [ip3 u, hb, hc] at hbc
    rw [exp3 u b, exp3 u c, hb, hc]
    simp only [hC.add2, hC.add3, hC.smul2, hC.smul3]
    rw [hC.swap' (u 0) (u 2) (u 1), h1, h2]
    linear_combination C (u 0) (u 2) (u 2) * hbc

/-- Cyclic change of the numbering of an orthonormal basis. -/
noncomputable def rot (u : OrthonormalBasis (Fin 3) ℝ E) : OrthonormalBasis (Fin 3) ℝ E :=
  u.reindex (finRotate 3).symm

theorem rot_apply (u : OrthonormalBasis (Fin 3) ℝ E) :
    rot u 0 = u 1 ∧ rot u 1 = u 2 ∧ rot u 2 = u 0 := by
  simp only [rot, OrthonormalBasis.reindex_apply, Equiv.symm_symm]
  exact ⟨rfl, rfl, rfl⟩

/-- **067d, section 3.**  With a special triangle as axes, the value on a frame is
`(5/2) ∑ cᵢ xᵢ yᵢ zᵢ`. -/
theorem diagonal (hC : IsCubic C) (hh : IsHarmonic C) (u : OrthonormalBasis (Fin 3) ℝ E)
    (h0 : Special C (u 0)) (h1 : Special C (u 1)) (h2 : Special C (u 2)) {x y z : E}
    (xy : ⟪x, y⟫_ℝ = 0) (xz : ⟪x, z⟫_ℝ = 0) (yz : ⟪y, z⟫_ℝ = 0) :
    C x y z = 5 / 2 * (C (u 0) (u 0) (u 0) * (⟪u 0, x⟫_ℝ * ⟪u 0, y⟫_ℝ * ⟪u 0, z⟫_ℝ)
      + C (u 1) (u 1) (u 1) * (⟪u 1, x⟫_ℝ * ⟪u 1, y⟫_ℝ * ⟪u 1, z⟫_ℝ)
      + C (u 2) (u 2) (u 2) * (⟪u 2, x⟫_ℝ * ⟪u 2, y⟫_ℝ * ⟪u 2, z⟫_ℝ)) := by
  obtain ⟨r0, r1, r2⟩ := rot_apply u
  obtain ⟨s0, s1, s2⟩ := rot_apply (rot u)
  rw [r0] at s2
  rw [r1] at s0
  rw [r2] at s1
  obtain ⟨a1, a2⟩ := (special_iff hC u).1 h0
  have b := (special_iff hC (rot u)).1 (by rwa [r0])
  have c := (special_iff hC (rot (rot u))).1 (by rwa [s0])
  rw [r0, r1, r2] at b
  rw [s0, s1, s2] at c
  have t0 := hh.trace hC u (u 0)
  have t1 := hh.trace hC u (u 1)
  have t2 := hh.trace hC u (u 2)
  have k : ∀ i j, C (u j) (u j) (u i) = C (u i) (u j) (u j) := fun i j => by
    rw [hC.swap', hC.swap]
  rw [k 0 1, k 0 2] at t0
  rw [k 1 0, k 1 2] at t1
  rw [k 2 0, k 2 1] at t2
  rw [ip3 u] at xy xz yz
  set A := C (u 0) (u 0) (u 0)
  set B := C (u 1) (u 1) (u 1)
  set D := C (u 2) (u 2) (u 2)
  have e1 : C (u 0) (u 1) (u 1) = -A / 2 := by linarith
  have e2 : C (u 0) (u 2) (u 2) = -A / 2 := by linarith
  have e3 : C (u 1) (u 0) (u 0) = -B / 2 := by linarith [b.2]
  have e4 : C (u 1) (u 2) (u 2) = -B / 2 := by linarith [b.2]
  have e5 : C (u 2) (u 0) (u 0) = -D / 2 := by linarith [c.2]
  have e6 : C (u 2) (u 1) (u 1) = -D / 2 := by linarith [c.2]
  have p1 : ∀ i j, C (u j) (u i) (u j) = C (u i) (u j) (u j) := fun i j => hC.swap _ _ _
  rw [exp3 u x, exp3 u y, exp3 u z]
  simp only [hC.add, hC.add2, hC.add3, hC.smul, hC.smul2, hC.smul3]
  rw [k 0 1, k 0 2, k 1 0, k 1 2, k 2 0, k 2 1, p1 0 1, p1 0 2, p1 1 0, p1 1 2, p1 2 0, p1 2 1,
    hC.swap' (u 0) (u 2) (u 1), hC.swap (u 1) (u 0) (u 2), hC.swap' (u 1) (u 2) (u 0),
    hC.swap (u 1) (u 0) (u 2), hC.swap (u 2) (u 0) (u 1), hC.swap' (u 0) (u 2) (u 1),
    hC.swap' (u 2) (u 1) (u 0), hC.swap (u 2) (u 0) (u 1), hC.swap' (u 0) (u 2) (u 1),
    a1, e1, e2, e3, e4, e5, e6]
  simp only [← exp3 u]
  linear_combination
    (-1 / 2 : ℝ) * (A * ⟪u 0, z⟫_ℝ + B * ⟪u 1, z⟫_ℝ + D * ⟪u 2, z⟫_ℝ) * xy
    + (-1 / 2 : ℝ) * (A * ⟪u 0, y⟫_ℝ + B * ⟪u 1, y⟫_ℝ + D * ⟪u 2, y⟫_ℝ) * xz
    + (-1 / 2 : ℝ) * (A * ⟪u 0, x⟫_ℝ + B * ⟪u 1, x⟫_ℝ + D * ⟪u 2, x⟫_ℝ) * yz

end FrameCubics
