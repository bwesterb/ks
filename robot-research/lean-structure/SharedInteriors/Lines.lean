import SharedInteriors.Pair

/-! Rays on one line, and bases that share rays. -/

open scoped InnerProductSpace symmDiff
open TriangleRules AlternatingPaths

set_option linter.unusedSectionVars false

namespace SharedInteriors

variable {V : Type*} {x : V → E} {a b c : E} {i j k l : Fin 4} {p : Fin 4 → Fin 4 → V}

theorem SameLine.refl (u : E) : SameLine u u := ⟨1, by simp⟩

theorem SameLine.trans {u v w : E} (h : SameLine u v) (h' : SameLine v w) : SameLine u w := by
  obtain ⟨r, rfl⟩ := h; obtain ⟨s, rfl⟩ := h'; exact ⟨r * s, by rw [mul_smul]⟩

theorem SameLine.symm {u v : E} (hu : u ≠ 0) (h : SameLine u v) : SameLine v u := by
  obtain ⟨r, rfl⟩ := h
  have r0 : r ≠ 0 := by rintro rfl; simp at hu
  exact ⟨r⁻¹, by rw [smul_smul, inv_mul_cancel₀ r0, one_smul]⟩

theorem SameLine.orth {u v w : E} (h : SameLine u v) (o : ⟪v, w⟫_ℝ = 0) : ⟪u, w⟫_ℝ = 0 := by
  obtain ⟨r, rfl⟩ := h; rw [real_inner_smul_left, o, mul_zero]

theorem off_ne {u : E} (h : OffPlanes a b c u) : u ≠ 0 := by
  rintro rfl; exact h.1 (inner_zero_left _)

/-- A vector orthogonal to two members of an orthogonal base lies on the line of the third. -/
theorem sameLine_of_orth {u v w z : E} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (uv : ⟪u, v⟫_ℝ = 0) (uw : ⟪u, w⟫_ℝ = 0)
    (vw : ⟪v, w⟫_ℝ = 0) (zu : ⟪z, u⟫_ℝ = 0) (zv : ⟪z, v⟫_ℝ = 0) : SameLine z w := by
  have n : ∀ {v : E}, v ≠ 0 → ‖(‖v‖)⁻¹ • v‖ = 1 := fun h => norm_smul_inv_norm (𝕜 := ℝ) h
  have F : IsFrame ((‖u‖)⁻¹ • u) ((‖v‖)⁻¹ • v) ((‖w‖)⁻¹ • w) := by
    refine ⟨n hu, n hv, n hw, ?_, ?_, ?_⟩ <;> rw [real_inner_smul_left, real_inner_smul_right] <;> simp [uv, uw, vw]
  have R := F.repr z
  rw [real_inner_smul_right, real_inner_smul_right, zu, zv, mul_zero, mul_zero, zero_smul, zero_smul, zero_add,
    zero_add, smul_smul] at R
  exact ⟨_, R⟩

theorem inClass_smul {r : ℝ} (hr : r ≠ 0) {u : E} (h : InClass a b c i u) : InClass a b c i (r • u) := by
  unfold InClass Pos at *
  simp only [real_inner_smul_left]
  have r2 : 0 < r * r := mul_self_pos.2 hr
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := mul_nonneg r2.le h1; linarith
  · have := mul_nonneg r2.le h2; linarith
  · have := mul_nonneg r2.le h3; linarith
  · have := mul_pos r2 h4; linarith

/-- Interiors on one line lie in the same octant. -/
theorem sameLine_class {u v : E} (hu : OffPlanes a b c u) (hi : InClass a b c i u) (hj : InClass a b c j v)
    (h : SameLine u v) : i = j := by
  by_contra ij
  obtain ⟨r, rfl⟩ := h
  have r0 : r ≠ 0 := by rintro rfl; exact off_ne hu (zero_smul _ _)
  exact class_unique ij hi (inClass_smul r0 hj) hu

/-- No ring of four right angles, apart from repeated lines. -/
theorem no_ring {u v w z : E} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hz : z ≠ 0) (uv : ⟪u, v⟫_ℝ = 0) (vw : ⟪v, w⟫_ℝ = 0)
    (wz : ⟪w, z⟫_ℝ = 0) (zu : ⟪z, u⟫_ℝ = 0) : SameLine u w ∨ SameLine v z := by
  by_cases h : SameLine u w
  · exact Or.inl h
  right
  have n : ⟪u, u⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hu
  set w' : E := w - (⟪u, w⟫_ℝ / ⟪u, u⟫_ℝ) • u with hw'
  have n' : w' ≠ 0 := by
    intro e
    exact h (SameLine.symm hw ⟨_, sub_eq_zero.1 e⟩)
  have uw' : ⟪u, w'⟫_ℝ = 0 := by
    rw [hw', inner_sub_right, real_inner_smul_right]; field_simp; ring
  have w'z : ⟪w', z⟫_ℝ = 0 := by
    rw [hw', inner_sub_left, real_inner_smul_left, wz, (by rw [real_inner_comm]; exact zu : ⟪u, z⟫_ℝ = 0)]; ring
  have vw' : ⟪v, w'⟫_ℝ = 0 := by
    rw [hw', inner_sub_right, real_inner_smul_right, vw, (by rw [real_inner_comm]; exact uv : ⟪v, u⟫_ℝ = 0)]; ring
  exact sameLine_of_orth hu n' hz uw' (by rw [real_inner_comm]; exact zu) w'z (by rw [real_inner_comm]; exact uv) vw'

section quad
variable (h : IsFrame a b c) (H : IsQuad x a b c p)
include H

theorem quad_ne (ij : i ≠ j) : x (p i j) ≠ 0 := off_ne (H.off i j ij)

theorem ShareAt.symm (s : ShareAt x p i j k) : ShareAt x p j i k :=
  ⟨s.2.1, s.1, s.2.2.symm (quad_ne H s.1.symm)⟩

omit H in
theorem ShareAt.trans (s : ShareAt x p i j l) (t : ShareAt x p j k l) : ShareAt x p i k l :=
  ⟨s.1, t.2.1, s.2.2.trans t.2.2⟩

include h

omit h in
/-- A ray at right angles to two rays of a base has the octant of the third. -/
theorem third_octant {m : Fin 4} {v : V} (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (hv : OffPlanes a b c (x v)) (hm : v ∈ selected x a b c m) (o1 : ⟪x v, x (p i j)⟫_ℝ = 0)
    (o2 : ⟪x v, x (p i k)⟫_ℝ = 0) : m = l ∧ SameLine (x v) (x (p i l)) := by
  have s := sameLine_of_orth (quad_ne H ij) (quad_ne H ik) (quad_ne H il) (H.orth i j k ij ik jk)
    (H.orth i j l ij il jl) (H.orth i k l ik il kl) o1 o2
  exact ⟨sameLine_class hv hm (H.mem i l il) s, s⟩

omit h in
/-- Two bases share at most one ray. -/
theorem share_unique (ij : i ≠ j) (kl : k ≠ l) (s : ShareAt x p i j k) (t : ShareAt x p i j l) : False := by
  have o1 : ⟪x (p i j), x (p j k)⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (ShareAt.symm H s).2.2.orth (H.orth i k j s.1.symm ij s.2.1)
  have o2 : ⟪x (p i j), x (p j l)⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (ShareAt.symm H t).2.2.orth (H.orth i l j t.1.symm ij t.2.1)
  exact ij (third_octant H s.2.1.symm t.2.1.symm ij.symm kl s.1 t.1 (H.off i j ij) (H.mem i j ij) o1 o2).1.symm

/-- Three bases that share rays in pairs share one ray: a triangle in the intersection graph comes from a ray in
three bases. -/
theorem triangle_common {m n r : Fin 4} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (s : ShareAt x p i j m)
    (t : ShareAt x p i k n) (u : ShareAt x p j k r) : m = n ∧ m = r := by
  have key : ∀ {i j k m n r : Fin 4}, i ≠ j → i ≠ k → j ≠ k → ShareAt x p i j m → ShareAt x p i k n →
      ShareAt x p j k r → m ≠ n → m ≠ r → False := by
    intro i j k m n r ij ik jk s t u mn mr
    by_cases nr : n = r
    · subst nr
      exact share_unique H ij mn s (ShareAt.trans t (ShareAt.symm H u))
    -- the shared ray of `j`, `k` is at right angles to two rays of `D i`
    have o1 : ⟪x (p j r), x (p i m)⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact s.2.2.orth (H.orth j m r s.2.1.symm u.1.symm mr)
    have o2 : ⟪x (p j r), x (p i n)⟫_ℝ = 0 := by
      refine u.2.2.orth ?_
      rw [real_inner_comm]; exact t.2.2.orth (H.orth k n r t.2.1.symm u.2.1.symm nr)
    obtain ⟨l, il, ml, nl⟩ := exists_fourth i m n
    obtain ⟨rfl, q⟩ := third_octant H s.1.symm t.1.symm il mn ml nl (H.off j r u.1.symm) (H.mem j r u.1.symm) o1 o2
    exact share_unique H ij mr s (ShareAt.symm H ⟨u.1, il.symm, q⟩)
  by_cases mn : m = n
  · subst mn
    refine ⟨rfl, by_contra fun mr => ?_⟩
    exact share_unique H jk mr (ShareAt.trans (ShareAt.symm H s) t) u
  · by_cases mr : m = r
    · subst mr; exact (share_unique H ik mn (ShareAt.trans s u) t).elim
    · exact (key ij ik jk s t u mn mr).elim

end quad

end SharedInteriors
