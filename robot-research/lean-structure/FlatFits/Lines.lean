import FlatFits.Statement
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinates: a frame on the axes, all further rays as cross products

`OnLine u a b c`: the vector `u` is a nonzero multiple of `(a, b, c)`.  The numbers `a, b, c` are
polynomials in two unknowns; no cross product is normalised.
-/

open scoped InnerProductSpace
open TriangleRules

namespace FlatFits

/-- `u` is a nonzero multiple of `(a, b, c)`. -/
def OnLine (u : E) (a b c : ℝ) : Prop :=
  ∃ l : ℝ, l ≠ 0 ∧ u 0 = l * a ∧ u 1 = l * b ∧ u 2 = l * c

theorem inner_eq (u v : E) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem ext3 {u v : E} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption

/-- Orthogonal multiples: the dot product of the coordinates vanishes. -/
theorem OnLine.dot {u v : E} {a b c a' b' c' : ℝ} (hu : OnLine u a b c) (hv : OnLine v a' b' c')
    (h : ⟪u, v⟫_ℝ = 0) : a * a' + b * b' + c * c' = 0 := by
  obtain ⟨l, hl, h0, h1, h2⟩ := hu
  obtain ⟨m, hm, k0, k1, k2⟩ := hv
  rw [inner_eq, h0, h1, h2, k0, k1, k2] at h
  have : l * m * (a * a' + b * b' + c * c') = 0 := by linear_combination h
  exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hl hm)

theorem sq3 {a b c : ℝ} (h : a * a + b * b + c * c = 0) : a = 0 ∧ b = 0 ∧ c = 0 :=
  ⟨by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c],
   by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c],
   by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c]⟩

/-- A vector at right angles to two vectors on different lines is a nonzero multiple of their
cross product `(p, q, r)`. -/
theorem OnLine.cross {u v w : E} {a b c a' b' c' p q r : ℝ} (hu : OnLine u a b c)
    (hv : OnLine v a' b' c') (hu0 : u ≠ 0) (huv : ∀ t : ℝ, v ≠ t • u) (hw : w ≠ 0)
    (h1 : ⟪w, u⟫_ℝ = 0) (h2 : ⟪w, v⟫_ℝ = 0)
    (hp : b * c' - c * b' = p) (hq : c * a' - a * c' = q) (hr : a * b' - b * a' = r) :
    OnLine w p q r := by
  obtain ⟨l, hl, u0, u1, u2⟩ := hu
  obtain ⟨m, hm, v0, v1, v2⟩ := hv
  rw [inner_eq] at h1 h2
  rw [u0, u1, u2] at h1
  rw [v0, v1, v2] at h2
  have e1 : w 0 * a + w 1 * b + w 2 * c = 0 := (mul_eq_zero.1
    (show l * (w 0 * a + w 1 * b + w 2 * c) = 0 by linear_combination h1)).resolve_left hl
  have e2 : w 0 * a' + w 1 * b' + w 2 * c' = 0 := (mul_eq_zero.1
    (show m * (w 0 * a' + w 1 * b' + w 2 * c') = 0 by linear_combination h2)).resolve_left hm
  have hN : a * a + b * b + c * c ≠ 0 := by
    intro h0
    obtain ⟨a0, b0, c0⟩ := sq3 h0
    exact hu0 (ext3 (by simp [u0, a0]) (by simp [u1, b0]) (by simp [u2, c0]))
  -- the cross product is not zero
  have hne : p * p + q * q + r * r ≠ 0 := by
    intro h0
    obtain ⟨p0, q0, r0⟩ := sq3 h0
    rw [p0] at hp; rw [q0] at hq; rw [r0] at hr
    refine huv (m * (a * a' + b * b' + c * c') / (l * (a * a + b * b + c * c))) (ext3 ?_ ?_ ?_)
    · simp only [PiLp.smul_apply, smul_eq_mul]
      rw [u0, v0, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hl hN)]; linear_combination l * m * (c * hq - b * hr)
    · simp only [PiLp.smul_apply, smul_eq_mul]
      rw [u1, v1, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hl hN)]; linear_combination l * m * (a * hr - c * hp)
    · simp only [PiLp.smul_apply, smul_eq_mul]
      rw [u2, v2, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hl hN)]; linear_combination l * m * (b * hp - a * hq)
  have f0 : w 1 * r - w 2 * q = 0 := by subst hq hr; linear_combination a * e2 - a' * e1
  have f1 : w 2 * p - w 0 * r = 0 := by subst hp hr; linear_combination b * e2 - b' * e1
  have f2 : w 0 * q - w 1 * p = 0 := by subst hp hq; linear_combination c * e2 - c' * e1
  have g0 : w 0 = (w 0 * p + w 1 * q + w 2 * r) / (p * p + q * q + r * r) * p := by
    rw [div_mul_eq_mul_div, eq_div_iff hne]; linear_combination q * f2 - r * f1
  have g1 : w 1 = (w 0 * p + w 1 * q + w 2 * r) / (p * p + q * q + r * r) * q := by
    rw [div_mul_eq_mul_div, eq_div_iff hne]; linear_combination r * f0 - p * f2
  have g2 : w 2 = (w 0 * p + w 1 * q + w 2 * r) / (p * p + q * q + r * r) * r := by
    rw [div_mul_eq_mul_div, eq_div_iff hne]; linear_combination p * f1 - q * f0
  refine ⟨_, ?_, g0, g1, g2⟩
  intro h0
  rw [h0] at g0 g1 g2
  exact hw (ext3 (by simpa using g0) (by simpa using g1) (by simpa using g2))

/-- A vector at right angles to the first axis, on neither other axis, lies on `(0, 1, t)`, `t ≠ 0`. -/
theorem OnLine.pencil0 {u v w e : E} (hu : OnLine u 1 0 0) (hv : OnLine v 0 1 0)
    (he : OnLine e 0 0 1) (h : ⟪w, u⟫_ℝ = 0) (nv : ∀ t : ℝ, w ≠ t • v)
    (ne : ∀ t : ℝ, w ≠ t • e) : ∃ t : ℝ, t ≠ 0 ∧ OnLine w 0 1 t := by
  obtain ⟨l, hl, u0, u1, u2⟩ := hu
  obtain ⟨m, hm, v0, v1, v2⟩ := hv
  obtain ⟨k, hk, e0, e1, e2⟩ := he
  rw [inner_eq, u0, u1, u2] at h
  have w0 : w 0 = 0 := (mul_eq_zero.1 (show l * w 0 = 0 by linear_combination h)).resolve_left hl
  have w1 : w 1 ≠ 0 := fun w1 => ne (w 2 / k) (ext3 (by simp [w0, e0]) (by simp [w1, e1])
    (by simp only [PiLp.smul_apply, smul_eq_mul]; rw [e2]; field_simp))
  have w2 : w 2 ≠ 0 := fun w2 => nv (w 1 / m) (ext3 (by simp [w0, v0])
    (by simp only [PiLp.smul_apply, smul_eq_mul]; rw [v1]; field_simp) (by simp [w2, v2]))
  exact ⟨w 2 / w 1, div_ne_zero w2 w1, w 1, w1, by simp [w0], by simp, by field_simp⟩

/-- Rotating the coordinates: `(a, b, c) ↦ (b, c, a)`. -/
def rot (u : E) : E := !₂[u 1, u 2, u 0]

theorem rot_inner (u v : E) : ⟪rot u, rot v⟫_ℝ = ⟪u, v⟫_ℝ := by
  simp only [inner_eq, rot]; simp; ring

theorem rot_smul {u v : E} {t : ℝ} (h : rot u = t • rot v) : u = t • v := by
  have h0 := congrArg (fun z : E => z 0) h
  have h1 := congrArg (fun z : E => z 1) h
  have h2 := congrArg (fun z : E => z 2) h
  simp [rot] at h0 h1 h2
  exact ext3 (by simpa using h2) (by simpa using h0) (by simpa using h1)

theorem onLine_rot {u : E} {a b c : ℝ} : OnLine (rot u) b c a ↔ OnLine u a b c := by
  constructor
  · rintro ⟨l, hl, h0, h1, h2⟩
    exact ⟨l, hl, by simpa [rot] using h2, by simpa [rot] using h0, by simpa [rot] using h1⟩
  · rintro ⟨l, hl, h0, h1, h2⟩
    exact ⟨l, hl, by simpa [rot] using h1, by simpa [rot] using h2, by simpa [rot] using h0⟩

/-- The same for the second axis: `(1, 0, -t)`, `t ≠ 0`. -/
theorem OnLine.pencil1 {u v w e : E} (hu : OnLine u 1 0 0) (hv : OnLine v 0 1 0)
    (he : OnLine e 0 0 1) (h : ⟪w, v⟫_ℝ = 0) (nu : ∀ t : ℝ, w ≠ t • u)
    (ne : ∀ t : ℝ, w ≠ t • e) : ∃ t : ℝ, t ≠ 0 ∧ OnLine w 1 0 (-t) := by
  obtain ⟨t, ht, l, hl, h0, h1, h2⟩ := OnLine.pencil0 (u := rot v) (v := rot e) (e := rot u)
    (w := rot w) (onLine_rot.2 hv) (onLine_rot.2 he) (onLine_rot.2 hu)
    (by rw [rot_inner]; exact h) (fun t q => ne t (rot_smul q)) (fun t q => nu t (rot_smul q))
  simp only [rot] at h0 h1 h2
  refine ⟨-t⁻¹, by simpa using ht, l * t, mul_ne_zero hl ht, by simpa using h2, by simpa using h0, ?_⟩
  have : w 2 = l := by simpa using h1
  rw [this]; field_simp

/-- The same for the third axis: `(1, t, 0)`, `t ≠ 0`. -/
theorem OnLine.pencil2 {u v w e : E} (hu : OnLine u 1 0 0) (hv : OnLine v 0 1 0)
    (he : OnLine e 0 0 1) (h : ⟪w, e⟫_ℝ = 0) (nu : ∀ t : ℝ, w ≠ t • u)
    (nv : ∀ t : ℝ, w ≠ t • v) : ∃ t : ℝ, t ≠ 0 ∧ OnLine w 1 t 0 := by
  obtain ⟨t, ht, l, hl, h0, h1, h2⟩ := OnLine.pencil0 (u := rot (rot e)) (v := rot (rot u))
    (e := rot (rot v)) (w := rot (rot w)) (onLine_rot.2 (onLine_rot.2 he))
    (onLine_rot.2 (onLine_rot.2 hu)) (onLine_rot.2 (onLine_rot.2 hv))
    (by rw [rot_inner, rot_inner]; exact h) (fun t q => nu t (rot_smul (rot_smul q)))
    (fun t q => nv t (rot_smul (rot_smul q)))
  exact ⟨t, ht, l, hl, by simpa [rot] using h1, by simpa [rot] using h2, by simpa [rot] using h0⟩

/-- Three pairwise orthogonal nonzero vectors can be turned onto the three axes. -/
theorem exists_turn {a b c : E} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : ⟪a, b⟫_ℝ = 0)
    (hac : ⟪a, c⟫_ℝ = 0) (hbc : ⟪b, c⟫_ℝ = 0) :
    ∃ f : E ≃ₗᵢ[ℝ] E, OnLine (f a) 1 0 0 ∧ OnLine (f b) 0 1 0 ∧ OnLine (f c) 0 0 1 := by
  have na := norm_ne_zero_iff.2 ha
  have nb := norm_ne_zero_iff.2 hb
  have nc := norm_ne_zero_iff.2 hc
  let v : Fin 3 → E := ![‖a‖⁻¹ • a, ‖b‖⁻¹ • b, ‖c‖⁻¹ • c]
  have hv : Orthonormal ℝ v := by
    constructor
    · intro i; fin_cases i <;> simp [v, norm_smul, na, nb, nc]
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp [v, inner_smul_left, inner_smul_right, hab, hac, hbc, real_inner_comm a b,
          real_inner_comm a c, real_inner_comm b c] at hij ⊢
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ E := by simp
  let B := OrthonormalBasis.mk hv
    (by rw [hv.linearIndependent.span_eq_top_of_card_eq_finrank' hcard])
  have hB : ∀ i, B.repr (v i) = EuclideanSpace.single i 1 := by
    intro i
    have : v i = B i := by simp [B]
    rw [this]; exact B.repr_self i
  have key : ∀ (i : Fin 3) (u : E), u ≠ 0 → v i = ‖u‖⁻¹ • u →
      B.repr u = ‖u‖ • EuclideanSpace.single i (1 : ℝ) := by
    intro i u hu h
    rw [← hB i, h, map_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hu), one_smul]
  refine ⟨B.repr, ⟨‖a‖, na, ?_, ?_, ?_⟩, ⟨‖b‖, nb, ?_, ?_, ?_⟩, ⟨‖c‖, nc, ?_, ?_, ?_⟩⟩
  · rw [key 0 a ha rfl]; simp
  · rw [key 0 a ha rfl]; simp
  · rw [key 0 a ha rfl]; simp
  · rw [key 1 b hb rfl]; simp
  · rw [key 1 b hb rfl]; simp
  · rw [key 1 b hb rfl]; simp
  · rw [key 2 c hc rfl]; simp
  · rw [key 2 c hc rfl]; simp
  · rw [key 2 c hc rfl]; simp

end FlatFits
