import ParityBlocks.Boundary
import PathSigns.Rays
import SevenAndThree.Shapes

/-!
# Coordinates: a normal form and cross products

READ THIS.  `normal`: an isometry puts a basis along the axes and two further rays at `(1, 0, a)` and `(1, b, 0)` with `a, b > 0`.  `step`: a ray at right angles to two known rays is on the line of their cross
product; common factors may be divided out, and they are not zero.
-/

open scoped InnerProductSpace
open TriangleRules
open SevenAndThree (RealRays)

namespace ParityBlocks

/-- `v` is on the line of `(a, b, c)`. -/
def On (v : E) (a b c : ℝ) : Prop := ∃ r : ℝ, r ≠ 0 ∧ v 0 = r * a ∧ v 1 = r * b ∧ v 2 = r * c

theorem inner3 (a b : E) : ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := PathSigns.inner3 a b
theorem ext3 {v w : E} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) : v = w := by
  ext i; fin_cases i <;> assumption

theorem on_iff {v : E} {a b c : ℝ} : On v a b c ↔ ∃ r : ℝ, r ≠ 0 ∧ v = r • !₂[a, b, c] := by
  refine exists_congr fun r => and_congr_right fun _ => ⟨fun ⟨h0, h1, h2⟩ => ext3 (by simpa using h0) (by simpa using h1) (by simpa using h2), fun h => ?_⟩
  rw [h]; simp

theorem On.zero {v w : E} {a b c a' b' c' : ℝ} (hv : On v a b c) (hw : On w a' b' c') (h : ⟪v, w⟫_ℝ = 0) : a * a' + b * b' + c * c' = 0 := by
  obtain ⟨r, r0, x1, y1, z1⟩ := hv; obtain ⟨s, s0, x2, y2, z2⟩ := hw
  rw [inner3, x1, y1, z1, x2, y2, z2] at h
  exact (mul_eq_zero.1 (by linear_combination h : r * s * (a * a' + b * b' + c * c') = 0)).resolve_left (mul_ne_zero r0 s0)

section
variable {ι : Type} {x : ι → E}

theorem RealRays.map (hx : RealRays x) (φ : E ≃ₗᵢ[ℝ] E) : RealRays fun v => φ (x v) :=
  ⟨fun v e => hx.1 v (by simpa using e), fun v w vw r e => hx.2 v w vw r (φ.injective (by rw [map_smul]; exact e))⟩

/-- The cross product of two different rays is not zero. -/
theorem cross_ne (hx : RealRays x) {q r : ι} (qr : q ≠ r) :
    ¬(x q 1 * x r 2 - x q 2 * x r 1 = 0 ∧ x q 2 * x r 0 - x q 0 * x r 2 = 0 ∧ x q 0 * x r 1 - x q 1 * x r 0 = 0) := fun ⟨k1, k2, k3⟩ => by
  have n : ⟪x q, x q⟫_ℝ ≠ 0 := fun e => hx.1 q (inner_self_eq_zero.1 e)
  refine hx.2 q r qr (⟪x q, x r⟫_ℝ / ⟪x q, x q⟫_ℝ) ?_
  have e : ⟪x q, x q⟫_ℝ • x r = ⟪x q, x r⟫_ℝ • x q := by
    refine ext3 ?_ ?_ ?_ <;> simp only [PiLp.smul_apply, smul_eq_mul, inner3]
    · linear_combination -x q 1 * k3 + x q 2 * k2
    · linear_combination x q 0 * k3 - x q 2 * k1
    · linear_combination -x q 0 * k2 + x q 1 * k1
  rw [div_eq_inv_mul, ← smul_smul, ← e, smul_smul, inv_mul_cancel₀ n, one_smul]

/-- **A ray at right angles to two known rays** is on the line of the cross product; the common factor `s` is not zero. -/
theorem step (H : RealRays x) {p q r : ι} {q1 q2 q3 r1 r2 r3 : ℝ} (hq : On (x q) q1 q2 q3) (hr : On (x r) r1 r2 r3) (qr : q ≠ r) (pq : ⟪x p, x q⟫_ℝ = 0) (pr : ⟪x p, x r⟫_ℝ = 0) (u v w s : ℝ)
    (e1 : q2 * r3 - q3 * r2 = s * u) (e2 : q3 * r1 - q1 * r3 = s * v) (e3 : q1 * r2 - q2 * r1 = s * w) : On (x p) u v w ∧ s ≠ 0 := by
  obtain ⟨a, a0, x1, y1, z1⟩ := hq; obtain ⟨b, b0, x2, y2, z2⟩ := hr
  have n := cross_ne H qr
  have d1 := pq; have d2 := pr
  rw [inner3, x1, y1, z1] at d1; rw [inner3, x2, y2, z2] at d2; rw [x1, y1, z1, x2, y2, z2] at n
  have d1' : x p 0 * q1 + x p 1 * q2 + x p 2 * q3 = 0 := (mul_eq_zero.1 (by linear_combination d1 : a * (x p 0 * q1 + x p 1 * q2 + x p 2 * q3) = 0)).resolve_left a0
  have d2' : x p 0 * r1 + x p 1 * r2 + x p 2 * r3 = 0 := (mul_eq_zero.1 (by linear_combination d2 : b * (x p 0 * r1 + x p 1 * r2 + x p 2 * r3) = 0)).resolve_left b0
  have s0 : s * u ≠ 0 ∨ s * v ≠ 0 ∨ s * w ≠ 0 := by
    by_contra k; push Not at k
    exact n ⟨by linear_combination a * b * (e1 + k.1), by linear_combination a * b * (e2 + k.2.1), by linear_combination a * b * (e3 + k.2.2)⟩
  refine ⟨?_, fun k => by simp [k] at s0⟩
  have m1 : x p 1 * (s * w) = x p 2 * (s * v) := by rw [← e2, ← e3]; linear_combination -r1 * d1' + q1 * d2'
  have m2 : x p 2 * (s * u) = x p 0 * (s * w) := by rw [← e1, ← e3]; linear_combination -r2 * d1' + q2 * d2'
  have m3 : x p 0 * (s * v) = x p 1 * (s * u) := by rw [← e1, ← e2]; linear_combination -r3 * d1' + q3 * d2'
  have p0 : ¬ (x p 0 = 0 ∧ x p 1 = 0 ∧ x p 2 = 0) := fun ⟨k1, k2, k3⟩ => H.1 p (ext3 k1 k2 k3)
  have fin : ∀ t : ℝ, x p 0 = t * (s * u) → x p 1 = t * (s * v) → x p 2 = t * (s * w) → On (x p) u v w := fun t h1 h2 h3 => by
    refine ⟨t * s, fun k => p0 ⟨?_, ?_, ?_⟩, by rw [h1]; ring, by rw [h2]; ring, by rw [h3]; ring⟩
    · rw [h1]; linear_combination u * k
    · rw [h2]; linear_combination v * k
    · rw [h3]; linear_combination w * k
  rcases s0 with k | k | k
  · exact fin (x p 0 / (s * u)) (div_mul_cancel₀ _ k).symm (by rw [div_mul_eq_mul_div, eq_div_iff k]; exact m3.symm) (by rw [div_mul_eq_mul_div, eq_div_iff k]; exact m2)
  · exact fin (x p 1 / (s * v)) (by rw [div_mul_eq_mul_div, eq_div_iff k]; exact m3) (div_mul_cancel₀ _ k).symm (by rw [div_mul_eq_mul_div, eq_div_iff k]; exact m1.symm)
  · exact fin (x p 2 / (s * w)) (by rw [div_mul_eq_mul_div, eq_div_iff k]; exact m2.symm) (by rw [div_mul_eq_mul_div, eq_div_iff k]; exact m1) (div_mul_cancel₀ _ k).symm

theorem sign_of {r : ℝ} (r0 : r ≠ 0) : ∃ s : ℝ, s * s = 1 ∧ 0 < s * r := by
  rcases lt_or_gt_of_ne r0 with k | k
  · exact ⟨-1, by norm_num, by linarith⟩
  · exact ⟨1, by norm_num, by linarith⟩

/-- An isometry that puts a basis along the axes, with signs. -/
theorem axes (hx : RealRays x) {i j k : ι} (ij : ⟪x i, x j⟫_ℝ = 0) (ik : ⟪x i, x k⟫_ℝ = 0) (jk : ⟪x j, x k⟫_ℝ = 0) {s t : ℝ} (hs : s * s = 1) (ht : t * t = 1) :
    ∃ φ : E ≃ₗᵢ[ℝ] E, ∀ v, φ v 0 = ‖x i‖⁻¹ * ⟪x i, v⟫_ℝ ∧ φ v 1 = s * (‖x j‖⁻¹ * ⟪x j, v⟫_ℝ) ∧ φ v 2 = t * (‖x k‖⁻¹ * ⟪x k, v⟫_ℝ) := by
  have n : ∀ v, ‖x v‖ ≠ 0 := fun v => norm_ne_zero_iff.2 (hx.1 v)
  let e : Fin 3 → E := ![‖x i‖⁻¹ • x i, (s * ‖x j‖⁻¹) • x j, (t * ‖x k‖⁻¹) • x k]
  have on : Orthonormal ℝ e := by
    have ji := (real_inner_comm (x i) (x j)).trans ij; have ki := (real_inner_comm (x i) (x k)).trans ik; have kj := (real_inner_comm (x j) (x k)).trans jk
    have ab : ∀ s : ℝ, s * s = 1 → |s| = 1 := fun s h => by rcases mul_self_eq_one_iff.1 h with rfl | rfl <;> simp
    have nn : ∀ (s : ℝ) (v), s * s = 1 → ‖(s * ‖x v‖⁻¹) • x v‖ = 1 := fun s v h => by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, ab s h, one_mul, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)), inv_mul_cancel₀ (n v)]
    refine ⟨fun p => ?_, fun p q pq => ?_⟩
    · fin_cases p
      · simpa [e] using nn 1 i (by norm_num)
      · exact nn s j hs
      · exact nn t k ht
    · fin_cases p <;> fin_cases q <;> first | exact absurd rfl pq | simp [e, real_inner_smul_left, real_inner_smul_right, ij, ik, jk, ji, ki, kj]
  let B : OrthonormalBasis (Fin 3) ℝ E := OrthonormalBasis.mk on (by rw [on.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [E])])
  have Be : ∀ p, B p = e p := fun p => by simp [B]
  refine ⟨B.repr, fun v => ⟨?_, ?_, ?_⟩⟩ <;> rw [OrthonormalBasis.repr_apply_apply, Be] <;> simp [e, real_inner_smul_left] <;> ring

/-- **The normal form.** -/
theorem normal (hx : RealRays x) {i j k p q : ι} (ij : ⟪x i, x j⟫_ℝ = 0) (ik : ⟪x i, x k⟫_ℝ = 0) (jk : ⟪x j, x k⟫_ℝ = 0) (pj : ⟪x p, x j⟫_ℝ = 0) (qk : ⟪x q, x k⟫_ℝ = 0) (pi : p ≠ i) (pk : p ≠ k) (qi : q ≠ i) (qj : q ≠ j) :
    ∃ (φ : E ≃ₗᵢ[ℝ] E) (a b : ℝ), 0 < a ∧ 0 < b ∧ On (φ (x i)) 1 0 0 ∧ On (φ (x j)) 0 1 0 ∧ On (φ (x k)) 0 0 1 ∧ On (φ (x p)) 1 0 a ∧ On (φ (x q)) 1 b 0 := by
  have ji := (real_inner_comm (x i) (x j)).trans ij; have ki := (real_inner_comm (x i) (x k)).trans ik; have kj := (real_inner_comm (x j) (x k)).trans jk
  have n : ∀ v, ‖x v‖⁻¹ ≠ 0 := fun v => inv_ne_zero (norm_ne_zero_iff.2 (hx.1 v))
  have m : ∀ v, ‖x v‖⁻¹ * ⟪x v, x v⟫_ℝ ≠ 0 := fun v => mul_ne_zero (n v) fun e => hx.1 v (inner_self_eq_zero.1 e)
  have sq := SevenAndThree.noSquare hx.1 hx.2
  have ne : ∀ {v w : ι}, ⟪x v, x w⟫_ℝ = 0 → (orthGraph x).Adj v w := fun {v w} h => ⟨fun e => by rw [e] at h; exact hx.1 w (inner_self_eq_zero.1 h), h⟩
  have jp := (real_inner_comm (x p) (x j)).trans pj; have kq := (real_inner_comm (x q) (x k)).trans qk
  have p1 : ⟪x i, x p⟫_ℝ ≠ 0 := fun h => pk (sq i j p k (ne ij).1 (ne h) (ne jp) (ne ik) (ne jk))
  have p2 : ⟪x k, x p⟫_ℝ ≠ 0 := fun h => pi (sq k j p i (ne kj).1 (ne h) (ne jp) (ne ki) (ne ji))
  have q1 : ⟪x i, x q⟫_ℝ ≠ 0 := fun h => qj (sq i k q j (ne ik).1 (ne h) (ne kq) (ne ij) (ne kj))
  have q2 : ⟪x j, x q⟫_ℝ ≠ 0 := fun h => qi (sq j k q i (ne jk).1 (ne h) (ne kq) (ne ji) (ne ki))
  have r1 := mul_ne_zero (n i) p1; have r2 := mul_ne_zero (n i) q1
  obtain ⟨t, t1, ta⟩ := sign_of (div_ne_zero (mul_ne_zero (n k) p2) r1)
  obtain ⟨s, s1, sb⟩ := sign_of (div_ne_zero (mul_ne_zero (n j) q2) r2)
  have t0 : t ≠ 0 := fun k => by rw [k] at t1; norm_num at t1
  have s0 : s ≠ 0 := fun k => by rw [k] at s1; norm_num at s1
  obtain ⟨φ, h⟩ := axes hx ij ik jk s1 t1
  have canc : ∀ s A B : ℝ, A ≠ 0 → s * B = A * (s * (B / A)) := fun s A B h => by field_simp
  refine ⟨φ, _, _, ta, sb, ⟨_, m i, ?_⟩, ⟨_, mul_ne_zero s0 (m j), ?_⟩, ⟨_, mul_ne_zero t0 (m k), ?_⟩, ⟨_, r1, ?_⟩, ⟨_, r2, ?_⟩⟩
  · obtain ⟨a, b, c⟩ := h (x i); rw [a, b, c, ji, ki]; exact ⟨by ring, by ring, by ring⟩
  · obtain ⟨a, b, c⟩ := h (x j); rw [a, b, c, ij, kj]; exact ⟨by ring, by ring, by ring⟩
  · obtain ⟨a, b, c⟩ := h (x k); rw [a, b, c, ik, jk]; exact ⟨by ring, by ring, by ring⟩
  · obtain ⟨a, b, c⟩ := h (x p); rw [a, b, c, jp]; exact ⟨by ring, by ring, canc _ _ _ r1⟩
  · obtain ⟨a, b, c⟩ := h (x q); rw [a, b, c, kq]; exact ⟨by ring, canc _ _ _ r2, by ring⟩

end
end ParityBlocks
