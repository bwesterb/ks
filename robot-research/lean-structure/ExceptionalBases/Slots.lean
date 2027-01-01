import ExceptionalBases.Rays
import OneFailure.Pairs

/-! # Two facts used inside the searches: the square test of 049zza, section 3, and the positions in 049zzc, sections 3 and 4 -/

open TriangleRules BowTies BalancedCuts
open Exchange.Examples (vec dot inner_vec)
open scoped InnerProductSpace

namespace ExceptionalBases

/-- The determinant of three whole vectors. -/
def det (p q r : ℤ × ℤ × ℤ) : ℤ := p.1 * (q.2.1 * r.2.2 - q.2.2 * r.2.1) - p.2.1 * (q.1 * r.2.2 - q.2.2 * r.1) + p.2.2 * (q.1 * r.2.1 - q.2.1 * r.1)

/-- The square of the determinant by scalar products. -/
theorem gram (p q r : ℤ × ℤ × ℤ) : det p q r ^ 2 = dot p p * (dot q q * dot r r - dot q r ^ 2) - dot p q * (dot p q * dot r r - dot q r * dot p r) + dot p r * (dot p q * dot q r - dot q q * dot p r) := by
  simp only [det, dot]; ring

/-- **The square test** (049zza, section 3, last shortcut): if three whole vectors `a`, `b`, `v` are at right angles to the three different slots of an orthogonal triple of whole vectors, then `det² - 4 (a·b)(a·v)(b·v)` is a square. -/
theorem slots_square {t₁ t₂ t₃ a b v : ℤ × ℤ × ℤ} (h₁ : t₁ ≠ (0, 0, 0)) (h₂ : t₂ ≠ (0, 0, 0)) (h₃ : t₃ ≠ (0, 0, 0)) (o₁₂ : dot t₁ t₂ = 0) (o₁₃ : dot t₁ t₃ = 0) (o₂₃ : dot t₂ t₃ = 0)
    (ha : dot a t₁ = 0) (hb : dot b t₂ = 0) (hv : dot v t₃ = 0) : ∃ m : ℤ, det a b v ^ 2 - 4 * (dot a b * dot a v * dot b v) = m ^ 2 := by
  have v1 : vec t₁ ≠ 0 := fun k => h₁ (vec_zero.1 k)
  have v2 : vec t₂ ≠ 0 := fun k => h₂ (vec_zero.1 k)
  have v3 : vec t₃ ≠ 0 := fun k => h₃ (vec_zero.1 k)
  have P : ∀ p q : ℤ × ℤ × ℤ, (dot p q : ℝ) = dot p t₁ * dot q t₁ / dot t₁ t₁ + dot p t₂ * dot q t₂ / dot t₂ t₂ + dot p t₃ * dot q t₃ / dot t₃ t₃ := fun p q => by
    have := OneFailure.parseval v1 v2 v3 (by rw [inner_vec, o₁₂, Int.cast_zero]) (by rw [inner_vec, o₁₃, Int.cast_zero]) (by rw [inner_vec, o₂₃, Int.cast_zero]) (vec p) (vec q)
    rw [real_inner_comm (vec q) (vec t₁), real_inner_comm (vec q) (vec t₂), real_inner_comm (vec q) (vec t₃)] at this
    simpa only [inner_vec] using this
  have n1 : (dot t₁ t₁ : ℝ) ≠ 0 := by rw [← inner_vec]; exact inner_self_ne_zero.2 v1
  have n2 : (dot t₂ t₂ : ℝ) ≠ 0 := by rw [← inner_vec]; exact inner_self_ne_zero.2 v2
  have n3 : (dot t₃ t₃ : ℝ) ≠ 0 := by rw [← inner_vec]; exact inner_self_ne_zero.2 v3
  have D : det t₁ t₂ t₃ ^ 2 = dot t₁ t₁ * dot t₂ t₂ * dot t₃ t₃ := by rw [gram, o₁₂, o₁₃, o₂₃]; ring
  have D0 : det t₁ t₂ t₃ ≠ 0 := fun k => by
    have : ((dot t₁ t₁ * dot t₂ t₂ * dot t₃ t₃ : ℤ) : ℝ) ≠ 0 := by push_cast; exact mul_ne_zero (mul_ne_zero n1 n2) n3
    rw [← D, k] at this; simp at this
  have key : det t₁ t₂ t₃ ^ 2 * (det a b v ^ 2 - 4 * (dot a b * dot a v * dot b v)) = (dot a t₂ * dot b t₃ * dot v t₁ - dot a t₃ * dot b t₁ * dot v t₂) ^ 2 := by
    rw [D, gram a b v]
    have : (((dot t₁ t₁ * dot t₂ t₂ * dot t₃ t₃) * (dot a a * (dot b b * dot v v - dot b v ^ 2) - dot a b * (dot a b * dot v v - dot b v * dot a v) + dot a v * (dot a b * dot b v - dot b b * dot a v) - 4 * (dot a b * dot a v * dot b v)) : ℤ) : ℝ)
        = ((dot a t₂ * dot b t₃ * dot v t₁ - dot a t₃ * dot b t₁ * dot v t₂) ^ 2 : ℤ) := by
      push_cast
      rw [P a a, P b b, P v v, P a b, P a v, P b v, ha, hb, hv]
      field_simp
      push_cast
      ring
    exact_mod_cast this
  have dv : det t₁ t₂ t₃ ∣ dot a t₂ * dot b t₃ * dot v t₁ - dot a t₃ * dot b t₁ * dot v t₂ := (Int.pow_dvd_pow_iff two_ne_zero).1 ⟨_, key.symm⟩
  obtain ⟨m, hm⟩ := dv
  refine ⟨m, mul_left_cancel₀ (pow_ne_zero 2 D0) ?_⟩
  rw [key, hm]; ring

/-- **The test can fail**: these three vectors do not fit three slots of any orthogonal triple of whole vectors. -/
theorem slots_control : ¬∃ m : ℤ, det (1, 1, 1) (1, 1, 0) (1, 0, 2) ^ 2 - 4 * (dot (1, 1, 1) (1, 1, 0) * dot (1, 1, 1) (1, 0, 2) * dot (1, 1, 0) (1, 0, 2)) = m ^ 2 := by
  rintro ⟨m, h⟩
  have := sq_nonneg m
  rw [← h] at this
  norm_num [det, dot] at this

variable {X t : Finset Ray}

/-- **049zzc, section 3**: a ray `a` on an exceptional base through `z` is not at a right angle to the support `p` of `z`, and `z` is the common normal of `a` and `p`. -/
theorem centre_cross {a z p : Ray} (h : IsBasis t) (n : ∀ v ∈ t, v ∉ Z) (ha : a ∈ t) (hz : z ∈ t) (az : a ≠ z) (hp : p ∈ Z) (o : Orth ray z p) : ¬Orth ray a p ∧ ∀ w, Orth ray w a → Orth ray w p → w = z :=
  ⟨fun k => n p (h.third ha hz az (orth_symm k) (orth_symm o)) hp, fun w h1 h2 => normal_unique rays (fun e : a = p => n a ha (e.symm ▸ hp)) h1 h2 (h.orth hz ha az.symm) o⟩

/-- **049zzc, section 4**: an exceptional base through `z` with a slot `y` at the support `p`: `y` is the common normal of `z` and `p`, and the third slot that of `z` and `y`. -/
theorem base_cross {x y z p : Ray} (h : Base ray z y x) (n : z ∉ Z) (hp : p ∈ Z) (o : Orth ray y p) : (∀ w, Orth ray w z → Orth ray w p → w = y) ∧ ∀ w, Orth ray w z → Orth ray w y → w = x :=
  ⟨fun _ h1 h2 => normal_unique rays (fun e : z = p => n (e.symm ▸ hp)) h1 h2 (orth_symm h.1) o, fun _ h1 h2 => normal_unique rays (rays.ne_of_orth h.1) h1 h2 (orth_symm h.2.1) (orth_symm h.2.2)⟩

end ExceptionalBases
