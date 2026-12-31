import FourLoose.Space

/-!
# Contacts of one base with other rays (section 3)

`Z i`, `i < n`: rays; `y 0, y 1, y 2`: a base, different from all of them.  Which of the rays can be at a right angle to which slot?
-/

open scoped InnerProductSpace
open TriangleRules

namespace FourLoose

/-- `n` different rays. -/
structure Rays (n : ℕ) (Z : ℕ → E) : Prop where
  ne : ∀ i < n, Z i ≠ 0
  np : ∀ i < n, ∀ j < n, i ≠ j → ∀ r : ℝ, Z j ≠ r • Z i

/-- A base `y` whose rays differ from the first `n` rays `Z`. -/
structure Off (n : ℕ) (Z : ℕ → E) (y : Fin 3 → E) : Prop where
  ne : ∀ j, y j ≠ 0
  orth : ∀ j k, j ≠ k → ⟪y j, y k⟫_ℝ = 0
  apart : ∀ i < n, ∀ j, ∀ r : ℝ, y j ≠ r • Z i

/-- The ray `i` is at a right angle to the slot `j`. -/
def con (Z : ℕ → E) (y : Fin 3 → E) (j : Fin 3) (i : ℕ) : Prop := ⟪Z i, y j⟫_ℝ = 0

lemma fin3_third : ∀ j k : Fin 3, j ≠ k → ∃ l, l ≠ j ∧ l ≠ k := by decide
lemma fin3_others : ∀ j : Fin 3, ∃ q r, j ≠ q ∧ j ≠ r ∧ q ≠ r := by decide

/-- Two rays have only one common perpendicular. -/
lemma square {a b p q : E} (a0 : a ≠ 0) (ab : ∀ r : ℝ, b ≠ r • a) (p0 : p ≠ 0) (q0 : q ≠ 0) (pa : ⟪p, a⟫_ℝ = 0) (pb : ⟪p, b⟫_ℝ = 0)
    (qa : ⟪q, a⟫_ℝ = 0) (qb : ⟪q, b⟫_ℝ = 0) : ∃ r : ℝ, q = r • p := by
  let e : Fin 3 → E := fun i => EuclideanSpace.single i 1
  have on : ∀ i j, i ≠ j → ⟪e i, e j⟫_ℝ = 0 := fun i j ij => by simp [e, EuclideanSpace.inner_single_left, ij]
  have ne : ∀ i, e i ≠ 0 := fun i => by simp [e]
  obtain ⟨L, hL, -⟩ := frame (ne 0) (ne 1) (ne 2) (on _ _ (by decide)) (on _ _ (by decide)) (on _ _ (by decide))
  have self : ∀ v, Par (L v) (L v) := fun v => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have l0 : ∀ {v}, v ≠ 0 → L v ≠ 0 := fun h => by simpa using h
  have ab' : ∀ r : ℝ, L b ≠ r • L a := fun r h => ab r (L.injective (by rw [h, map_smul]))
  obtain ⟨c, c0, hc⟩ := par_cross (l0 p0) (l0 a0) ab' (self a) (self b) (by rw [← hL]; exact pa) (by rw [← hL]; exact pb)
  obtain ⟨d, d0, hd⟩ := par_cross (l0 q0) (l0 a0) ab' (self a) (self b) (by rw [← hL]; exact qa) (by rw [← hL]; exact qb)
  exact ⟨d * c⁻¹, L.injective (by rw [map_smul, hc, hd, smul_smul, inv_mul_cancel_right₀ c0])⟩

section
variable {n : ℕ} {Z : ℕ → E} {y : Fin 3 → E}

/-- **Same slot**: two contacts have no common perpendicular among the rays. -/
lemma same_slot (hZ : Rays n Z) (hy : Off n Z y) {j : Fin 3} {i i' k : ℕ} (hi : i < n) (hi' : i' < n) (hk : k < n) (ne : i ≠ i')
    (h : con Z y j i) (h' : con Z y j i') (o : ⟪Z i, Z k⟫_ℝ = 0) (o' : ⟪Z i', Z k⟫_ℝ = 0) : False := by
  obtain ⟨r, hr⟩ := square (hZ.ne i hi) (hZ.np i hi i' hi' ne) (hZ.ne k hk) (hy.ne j) (by rw [real_inner_comm]; exact o)
    (by rw [real_inner_comm]; exact o') (by rw [real_inner_comm]; exact h) (by rw [real_inner_comm]; exact h')
  exact hy.apart k hk j r hr

/-- **Different slots**: the contacts are different and not at a right angle. -/
lemma diff_slot (hy : Off n Z y) {j k : Fin 3} (jk : j ≠ k) {i i' : ℕ} (hi : i < n) (hi' : i' < n) (Z0 : Z i ≠ 0) (Z0' : Z i' ≠ 0)
    (h : con Z y j i) (h' : con Z y k i') : i ≠ i' ∧ ⟪Z i, Z i'⟫_ℝ ≠ 0 := by
  have yy : ∀ r : ℝ, y k ≠ r • y j := fun r e => by
    have := hy.orth j k jk
    rw [e, inner_smul_right] at this
    rcases mul_eq_zero.1 this with h | h
    · exact hy.ne k (by rw [e, h, zero_smul])
    · exact hy.ne j (inner_self_eq_zero.1 h)
  constructor
  · rintro rfl
    obtain ⟨l, h1, h2⟩ : ∃ l : Fin 3, l ≠ j ∧ l ≠ k := fin3_third j k jk
    obtain ⟨r, hr⟩ := square (hy.ne j) yy Z0 (hy.ne l) h h' (hy.orth l j h1) (hy.orth l k h2)
    exact hy.apart i hi l r hr
  · intro o
    have np : ∀ r : ℝ, y k ≠ r • Z i := hy.apart i hi k
    obtain ⟨r, hr⟩ := square Z0 np Z0' (hy.ne j) (by rw [real_inner_comm]; exact o) h' (by rw [real_inner_comm]; exact h) (hy.orth j k jk)
    exact hy.apart i' hi' j r hr
end

/-! ### The equations -/

/-- The Gram determinant of three vectors, from their inner products. -/
def gram (aa bb cc ab bc ac : ℝ) : ℝ := aa * bb * cc + 2 * ab * bc * ac - aa * bc ^ 2 - bb * ac ^ 2 - cc * ab ^ 2

section
variable {y : Fin 3 → E} (y0 : ∀ j, y j ≠ 0) (yo : ∀ j k, j ≠ k → ⟪y j, y k⟫_ℝ = 0)
include y0 yo

/-- Coordinates along the base. -/
lemma along {p q r : Fin 3} (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) : ∃ L : E ≃ₗ[ℝ] V3, (∀ v w, ⟪v, w⟫_ℝ = dot3 (L v) (L w)) ∧
    (∀ v, ⟪v, y p⟫_ℝ = 0 → (L v).1 = 0) ∧ (∀ v, ⟪v, y q⟫_ℝ = 0 → (L v).2.1 = 0) ∧ (∀ v, ⟪v, y r⟫_ℝ = 0 → (L v).2.2 = 0) := by
  obtain ⟨L, hL, h1, h2, h3⟩ := frame (y0 p) (y0 q) (y0 r) (yo _ _ pq) (yo _ _ pr) (yo _ _ qr)
  refine ⟨L, hL, fun v h => ?_, fun v h => ?_, fun v h => ?_⟩
  · obtain ⟨c, c0, e⟩ := h1; rw [hL, e] at h; simpa [dot3, c0] using h
  · obtain ⟨c, c0, e⟩ := h2; rw [hL, e] at h; simpa [dot3, c0] using h
  · obtain ⟨c, c0, e⟩ := h3; rw [hL, e] at h; simpa [dot3, c0] using h

/-- **Three contacts in one slot.** -/
lemma three_one {j : Fin 3} {A B C : E} (a : ⟪A, y j⟫_ℝ = 0) (b : ⟪B, y j⟫_ℝ = 0) (c : ⟪C, y j⟫_ℝ = 0) :
    gram ⟪A, A⟫_ℝ ⟪B, B⟫_ℝ ⟪C, C⟫_ℝ ⟪A, B⟫_ℝ ⟪B, C⟫_ℝ ⟪A, C⟫_ℝ = 0 := by
  obtain ⟨q, r, h1, h2, h3⟩ : ∃ q r : Fin 3, j ≠ q ∧ j ≠ r ∧ q ≠ r := fin3_others j
  obtain ⟨L, hL, l1, -, -⟩ := along y0 yo h1 h2 h3
  simp only [hL, dot3, gram, l1 A a, l1 B b, l1 C c]; ring

/-- **Two and two contacts.** -/
lemma two_two {j k : Fin 3} (jk : j ≠ k) {A B C D : E} (a : ⟪A, y j⟫_ℝ = 0) (b : ⟪B, y j⟫_ℝ = 0) (c : ⟪C, y k⟫_ℝ = 0) (d : ⟪D, y k⟫_ℝ = 0) :
    ⟪A, C⟫_ℝ * ⟪B, D⟫_ℝ - ⟪A, D⟫_ℝ * ⟪B, C⟫_ℝ = 0 := by
  obtain ⟨r, h2, h3⟩ : ∃ r : Fin 3, j ≠ r ∧ k ≠ r := (fin3_third j k jk).imp fun r h => ⟨h.1.symm, h.2.symm⟩
  obtain ⟨L, hL, l1, l2, -⟩ := along y0 yo jk h2 h3
  simp only [hL, dot3, l1 A a, l1 B b, l2 C c, l2 D d]; ring

/-- **Two contacts, one and one.** -/
lemma two_one_one {j k l : Fin 3} (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) {A B C D : E} (a : ⟪A, y j⟫_ℝ = 0) (b : ⟪B, y j⟫_ℝ = 0) (c : ⟪C, y k⟫_ℝ = 0)
    (d : ⟪D, y l⟫_ℝ = 0) :
    ⟪A, A⟫_ℝ * ⟪B, C⟫_ℝ * ⟪B, D⟫_ℝ - ⟪A, B⟫_ℝ * (⟪A, C⟫_ℝ * ⟪B, D⟫_ℝ + ⟪A, D⟫_ℝ * ⟪B, C⟫_ℝ) + ⟪B, B⟫_ℝ * ⟪A, C⟫_ℝ * ⟪A, D⟫_ℝ = 0 := by
  obtain ⟨L, hL, l1, l2, l3⟩ := along y0 yo jk jl kl
  simp only [hL, dot3, l1 A a, l1 B b, l2 C c, l3 D d]; ring

/-- **One contact in every slot**: an inequality. -/
lemma one_one_one {j k l : Fin 3} (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) {A B C : E} (a : ⟪A, y j⟫_ℝ = 0) (b : ⟪B, y k⟫_ℝ = 0) (c : ⟪C, y l⟫_ℝ = 0) :
    0 ≤ gram ⟪A, A⟫_ℝ ⟪B, B⟫_ℝ ⟪C, C⟫_ℝ ⟪A, B⟫_ℝ ⟪B, C⟫_ℝ ⟪A, C⟫_ℝ - 4 * ⟪A, B⟫_ℝ * ⟪B, C⟫_ℝ * ⟪A, C⟫_ℝ := by
  obtain ⟨L, hL, l1, l2, l3⟩ := along y0 yo jk jl kl
  simp only [hL, dot3, gram, l1 A a, l2 B b, l3 C c]
  have : 0 ≤ ((L A).2.1 * (L B).2.2 * (L C).1 - (L A).2.2 * (L B).1 * (L C).2.1) ^ 2 := sq_nonneg _
  nlinarith [this]
end

end FourLoose
