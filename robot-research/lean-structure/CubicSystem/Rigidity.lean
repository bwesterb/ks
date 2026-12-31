import CubicSystem.System
import CosineField.General

/-!
# Rigidity (section 3), by hand

`K` is any field, `X` a placement of the 39 names in `K³` with the coordinate axes at `e₀ e₁ e₂` and right angles at the 75
pairs of `core`.  Then, after changing the signs of coordinates, `X` is `model a` with `a³ = 2`, up to factors.
-/

open scoped InnerProductSpace
open TriangleRules CosineField RealEmbeddings

namespace CubicSystem

theorem sum3 {K : Type*} [AddCommMonoid K] (f : Fin 3 → K) (i : Fin 3) : ∑ j, f j = f i + f (i + 1) + f (i + 2) := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · rfl
  · show _ = f 1 + f 2 + f 0; abel
  · show _ = f 2 + f 0 + f 1; abel

theorem idx (i : Fin 3) : i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 := by revert i; decide

theorem ne1 (i : Fin 3) : i + 1 ≠ i ∧ i + 2 ≠ i ∧ i ≠ i + 1 := by revert i; decide

theorem cover (i j : Fin 3) : j = i ∨ j = i + 1 ∨ j = i + 2 := by revert i j; decide

theorem cover2 {i i' : Fin 3} (h : i ≠ i') (j : Fin 3) : j = i + 1 ∨ j = i + 2 ∨ j = i' + 1 ∨ j = i' + 2 := by
  revert i i' j; decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem core_plane : ∀ i : Fin 3, (e i, p i) ∈ core ∧ (e i, P i) ∈ core ∧ (e i, q i) ∈ core ∧ (e i, Q i) ∈ core ∧
    (e i, r i) ∈ core ∧ (e i, R i) ∈ core ∧ (e i, s i) ∈ core ∧ (p i, P i) ∈ core ∧ (q i, Q i) ∈ core ∧ (r i, R i) ∈ core := by
  decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem core_inner : ∀ i : Fin 3, (A i, p i) ∈ core ∧ (A i, q (i + 1)) ∈ core ∧ (A i, p (i + 2)) ∈ core ∧
    (B i, P (i + 1)) ∈ core ∧ (B i, Q (i + 2)) ∈ core ∧ (C i, r i) ∈ core ∧ (C i, s (i + 2)) ∈ core ∧ (D i, p i) ∈ core ∧
    (D i, s (i + 1)) ∈ core ∧ (D i, P (i + 2)) ∈ core ∧ (E' i, q i) ∈ core ∧ (E' i, Q (i + 1)) ∈ core := by
  decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem core_rest : (C 0, R 1) ∈ core ∧ (C 1, R 2) ∈ core ∧ (E' 0, s 2) ∈ core ∧ (E' 2, s 1) ∈ core ∧ (D 0, E' 2) ∈ core ∧
    (A 0, C 1) ∈ core := by decide +kernel

section Field
variable {K : Type*} [Field K] {X : Ray → Fin 3 → K}

namespace Places

theorem orth' (h : Places X) {v w : Ray} (a : (v, w) ∈ core) (i : Fin 3) :
    X v i * X w i + X v (i + 1) * X w (i + 1) + X v (i + 2) * X w (i + 2) = 0 := by
  rw [← sum3 (fun j => X v j * X w j) i]; exact h.orth _ a

theorem ne0 (h : Places X) (v : Ray) : X v ≠ 0 := by
  obtain ⟨w, hw⟩ := exists_ne v
  intro e; exact h.not_parallel w v hw 0 (by rw [e, zero_smul])

theorem axis_ne (h : Places X) (i : Fin 3) : X (e i) i ≠ 0 := by
  intro z; apply h.ne0 (e i); ext j
  by_cases ji : j = i
  · rw [ji, z]; rfl
  · rw [h.axes i j ji]; rfl

/-- A ray with two zero coordinates is an axis. -/
theorem two_ne (h : Places X) {v : Ray} {i : Fin 3} (hv : v ≠ e i) (z : X v (i + 1) = 0) (z' : X v (i + 2) = 0) : False := by
  refine h.not_parallel (e i) v hv.symm (X v i / X (e i) i) ?_
  ext j
  rcases cover i j with rfl | rfl | rfl
  · simp [div_mul_cancel₀ _ (h.axis_ne _)]
  · rw [Pi.smul_apply, h.axes i _ (ne1 i).1, z, smul_zero]
  · rw [Pi.smul_apply, h.axes i _ (ne1 i).2.1, z', smul_zero]

/-- A ray of plane `i` that is no axis: coordinate `i` is 0, the two others are not. -/
theorem plane (h : Places X) {i : Fin 3} {u : Ray} (a : (e i, u) ∈ core) (hu : u.1 ≠ 0) :
    X u i = 0 ∧ X u (i + 1) ≠ 0 ∧ X u (i + 2) ≠ 0 := by
  have ne : ∀ j, u ≠ e j := by rintro j rfl; exact hu rfl
  have z : X u i = 0 := by
    have o := h.orth' a i
    rw [h.axes i (i + 1) (ne1 i).1, h.axes i (i + 2) (ne1 i).2.1] at o
    simpa [h.axis_ne i] using o
  obtain ⟨h1, h2, h3, h4⟩ := idx i
  exact ⟨z, fun z1 => h.two_ne (i := i + 2) (ne _) (by rw [h3]; exact z) (by rw [h4]; exact z1),
    fun z2 => h.two_ne (i := i + 1) (ne _) (by rw [h1]; exact z2) (by rw [h2]; exact z)⟩

end Places

/-- The ratio `L_i(x) = x_{i+1}/x_{i+2}` that a contact with the ray `u` of plane `i` fixes. -/
def sl (X : Ray → Fin 3 → K) (u : Ray) (i : Fin 3) : K := -X u (i + 2) / X u (i + 1)

namespace Places

/-- A contact with a ray of plane `i` fixes the ratio of the coordinates `i+1`, `i+2`. -/
theorem contact (h : Places X) {i : Fin 3} {x u : Ray} (a : (e i, u) ∈ core) (hu : u.1 ≠ 0) (o : (x, u) ∈ core) :
    X x (i + 1) = sl X u i * X x (i + 2) := by
  obtain ⟨z, n1, n2⟩ := h.plane a hu
  have := h.orth' o i
  rw [z] at this
  rw [sl]; field_simp
  linear_combination this

theorem sl_ne (h : Places X) {i : Fin 3} {u : Ray} (a : (e i, u) ∈ core) (hu : u.1 ≠ 0) : sl X u i ≠ 0 := by
  obtain ⟨z, n1, n2⟩ := h.plane a hu
  exact div_ne_zero (neg_ne_zero.2 n2) n1

/-- Two orthogonal rays of one plane: the second ratio is `-1/α`. -/
theorem partner (h : Places X) {i : Fin 3} {u w : Ray} (a : (e i, u) ∈ core) (hu : u.1 ≠ 0) (a' : (e i, w) ∈ core) (hw : w.1 ≠ 0)
    (o : (u, w) ∈ core) : sl X u i * sl X w i = -1 := by
  obtain ⟨z, n1, n2⟩ := h.plane a hu
  obtain ⟨z', n1', n2'⟩ := h.plane a' hw
  have := h.orth' o i
  rw [z] at this
  rw [sl, sl]; field_simp
  linear_combination this

/-- Contacts in two planes: all coordinates are nonzero. -/
theorem interior (h : Places X) {i i' : Fin 3} (ii : i ≠ i') {x u u' : Ray} (hx : ∀ j, x ≠ e j) (a : (e i, u) ∈ core) (hu : u.1 ≠ 0)
    (o : (x, u) ∈ core) (a' : (e i', u') ∈ core) (hu' : u'.1 ≠ 0) (o' : (x, u') ∈ core) : ∀ j, X x j ≠ 0 := by
  have key : ∀ {i u}, (e i, u) ∈ core → u.1 ≠ 0 → (x, u) ∈ core → X x (i + 1) ≠ 0 ∧ X x (i + 2) ≠ 0 := by
    intro i u a hu o
    have c := h.contact a hu o
    have n := h.sl_ne a hu
    have z2 : X x (i + 2) ≠ 0 := fun z => h.two_ne (hx i) (by rw [c, z, mul_zero]) z
    exact ⟨by rw [c]; exact mul_ne_zero n z2, z2⟩
  intro j
  rcases cover2 ii j with rfl | rfl | rfl | rfl
  · exact (key a hu o).1
  · exact (key a hu o).2
  · exact (key a' hu' o').1
  · exact (key a' hu' o').2

/-- **The product rule.** -/
theorem product (h : Places X) {i : Fin 3} {x u u' u'' : Ray} (hx : ∀ j, x ≠ e j) (a : (e i, u) ∈ core) (hu : u.1 ≠ 0)
    (o : (x, u) ∈ core) (a' : (e (i + 1), u') ∈ core) (hu' : u'.1 ≠ 0) (o' : (x, u') ∈ core) (a'' : (e (i + 2), u'') ∈ core)
    (hu'' : u''.1 ≠ 0) (o'' : (x, u'') ∈ core) : sl X u i * sl X u' (i + 1) * sl X u'' (i + 2) = 1 := by
  have n := h.interior (i := i) (i' := i + 1) (ne1 i).2.2 hx a hu o a' hu' o'
  obtain ⟨h1, h2, h3, h4⟩ := idx i
  have c := h.contact a hu o
  have c' := h.contact a' hu' o'
  have c'' := h.contact a'' hu'' o''
  rw [h1, h2] at c'
  rw [h3, h4] at c''
  apply mul_right_cancel₀ (n (i + 2))
  calc _ = sl X u' (i + 1) * (sl X u'' (i + 2) * (sl X u i * X x (i + 2))) := by ring
    _ = _ := by rw [← c, ← c'', ← c', one_mul]

variable (h : Places X)
include h

theorem eqA (i : Fin 3) : sl X (p i) i * sl X (q (i + 1)) (i + 1) * sl X (p (i + 2)) (i + 2) = 1 :=
  h.product (x := A i) (by simp) (core_plane i).1 (by simp) (core_inner i).1 (core_plane (i + 1)).2.2.1 (by simp) (core_inner i).2.1
    (core_plane (i + 2)).1 (by simp) (core_inner i).2.2.1

theorem eqD (i : Fin 3) : sl X (p i) i * sl X (s (i + 1)) (i + 1) = -sl X (p (i + 2)) (i + 2) := by
  obtain ⟨-, -, -, -, -, -, -, c1, c2, c3, -⟩ := core_inner i
  obtain ⟨a1, a2, -, -, -, -, -, a3, -⟩ := core_plane (i + 2)
  have := h.product (x := D i) (by simp) (core_plane i).1 (by simp) c1 (core_plane (i + 1)).2.2.2.2.2.2.1 (by simp) c2 a2 (by simp) c3
  have pr := h.partner a1 (by simp) a2 (by simp) a3
  linear_combination -sl X (p (i + 2)) (i + 2) * this + sl X (p i) i * sl X (s (i + 1)) (i + 1) * pr

theorem eqE {i : Fin 3} (o : (E' i, s (i + 2)) ∈ core) : sl X (q i) i * sl X (s (i + 2)) (i + 2) = -sl X (q (i + 1)) (i + 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, c1, c2⟩ := core_inner i
  obtain ⟨-, -, a1, a2, -, -, -, -, a3, -⟩ := core_plane (i + 1)
  have := h.product (x := E' i) (by simp) (core_plane i).2.2.1 (by simp) c1 a2 (by simp) c2 (core_plane (i + 2)).2.2.2.2.2.2.1 (by simp) o
  have pr := h.partner a1 (by simp) a2 (by simp) a3
  linear_combination -sl X (q (i + 1)) (i + 1) * this + sl X (q i) i * sl X (s (i + 2)) (i + 2) * pr

theorem eqC {i : Fin 3} (o : (C i, R (i + 1)) ∈ core) : sl X (r i) i * sl X (s (i + 2)) (i + 2) = -sl X (r (i + 1)) (i + 1) := by
  obtain ⟨-, -, -, -, -, c1, c2, -⟩ := core_inner i
  obtain ⟨-, -, -, -, a1, a2, -, -, -, a3⟩ := core_plane (i + 1)
  have := h.product (x := C i) (by simp) (core_plane i).2.2.2.2.1 (by simp) c1 a2 (by simp) o (core_plane (i + 2)).2.2.2.2.2.2.1 (by simp) c2
  have pr := h.partner a1 (by simp) a2 (by simp) a3
  linear_combination -sl X (r (i + 1)) (i + 1) * this + sl X (r i) i * sl X (s (i + 2)) (i + 2) * pr

/-- **All `α_i²` are equal.** -/
theorem alpha_sq : sl X (p 1) 1 ^ 2 = sl X (p 0) 0 ^ 2 ∧ sl X (p 2) 2 ^ 2 = sl X (p 0) 0 ^ 2 := by
  have A0 : sl X (p 0) 0 * sl X (q 1) 1 * sl X (p 2) 2 = 1 := h.eqA 0
  have A1 : sl X (p 1) 1 * sl X (q 2) 2 * sl X (p 0) 0 = 1 := h.eqA 1
  have A2 : sl X (p 2) 2 * sl X (q 0) 0 * sl X (p 1) 1 = 1 := h.eqA 2
  have D0 : sl X (p 0) 0 * sl X (s 1) 1 = -sl X (p 2) 2 := h.eqD 0
  have D1 : sl X (p 1) 1 * sl X (s 2) 2 = -sl X (p 0) 0 := h.eqD 1
  have E0 : sl X (q 0) 0 * sl X (s 2) 2 = -sl X (q 1) 1 := h.eqE (i := 0) core_rest.2.2.1
  have E2 : sl X (q 2) 2 * sl X (s 1) 1 = -sl X (q 0) 0 := h.eqE (i := 2) core_rest.2.2.2.1
  generalize sl X (p 0) 0 = a0 at *
  generalize sl X (p 1) 1 = a1 at *
  generalize sl X (p 2) 2 = a2 at *
  generalize sl X (q 0) 0 = b0 at *
  generalize sl X (q 1) 1 = b1 at *
  generalize sl X (q 2) 2 = b2 at *
  have k : b0 * a0 = a1 * b1 := by linear_combination b0 * D1 - a1 * E0
  have l : b2 * a2 = a0 * b0 := by linear_combination b2 * D0 - a0 * E2
  constructor
  · linear_combination -(a0 * a1 * a2) * k + a0 ^ 2 * A2 - a1 ^ 2 * A0
  · linear_combination (a0 * a1 * a2) * l + a0 ^ 2 * A2 - a2 ^ 2 * A1

/-- **Change the signs of coordinates.** -/
theorem reflect {σ : Fin 3 → K} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) : Places fun v j => σ j * X v j := by
  have sq : ∀ i, σ i * σ i = 1 := fun i => by rcases hσ i with e | e <;> rw [e] <;> ring
  refine ⟨fun i j ij => by rw [h.axes i j ij, mul_zero], fun v w vw a e => h.not_parallel v w vw a ?_, fun a ha => ?_⟩
  · ext j
    have := congrFun e j
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination σ j * this + (-X w j + a * X v j) * sq j
  · rw [← h.orth a ha]
    exact Finset.sum_congr rfl fun j _ => by linear_combination X a.1 j * X a.2 j * sq j

/-- All three `α_i` equal after a change of signs. -/
theorem exists_signs : ∃ σ : Fin 3 → K, (∀ i, σ i = 1 ∨ σ i = -1) ∧ ∃ a, ∀ i, sl (fun v j => σ j * X v j) (p i) i = a := by
  obtain ⟨h1, h2⟩ := h.alpha_sq
  have g : ∀ σ : Fin 3 → K, (∀ i, σ i = 1 ∨ σ i = -1) → ∀ i,
      sl (fun v j => σ j * X v j) (p i) i = σ (i + 1) * σ (i + 2) * sl X (p i) i := by
    intro σ hσ i
    have n : σ (i + 1) ≠ 0 := by rcases hσ (i + 1) with e | e <;> rw [e] <;> simp
    have sq : σ (i + 1) * σ (i + 1) = 1 := by rcases hσ (i + 1) with e | e <;> rw [e] <;> ring
    have n1 := (h.plane (core_plane i).1 (by simp)).2.1
    simp only [sl]; field_simp
    linear_combination X (p i) (i + 2) * σ (i + 2) * sq
  have all : ∀ {f : Fin 3 → K}, f 0 = f 1 → f 0 = f 2 → ∀ i, f i = f 0 := by
    intro f h1 h2 i; fin_cases i
    · rfl
    · exact h1.symm
    · exact h2.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with e1 | e1 <;> rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with e2 | e2
  · refine ⟨![1, 1, 1], by intro i; fin_cases i <;> simp, _, all ?_ ?_⟩ <;>
      rw [g _ (by intro i; fin_cases i <;> simp), g _ (by intro i; fin_cases i <;> simp)] <;> simp [e1, e2]
  · refine ⟨![1, 1, -1], by intro i; fin_cases i <;> simp, _, all ?_ ?_⟩ <;>
      rw [g _ (by intro i; fin_cases i <;> simp), g _ (by intro i; fin_cases i <;> simp)] <;> simp [e1, e2]
  · refine ⟨![1, -1, 1], by intro i; fin_cases i <;> simp, _, all ?_ ?_⟩ <;>
      rw [g _ (by intro i; fin_cases i <;> simp), g _ (by intro i; fin_cases i <;> simp)] <;> simp [e1, e2]
  · refine ⟨![1, -1, -1], by intro i; fin_cases i <;> simp, _, all ?_ ?_⟩ <;>
      rw [g _ (by intro i; fin_cases i <;> simp), g _ (by intro i; fin_cases i <;> simp)] <;> simp [e1, e2]

end Places

theorem model_at (a : K) (k : Fin 13) (i m : Fin 3) : model a (k, i) (i + m) = val a (seed k m) := by simp [model, coef]

/-- Compare a ray with the model in the coordinates `i, i+1, i+2`. -/
theorem fits {a c : K} {k : Fin 13} {i : Fin 3} (h0 : X (k, i) i = c * val a (seed k 0)) (h1 : X (k, i) (i + 1) = c * val a (seed k 1))
    (h2 : X (k, i) (i + 2) = c * val a (seed k 2)) (j : Fin 3) : X (k, i) j = c * model a (k, i) j := by
  rcases cover i j with rfl | rfl | rfl
  · have := model_at a k j 0
    rw [add_zero] at this
    rw [h0, this]
  · rw [h1, model_at]
  · rw [h2, model_at]

namespace Places

/-- **The case of equal `α_i = a`.** -/
theorem normal (h : Places X) {a : K} (ha : ∀ i, sl X (p i) i = a) :
    a ^ 3 = 2 ∧ ∀ v, ∃ c, c ≠ 0 ∧ ∀ j, X v j = c * model a v j := by
  have a0 : a ≠ 0 := ha 0 ▸ h.sl_ne (core_plane 0).1 (by simp)
  have beta : ∀ i, sl X (q i) i * a ^ 2 = 1 := by
    intro i
    have := h.eqA (i + 2)
    obtain ⟨h1, h2, h3, h4⟩ := idx i
    rw [h3, h4, ha, ha] at this
    linear_combination this
  have delta : ∀ i, sl X (s i) i = -1 := by
    intro i
    have := h.eqD (i + 2)
    obtain ⟨h1, h2, h3, h4⟩ := idx i
    rw [h3, h4, ha, ha] at this
    exact mul_left_cancel₀ a0 (by rw [this]; ring)
  obtain ⟨b, gam⟩ : ∃ b, ∀ i, sl X (r i) i = b := by
    have c0 := h.eqC (i := 0) core_rest.1
    have c1 := h.eqC (i := 1) core_rest.2.1
    rw [delta] at c0 c1
    have c0' : sl X (r 1) 1 = sl X (r 0) 0 := by
      have : sl X (r 0) 0 * -1 = -sl X (r 1) 1 := c0
      linear_combination this
    have c1' : sl X (r 2) 2 = sl X (r 1) 1 := by
      have : sl X (r 1) 1 * -1 = -sl X (r 2) 2 := c1
      linear_combination this
    exact ⟨sl X (r 0) 0, fun i => by fin_cases i; exacts [rfl, c0', c1'.trans c0']⟩
  have Pp : ∀ i, a * sl X (P i) i = -1 := fun i => by
    have := h.partner (core_plane i).1 (by simp) (core_plane i).2.1 (by simp) (core_plane i).2.2.2.2.2.2.2.1
    rwa [ha] at this
  have Qq : ∀ i, sl X (Q i) i = -a ^ 2 := fun i => by
    have := h.partner (core_plane i).2.2.1 (by simp) (core_plane i).2.2.2.1 (by simp) (core_plane i).2.2.2.2.2.2.2.2.1
    linear_combination a ^ 2 * this - sl X (Q i) i * beta i
  have Rr : ∀ i, b * sl X (R i) i = -1 := fun i => by
    have := h.partner (core_plane i).2.2.2.2.1 (by simp) (core_plane i).2.2.2.2.2.1 (by simp) (core_plane i).2.2.2.2.2.2.2.2.2
    rwa [gam] at this
  -- the interiors
  have fA : ∀ i, X (A i) i = X (A i) (i + 2) * a ^ 2 ∧ X (A i) (i + 1) = X (A i) (i + 2) * a := fun i => by
    obtain ⟨h1, h2, h3, h4⟩ := idx i
    have c := h.contact (core_plane i).1 (by simp) (core_inner i).1
    have c' := h.contact (core_plane (i + 1)).2.2.1 (by simp) (core_inner i).2.1
    rw [ha] at c; rw [h1, h2] at c'
    exact ⟨by linear_combination -a ^ 2 * c' - X (A i) i * beta (i + 1), by rw [c, mul_comm]⟩
  have fB : ∀ i, X (B i) i = X (B i) (i + 1) * -a ^ 2 ∧ X (B i) (i + 2) = X (B i) (i + 1) * a := fun i => by
    obtain ⟨h1, h2, h3, h4⟩ := idx i
    obtain ⟨-, -, -, o1, o2, -⟩ := core_inner i
    have c := h.contact (core_plane (i + 1)).2.1 (by simp) o1
    have c' := h.contact (core_plane (i + 2)).2.2.2.1 (by simp) o2
    rw [h1, h2] at c; rw [h3, h4, Qq] at c'
    refine ⟨by rw [c', mul_comm], mul_left_cancel₀ a0 ?_⟩
    linear_combination a * c + X (B i) i * Pp (i + 1) - c'
  have fC : ∀ i, X (C i) i = X (C i) (i + 2) * -b ∧ X (C i) (i + 1) = X (C i) (i + 2) * b := fun i => by
    obtain ⟨h1, h2, h3, h4⟩ := idx i
    obtain ⟨-, -, -, -, -, o1, o2, -⟩ := core_inner i
    have c := h.contact (core_plane i).2.2.2.2.1 (by simp) o1
    have c' := h.contact (core_plane (i + 2)).2.2.2.2.2.2.1 (by simp) o2
    rw [gam] at c; rw [h3, h4, delta] at c'
    exact ⟨by linear_combination c' - c, by rw [c, mul_comm]⟩
  have fD : ∀ i, X (D i) i = X (D i) (i + 2) * -1 ∧ X (D i) (i + 1) = X (D i) (i + 2) * a := fun i => by
    obtain ⟨h1, h2, h3, h4⟩ := idx i
    obtain ⟨-, -, -, -, -, -, -, o1, o2, -⟩ := core_inner i
    have c := h.contact (core_plane i).1 (by simp) o1
    have c' := h.contact (core_plane (i + 1)).2.2.2.2.2.2.1 (by simp) o2
    rw [ha] at c; rw [h1, h2, delta] at c'
    exact ⟨by linear_combination c', by rw [c, mul_comm]⟩
  have fE : ∀ i, X (E' i) i = X (E' i) (i + 1) * -1 ∧ X (E' i) (i + 2) = X (E' i) (i + 1) * a ^ 2 := fun i => by
    obtain ⟨h1, h2, h3, h4⟩ := idx i
    obtain ⟨-, -, -, -, -, -, -, -, -, -, o1, o2⟩ := core_inner i
    have c := h.contact (core_plane i).2.2.1 (by simp) o1
    have c' := h.contact (core_plane (i + 1)).2.2.2.1 (by simp) o2
    rw [h1, h2, Qq] at c'
    have k : X (E' i) (i + 2) = X (E' i) (i + 1) * a ^ 2 := by linear_combination -a ^ 2 * c - X (E' i) (i + 2) * beta i
    refine ⟨mul_left_cancel₀ (pow_ne_zero 2 a0) ?_, k⟩
    linear_combination c' - k
  -- the two right angles that fix `a` and `b`
  have ne : ∀ {v : Ray} {c m0 m1 m2 : K} {i : Fin 3}, X v i = c * m0 → X v (i + 1) = c * m1 → X v (i + 2) = c * m2 → c ≠ 0 := by
    rintro v c m0 m1 m2 i e0 e1 e2 rfl
    apply h.ne0 v; ext j
    rcases cover i j with rfl | rfl | rfl
    · rw [e0]; simp
    · rw [e1]; simp
    · rw [e2]; simp
  have nA := fun i => ne (fA i).1 (fA i).2 (mul_one _).symm
  have nB := fun i => ne (fB i).1 (mul_one _).symm (fB i).2
  have nC := fun i => ne (fC i).1 (fC i).2 (mul_one _).symm
  have nD := fun i => ne (fD i).1 (fD i).2 (mul_one _).symm
  have nE := fun i => ne (fE i).1 (mul_one _).symm (fE i).2
  have cube : a ^ 3 = 2 := by
    have o : X (D 0) 0 * X (E' 2) 0 + X (D 0) 1 * X (E' 2) 1 + X (D 0) 2 * X (E' 2) 2 = 0 := h.orth' core_rest.2.2.2.2.1 0
    have d1 : X (D 0) 0 = X (D 0) 2 * -1 := (fD 0).1
    have d2 : X (D 0) 1 = X (D 0) 2 * a := (fD 0).2
    have e1 : X (E' 2) 2 = X (E' 2) 0 * -1 := (fE 2).1
    have e2 : X (E' 2) 1 = X (E' 2) 0 * a ^ 2 := (fE 2).2
    have n1 : X (D 0) 2 ≠ 0 := nD 0
    have n2 : X (E' 2) 0 ≠ 0 := nE 2
    rw [d1, d2, e1, e2] at o
    apply mul_left_cancel₀ (mul_ne_zero n1 n2)
    linear_combination o
  have hb : b * (a - 1) = a ^ 2 := by
    have o : X (A 0) 0 * X (C 1) 0 + X (A 0) 1 * X (C 1) 1 + X (A 0) 2 * X (C 1) 2 = 0 := h.orth' core_rest.2.2.2.2.2 0
    have d1 : X (A 0) 0 = X (A 0) 2 * a ^ 2 := (fA 0).1
    have d2 : X (A 0) 1 = X (A 0) 2 * a := (fA 0).2
    have e1 : X (C 1) 1 = X (C 1) 0 * -b := (fC 1).1
    have e2 : X (C 1) 2 = X (C 1) 0 * b := (fC 1).2
    have n1 : X (A 0) 2 ≠ 0 := nA 0
    have n2 : X (C 1) 0 ≠ 0 := nC 1
    rw [d1, d2, e1, e2] at o
    apply mul_left_cancel₀ (mul_ne_zero n1 n2)
    linear_combination -o
  have a1 : a - 1 ≠ 0 := by
    intro z; rw [z, mul_zero] at hb
    exact a0 (pow_eq_zero_iff two_ne_zero |>.1 hb.symm)
  -- the rays of the planes
  have pl : ∀ {i : Fin 3} {u : Ray}, (e i, u) ∈ core → u.1 ≠ 0 →
      X u i = 0 ∧ X u (i + 1) ≠ 0 ∧ X u (i + 2) = -sl X u i * X u (i + 1) := by
    intro i u o hu
    obtain ⟨z, n1, n2⟩ := h.plane o hu
    exact ⟨z, n1, by rw [sl]; field_simp⟩
  refine ⟨cube, ?_⟩
  rintro ⟨k, i⟩
  have cp := core_plane i
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -⟩ := cp
  fin_cases k
  · refine ⟨_, h.axis_ne i, fits ?_ ?_ ?_⟩
    · simp [val, seed]
    · simpa [val, seed] using h.axes i (i + 1) (ne1 i).1
    · simpa [val, seed] using h.axes i (i + 2) (ne1 i).2.1
  · exact ⟨_, nA i, fits (by simpa [val, seed] using (fA i).1) (by simpa [val, seed] using (fA i).2) (by simp [val, seed])⟩
  · exact ⟨_, nB i, fits (by simpa [val, seed] using (fB i).1) (by simp [val, seed]) (by simpa [val, seed] using (fB i).2)⟩
  · have g1 := (fC i).1
    have g2 := (fC i).2
    refine ⟨X (C i) (i + 2) / (a - 1), div_ne_zero (nC i) a1, fits ?_ ?_ ?_⟩
    · show X (C i) i = _
      simp [val, seed]; field_simp; linear_combination (a - 1) * g1 - X (C i) (i + 2) * hb
    · show X (C i) (i + 1) = _
      simp [val, seed]; field_simp; linear_combination (a - 1) * g2 + X (C i) (i + 2) * hb
    · show X (C i) (i + 2) = _
      simp [val, seed]; field_simp; ring
  · exact ⟨_, nD i, fits (by simpa [val, seed] using (fD i).1) (by simpa [val, seed] using (fD i).2) (by simp [val, seed])⟩
  · exact ⟨_, nE i, fits (by simpa [val, seed] using (fE i).1) (by simp [val, seed]) (by simpa [val, seed] using (fE i).2)⟩
  · obtain ⟨z, n1, g⟩ := pl o1 (by simp)
    rw [ha] at g
    exact ⟨_, n1, fits (by simpa [val, seed] using z) (by simp [val, seed]) (by simp [val, seed]; linear_combination g)⟩
  · obtain ⟨z, n1, g⟩ := pl o2 (by simp)
    refine ⟨X (P i) (i + 1) / a, div_ne_zero n1 a0, fits (by simpa [val, seed] using z) ?_ ?_⟩
    · show X (P i) (i + 1) = _
      simp [val, seed]; field_simp
    · show X (P i) (i + 2) = _
      simp [val, seed]; field_simp; linear_combination a * g - X (P i) (i + 1) * Pp i
  · obtain ⟨z, n1, g⟩ := pl o3 (by simp)
    refine ⟨X (q i) (i + 1) / a ^ 2, div_ne_zero n1 (pow_ne_zero 2 a0), fits (by simpa [val, seed] using z) ?_ ?_⟩
    · show X (q i) (i + 1) = _
      simp [val, seed]; field_simp
    · show X (q i) (i + 2) = _
      simp [val, seed]; field_simp; linear_combination a ^ 2 * g - X (q i) (i + 1) * beta i
  · obtain ⟨z, n1, g⟩ := pl o4 (by simp)
    rw [Qq] at g
    exact ⟨_, n1, fits (by simpa [val, seed] using z) (by simp [val, seed]) (by simp [val, seed]; linear_combination g)⟩
  · obtain ⟨z, n1, g⟩ := pl o5 (by simp)
    rw [gam] at g
    refine ⟨X (r i) (i + 1) / (a - 1), div_ne_zero n1 a1, fits (by simpa [val, seed] using z) ?_ ?_⟩
    · show X (r i) (i + 1) = _
      simp [val, seed]; field_simp; ring
    · show X (r i) (i + 2) = _
      simp [val, seed]; field_simp; linear_combination (a - 1) * g - X (r i) (i + 1) * hb
  · obtain ⟨z, n1, g⟩ := pl o6 (by simp)
    refine ⟨X (R i) (i + 1) / a ^ 2, div_ne_zero n1 (pow_ne_zero 2 a0), fits (by simpa [val, seed] using z) ?_ ?_⟩
    · show X (R i) (i + 1) = _
      simp [val, seed]; field_simp
    · show X (R i) (i + 2) = _
      simp [val, seed]; field_simp
      linear_combination a ^ 2 * g - (a - 1) * X (R i) (i + 1) * Rr i + sl X (R i) i * X (R i) (i + 1) * hb
  · obtain ⟨z, n1, g⟩ := pl o7 (by simp)
    rw [delta] at g
    exact ⟨_, n1, fits (by simpa [val, seed] using z) (by simp [val, seed]) (by simp [val, seed]; linear_combination g)⟩

/-- **All placements over a field**: up to signs of the coordinates and factors, `X` is the model at a cube root of 2. -/
theorem classify (h : Places X) : ∃ a : K, a ^ 3 = 2 ∧ ∃ σ : Fin 3 → K, (∀ i, σ i = 1 ∨ σ i = -1) ∧
    ∀ v, ∃ c, c ≠ 0 ∧ ∀ j, X v j = c * (σ j * model a v j) := by
  obtain ⟨σ, hσ, a, ha⟩ := h.exists_signs
  obtain ⟨h1, h2⟩ := (h.reflect hσ).normal ha
  refine ⟨a, h1, σ, hσ, fun v => ?_⟩
  obtain ⟨c, hc, e⟩ := h2 v
  refine ⟨c, hc, fun j => ?_⟩
  have sq : σ j * σ j = 1 := by rcases hσ j with e | e <;> rw [e] <;> ring
  linear_combination σ j * e j - X v j * sq

end Places

/-- Conversely the model at any cube root of 2 is a placement (characteristic 0). -/
theorem places_model [CharZero K] {a : K} (h : a ^ 3 = 2) : Places (model a) where
  axes := by
    intro i j ij
    have : coef (e i) j = 0 := by revert i j; decide +kernel
    rw [model, this, val_zero]
  not_parallel := model_not_parallel h
  orth := fun x hx => (model_orth h (core_sub.2 x hx).ne).2 (core_sub.2 x hx)

/-- **Over a field of characteristic 0 the 39 rays can be placed with axes `e₀ e₁ e₂` exactly if 2 is a cube.** -/
theorem placeable_iff [CharZero K] : (∃ X : Ray → Fin 3 → K, Places X) ↔ ∃ a : K, a ^ 3 = 2 :=
  ⟨fun ⟨_, h⟩ => let ⟨a, ha, _⟩ := h.classify; ⟨a, ha⟩, fun ⟨_, h⟩ => ⟨_, places_model h⟩⟩

end Field

/-! ### Euclidean space -/

/-- **Rigidity from 75 right angles.**  Any 39 vectors on different lines with right angles at the 75 pairs `core` (more are
allowed) are the system `ray`, up to an isometry and factors. -/
theorem rigid_core {x' : Ray → E} (np : ∀ v w, v ≠ w → ∀ a : ℝ, x' w ≠ a • x' v) (orth : ∀ a ∈ core, ⟪x' a.1, x' a.2⟫_ℝ = 0) :
    Congruent ray x' := by
  have n0 : ∀ v, x' v ≠ 0 := fun v z => by
    obtain ⟨w, hw⟩ := exists_ne v
    exact np w v hw 0 (by rw [z, zero_smul])
  have ec : (e 0, e 1) ∈ core ∧ (e 0, e 2) ∈ core ∧ (e 1, e 2) ∈ core := by decide +kernel
  have ax : IsAxes fun i => x' (e i) := by
    refine ⟨fun i => n0 _, fun i j ij => ?_⟩
    have h1 := orth _ ec.1; have h2 := orth _ ec.2.1; have h3 := orth _ ec.2.2
    fin_cases i <;> fin_cases j
    all_goals first | exact absurd rfl ij | assumption | (rw [real_inner_comm]; assumption)
  set f : Fin 3 → E := fun i => x' (e i) with hf
  have pX : Places fun v i => coord f (x' v) i := by
    refine ⟨fun i j ij => ?_, fun v w vw a h => ?_, fun a ha => ?_⟩
    · show ⟪x' (e i), x' (e j)⟫_ℝ / _ = 0
      rw [show ⟪x' (e i), x' (e j)⟫_ℝ = 0 from ax.orth i j ij.symm, zero_div]
    · have : x' w - a • x' v ≠ 0 := sub_ne_zero.2 (np v w vw a)
      obtain ⟨i, hi⟩ := ax.exists_ne this
      apply hi
      have := congrFun h i
      simp only [coord, Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [inner_sub_left, real_inner_smul_left, sub_div, this]; ring
    · rw [← ax.inner]; exact orth a ha
  obtain ⟨a, ha, σ, hσ, h⟩ := pX.classify
  obtain rfl := eq_t ha
  choose c hc e using h
  have sq : ∀ i, σ i * σ i = 1 := fun i => by rcases hσ i with e | e <;> rw [e] <;> ring
  have inn : ∀ v w, ⟪x' v, x' w⟫_ℝ = c v * c w * ⟪ray v, ray w⟫_ℝ := by
    intro v w
    rw [ax.inner, inner_ray, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [e, e]
    linear_combination c v * c w * model t v j * model t w j * sq j
  refine congruent isKS n0 fun v w => ?_
  have nv := ne_zero v; have nw := ne_zero w
  have cv := hc v; have cw := hc w
  unfold cosSq
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inn, inn, inn, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have i1 : ⟪ray v, ray v⟫_ℝ ≠ 0 := fun z => nv (inner_self_eq_zero.1 z)
  have i2 : ⟪ray w, ray w⟫_ℝ ≠ 0 := fun z => nw (inner_self_eq_zero.1 z)
  field_simp

/-- The 75 right angles force the twelve others, and no further right angle is possible. -/
theorem core_forces {x' : Ray → E} (np : ∀ v w, v ≠ w → ∀ a : ℝ, x' w ≠ a • x' v) (orth : ∀ a ∈ core, ⟪x' a.1, x' a.2⟫_ℝ = 0)
    {v w : Ray} (vw : v ≠ w) : ⟪x' v, x' w⟫_ℝ = 0 ↔ Listed v w := by
  have n0 : ∀ v, x' v ≠ 0 := fun v z => by
    obtain ⟨w, hw⟩ := exists_ne v
    exact np w v hw 0 (by rw [z, zero_smul])
  rw [← cosSq_eq_zero (n0 v) (n0 w), (rigid_core np orth).cosSq, cosSq_eq_zero (ne_zero v) (ne_zero w), orth_iff vw]

/-- Every embedding of the graph of the 87 right angles is congruent to `ray`; additional right angles are allowed. -/
theorem embedding_congruent {x' : Ray → E} (h : IsEmbedding (orthGraph ray) x') : Congruent ray x' :=
  rigid_core h.not_parallel fun a ha => h.orth _ _ (orthGraph_adj_iff.2 (core_sub.2 a ha))

/-- **The system is rigid** in the sense of `RealEmbeddings`. -/
theorem rigid : Rigid ray := fun x' h => rigid_core h.not_parallel fun a ha =>
  (h.orth _ _).2 ((orth_iff (core_sub.2 a ha).ne).2 (core_sub.2 a ha))

end CubicSystem
