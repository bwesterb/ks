import DyadicAngles.Small

/-! # Frames over a subring of `ℝ` that is closed under square roots -/

namespace DyadicAngles

/-- Vectors in coordinates. -/
abbrev R3 := Fin 3 → ℝ

/-- The cross product. -/
def cr (p q : R3) : R3 := ![p 1 * q 2 - p 2 * q 1, p 2 * q 0 - p 0 * q 2, p 0 * q 1 - p 1 * q 0]

/-- The coordinates of `p` in the frame `F`. -/
def co (F : Fin 3 → R3) (p : R3) : R3 := fun i => F i ⬝ᵥ p

/-- `F` is an orthonormal frame: unit vectors, and dot products can be computed in the coordinates. -/
structure Frame (F : Fin 3 → R3) : Prop where
  unit : ∀ i, F i ⬝ᵥ F i = 1
  dot : ∀ p q, co F p ⬝ᵥ co F q = p ⬝ᵥ q

/-- The frame `a, b, a × b`. -/
def fr (a b : R3) : Fin 3 → R3 := ![a, b, cr a b]

@[simp] theorem fr0 (a b : R3) : fr a b 0 = a := rfl
@[simp] theorem fr1 (a b : R3) : fr a b 1 = b := rfl
@[simp] theorem fr2 (a b : R3) : fr a b 2 = cr a b := rfl

/-- The dot product from the coordinates along `x`, `y` and `x × y`. -/
theorem lagrange (x y p q : R3) : ((x ⬝ᵥ x) * (y ⬝ᵥ y) - (x ⬝ᵥ y) ^ 2) * (p ⬝ᵥ q) =
    (y ⬝ᵥ y) * (p ⬝ᵥ x) * (q ⬝ᵥ x) + (x ⬝ᵥ x) * (p ⬝ᵥ y) * (q ⬝ᵥ y)
      - (x ⬝ᵥ y) * ((p ⬝ᵥ x) * (q ⬝ᵥ y) + (p ⬝ᵥ y) * (q ⬝ᵥ x)) + (p ⬝ᵥ cr x y) * (q ⬝ᵥ cr x y) := by
  simp only [dot3, cr, Matrix.cons_val]; ring

theorem frame_fr {a b : R3} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0) : Frame (fr a b) where
  unit i := by
    fin_cases i
    · exact ha
    · exact hb
    · have : cr a b ⬝ᵥ cr a b = (a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2 := by
        simp only [dot3, cr, Matrix.cons_val]; ring
      change cr a b ⬝ᵥ cr a b = 1
      rw [this, ha, hb, hab]; norm_num
  dot p q := by
    have := lagrange a b p q
    rw [ha, hb, hab] at this
    rw [dot3 (co _ p)]
    simp only [co, fr0, fr1, fr2]
    rw [dotProduct_comm a p, dotProduct_comm b p, dotProduct_comm a q, dotProduct_comm b q,
      dotProduct_comm (cr a b) p, dotProduct_comm (cr a b) q]
    linarith

section Ring
variable (R : Subring ℝ)

/-- The transition between the frames has entries in `R`. -/
def Rel (F G : Fin 3 → R3) : Prop := ∀ i j, F i ⬝ᵥ G j ∈ R

variable {R}

theorem dot_mem {r s : R3} (hr : ∀ i, r i ∈ R) (hs : ∀ i, s i ∈ R) : r ⬝ᵥ s ∈ R := by
  rw [dot3]
  exact R.add_mem (R.add_mem (R.mul_mem (hr 0) (hs 0)) (R.mul_mem (hr 1) (hs 1))) (R.mul_mem (hr 2) (hs 2))

theorem Rel.symm {F G : Fin 3 → R3} (h : Rel R F G) : Rel R G F := fun i j => by
  rw [dotProduct_comm]; exact h j i

theorem Rel.trans {F G H : Fin 3 → R3} (hG : Frame G) (h : Rel R F G) (k : Rel R G H) : Rel R F H := fun i j => by
  rw [← hG.dot]
  exact dot_mem (fun l => h.symm l i) (fun l => k l j)

variable (hroot : ∀ t : ℝ, t ^ 2 ∈ R → t ∈ R)
include hroot

/-- Two frames with a common axis `a`: the transition is integral if the angle of the second axes is. -/
theorem rel_pivot {a b c : R3} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hc : c ⬝ᵥ c = 1) (hab : a ⬝ᵥ b = 0)
    (hac : a ⬝ᵥ c = 0) (h : (b ⬝ᵥ c) ^ 2 ∈ R) : Rel R (fr a b) (fr a c) := by
  have hbc := hroot _ h
  have s1 : b ⬝ᵥ cr a c ∈ R := by
    apply hroot
    have := (frame_fr ha hc hac).dot b b
    rw [dot3] at this
    simp only [co, fr0, fr1, fr2] at this
    rw [hb, hab, dotProduct_comm c b, dotProduct_comm (cr a c) b] at this
    have e : (b ⬝ᵥ cr a c) ^ 2 = 1 - (b ⬝ᵥ c) ^ 2 := by linarith
    rw [e]; exact R.sub_mem R.one_mem h
  have s2 : cr a b ⬝ᵥ c = -(b ⬝ᵥ cr a c) := by simp only [dot3, cr, Matrix.cons_val]; ring
  have s3 : cr a b ⬝ᵥ cr a c = (a ⬝ᵥ a) * (b ⬝ᵥ c) - (a ⬝ᵥ c) * (a ⬝ᵥ b) := by
    simp only [dot3, cr, Matrix.cons_val]; ring
  have s4 : a ⬝ᵥ cr a c = 0 := by simp only [dot3, cr, Matrix.cons_val]; ring
  have s5 : cr a b ⬝ᵥ a = 0 := by simp only [dot3, cr, Matrix.cons_val]; ring
  intro i j
  fin_cases i <;> fin_cases j
  · change a ⬝ᵥ a ∈ R; rw [ha]; exact R.one_mem
  · change a ⬝ᵥ c ∈ R; rw [hac]; exact R.zero_mem
  · change a ⬝ᵥ cr a c ∈ R; rw [s4]; exact R.zero_mem
  · change b ⬝ᵥ a ∈ R; rw [dotProduct_comm, hab]; exact R.zero_mem
  · exact hbc
  · exact s1
  · change cr a b ⬝ᵥ a ∈ R; rw [s5]; exact R.zero_mem
  · change cr a b ⬝ᵥ c ∈ R; rw [s2]; exact R.neg_mem s1
  · change cr a b ⬝ᵥ cr a c ∈ R; rw [s3, ha, hac, one_mul, zero_mul, sub_zero]; exact hbc

omit hroot in
/-- Exchanging the two axes does not matter. -/
theorem rel_swap {a b : R3} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0) : Rel R (fr a b) (fr b a) := by
  have s3 : cr a b ⬝ᵥ cr b a = -((a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2) := by
    simp only [dot3, cr, Matrix.cons_val]; ring
  have s4 : ∀ p q : R3, p ⬝ᵥ cr p q = 0 := fun p q => by simp only [dot3, cr, Matrix.cons_val]; ring
  have s5 : ∀ p q : R3, p ⬝ᵥ cr q p = 0 := fun p q => by simp only [dot3, cr, Matrix.cons_val]; ring
  intro i j
  fin_cases i <;> fin_cases j
  · change a ⬝ᵥ b ∈ R; rw [hab]; exact R.zero_mem
  · change a ⬝ᵥ a ∈ R; rw [ha]; exact R.one_mem
  · change a ⬝ᵥ cr b a ∈ R; rw [s5]; exact R.zero_mem
  · change b ⬝ᵥ b ∈ R; rw [hb]; exact R.one_mem
  · change b ⬝ᵥ a ∈ R; rw [dotProduct_comm, hab]; exact R.zero_mem
  · change b ⬝ᵥ cr b a ∈ R; rw [s4]; exact R.zero_mem
  · change cr a b ⬝ᵥ b ∈ R; rw [dotProduct_comm, s5]; exact R.zero_mem
  · change cr a b ⬝ᵥ a ∈ R; rw [dotProduct_comm, s4]; exact R.zero_mem
  · change cr a b ⬝ᵥ cr b a ∈ R; rw [s3, ha, hb, hab]; norm_num

/-- **Two unit vectors that are integral in both frames tie the frames together**, if `1 - (x·y)²` is a unit. -/
theorem rel_shared {F G : Fin 3 → R3} (hF : Frame F) (hG : Frame G) {x y : R3} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (Fx : ∀ i, co F x i ∈ R) (Fy : ∀ i, co F y i ∈ R) (Gx : ∀ i, co G x i ∈ R) (Gy : ∀ i, co G y i ∈ R)
    (hne : 1 - (x ⬝ᵥ y) ^ 2 ≠ 0) (hu : (1 - (x ⬝ᵥ y) ^ 2)⁻¹ ∈ R) : Rel R F G := by
  have hg : x ⬝ᵥ y ∈ R := by rw [← hF.dot]; exact dot_mem Fx Fy
  have key : ∀ {H : Fin 3 → R3}, Frame H → (∀ i, co H x i ∈ R) → (∀ i, co H y i ∈ R) → ∀ i,
      H i ⬝ᵥ cr x y ∈ R := by
    intro H hH Hx Hy i
    apply hroot
    have := lagrange x y (H i) (H i)
    rw [hx, hy, hH.unit] at this
    have e : (H i ⬝ᵥ cr x y) ^ 2 = 1 - (x ⬝ᵥ y) * (x ⬝ᵥ y) - (H i ⬝ᵥ x) * (H i ⬝ᵥ x) - (H i ⬝ᵥ y) * (H i ⬝ᵥ y)
        + (x ⬝ᵥ y) * ((H i ⬝ᵥ x) * (H i ⬝ᵥ y) + (H i ⬝ᵥ y) * (H i ⬝ᵥ x)) := by linarith
    rw [e]
    have h1 : H i ⬝ᵥ x ∈ R := Hx i
    have h2 : H i ⬝ᵥ y ∈ R := Hy i
    exact R.add_mem (R.sub_mem (R.sub_mem (R.sub_mem R.one_mem (R.mul_mem hg hg)) (R.mul_mem h1 h1)) (R.mul_mem h2 h2))
      (R.mul_mem hg (R.add_mem (R.mul_mem h1 h2) (R.mul_mem h2 h1)))
  intro i j
  have := lagrange x y (F i) (G j)
  rw [hx, hy] at this
  have e : F i ⬝ᵥ G j = (1 - (x ⬝ᵥ y) ^ 2)⁻¹ * ((F i ⬝ᵥ x) * (G j ⬝ᵥ x) + (F i ⬝ᵥ y) * (G j ⬝ᵥ y)
      - (x ⬝ᵥ y) * ((F i ⬝ᵥ x) * (G j ⬝ᵥ y) + (F i ⬝ᵥ y) * (G j ⬝ᵥ x)) + (F i ⬝ᵥ cr x y) * (G j ⬝ᵥ cr x y)) := by
    rw [eq_inv_mul_iff_mul_eq₀ hne]; linarith
  rw [e]
  have f1 : F i ⬝ᵥ x ∈ R := Fx i
  have f2 : F i ⬝ᵥ y ∈ R := Fy i
  have g1 : G j ⬝ᵥ x ∈ R := Gx j
  have g2 : G j ⬝ᵥ y ∈ R := Gy j
  exact R.mul_mem hu (R.add_mem (R.sub_mem (R.add_mem (R.mul_mem f1 g1) (R.mul_mem f2 g2))
    (R.mul_mem hg (R.add_mem (R.mul_mem f1 g2) (R.mul_mem f2 g1)))) (R.mul_mem (key hF Fx Fy i) (key hG Gx Gy j)))

end Ring

/-! ### Reduction -/

section Red
variable {R : Subring ℝ} {κ : Type*} [CommRing κ] (φ : R →+* κ)

open Classical in
/-- `φ`, extended by 0 to all real numbers. -/
noncomputable def ext (t : ℝ) : κ := if h : t ∈ R then φ ⟨t, h⟩ else 0

theorem ext_of {t : ℝ} (h : t ∈ R) : ext φ t = φ ⟨t, h⟩ := dite_eq_left h

theorem ext_add {s t : ℝ} (hs : s ∈ R) (ht : t ∈ R) : ext φ (s + t) = ext φ s + ext φ t := by
  rw [ext_of φ hs, ext_of φ ht, ext_of φ (R.add_mem hs ht), ← map_add]; rfl

theorem ext_mul {s t : ℝ} (hs : s ∈ R) (ht : t ∈ R) : ext φ (s * t) = ext φ s * ext φ t := by
  rw [ext_of φ hs, ext_of φ ht, ext_of φ (R.mul_mem hs ht), ← map_mul]; rfl

theorem ext_one : ext φ 1 = 1 := by rw [ext_of φ R.one_mem]; exact map_one φ
theorem ext_zero : ext φ 0 = 0 := by rw [ext_of φ R.zero_mem]; exact map_zero φ

/-- The reduced coordinates of `p` in the frame `F`. -/
noncomputable def red (F : Fin 3 → R3) (p : R3) : Fin 3 → κ := fun i => ext φ (co F p i)

theorem red_dot {F : Fin 3 → R3} (hF : Frame F) {p q : R3} (hp : ∀ i, co F p i ∈ R) (hq : ∀ i, co F q i ∈ R) :
    red φ F p ⬝ᵥ red φ F q = ext φ (p ⬝ᵥ q) := by
  rw [← hF.dot, dot3, dot3]
  have m := fun i => R.mul_mem (hp i) (hq i)
  rw [ext_add φ (R.add_mem (m 0) (m 1)) (m 2), ext_add φ (m 0) (m 1), ext_mul φ (hp 0) (hq 0),
    ext_mul φ (hp 1) (hq 1), ext_mul φ (hp 2) (hq 2)]
  rfl

end Red

end DyadicAngles
