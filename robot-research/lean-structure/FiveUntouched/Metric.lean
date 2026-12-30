import FiveUntouched.Info
import FiveUntouched.Numbers

/-!
# Squared heights, order and orientation of the four bases
-/

open Classical Ring

namespace FiveUntouched

namespace Core
variable {V : Type} {F : Flat V} (C : Core F)

/-- Another numbering of the three indices. -/
def perm (π : Equiv.Perm (Fin 3)) : Core F where
  P := C.P ∘ π
  w := fun q => C.w q ∘ π
  h := C.h ∘ π
  prod := fun i j hij => C.prod _ _ (π.injective.ne hij)
  zw := fun q i => C.zw q _
  pw := fun q i => C.pw q _
  unt := by
    intro t
    rw [C.unt]
    have key : ∀ q, ({C.w q 0, C.w q 1, C.w q 2} : Finset V) = {C.w q (π 0), C.w q (π 1), C.w q (π 2)} := by
      intro q
      have h1 : ∀ f : Fin 3 → V, ({f 0, f 1, f 2} : Finset V) = Finset.univ.image f := by
        intro f; ext y; simp [Fin.exists_fin_succ, eq_comm]
      have := h1 (C.w q ∘ π)
      rw [h1 (C.w q)]
      refine Eq.trans ?_ this.symm
      rw [← Finset.image_image, Finset.image_univ_of_surjective π.surjective]
    simp only [key, Function.comp]
  zh := fun i s => C.zh _ s
  h0 := fun i => C.h0 _
  h1 := fun i => C.h1 _

end Core

/-- Reflection of the plane. -/
def mir (z : P2) : P2 := (z.1, -z.2)

theorem pd_mir (x y : P2) : pd (mir x) (mir y) = pd x y := by simp [pd, mir]
theorem mir_J (x : P2) : mir (J x) = -J (mir x) := by ext <;> simp [mir, J]
theorem mir_neg (x : P2) : mir (-x) = -mir x := by ext <;> simp [mir]
theorem mir_mir (x : P2) : mir (mir x) = x := by ext <;> simp [mir]
theorem mir_smul (t : ℝ) (x : P2) : mir (t • x) = t • mir x := by ext <;> simp [mir]
theorem mir_zero : mir 0 = 0 := by ext <;> simp [mir]
theorem mir_rot (q : Fin 4) (x : P2) : mir (rot q x) = rot (-q) (mir x) := by
  fin_cases q
  · rfl
  · exact mir_J x
  · exact mir_neg x
  · show mir (-J x) = J (mir x); rw [mir_neg, mir_J, neg_neg]

def Flat.mirror {V : Type} (F : Flat V) : Flat V where
  o := F.o
  p := fun u => mir (F.p u)
  z := F.z
  zo := F.zo
  po := by rw [F.po, mir_zero]
  z01 := F.z01
  dist := fun u w huw r h => F.dist u w huw r ⟨by rw [← mir_mir (F.p w), h.1, mir_smul, mir_mir], h.2⟩
  ne0 := fun u h => F.ne0 u ⟨by rw [← mir_mir (F.p u), h.1, mir_zero], h.2⟩
  uncol := by simpa only [pd_mir] using F.uncol

namespace Core
variable {V : Type} {F : Flat V} (C : Core F)

def mirror : Core F.mirror where
  P := fun i => mir (C.P i)
  w := fun q => C.w (-q)
  h := C.h
  prod := fun i j hij => by rw [pd_mir]; exact C.prod i j hij
  zw := fun q i => C.zw _ i
  pw := fun q i => by show mir (F.p _) = _; rw [C.pw, mir_rot, neg_neg]
  unt := by
    intro t
    have : F.mirror.Unt t ↔ F.Unt t := by
      unfold Flat.Unt; simp only [Flat.mirror, pd_mir]
    rw [this, C.unt]
    constructor
    · rintro ⟨q, h⟩; exact ⟨-q, by rw [neg_neg]; exact h⟩
    · rintro ⟨q, h⟩; exact ⟨-q, h⟩
  zh := C.zh
  h0 := fun i => by show pd (mir _) (mir _) = 0; rw [pd_mir]; exact C.h0 i
  h1 := fun i => by
    show pd (mir _) (J (mir _)) = 0
    rw [← neg_neg (J (mir (C.P i))), ← mir_J, pd_neg_right, pd_mir, C.h1, neg_zero]

/-- Squared heights. -/
noncomputable def c (i : Fin 3) : ℝ := (1 + pd (C.P i) (C.P i))⁻¹

theorem c_pos (i : Fin 3) : 0 < C.c i := inv_pos.2 (by have := pd_self_nonneg (C.P i); linarith)

theorem hc (i : Fin 3) : pd (C.P i) (C.P i) = (1 - C.c i) / C.c i := by
  have : 1 + pd (C.P i) (C.P i) ≠ 0 := by have := pd_self_nonneg (C.P i); positivity
  unfold c; field_simp; ring

theorem hc1 (i : Fin 3) : 0 < 1 - C.c i := by
  have h1 := pd_pos (C.P0 i); rw [C.hc] at h1
  by_contra h; push Not at h
  have := div_nonpos_of_nonpos_of_nonneg h (C.c_pos i).le; linarith

theorem sum_c : C.c 0 + C.c 1 + C.c 2 = 1 := by
  have a := C.prod 0 1 (by decide)
  have b := C.prod 0 2 (by decide)
  have d := C.prod 1 2 (by decide)
  have ha := pd_pos (C.P0 0); have hb := pd_pos (C.P0 1); have hd := pd_pos (C.P0 2)
  have gram : ∀ x y z : P2, pd x x * pd y y * pd z z + 2 * pd x y * pd x z * pd y z
      - pd x x * pd y z ^ 2 - pd y y * pd x z ^ 2 - pd z z * pd x y ^ 2 = 0 := by
    intro x y z; simp only [pd]; ring
  have := gram (C.P 0) (C.P 1) (C.P 2)
  rw [a, b, d] at this
  unfold c
  generalize pd (C.P 0) (C.P 0) = A at *
  generalize pd (C.P 1) (C.P 1) = B at *
  generalize pd (C.P 2) (C.P 2) = D at *
  field_simp
  linear_combination -this

theorem sum_c' (i : Fin 3) : C.c i + C.c (i + 1) + C.c (i + 2) = 1 := by
  have := C.sum_c
  fin_cases i
  · exact this
  · show C.c 1 + C.c 2 + C.c 0 = 1; linarith
  · show C.c 2 + C.c 0 + C.c 1 = 1; linarith

theorem i1 (i : Fin 3) : i ≠ i + 1 := by revert i; decide
theorem i2 (i : Fin 3) : i ≠ i + 2 := by revert i; decide
theorem i12 (i : Fin 3) : i + 1 ≠ i + 2 := by revert i; decide

/-- `J (P i) · P (i+1)` squared. -/
theorem cross_sq (i : Fin 3) : pd (J (C.P i)) (C.P (i + 1)) ^ 2 = C.c (i + 2) / (C.c i * C.c (i + 1)) := by
  have k : ∀ x y : P2, pd (J x) y ^ 2 = pd x x * pd y y - pd x y ^ 2 := by intro x y; simp only [pd, J]; ring
  rw [k, C.prod _ _ (i1 i), C.hc, C.hc]
  have h1 := C.c_pos i; have h2 := C.c_pos (i + 1)
  have s := C.sum_c' i
  field_simp
  linear_combination -s

/-- The orientation is the same for all three pairs. -/
theorem or_step (i : Fin 3) (h : 0 < pd (J (C.P i)) (C.P (i + 1))) : 0 < pd (J (C.P (i + 1))) (C.P (i + 2)) := by
  -- `J x · y` for three vectors with products `-1`
  have a := C.prod i (i + 1) (i1 i)
  have b := C.prod i (i + 2) (i2 i)
  have d := C.prod (i + 1) (i + 2) (i12 i)
  have k : ∀ x y z : P2, pd (J x) y * pd (J y) z = pd x y * pd y z - pd x z * pd y y := by
    intro x y z; simp only [pd, J]; ring
  have e := k (C.P i) (C.P (i + 1)) (C.P (i + 2))
  rw [a, b, d] at e
  have := pd_pos (C.P0 (i + 1))
  exact pos_of_mul_pos_right (by rw [e]; linarith) h.le

/-- In order and positively oriented. -/
structure Nice : Prop where
  le1 : C.c 1 ≤ C.c 0
  le2 : C.c 2 ≤ C.c 1
  or : ∀ i, 0 < pd (J (C.P i)) (C.P (i + 1))

theorem exists_nice (C : Core F) : ∃ (F' : Flat V) (C' : Core F'), C'.Nice ∧ F'.o = F.o ∧ F'.z = F.z ∧
    ∀ u w, pd (F'.p u) (F'.p w) = pd (F.p u) (F.p w) := by
  -- sort
  obtain ⟨π, h1, h2⟩ : ∃ π : Equiv.Perm (Fin 3), C.c (π 1) ≤ C.c (π 0) ∧ C.c (π 2) ≤ C.c (π 1) := by
    refine ⟨Tuple.sort (fun i => -C.c i), ?_, ?_⟩
    · have := Tuple.monotone_sort (fun i => -C.c i) (show (0 : Fin 3) ≤ 1 by decide)
      simpa using this
    · have := Tuple.monotone_sort (fun i => -C.c i) (show (1 : Fin 3) ≤ 2 by decide)
      simpa using this
  set D := C.perm π
  have e1 : D.c 1 ≤ D.c 0 := h1
  have e2 : D.c 2 ≤ D.c 1 := h2
  have all : ∀ (F : Flat V) (D : Core F), 0 < pd (J (D.P 0)) (D.P 1) → ∀ i, 0 < pd (J (D.P i)) (D.P (i + 1)) := by
    intro F D h i
    have a := D.or_step 0 h
    have b := D.or_step 1 a
    fin_cases i
    · exact h
    · exact a
    · exact b
  have n0 : pd (J (D.P 0)) (D.P 1) ≠ 0 := by
    have := D.cross_sq 0
    intro h
    change pd (J (D.P 0)) (D.P 1) ^ 2 = D.c 2 / (D.c 0 * D.c 1) at this
    rw [h] at this
    have := div_pos (D.c_pos 2) (mul_pos (D.c_pos 0) (D.c_pos 1))
    norm_num at *; linarith
  rcases lt_or_gt_of_ne n0 with h | h
  · refine ⟨_, D.mirror, ⟨?_, ?_, all _ _ ?_⟩, rfl, rfl, fun u w => pd_mir _ _⟩
    · show (1 + pd (mir _) (mir _))⁻¹ ≤ (1 + pd (mir _) (mir _))⁻¹; rw [pd_mir, pd_mir]; exact e1
    · show (1 + pd (mir _) (mir _))⁻¹ ≤ (1 + pd (mir _) (mir _))⁻¹; rw [pd_mir, pd_mir]; exact e2
    · show 0 < pd (J (mir (D.P 0))) (mir (D.P 1))
      rw [← neg_neg (J (mir (D.P 0))), ← mir_J, pd_neg_left, pd_mir]; linarith
  · exact ⟨_, D, ⟨e1, e2, all _ _ h⟩, rfl, rfl, fun _ _ => rfl⟩

theorem Nice.heights {C : Core F} (h : C.Nice) : Heights C.c := ⟨C.c_pos, C.sum_c, h.le1, h.le2⟩

/-- Squared cosine of the lines of two orbit slopes. -/
theorem dc_core (c : C.Choice) {l l' : Fin 4} (h3 : l ≠ 3) (h3' : l' ≠ 3) (hne : l ≠ l') (g : Fin 3) (x : ℝ) (side : Fin 2) :
    c.sel.D l l' = dc C.c g x side c.o l l' := by
  have e : ∀ l : Fin 4, l ≠ 3 → c.sel.a l = rot (turns c.e l) (C.P (idx c.o l)) := fun l h => by
    show c.a l = _; unfold Choice.a; rw [ite_eq_right h]
  have p01 : ∀ i, pd (C.P i) (C.P (i + 2)) = -1 := fun i => C.prod _ _ (i2 i)
  have i0 : idx c.o 0 = c.o := by unfold idx; exact add_zero _
  have i1' : idx c.o 1 = c.o + 1 := rfl
  have i2' : idx c.o 2 = c.o + 2 := rfl
  have k1 := C.cross_sq c.o
  have k2 := C.cross_sq (c.o + 1)
  have e2 : c.o + 1 + 1 = c.o + 2 := by rw [add_assoc]; rfl
  have e3 : c.o + 1 + 2 = c.o := by rw [add_assoc]; exact add_zero _
  rw [e2, e3] at k2
  have c0 := (C.c_pos c.o).ne'; have c1 := (C.c_pos (c.o + 1)).ne'; have c2 := (C.c_pos (c.o + 2)).ne'
  have d0 := (C.hc1 c.o).ne'; have d1 := (C.hc1 (c.o + 1)).ne'; have d2 := (C.hc1 (c.o + 2)).ne'
  have D01 : ∀ σ : ℝ, σ ^ 2 = 1 → (σ * pd (J (C.P c.o)) (C.P (c.o + 1))) ^ 2 / (pd (C.P c.o) (C.P c.o) * pd (C.P (c.o + 1)) (C.P (c.o + 1))) =
      C.c (c.o + 2) / ((1 - C.c c.o) * (1 - C.c (c.o + 1))) := by
    intro σ hσ; rw [mul_pow, hσ, one_mul, k1, C.hc, C.hc]; field_simp
  have D12 : ∀ σ : ℝ, σ ^ 2 = 1 → (σ * pd (J (C.P (c.o + 1))) (C.P (c.o + 2))) ^ 2 / (pd (C.P (c.o + 1)) (C.P (c.o + 1)) * pd (C.P (c.o + 2)) (C.P (c.o + 2))) =
      C.c c.o / ((1 - C.c (c.o + 1)) * (1 - C.c (c.o + 2))) := by
    intro σ hσ; rw [mul_pow, hσ, one_mul, k2, C.hc, C.hc]; field_simp
  have D02 : ∀ σ : ℝ, σ ^ 2 = 1 → (σ * pd (C.P c.o) (C.P (c.o + 2))) ^ 2 / (pd (C.P c.o) (C.P c.o) * pd (C.P (c.o + 2)) (C.P (c.o + 2))) =
      C.c c.o * C.c (c.o + 2) / ((1 - C.c c.o) * (1 - C.c (c.o + 2))) := by
    intro σ hσ; rw [mul_pow, hσ, p01, C.hc, C.hc]; field_simp
  unfold Flat.Sel.D dc
  rw [ite_eq_right h3, ite_eq_right h3', e l h3, e l' h3', pd_rot, pd_rot, pd_rot_rot]
  unfold turns
  rw [add_sub_add_left_eq_sub]
  have t3 : ∀ l : Fin 4, l ≠ 3 → l = 0 ∨ l = 1 ∨ l = 2 := by decide
  rcases t3 l h3 with rfl | rfl | rfl <;> rcases t3 l' h3' with rfl | rfl | rfl <;>
    first | exact absurd rfl hne | skip
  · refine Eq.trans ?_ ((D01 1 (by norm_num)).trans (by simp))
    show pd (C.P (idx c.o 0)) (-J (C.P (idx c.o 1))) ^ 2 / _ = _
    rw [i0, i1', pd_neg_right, pd_J_right, neg_neg, one_mul]
  · refine Eq.trans ?_ ((D02 (-1) (by norm_num)).trans (by simp))
    show pd (C.P (idx c.o 0)) (-(C.P (idx c.o 2))) ^ 2 / _ = _
    rw [i0, i2', pd_neg_right, neg_one_mul]
  · refine Eq.trans ?_ ((D01 1 (by norm_num)).trans (by simp))
    show pd (C.P (idx c.o 1)) (J (C.P (idx c.o 0))) ^ 2 / _ = _
    rw [i0, i1', pd_comm, one_mul, mul_comm (pd (C.P (c.o + 1)) (C.P (c.o + 1)))]
  · refine Eq.trans ?_ ((D12 1 (by norm_num)).trans (by simp))
    show pd (C.P (idx c.o 1)) (-J (C.P (idx c.o 2))) ^ 2 / _ = _
    rw [i1', i2', pd_neg_right, pd_J_right, neg_neg, one_mul]
  · refine Eq.trans ?_ ((D02 (-1) (by norm_num)).trans (by simp))
    show pd (C.P (idx c.o 2)) (-(C.P (idx c.o 0))) ^ 2 / _ = _
    rw [i0, i2', pd_neg_right, neg_one_mul, pd_comm, mul_comm (pd (C.P (c.o + 2)) (C.P (c.o + 2)))]
  · refine Eq.trans ?_ ((D12 1 (by norm_num)).trans (by simp))
    show pd (C.P (idx c.o 2)) (J (C.P (idx c.o 1))) ^ 2 / _ = _
    rw [i1', i2', pd_comm, one_mul, mul_comm (pd (C.P (c.o + 2)) (C.P (c.o + 2)))]

end Core
end FiveUntouched
