import Independent.Two
import Independent.Ring
import Exchange.Examples
import Cutting.Examples

/-!
# Controls

`ck` = the 31 rays of Conway and Kochen (17 bases, `Exchange.Examples.ck_isKS`); the ray 0 is `(0,0,1)`.

* `family_ck`, `ck_not_forced`: the hypotheses of `twoUntouched` can be met (two untouched, two touched bases).
* `selection_needs_independence`: without independent touched pairs `Selection` is false: in `ck` the ray 0 is forced
  to 0 by the bases that miss it, and still a pairwise compatible selection exists.
* `regular_ring`: the bound `ring_ge` is attained by five unit vectors: a ring of five right angles by itself exists.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Exchange.Examples Cutting Cutting.Examples Interval

namespace Independent.Examples

lemma ck_rays : IsRays ck := ⟨ck_isKS.ne_zero, fun v w h r => ck_isKS.not_parallel v w h r⟩

lemma ck_unt {t : Finset (Fin 31)} : Untouched ck 0 t ↔ ∀ a ∈ t, dot (z a) (z 0) ≠ 0 := by
  unfold Untouched; simp only [Ne, ck_orth]

/-- Two untouched and two touched bases for the ray 0. -/
def four : Finset (Finset (Fin 31)) := {{2, 21, 26}, {4, 19, 28}, {3, 13, 30}, {3, 14, 16}}

lemma four_iff {B : Finset (Fin 31)} (hB : B ∈ (four : Set (Finset (Fin 31)))) :
    B = {2, 21, 26} ∨ B = {4, 19, 28} ∨ B = {3, 13, 30} ∨ B = {3, 14, 16} := by simpa [four] using hB

theorem family_ck : Family ck (four : Set (Finset (Fin 31))) 0 := by
  refine ⟨ck_rays, ?_, ?_⟩
  · intro t ht
    rcases four_iff ht with rfl | rfl | rfl | rfl <;> exact ⟨ck_base (by decide +kernel), by decide⟩
  · intro t ht s hs hne hU hU' a ha b hb h1 h2
    rw [ck_unt] at hU hU'
    rw [Ne, ck_orth] at h1 h2 ⊢
    rcases four_iff ht with rfl | rfl | rfl | rfl <;> rcases four_iff hs with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hne
      | exact absurd (by decide +kernel) hU
      | exact absurd (by decide +kernel) hU'
      | (simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
         rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          first
          | exact absurd (by decide +kernel) h1
          | exact absurd (by decide +kernel) h2
          | decide +kernel)

/-- `twoUntouched` applies: these four bases do not force the ray 0. -/
theorem ck_not_forced : ¬Forces ck (four : Set (Finset (Fin 31))) 0 := by
  refine twoUntouched ck _ 0 family_ck ?_
  have : {t ∈ (four : Set (Finset (Fin 31))) | Untouched ck 0 t} ⊆ {{2, 21, 26}, {4, 19, 28}} := by
    rintro t ⟨ht, hU⟩
    rw [ck_unt] at hU
    rcases four_iff ht with rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact (hU 3 (by simp) (by decide +kernel)).elim
    · exact (hU 3 (by simp) (by decide +kernel)).elim
  refine (Set.encard_le_encard this).trans ((Set.encard_insert_le _ _).trans ?_)
  rw [Set.encard_singleton]; norm_num

/-! ### Without independence -/

/-- The selected rays 26 = (2,-1,-1), 4 = (0,1,1), 9 = (1,-1,-1), 14 = (1,0,-1). -/
def sel (t : Finset (Fin 31)) : Fin 31 :=
  if t = {2, 21, 26} then 26 else if t = {4, 19, 28} then 4 else if t = {9, 16, 23} then 9 else 14

lemma ck_untouched : ∀ t, IsBase ck t → (0 : Fin 31) ∉ t → Untouched ck 0 t →
    t = {2, 21, 26} ∨ t = {4, 19, 28} ∨ t = {9, 16, 23} ∨ t = {11, 14, 25} := by
  simp only [ck_unt]
  exact ck_all (P := fun t => (0 : Fin 31) ∉ t → (∀ a ∈ t, dot (z a) (z 0) ≠ 0) →
    t = {2, 21, 26} ∨ t = {4, 19, 28} ∨ t = {9, 16, 23} ∨ t = {11, 14, 25}) (by decide +kernel)

lemma compat_of {a b : Fin 31} (A s B t D : ℤ) (hA : dot (z a) (z a) = A) (hs : dot (z a) (z 0) = s)
    (hB : dot (z b) (z b) = B) (ht : dot (z b) (z 0) = t) (hD : dot (z a) (z b) = D) (s0 : s ≠ 0) (t0 : t ≠ 0)
    (h0 : 0 < 2 + ((D : ℝ) / (s * t) - 1))
    (h : ((A : ℝ) / s ^ 2 - 1) * ((B : ℝ) / t ^ 2 - 1) < (2 + ((D : ℝ) / (s * t) - 1)) ^ 2) :
    Compatible (ck 0) (ck a) (ck b) := by
  have n0 : ck 0 ≠ 0 := ck_isKS.ne_zero 0
  have e : ∀ i j, ⟪ck i, ck j⟫_ℝ = (dot (z i) (z j) : ℝ) := fun i j => by unfold ck; exact inner_vec _ _
  have nn : ∀ i, ‖ck i‖ ^ 2 = (dot (z i) (z i) : ℝ) := fun i => by unfold ck; exact norm_vec _
  have z0 : dot (z 0) (z 0) = 1 := by decide +kernel
  have ha' : ⟪ck a, ck 0⟫_ℝ ≠ 0 := by rw [e, hs]; exact_mod_cast s0
  have hb' : ⟪ck b, ck 0⟫_ℝ ≠ 0 := by rw [e, ht]; exact_mod_cast t0
  have h1 := norm_planar_sq n0 ha'
  have h2 := norm_planar_sq n0 hb'
  have h3 := inner_planar n0 ha' hb'
  rw [nn, nn, e, z0, Int.cast_one, one_mul, hA, hs] at h1
  rw [nn, nn, e, z0, Int.cast_one, one_mul, hB, ht] at h2
  rw [nn, e, e, e, z0, Int.cast_one, one_mul, hD, hs, ht] at h3
  unfold Compatible
  rw [h3]
  have : ‖planar (ck 0) (ck a)‖ * ‖planar (ck 0) (ck b)‖ < 2 + ((D : ℝ) / (s * t) - 1) := by
    rw [← sq_lt_sq₀ (by positivity) h0.le, mul_pow, h1, h2]; exact h
  linarith

/-- **`Selection` is false without independence.** -/
theorem selection_needs_independence : IsRays ck ∧ (∀ t ∈ basesOff ck 0, IsBase ck t ∧ (0 : Fin 31) ∉ t) ∧
    (∀ t ∈ basesOff ck 0, Untouched ck 0 t → sel t ∈ t) ∧
    (∀ t ∈ basesOff ck 0, ∀ s ∈ basesOff ck 0, Untouched ck 0 t → Untouched ck 0 s →
      Compatible (ck 0) (ck (sel t)) (ck (sel s))) ∧ Forces ck (basesOff ck 0) 0 := by
  refine ⟨ck_rays, fun t ht => ht, ?_, ?_, forced ck_isKS 0⟩
  · intro t ht hU
    rcases ck_untouched t ht.1 ht.2 hU with rfl | rfl | rfl | rfl <;> decide
  · intro t ht s hs hU hU'
    have s1 : sel {2, 21, 26} = 26 := by decide
    have s2 : sel {4, 19, 28} = 4 := by decide
    have s3 : sel {9, 16, 23} = 9 := by decide
    have s4 : sel {11, 14, 25} = 14 := by decide
    have m : ∀ a ∈ ({26, 4, 9, 14} : Finset (Fin 31)), ∀ b ∈ ({26, 4, 9, 14} : Finset (Fin 31)),
        a = b ∨ Compatible (ck 0) (ck a) (ck b) := by
      have h1 : Compatible (ck 0) (ck 26) (ck 4) := compat_of (6) (-1) (2) (1) (-2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h2 : Compatible (ck 0) (ck 26) (ck 9) := compat_of (6) (-1) (3) (-1) (4) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h3 : Compatible (ck 0) (ck 26) (ck 14) := compat_of (6) (-1) (2) (-1) (3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h4 : Compatible (ck 0) (ck 4) (ck 9) := compat_of (2) (1) (3) (-1) (-2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h5 : Compatible (ck 0) (ck 4) (ck 14) := compat_of (2) (1) (2) (-1) (-1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h6 : Compatible (ck 0) (ck 9) (ck 14) := compat_of (3) (-1) (2) (-1) (2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      intro a ha b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr h1
      · exact Or.inr h2
      · exact Or.inr h3
      · exact Or.inr h1.symm
      · exact Or.inl rfl
      · exact Or.inr h4
      · exact Or.inr h5
      · exact Or.inr h2.symm
      · exact Or.inr h4.symm
      · exact Or.inl rfl
      · exact Or.inr h6
      · exact Or.inr h3.symm
      · exact Or.inr h5.symm
      · exact Or.inr h6.symm
      · exact Or.inl rfl
    have r : ∀ t, t = {2, 21, 26} ∨ t = {4, 19, 28} ∨ t = {9, 16, 23} ∨ t = {11, 14, 25} →
        sel t ∈ ({26, 4, 9, 14} : Finset (Fin 31)) := by
      rintro t (rfl | rfl | rfl | rfl) <;> decide
    rcases m _ (r t (ck_untouched t ht.1 ht.2 hU)) _ (r s (ck_untouched s hs.1 hs.2 hU')) with h | h
    · rw [h]; exact compatible_self _ _
    · exact h

/-! ### The regular ring -/

/-- The five vectors `(cos 144°i, sin 144°i, h)` with `h² = cos 36°`. -/
noncomputable def reg (i : Fin 5) : E :=
  !₂[Real.cos (4 * Real.pi / 5 * i.1), Real.sin (4 * Real.pi / 5 * i.1), √(Real.cos (Real.pi / 5))]

lemma reg_inner (i j : Fin 5) :
    ⟪reg i, reg j⟫_ℝ = Real.cos (4 * Real.pi / 5 * i.1 - 4 * Real.pi / 5 * j.1) + Real.cos (Real.pi / 5) := by
  have h : 0 ≤ Real.cos (Real.pi / 5) := by rw [Real.cos_pi_div_five]; positivity
  rw [inner_eq, Real.cos_sub]
  simp [reg, -Real.cos_pi_div_five, Real.mul_self_sqrt h]

/-- **The bound for the ring is attained**: five nonzero vectors, each orthogonal to the next, with equality in
`ring_ge`. -/
theorem regular_ring : (∀ i, reg i ≠ 0) ∧ (∀ i, ⟪reg i, reg (i + 1)⟫_ℝ = 0) ∧
    ∑ i, csq (reg (i - 1)) (reg (i + 1)) = 5 * (3 - √5) / 2 := by
  have c := Real.cos_pi_div_five
  have r5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have p5 : 0 < √5 := by positivity
  obtain ⟨C, hC⟩ : ∃ C, C = Real.cos (Real.pi / 5) := ⟨_, rfl⟩
  have k4 : Real.cos (4 * Real.pi / 5) = -Real.cos (Real.pi / 5) := by
    rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub]
  have k16 : Real.cos (16 * Real.pi / 5) = -Real.cos (Real.pi / 5) := by
    rw [show 16 * Real.pi / 5 = (Real.pi / 5 + Real.pi) + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_add_pi]
  have k2 : Real.cos (2 * Real.pi / 5) = 2 * Real.cos (Real.pi / 5) ^ 2 - 1 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul]
  have k8 : Real.cos (8 * Real.pi / 5) = 2 * Real.cos (Real.pi / 5) ^ 2 - 1 := by
    rw [← k2, show 8 * Real.pi / 5 = -(2 * Real.pi / 5) + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg]
  have k12 : Real.cos (12 * Real.pi / 5) = 2 * Real.cos (Real.pi / 5) ^ 2 - 1 := by
    rw [← k2, show 12 * Real.pi / 5 = 2 * Real.pi / 5 + 2 * Real.pi by ring, Real.cos_add_two_pi]
  rw [← hC] at k4 k16 k2 k8 k12 c
  have n : ∀ i, ‖reg i‖ ^ 2 = 1 + (1 + √5) / 4 := fun i => by
    rw [← real_inner_self_eq_norm_sq, reg_inner, sub_self, Real.cos_zero, ← hC, c]
  have two : ∀ i, csq (reg (i - 1)) (reg (i + 1)) = (3 - √5) / 2 := by
    intro i
    have e : ⟪reg (i - 1), reg (i + 1)⟫_ℝ = 2 * C ^ 2 - 1 + C := by
      rw [reg_inner, ← hC]; congr 1
      fin_cases i <;> norm_num <;> first
        | (rw [← k8]; congr 1; ring1)
        | (rw [← k8, ← Real.cos_neg]; congr 1; ring1)
        | (rw [← k12]; congr 1; ring1)
    unfold csq
    rw [e, n, n, c, div_eq_iff (by positivity)]
    nlinarith
  refine ⟨fun i h => ?_, fun i => ?_, ?_⟩
  · have := n i; rw [h] at this; simp at this; linarith
  · rw [reg_inner]
    have : Real.cos (4 * Real.pi / 5 * i.1 - 4 * Real.pi / 5 * (i + 1).1) = -C := by
      fin_cases i <;> norm_num <;> first
        | exact k4
        | (rw [← k4]; congr 1; ring1)
        | (rw [← k4, ← Real.cos_neg]; congr 1; ring1)
        | (rw [← k16]; congr 1; ring1)
    rw [this, ← hC]; ring
  · rw [Finset.sum_congr rfl fun i _ => two i]; simp; ring

end Independent.Examples
