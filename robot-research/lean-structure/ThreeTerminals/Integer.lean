import ThreeTerminals.Table

/-! # The four examples with whole-number coordinates -/

open scoped InnerProductSpace
open TriangleRules Cutting

namespace ThreeTerminals

/-- The inner product of whole-number vectors. -/
def dotZ (u v : Fin 3 → ℤ) : ℤ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

theorem inner_coord (u v : E) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem inner_ofInt (u v : Fin 3 → ℤ) : ⟪ofInt u, ofInt v⟫_ℝ = dotZ u v := by
  rw [inner_coord]; simp [ofInt, dotZ]

theorem isTable_int {n : ℕ} {rows : List ℕ} (c : Fin n → Fin 3 → ℤ)
    (h : ∀ i j : Fin n, decide (dotZ (c i) (c j) = 0) = bit rows i j) : IsTable rows fun i => ofInt (c i) := fun i j => by
  rw [← h i j, decide_eq_true_iff, inner_ofInt]; exact_mod_cast Iff.rfl

/-- Whole-number vectors are different rays: nonzero, and some 2 × 2 determinant of any two is nonzero. -/
theorem rays_int {n : ℕ} (c : Fin n → Fin 3 → ℤ)
    (h : ∀ i j : Fin n, i ≠ j → ∃ a b, c i a * c j b ≠ c i b * c j a) (h0 : ∀ i, ∃ a, c i a ≠ 0) :
    IsRays fun i => ofInt (c i) := by
  have e : ∀ (v : Fin 3 → ℤ) (a : Fin 3), ofInt v a = v a := fun v a => by fin_cases a <;> rfl
  constructor
  · intro i hi
    obtain ⟨a, ha⟩ := h0 i
    have := congrArg (fun w : E => w a) hi
    simp only [e, PiLp.zero_apply] at this
    exact ha (by exact_mod_cast this)
  · intro i j hij r hr
    obtain ⟨a, b, hab⟩ := h i j hij
    have ha := congrArg (fun w : E => w a) hr
    have hb := congrArg (fun w : E => w b) hr
    simp only [e, PiLp.smul_apply, smul_eq_mul] at ha hb
    apply hab
    have : (c i a : ℝ) * c j b = c i b * c j a := by rw [ha, hb]; ring
    exact_mod_cast this

def r111 : List ℕ := [14, 21, 35, 1, 2, 4]
def r110 : List ℕ := [14, 21, 3, 1, 2]
def r100 : List ℕ := [70, 21, 3, 112, 42, 24, 9]
def r000 : List ℕ := [30, 293, 2051, 4177, 521, 194, 168, 608, 5634, 1424, 768, 12292, 10504, 6144]

theorem t111 : IsTable r111 x111 := isTable_int c111 (by decide +kernel)
theorem t110 : IsTable r110 x110 := isTable_int c110 (by decide +kernel)
theorem t100 : IsTable r100 x100 := isTable_int c100 (by decide +kernel)
theorem t000 : IsTable r000 x000 := isTable_int c000 (by decide +kernel)

theorem num_ne : ∀ s s' : Fin 3 → Bool, num s ≠ num s' ↔ s ≠ s' := by decide

/-- **111 on six rays with one base.** -/
theorem ex111 : IsRays x111 ∧ typ x111 ![3, 4, 5] = {s | s ≠ s111} ∧ HasPicture x111 [(0, 1, 2)] [(0, 3), (1, 4), (2, 5)] := by
  have hr : IsRays x111 := rays_int c111 (by decide +kernel) (by decide +kernel)
  refine ⟨hr, ?_, hasPicture_of t111 (by decide +kernel)⟩
  rw [typ_of t111 hr _ [0, 1, 2, 3, 4, 5, 6] (by decide +kernel) (enum r111 6) (by decide +kernel)]
  ext s; revert s; decide

/-- **110 on five rays with one base.** -/
theorem ex110 : IsRays x110 ∧ typ x110 ![3, 4, 2] = {s | s ≠ s110} ∧ HasPicture x110 [(0, 1, 2)] [(0, 3), (1, 4)] := by
  have hr : IsRays x110 := rays_int c110 (by decide +kernel) (by decide +kernel)
  refine ⟨hr, ?_, hasPicture_of t110 (by decide +kernel)⟩
  rw [typ_of t110 hr _ [0, 1, 2, 3, 4, 5, 7] (by decide +kernel) (enum r110 5) (by decide +kernel)]
  ext s; revert s; decide

/-- **100 on seven rays with two bases.** -/
theorem ex100 : IsRays x100 ∧ typ x100 ![6, 2, 5] = {s | s ≠ s100} ∧
    HasPicture x100 [(0, 1, 2), (3, 4, 5)] [(0, 6), (1, 4), (3, 6)] := by
  have hr : IsRays x100 := t100.rays (by decide +kernel)
  refine ⟨hr, ?_, hasPicture_of t100 (by decide +kernel)⟩
  rw [typ_of t100 hr _ [0, 1, 2, 3, 5, 6, 7] (by decide +kernel) (enum r100 7) (by decide +kernel)]
  ext s; revert s; decide

/-- **000 on fourteen rays with five bases**, and the eight pairs of the text. -/
theorem ex000 : IsRays x000 ∧ typ x000 ![0, 10, 13] = {s | s ≠ s000} ∧
    HasPicture x000 [(0, 1, 2), (0, 3, 4), (5, 6, 7), (8, 9, 10), (11, 12, 13)]
      [(1, 5), (1, 8), (2, 11), (3, 6), (3, 12), (4, 9), (7, 9), (8, 12)] := by
  have hr : IsRays x000 := t000.rays (by decide +kernel)
  refine ⟨hr, ?_, hasPicture_of t000 (by decide +kernel)⟩
  rw [typ_of t000 hr _ [1, 2, 3, 4, 5, 6, 7] (by decide +kernel) (enum r000 14) (by decide +kernel)]
  ext s; revert s; decide

end ThreeTerminals
