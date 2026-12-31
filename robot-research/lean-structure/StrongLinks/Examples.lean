import StrongLinks.Main

/-!
# Controls

1. Both patterns exist, with a ninth base whose three new rays have five right angles to the 24 rays (`exists_pattern`): so the conditions of `placed`, `rigid`, `fifty` and `atMostFive` can be met, and five
cannot be replaced by four.
2. So eight different bases with 26 contacts exist (`exists_26`): the number 26 of `eightBases` is attained.
3. Seven bases with all contacts exist: `SevenAndThree.Examples.exists_seven`; seven with one missing contact are not shown to exist here.
4. The condition "no transverse triangle" of `TwoMarks` is needed for its proof only; the two patterns themselves have three such triangles (`three_triples`).
-/

open scoped InnerProductSpace
open TriangleRules Finset SevenAndThree

namespace StrongLinks.Examples

/-- The rays 24, 25, 26 of the ninth base (`search/five.py`). -/
def extra : Fin 2 → Fin 3 → Fin 3 → ℤ := ![![![1, 3, -2], ![2, -3, -4], ![4, 0, 1]], ![![0, 1, -1], ![1, -1, -2], ![3, 1, 2]]]

/-- The coordinates of the 27 rays. -/
def co (m : Fin 2) (n : Fin 27) : Fin 3 → ℤ := if h : n.val < 24 then coord m ⟨n.val, h⟩ else extra m ⟨n.val - 24, by omega⟩

def dt (m : Fin 2) (p q : Fin 3 → ℤ) : ℤ := metric m 0 * p 0 * q 0 + metric m 1 * p 1 * q 1 + metric m 2 * p 2 * q 2

def num (i : Fin 8) (a : Fin 3) : Fin 27 := ⟨3 * i.val + a.val, by omega⟩
def new (a : Fin 3) : Fin 27 := ⟨24 + a.val, by omega⟩

/-- The rays: the axis `k` is scaled by the square root of the metric. -/
noncomputable def vec (m : Fin 2) (n : Fin 27) : E := !₂[√(metric m 0) * co m n 0, √(metric m 1) * co m n 1, √(metric m 2) * co m n 2]

theorem inner_vec (m : Fin 2) (n k : Fin 27) : ⟪vec m n, vec m k⟫_ℝ = (dt m (co m n) (co m k) : ℤ) := by
  have mp : ∀ m i, 0 ≤ metric m i := by decide
  have s : ∀ i, √(metric m i : ℝ) * √(metric m i : ℝ) = metric m i := fun i => Real.mul_self_sqrt (by exact_mod_cast mp m i)
  have s0 := s 0; have s1 := s 1; have s2 := s 2
  simp only [vec, PiLp.inner_apply, Fin.sum_univ_three, dt]
  simp
  linear_combination (co m n 0 * co m k 0 : ℝ) * s0 + (co m n 1 * co m k 1 : ℝ) * s1 + (co m n 2 * co m k 2 : ℝ) * s2

theorem zero_iff (m : Fin 2) (n k : Fin 27) : ⟪vec m n, vec m k⟫_ℝ = 0 ↔ dt m (co m n) (co m k) = 0 := by rw [inner_vec]; exact Int.cast_eq_zero

theorem self_ne : ∀ m n, dt m (co m n) (co m n) ≠ 0 := by decide +kernel
/-- Strict Cauchy-Schwarz: the 27 lines are different. -/
theorem lines : ∀ m n k, n ≠ k → dt m (co m n) (co m k) * dt m (co m n) (co m k) ≠ dt m (co m n) (co m n) * dt m (co m k) (co m k) := by decide +kernel

theorem rays (m : Fin 2) : RealRays (vec m) := by
  refine ⟨fun n z => self_ne m n ((zero_iff m n n).1 (by rw [z, inner_zero_left])), fun n k nk r e => lines m n k nk ?_⟩
  have h1 := inner_vec m n k; have h2 := inner_vec m k k; have h0 := inner_vec m n n
  rw [e, real_inner_smul_right, h0] at h1
  rw [e, real_inner_smul_left, real_inner_smul_right, h0] at h2
  have : ((dt m (co m n) (co m k) * dt m (co m n) (co m k) : ℤ) : ℝ) = ((dt m (co m n) (co m n) * dt m (co m k) (co m k) : ℤ) : ℝ) := by
    rw [Int.cast_mul, Int.cast_mul, ← h1, ← h2]; ring
  exact_mod_cast this

theorem table : ∀ m i j, i ≠ j → ∀ a b, dt m (co m (num i a)) (co m (num j b)) = 0 ↔ pattern m i j = some a ∧ pattern m j i = some b := by decide +kernel
theorem in_base : ∀ m i a b, a ≠ b → dt m (co m (num i a)) (co m (num i b)) = 0 := by decide +kernel
theorem new_base : ∀ m a b, a ≠ b → dt m (co m (new a)) (co m (new b)) = 0 := by decide +kernel
theorem num_inj (i j : Fin 8) (a b : Fin 3) (h : num i a = num j b) : i = j ∧ a = b := by
  have := congrArg Fin.val h; dsimp only [num] at this
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

theorem exactly (m : Fin 2) : Exactly (vec m) num (pattern m) :=
  ⟨fun i a b ab => (zero_iff m _ _).2 (in_base m i a b ab), num_inj, fun i j ij a b => (zero_iff m _ _).trans (table m i j ij a b)⟩

theorem five_there : ∀ m, (univ.filter fun p : Fin 3 × (Fin 8 × Fin 3) => dt m (co m (new p.1)) (co m (num p.2.1 p.2.2)) = 0).card = 5 := by decide +kernel

/-- **Both patterns exist, and five is attained.** -/
theorem exists_pattern (m : Fin 2) : ∃ (x : Fin 27 → E) (e : Fin 8 → Fin 3 → Fin 27) (B : Finset (Fin 27)), RealRays x ∧ Exactly x e (pattern m) ∧ (orthGraph x).IsNClique 3 B ∧
    5 ≤ ((B ×ˢ (univ : Finset (Fin 8 × Fin 3))).filter fun p => (∀ i a, p.1 ≠ e i a) ∧ ⟪x p.1, x (e p.2.1 p.2.2)⟫_ℝ = 0).card := by
  have ni : Function.Injective new := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp only [new] at this; omega)
  refine ⟨vec m, num, univ.image new, rays m, exactly m, ⟨fun v hv w hw vw => ?_, by rw [card_image_of_injective _ ni]; rfl⟩, ?_⟩
  · obtain ⟨a, -, rfl⟩ := mem_image.1 (mem_coe.1 hv); obtain ⟨b, -, rfl⟩ := mem_image.1 (mem_coe.1 hw)
    exact adj_of (rays m) ((zero_iff m _ _).2 (new_base m a b fun h => vw (by rw [h])))
  · rw [← five_there m]
    refine card_le_card_of_injOn (fun p => (new p.1, p.2)) (fun p hp => ?_) fun p _ q _ h => Prod.ext (ni (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
    refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨mem_image_of_mem _ (mem_univ _), mem_univ _⟩, fun i a h => ?_, (zero_iff m _ _).2 (mem_filter.1 (mem_coe.1 hp)).2⟩)
    have := congrArg Fin.val h; dsimp only [new, num] at this; omega

/-- With each pattern, the eight bases are different and have at least 26 contacts. -/
theorem exists_26 (m : Fin 2) : Bases (vec m) num ∧ 26 ≤ (contacts (vec m) num).card := by
  classical
  have ex := exactly m
  have b : Bases (vec m) num := ⟨rays m, fun i a b h => (num_inj _ _ _ _ h).2, ex.base, fun i j h => by
    have : num i 0 ∈ setOf num j := by rw [← h]; exact mem_setOf.2 ⟨0, rfl⟩
    obtain ⟨b, hb⟩ := mem_setOf.1 this
    exact (num_inj _ _ _ _ hb).1.symm⟩
  refine ⟨b, ?_⟩
  have c : ∀ m, (univ.filter fun p : (Fin 8 × Fin 3) × (Fin 8 × Fin 3) => p.1.1 < p.2.1 ∧ dt m (co m (num p.1.1 p.1.2)) (co m (num p.2.1 p.2.2)) = 0).card = 26 := by decide +kernel
  rw [← c m]
  refine card_le_card_of_injOn (fun p => s(num p.1.1 p.1.2, num p.2.1 p.2.2)) (fun p hp => ?_) fun p hp q hq h => ?_
  · obtain ⟨-, lt, z⟩ := mem_filter.1 (mem_coe.1 hp)
    exact mem_coe.2 (witness_of lt.ne (fun ⟨a, b, k⟩ => lt.ne (num_inj _ _ _ _ k).1) ((zero_iff m _ _).2 z))
  · have l1 := (mem_filter.1 (mem_coe.1 hp)).2.1; have l2 := (mem_filter.1 (mem_coe.1 hq)).2.1
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have a := num_inj _ _ _ _ h1; have b := num_inj _ _ _ _ h2
      exact Prod.ext (Prod.ext a.1 a.2) (Prod.ext b.1 b.2)
    · have a := (num_inj _ _ _ _ h1).1; have b := (num_inj _ _ _ _ h2).1
      rw [a, b] at l1; exact absurd l1 l2.not_gt

end StrongLinks.Examples
