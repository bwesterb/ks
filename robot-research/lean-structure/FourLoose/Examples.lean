import FourLoose.Need
import FourLoose.Statement
import SixCycles.Degrees

/-!
# Controls

* `hypotheses_met`: 29 different rays in 14 bases, four of them loose, every ray in at most two bases: all hypotheses of the theorem hold (parameter
  `u = 6 / 5`).  So the theorem is not empty.
* `three_forbidden`: three forbidden slots in one base suffice for a failure, so `3 ≤` in section 4 cannot be improved.
-/

open scoped InnerProductSpace

namespace FourLoose.Examples

open Classical TriangleRules
open NoFourfold (Shared through)
open FlatBudget (Flat sharedIn)

/-- The 29 rays, in the coordinates `(√11 a, 5 b, √19 c)`. -/
def tab : Fin 29 → ℤ × ℤ × ℤ := ![(0, 6, 5), (1, 0, 0), (0, 0, 1), (25, 11, 0), (-1, 1, -1), (-475, -209, 330), (-1, 1, 0), (0, 1, 0), (19, 0, -11), (55, -19, 30), (-19, 19, 36), (0, -19, 30), (-5, -6, -5), (25, 11, 30), (1, 0, 1), (19, 17, -6), (-25, 6, 5), (1, 1, 2), (-139, -27, 58), (475, -627, 275), (1, 2, 1), (-13, 4, -3), (-475, -209, 825), (2, 1, 1), (7, -13, 9), (950, -209, -825), (1, 3, 2), (-47, 15, -16), (-475, -209, 550)]

/-- The rays. -/
noncomputable def x₀ (i : Fin 29) : E := !₂[√11 * (tab i).1, 5 * (tab i).2.1, √19 * (tab i).2.2]

/-- The 14 bases. -/
def T₀ : Finset (Finset (Fin 29)) := {{0, 5, 9}, {0, 1, 11}, {1, 2, 7}, {2, 3, 6}, {3, 4, 10}, {4, 8, 12}, {5, 6, 13}, {7, 8, 14}, {9, 10, 15}, {11, 12, 16}, {17, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}}

lemma inner₀ (i j : Fin 29) : ⟪x₀ i, x₀ j⟫_ℝ = ((11 * (tab i).1 * (tab j).1 + 25 * (tab i).2.1 * (tab j).2.1 + 19 * (tab i).2.2 * (tab j).2.2 : ℤ) : ℝ) := by
  have a : √11 * √11 = (11 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have b : √19 * √19 = (19 : ℝ) := Real.mul_self_sqrt (by norm_num)
  simp only [x₀, PiLp.inner_apply, Fin.sum_univ_three]
  simp
  linear_combination (tab i).1 * (tab j).1 * a + (tab i).2.2 * (tab j).2.2 * b

lemma cross₀ : ∀ i j : Fin 29, i ≠ j → (tab i).1 * (tab j).2.1 ≠ (tab i).2.1 * (tab j).1 ∨ (tab i).1 * (tab j).2.2 ≠ (tab i).2.2 * (tab j).1 ∨
    (tab i).2.1 * (tab j).2.2 ≠ (tab i).2.2 * (tab j).2.1 := by decide +kernel

lemma rays₀ : BowTies.IsRays x₀ where
  ne_zero i h := by
    have := inner₀ i i
    rw [h, inner_zero_left] at this
    have k : ∀ i, 11 * (tab i).1 * (tab i).1 + 25 * (tab i).2.1 * (tab i).2.1 + 19 * (tab i).2.2 * (tab i).2.2 ≠ 0 := by decide +kernel
    exact k i (by exact_mod_cast this.symm)
  not_parallel i j ij r h := by
    have a : √11 ≠ 0 := by positivity
    have b : √19 ≠ 0 := by positivity
    have h0 := congrArg (fun v : E => v 0) h
    have h1 := congrArg (fun v : E => v 1) h
    have h2 := congrArg (fun v : E => v 2) h
    simp [x₀] at h0 h1 h2
    have h0' : ((tab j).1 : ℝ) = r * (tab i).1 := mul_left_cancel₀ a (by linarith)
    have h1' : ((tab j).2.1 : ℝ) = r * (tab i).2.1 := by linarith
    have h2' : ((tab j).2.2 : ℝ) = r * (tab i).2.2 := mul_left_cancel₀ b (by linarith)
    rcases cross₀ i j ij with k | k | k <;> refine k ?_ <;> rify
    · rw [h0', h1']; ring
    · rw [h0', h2']; ring
    · rw [h1', h2']; ring

/-- **All hypotheses of the theorem can be met.** -/
theorem hypotheses_met : ∃ (x : Fin 29 → E) (T : Finset (Finset (Fin 29))), BowTies.IsRays x ∧ (∀ t ∈ T, (orthGraph x).IsNClique 3 t) ∧ Flat T ∧
    T.card = 14 ∧ (T.biUnion id).card = 29 ∧ 4 ≤ (loose T).card := by
  refine ⟨x₀, T₀, rays₀, ?_, ?_, by decide +kernel, by decide +kernel, ?_⟩
  · intro t ht
    have k : ∀ t ∈ T₀, t.card = 3 ∧ ∀ i ∈ t, ∀ j ∈ t, i ≠ j → 11 * (tab i).1 * (tab j).1 + 25 * (tab i).2.1 * (tab j).2.1 + 19 * (tab i).2.2 * (tab j).2.2 = 0 := by
      intro t ht
      simp only [T₀, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    exact ⟨fun i hi j hj ij => ⟨ij, by rw [inner₀, (k t ht).2 i hi j hj ij]; norm_num⟩, (k t ht).1⟩
  · intro v
    have k : ∀ v, (T₀.filter fun t => v ∈ t).card ≤ 2 := by decide +kernel
    convert k v using 2
    ext t; simp [through]
  · have k : ({{17, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}} : Finset (Finset (Fin 29))) ⊆ loose T₀ := by
      intro t ht
      have k : ∀ t ∈ ({{17, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}} : Finset (Finset (Fin 29))), t ∈ T₀ ∧
          ∀ v ∈ t, ∀ s ∈ T₀, v ∈ s → s = t := by
        intro t ht
        constructor
        · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          simp only [T₀, Finset.mem_insert, Finset.mem_singleton]
          rcases ht with h | h | h | h <;> simp [h]
        · intro v hv s hs hvs
          by_contra n
          have d : Disjoint t s := by
            simp only [T₀, Finset.mem_insert, Finset.mem_singleton] at ht hs
            rcases ht with rfl | rfl | rfl | rfl <;>
              rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl n | decide +kernel
          exact Finset.disjoint_left.1 d hv hvs
      refine Finset.mem_filter.2 ⟨(k t ht).1, Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun v hv => ?_)⟩
      obtain ⟨h1, s, hs, s', hs', n, a, b⟩ := SixCycles.mem_sharedIn.1 hv
      exact n (((k t ht).2 v h1 s hs a).trans ((k t ht).2 v h1 s' hs' b).symm)
    have c : ({{17, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}} : Finset (Finset (Fin 29))).card = 4 := by decide +kernel
    exact c ▸ Finset.card_le_card k

/-- **Three forbidden slots can suffice**: all slots of one base. -/
theorem three_forbidden (y : Fin 4 → Fin 3 → E) : Stuck y {(0, 0), (0, 1), (0, 2)} := fun c => Or.inl ⟨0, by
  have : ∀ j : Fin 3, ((0 : Fin 4), j) ∈ ({(0, 0), (0, 1), (0, 2)} : Finset (Fin 4 × Fin 3)) := by decide
  exact this _⟩

end FourLoose.Examples
