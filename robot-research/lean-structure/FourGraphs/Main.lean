import FourGraphs.Graph0
import FourGraphs.Graph1
import FourGraphs.Graph2
import FourGraphs.Graph3

/-!
# The four graphs have no embedding: main theorems

* `no_embeddingK`: graph `K` has no embedding in ℝ³ (`TriangleRules.IsEmbedding`).
* `no_solutionK`: stronger: joined vertices orthogonal and only the 8 to 10 pairs in `usedK` on
  different lines is already impossible.
* `last_not_orthK`: in every embedding of graph `K` without its last right angle, the two rays of
  that right angle are not orthogonal.
* `no_copyK`: no graph that contains graph `K` has an embedding.
-/

open scoped InnerProductSpace
open TriangleRules

namespace FourGraphs

theorem IsEmbedding.solution {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n → E}
    (h : IsEmbedding G x) : IsSolution G x := ⟨h.ne_zero, h.orth⟩

theorem IsEmbedding.differentOn {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n → E}
    (h : IsEmbedding G x) {D : List (Fin n × Fin n)} (hD : ∀ p ∈ D, p.1 ≠ p.2) :
    DifferentOn x D := fun p hp => h.not_parallel p.1 p.2 (hD p hp)

/-! ### Graph 0: 18 rays, 30 right angles -/

/-- Graph 0 has no solution in which the pairs in `used0` are on different lines. -/
theorem no_solution0 : ¬∃ x : Fin 18 → E, IsSolution graph0 x ∧ DifferentOn x used0 :=
  fun ⟨_, h, hD⟩ => core0 h hD

/-- **Graph 0 has no embedding.** -/
theorem no_embedding0 : ¬∃ x : Fin 18 → E, IsEmbedding graph0 x :=
  fun ⟨_, h⟩ => core0 (IsEmbedding.solution h) (IsEmbedding.differentOn h (by decide +kernel))

/-- Without the right angle 9-11: in every embedding the rays 9 and 11 are not orthogonal. -/
theorem last_not_orth0 {x : Fin 18 → E} (h : IsEmbedding open0 x) : ⟪x 9, x 11⟫_ℝ ≠ 0 := by
  intro h0
  have key : ∀ v w, graph0.Adj v w → open0.Adj v w ∨ (v = 9 ∧ w = 11) ∨ (v = 11 ∧ w = 9) := by
    decide +kernel
  refine no_embedding0 ⟨x, h.ne_zero, h.not_parallel, fun v w hvw => ?_⟩
  rcases key v w hvw with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.orth v w h1
  · exact h0
  · rw [real_inner_comm]; exact h0

/-- No graph that contains graph 0 has an embedding. -/
theorem no_copy0 {V : Type*} {G : SimpleGraph V} (f : Fin 18 → V) (hf : Function.Injective f)
    (hG : ∀ v w, graph0.Adj v w → G.Adj (f v) (f w)) : ¬∃ x : V → E, IsEmbedding G x :=
  fun ⟨x, h⟩ => no_embedding0 ⟨x ∘ f, fun _ => h.ne_zero _,
    fun _ _ hvw => h.not_parallel _ _ (hf.ne hvw), fun v w hvw => h.orth _ _ (hG v w hvw)⟩

/-! ### Graph 1: 16 rays, 27 right angles -/

/-- Graph 1 has no solution in which the pairs in `used1` are on different lines. -/
theorem no_solution1 : ¬∃ x : Fin 16 → E, IsSolution graph1 x ∧ DifferentOn x used1 :=
  fun ⟨_, h, hD⟩ => core1 h hD

/-- **Graph 1 has no embedding.** -/
theorem no_embedding1 : ¬∃ x : Fin 16 → E, IsEmbedding graph1 x :=
  fun ⟨_, h⟩ => core1 (IsEmbedding.solution h) (IsEmbedding.differentOn h (by decide +kernel))

/-- Without the right angle 7-9: in every embedding the rays 7 and 9 are not orthogonal. -/
theorem last_not_orth1 {x : Fin 16 → E} (h : IsEmbedding open1 x) : ⟪x 7, x 9⟫_ℝ ≠ 0 := by
  intro h0
  have key : ∀ v w, graph1.Adj v w → open1.Adj v w ∨ (v = 7 ∧ w = 9) ∨ (v = 9 ∧ w = 7) := by
    decide +kernel
  refine no_embedding1 ⟨x, h.ne_zero, h.not_parallel, fun v w hvw => ?_⟩
  rcases key v w hvw with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.orth v w h1
  · exact h0
  · rw [real_inner_comm]; exact h0

/-- No graph that contains graph 1 has an embedding. -/
theorem no_copy1 {V : Type*} {G : SimpleGraph V} (f : Fin 16 → V) (hf : Function.Injective f)
    (hG : ∀ v w, graph1.Adj v w → G.Adj (f v) (f w)) : ¬∃ x : V → E, IsEmbedding G x :=
  fun ⟨x, h⟩ => no_embedding1 ⟨x ∘ f, fun _ => h.ne_zero _,
    fun _ _ hvw => h.not_parallel _ _ (hf.ne hvw), fun v w hvw => h.orth _ _ (hG v w hvw)⟩

/-! ### Graph 2: 18 rays, 31 right angles -/

/-- Graph 2 has no solution in which the pairs in `used2` are on different lines. -/
theorem no_solution2 : ¬∃ x : Fin 18 → E, IsSolution graph2 x ∧ DifferentOn x used2 :=
  fun ⟨_, h, hD⟩ => core2 h hD

/-- **Graph 2 has no embedding.** -/
theorem no_embedding2 : ¬∃ x : Fin 18 → E, IsEmbedding graph2 x :=
  fun ⟨_, h⟩ => core2 (IsEmbedding.solution h) (IsEmbedding.differentOn h (by decide +kernel))

/-- Without the right angle 4-13: in every embedding the rays 4 and 13 are not orthogonal. -/
theorem last_not_orth2 {x : Fin 18 → E} (h : IsEmbedding open2 x) : ⟪x 4, x 13⟫_ℝ ≠ 0 := by
  intro h0
  have key : ∀ v w, graph2.Adj v w → open2.Adj v w ∨ (v = 4 ∧ w = 13) ∨ (v = 13 ∧ w = 4) := by
    decide +kernel
  refine no_embedding2 ⟨x, h.ne_zero, h.not_parallel, fun v w hvw => ?_⟩
  rcases key v w hvw with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.orth v w h1
  · exact h0
  · rw [real_inner_comm]; exact h0

/-- No graph that contains graph 2 has an embedding. -/
theorem no_copy2 {V : Type*} {G : SimpleGraph V} (f : Fin 18 → V) (hf : Function.Injective f)
    (hG : ∀ v w, graph2.Adj v w → G.Adj (f v) (f w)) : ¬∃ x : V → E, IsEmbedding G x :=
  fun ⟨x, h⟩ => no_embedding2 ⟨x ∘ f, fun _ => h.ne_zero _,
    fun _ _ hvw => h.not_parallel _ _ (hf.ne hvw), fun v w hvw => h.orth _ _ (hG v w hvw)⟩

/-! ### Graph 3: 17 rays, 28 right angles -/

/-- Graph 3 has no solution in which the pairs in `used3` are on different lines. -/
theorem no_solution3 : ¬∃ x : Fin 17 → E, IsSolution graph3 x ∧ DifferentOn x used3 :=
  fun ⟨_, h, hD⟩ => core3 h hD

/-- **Graph 3 has no embedding.** -/
theorem no_embedding3 : ¬∃ x : Fin 17 → E, IsEmbedding graph3 x :=
  fun ⟨_, h⟩ => core3 (IsEmbedding.solution h) (IsEmbedding.differentOn h (by decide +kernel))

/-- Without the right angle 1-15: in every embedding the rays 1 and 15 are not orthogonal. -/
theorem last_not_orth3 {x : Fin 17 → E} (h : IsEmbedding open3 x) : ⟪x 1, x 15⟫_ℝ ≠ 0 := by
  intro h0
  have key : ∀ v w, graph3.Adj v w → open3.Adj v w ∨ (v = 1 ∧ w = 15) ∨ (v = 15 ∧ w = 1) := by
    decide +kernel
  refine no_embedding3 ⟨x, h.ne_zero, h.not_parallel, fun v w hvw => ?_⟩
  rcases key v w hvw with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.orth v w h1
  · exact h0
  · rw [real_inner_comm]; exact h0

/-- No graph that contains graph 3 has an embedding. -/
theorem no_copy3 {V : Type*} {G : SimpleGraph V} (f : Fin 17 → V) (hf : Function.Injective f)
    (hG : ∀ v w, graph3.Adj v w → G.Adj (f v) (f w)) : ¬∃ x : V → E, IsEmbedding G x :=
  fun ⟨x, h⟩ => no_embedding3 ⟨x ∘ f, fun _ => h.ne_zero _,
    fun _ _ hvw => h.not_parallel _ _ (hf.ne hvw), fun v w hvw => h.orth _ _ (hG v w hvw)⟩

end FourGraphs
