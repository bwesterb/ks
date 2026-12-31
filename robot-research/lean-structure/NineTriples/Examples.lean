import NineTriples.Main

/-! # Controls: the hypotheses can be met, and cannot be dropped -/

open scoped InnerProductSpace
open TriangleRules

namespace NineTriples

set_option maxRecDepth 100000

lemma pattern_of {C : Case} {v : ℝ} (hC : C.Good) (h : C.IsRoot v)
    (k : ∀ i : Fin 26, 9 ≤ i → i < 15 → Quint.isPos C.l (Quint.scale (-1) (Quint.add (Quint.scale 2 (Quint.mul C.r (C.ip X i) (C.ip X i)))
      (Quint.scale (-1) (Quint.mul C.r (C.ip X X) (C.ip i i))))) = true) : Pattern fun i => C.ray v (place i) := by
  have x := Case.exact hC h
  have t : ∀ t ∈ triples, G26.Adj (place t.1) (place t.2.1) ∧ G26.Adj (place t.1) (place t.2.2) ∧ G26.Adj (place t.2.1) (place t.2.2) := ball (by decide +kernel)
  have c : ∀ e ∈ contacts ++ polar, G26.Adj (place e.1) (place e.2) := ball (by decide +kernel)
  have a : ∀ i : Fin 28, i < 21 → ¬G26.Adj (place 27) (place i) := by decide +kernel
  have p : ∀ i : Fin 28, 9 ≤ i → i < 15 → 9 ≤ place i ∧ place i < 15 := by decide +kernel
  refine ⟨fun i => x.ne_zero _, fun s hs => ?_, fun e he => (x.orth _ _).2 (c e he), fun i hi h => a i hi ((x.orth _ _).1 h), fun i h1 h2 => ?_, fun h => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := t s hs
    exact ⟨(x.orth _ _).2 h1, (x.orth _ _).2 h2, (x.orth _ _).2 h3⟩
  · have := Case.cos_bound hC h X (place i) 2 1 (-1) (k _ (p i h1 h2).1 (p i h1 h2).2)
    push_cast at this
    have e : place 27 = X := rfl
    rw [e]; linarith
  · obtain ⟨r, -, e⟩ := h.1
    exact x.not_parallel (place 14) (place 13) (by decide) r e

/-- **Both placements are patterns** in the sense of 056ao3, merged (`m₂ = D̄`) and with `H_B = H_D`: `Pattern` can be met. -/
theorem pattern_exists : ∃ x : Fin 28 → E, Pattern x ∧ ⟪x 5, x 12⟫_ℝ = 0 ∧ Par (x 5) (x 18) ∧ Par (x 22) (x 24) := by
  obtain ⟨v, h⟩ := rootR
  have rf : ∀ i, Par (caseR.ray v i) (caseR.ray v i) := fun i => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  exact ⟨_, pattern_of goodR h (by decide +kernel), ((Case.exact goodR h).orth _ _).2 (by decide +kernel), rf 5, rf 21⟩

theorem pattern_exists' : ∃ x : Fin 28 → E, Pattern x ∧ ⟪x 5, x 12⟫_ℝ = 0 := by
  obtain ⟨v, h⟩ := rootS
  exact ⟨_, pattern_of goodS h (by decide +kernel), ((Case.exact goodS h).orth _ _).2 (by decide +kernel)⟩

/-- **The bound 1/3 is attained**: `f = (e₁; (0,1,1), (0,1,-1))`, `g = (e₂; (1,0,1), (1,0,-1))`; `b = (1,1,-1)`, `d = (1,1,1)`. -/
theorem third_sharp : ∃ f0 f1 f2 g0 g1 g2 b d : E, (f0 ≠ 0 ∧ f1 ≠ 0 ∧ f2 ≠ 0 ∧ g0 ≠ 0 ∧ g1 ≠ 0 ∧ g2 ≠ 0 ∧ b ≠ 0 ∧ d ≠ 0) ∧
    (⟪f0, f1⟫_ℝ = 0 ∧ ⟪f0, f2⟫_ℝ = 0 ∧ ⟪f1, f2⟫_ℝ = 0 ∧ ⟪g0, g1⟫_ℝ = 0 ∧ ⟪g0, g2⟫_ℝ = 0 ∧ ⟪g1, g2⟫_ℝ = 0) ∧
    (⟪f2, g2⟫_ℝ = 0 ∧ ⟪f0, b⟫_ℝ = 0 ∧ ⟪g0, b⟫_ℝ = 0 ∧ ⟪f1, d⟫_ℝ = 0 ∧ ⟪g1, d⟫_ℝ = 0) ∧ 9 * ⟪b, d⟫_ℝ ^ 2 = ⟪b, b⟫_ℝ * ⟪d, d⟫_ℝ := by
  have nz : ∀ (u : E) (i : Fin 3), u i ≠ 0 → u ≠ 0 := fun u i h e => h (by rw [e]; rfl)
  refine ⟨!₂[0, 1, 1], !₂[0, 1, -1], !₂[1, 0, 0], !₂[1, 0, 1], !₂[1, 0, -1], !₂[0, 1, 0], !₂[1, 1, -1], !₂[1, 1, 1], ?_, ?_, ?_, ?_⟩
  · exact ⟨nz _ 1 (by simp), nz _ 1 (by simp), nz _ 0 (by simp), nz _ 0 (by simp), nz _ 0 (by simp), nz _ 1 (by simp), nz _ 0 (by simp), nz _ 0 (by simp)⟩
  all_goals simp only [ip_coord]; norm_num [Matrix.cons_val]

/-- The right angle `f₂ ⟂ g₂` cannot be dropped from the bound: with `f = g` and `b = d` the angle is 0. -/
theorem third_needs : ¬∀ f0 f1 f2 g0 g1 g2 b d : E, f0 ≠ 0 → f1 ≠ 0 → f2 ≠ 0 → g0 ≠ 0 → g1 ≠ 0 → g2 ≠ 0 → ⟪f0, f1⟫_ℝ = 0 → ⟪f0, f2⟫_ℝ = 0 → ⟪f1, f2⟫_ℝ = 0 →
    ⟪g0, g1⟫_ℝ = 0 → ⟪g0, g2⟫_ℝ = 0 → ⟪g1, g2⟫_ℝ = 0 → ⟪f0, b⟫_ℝ = 0 → ⟪g0, b⟫_ℝ = 0 → ⟪f1, d⟫_ℝ = 0 → ⟪g1, d⟫_ℝ = 0 →
    9 * ⟪b, d⟫_ℝ ^ 2 ≤ ⟪b, b⟫_ℝ * ⟪d, d⟫_ℝ := by
  intro h
  have nz : ∀ (u : E) (i : Fin 3), u i ≠ 0 → u ≠ 0 := fun u i h e => h (by rw [e]; rfl)
  have := h !₂[1, 0, 0] !₂[0, 1, 0] !₂[0, 0, 1] !₂[1, 0, 0] !₂[0, 1, 0] !₂[0, 0, 1] !₂[0, 0, 1] !₂[0, 0, 1] (nz _ 0 (by simp)) (nz _ 1 (by simp)) (nz _ 2 (by simp))
    (nz _ 0 (by simp)) (nz _ 1 (by simp)) (nz _ 2 (by simp))
  simp only [ip_coord] at this
  norm_num [Matrix.cons_val] at this

/-- The slip in 056ao3, section 1: "either or both of `H_A = H_C`, `H_B = H_D`" for all five ordinary rows gives 20 lists; the program has 16, since the two rows with `B̄`
allow only one of the additions.  Pure counting. -/
example : 5 * 4 = 20 ∧ 3 * 4 + 2 * 2 = 16 := by decide

end NineTriples
