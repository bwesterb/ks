import YuOh.Check

/-!
# Controls

* `cube_embedding`, `cube_four`, `cube_isYuOh`: the thirteen rays meet all hypotheses.
* `cube_not_excluded`: no certificate whatever makes the checker reject the thirteen rays.
* `cube_equality`: the four body diagonals give equality in the test, so its `<` cannot be `≤`.
* `broken`: a wrong move counts as no information.
* `coinciding`: with coinciding rays the terminals of a gadget can be orthogonal.
* `three_do_not_suffice`: three pairwise short rays with a right angle exist (a base).
* `five_ninths_needs`: without a right angle among the five pairs the bound 5/9 is false.
-/

open scoped InnerProductSpace

namespace YuOh

open TriangleRules Interval

noncomputable def cubeE (k : Fin 13) : E := toE (cube k)

theorem cube_pos : ∀ k : Fin 13, dotZ (cube k) (cube k) ≠ 0 := by decide

theorem cubeE_ne (k : Fin 13) : cubeE k ≠ 0 := (orthogonalZ cube_pos).ne_zero k

theorem cube_copy : Copy cubeE id (.refl ℝ E) := fun i => ⟨1, by simp [cubeE]⟩

theorem cube_embedding : IsEmbedding (orthGraph cubeE) cubeE := by
  refine ⟨cubeE_ne, fun v w hvw r h => ?_, fun _ _ h => h.2⟩
  have h3 := cube_ne v w hvw
  have a : ((dotZ (cube v) (cube w) : ℤ) : ℝ) = r * dotZ (cube v) (cube v) := by
    rw [← inner_toE, ← inner_toE]; exact (congrArg (fun u => ⟪cubeE v, u⟫_ℝ) h).trans (real_inner_smul_right _ _ _)
  have b : ((dotZ (cube w) (cube w) : ℤ) : ℝ) = r * (r * dotZ (cube v) (cube v)) := by
    rw [← inner_toE, ← inner_toE]
    refine (congrArg (fun u => ⟪u, u⟫_ℝ) h).trans ?_
    rw [real_inner_smul_left, real_inner_smul_right]; rfl
  have h3' : ((dotZ (cube v) (cube w) : ℤ) : ℝ) ^ 2 < dotZ (cube v) (cube v) * dotZ (cube w) (cube w) := by
    exact_mod_cast h3
  rw [a, b] at h3'
  linarith

theorem cube_isYuOh : IsYuOh cubeE (Set.range diag) Set.univ :=
  ⟨id, .refl ℝ E, cube_copy, rfl, Set.range_id.symm⟩

theorem cube_four : ShortFour (orthGraph cubeE) (Set.range diag) :=
  (shortFour_iff cube_embedding _).2 ⟨_, cube_isYuOh⟩

/-! ### The checker -/

/-- The thirteen rays with their 24 right angles. -/
def cubeGraph : Ring.Graph := ⟨13, [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4), (1, 5), (1, 6), (5, 6),
  (2, 7), (2, 8), (7, 8), (4, 9), (6, 9), (8, 9), (4, 10), (5, 10), (7, 10), (3, 11), (6, 11), (7, 11),
  (3, 12), (5, 12), (8, 12)]⟩

theorem cubeGraph_placeable : Linear.Placeable cubeGraph := by
  refine ⟨fun i => if h : i < 13 then cubeE ⟨i, h⟩ else 0, fun i hi => ?_, ?_⟩
  · have hi' : i < 13 := hi
    simp only [hi', dite_true]; exact cubeE_ne _
  · have h : ∀ e ∈ cubeGraph.edges, ∃ (h1 : e.1 < 13) (h2 : e.2 < 13),
        dotZ (cube ⟨e.1, h1⟩) (cube ⟨e.2, h2⟩) = 0 := by decide +kernel
    intro e he
    obtain ⟨h1, h2, h0⟩ := h e he
    simp only [h1, h2, dite_true, cubeE]
    rw [inner_toE, h0, Int.cast_zero]

theorem cube_not_excluded (C : Cert) : check cubeGraph C = false := by
  cases h : check cubeGraph C with
  | false => rfl
  | true => exact absurd cubeGraph_placeable (sound _ C h)

/-- The best certificate for the four body diagonals: every pair has two correct moves. -/
def cubeCert : Cert :=
  [(9, 1, [ [(6, 5, 1), (8, 7, 2)], [(4, 3, 0), (8, 7, 2)], [(4, 3, 0), (6, 5, 1)] ]),
   (10, 1, [ [(4, 3, 0), (5, 6, 1)], [(4, 3, 0), (7, 8, 2)] ]), (11, 1, [ [(6, 5, 1), (7, 8, 2)] ]), (12, 1, [])]

/-- Equality in the test: the strict sign in the checker is needed. -/
theorem cube_equality :
    2 * pairTotal cubeGraph cubeCert + 45 * squares cubeCert = 15 * weight cubeCert ^ 2 := by decide +kernel

theorem broken : link cubeGraph 9 10 [(6, 5, 1), (7, 7, 2)] = 45 := by decide +kernel

/-! ### The hypotheses -/

/-- Eight vertices with the edges of the gadget, terminals 0 and 1. -/
def eightGraph : SimpleGraph (Fin 8) := SimpleGraph.fromRel fun i j =>
  (i, j) ∈ [((0 : Fin 8), (2 : Fin 8)), (1, 3), (2, 3), (2, 4), (3, 4), (0, 5), (1, 6), (5, 6), (5, 7), (6, 7), (4, 7)]

/-- The terminal 0 lies on the line of 3 and 6. -/
def eightZ : Fin 8 → ℤ × ℤ × ℤ :=
  ![(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 0, 0), (0, 1, 0), (0, 1, 0), (1, 0, 0), (0, 0, 1)]

theorem coinciding : ∃ (V : Type) (G : SimpleGraph V) (x : V → E) (p q : V), Orthogonal G x ∧
    IsGadgetPair G p q ∧ ⟪x p, x q⟫_ℝ = 0 := by
  refine ⟨Fin 8, eightGraph, fun i => toE (eightZ i), 0, 1, ⟨(orthogonalZ (z := eightZ) (by decide)).ne_zero, ?_⟩,
    ⟨2, 3, 4, 5, 6, 7, ?_⟩, by rw [inner_toE, show dotZ (eightZ 0) (eightZ 1) = 0 by decide, Int.cast_zero]⟩
  · have : ∀ v w, eightGraph.Adj v w → dotZ (eightZ v) (eightZ w) = 0 := by
      simp only [eightGraph, SimpleGraph.fromRel_adj]; decide
    intro v w h; rw [inner_toE, this v w h, Int.cast_zero]
  · constructor <;> first | (simp only [eightGraph, SimpleGraph.fromRel_adj]; decide) | decide

theorem three_do_not_suffice : Orthogonal (graphZ cube) cubeE ∧ Short (graphZ cube) 0 1 ∧
    Short (graphZ cube) 0 2 ∧ Short (graphZ cube) 1 2 ∧ ⟪cubeE 0, cubeE 1⟫_ℝ = 0 :=
  ⟨orthogonalZ cube_pos, .inl (by decide), .inl (by decide), .inl (by decide),
    (orthogonalZ cube_pos).orth 0 1 (by decide)⟩

theorem five_ninths_needs : ∃ (V : Type) (G : SimpleGraph V) (x : V → E) (p q r s : V),
    IsEmbedding G x ∧ Five G p q r s ∧ csq (x r) (x s) < 25 / 81 := by
  have g : ∀ i j : Fin 4, i ≠ j → Short (orthGraph cubeE) (diag i) (diag j) := fun i j hij =>
    .inr ⟨_, _, _, _, _, _, cube_copy.gadget cubeE_ne hij⟩
  refine ⟨_, _, cubeE, diag 0, diag 1, diag 2, diag 3, cube_embedding, ⟨g _ _ (by decide), g _ _ (by decide),
    g _ _ (by decide), g _ _ (by decide), g _ _ (by decide)⟩, ?_⟩
  have h : csq (cubeE (diag 2)) (cubeE (diag 3)) = 1 / 9 :=
    csq_diag (cubeE_ne _) (cubeE_ne _) (cube_copy (diag 2)) (cube_copy (diag 3)) (by decide)
  rw [h]; norm_num

end YuOh
