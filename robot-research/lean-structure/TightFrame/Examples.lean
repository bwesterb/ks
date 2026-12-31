import TightFrame.Main

/-! # The 30-ray near miss (section 5) and controls -/

open scoped InnerProductSpace
open TriangleRules

namespace TightFrame.Examples

/-- A base from its three right angles. -/
theorem base_of {u v w : E} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (uv : ⟪u, v⟫_ℝ = 0) (uw : ⟪u, w⟫_ℝ = 0) (vw : ⟪v, w⟫_ℝ = 0) :
    IsBase ![u, v, w] where
  ne_zero k := by fin_cases k; exacts [hu, hv, hw]
  orth k l hkl := by
    fin_cases k <;> fin_cases l
    exacts [(hkl rfl).elim, uv, uw, by rw [real_inner_comm]; exact uv, (hkl rfl).elim, vw, by rw [real_inner_comm]; exact uw,
      by rw [real_inner_comm]; exact vw, (hkl rfl).elim]
  card := by simp

/-! ### The near miss -/

/-- The neighbours of a vertex, as bits. -/
def nb : Fin 30 → ℕ := ![16781318, 34603013, 134348803, 16785456, 541065256, 276824088, 536890368, 33587968, 69206656, 268697984, 134744128, 67175488, 285278209, 153092104, 553680960, 50348160, 335550464, 671350788, 805437952, 176161792, 104857602, 201335040, 605028368, 302514208, 61449, 9994370, 7407872, 2761732, 8720928, 4603984]

/-- The graph of line 58 of `open_all.g6`. -/
def nearMiss : SimpleGraph (Fin 30) where
  Adj v w := (nb v).testBit w = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

/-- The characters of that line after the first (which says: 30 vertices), each minus 63. -/
def g6 : List ℕ := [56, 4, 24, 0, 0, 1, 0, 24, 4, 0, 17, 32, 0, 4, 0, 0, 16, 0, 2, 1, 0, 1, 32, 32, 0, 0, 0, 32, 8, 0, 16, 1, 0, 0, 0, 0, 8, 16, 0, 16, 0, 1, 0, 32, 0, 8, 36, 0, 60, 0, 16, 16, 4, 25, 0, 4, 33, 7, 1, 0, 18, 10, 32, 1, 4, 34, 33, 0, 10, 0, 38, 8, 0]

/-- The graph is the one of the line in graph6 format: for `v < w` the pair is bit number `w (w - 1) / 2 + v`. -/
theorem nearMiss_g6 : ∀ v w : Fin 30, v < w →
    (nb v).testBit w = (g6.getD ((w.val * (w.val - 1) / 2 + v.val) / 6) 0).testBit (5 - (w.val * (w.val - 1) / 2 + v.val) % 6) := by
  decide +kernel

/-- The table of section 5; vertices 0 to 5 are 24, 25, 27, 26, 29, 28, so the pairs are `i, i + 3`. -/
noncomputable def shape : Shape where
  target a := (![![1, 4], ![2, 5], ![0, 3], ![1, 4], ![2, 5], ![0, 3]] : Fin 6 → Fin 2 → Fin 6) a.1 a.2
  loopless := by decide
  simple := by decide
  no_opposite := by decide
  indegree := by decide
  last := Equiv.ofBijective (fun k : Fin 4 × Fin 3 =>
    (![![(5, 0), (3, 0), (4, 0)], ![(2, 0), (3, 1), (1, 1)], ![(0, 0), (2, 1), (4, 1)], ![(0, 1), (1, 0), (5, 1)]] :
      Fin 4 → Fin 3 → Arc) k.1 k.2) (by decide +kernel)

/-- Its orientation is the cyclic one. -/
theorem shape_cyclic : ∀ v w, shape.adj v w = cyc v w := by
  have : ∀ v w : Fin 6, decide (∃ i, (![![1, 4], ![2, 5], ![0, 3], ![1, 4], ![2, 5], ![0, 3]] : Fin 6 → Fin 2 → Fin 6) v i = w) =
    cyc v w := by decide
  exact this

/-- The vertex of a ray. -/
def name : Ray → Fin 30
  | .c v => (![24, 25, 27, 26, 29, 28] : Fin 6 → Fin 30) v
  | .n a => (![![15, 14], ![19, 23], ![13, 21], ![20, 22], ![17, 18], ![12, 16]] : Fin 6 → Fin 2 → Fin 30) a.1 a.2
  | .p a => (![![7, 6], ![10, 5], ![3, 8], ![1, 4], ![2, 9], ![0, 11]] : Fin 6 → Fin 2 → Fin 30) a.1 a.2

/-- The ray of a vertex. -/
def ray (i : Fin 30) : Ray := (![.p (5, 0), .p (3, 0), .p (4, 0), .p (2, 0), .p (3, 1), .p (1, 1), .p (0, 1), .p (0, 0), .p (2, 1), .p (4, 1), .p (1, 0), .p (5, 1), .n (5, 0), .n (2, 0), .n (0, 1), .n (0, 0), .n (5, 1), .n (4, 0), .n (4, 1), .n (1, 0), .n (3, 0), .n (2, 1), .n (3, 1), .n (1, 1), .c 0, .c 1, .c 3, .c 2, .c 5, .c 4] : Fin 30 → Ray) i

theorem ray_name : ∀ r, ray (name r) = r := by
  rintro (v | ⟨v, i⟩ | ⟨v, i⟩)
  · revert v; decide +kernel
  · revert v i; decide +kernel
  · revert v i; decide +kernel

theorem name_ray : ∀ i, name (ray i) = i := by decide +kernel

theorem adj1 : ∀ v : Fin 6, nearMiss.Adj (name (.c v)) (name (.n (v, 0))) ∧ nearMiss.Adj (name (.c v)) (name (.n (v, 1))) ∧
    nearMiss.Adj (name (.n (v, 0))) (name (.n (v, 1))) := by
  change ∀ v : Fin 6, (nb _).testBit _ = true ∧ (nb _).testBit _ = true ∧ (nb _).testBit _ = true
  decide +kernel

theorem adj2 : ∀ a : Arc, nearMiss.Adj (name (.c (shape.target a))) (name (.n a)) ∧
    nearMiss.Adj (name (.c (shape.target a))) (name (.p a)) ∧ nearMiss.Adj (name (.n a)) (name (.p a)) := by
  change ∀ a : Arc, (nb (name (.c ((![![1, 4], ![2, 5], ![0, 3], ![1, 4], ![2, 5], ![0, 3]] : Fin 6 → Fin 2 → Fin 6) a.1 a.2)))).testBit _
    = true ∧ (nb (name (.c ((![![1, 4], ![2, 5], ![0, 3], ![1, 4], ![2, 5], ![0, 3]] : Fin 6 → Fin 2 → Fin 6) a.1 a.2)))).testBit _
    = true ∧ (nb _).testBit _ = true
  decide +kernel

theorem adj3 : ∀ k, ∀ i j : Fin 3, i ≠ j → nearMiss.Adj (name (.p (shape.last (k, i)))) (name (.p (shape.last (k, j)))) := by
  change ∀ k : Fin 4, ∀ i j : Fin 3, i ≠ j → (nb (name (.p ((![![(5, 0), (3, 0), (4, 0)], ![(2, 0), (3, 1), (1, 1)],
    ![(0, 0), (2, 1), (4, 1)], ![(0, 1), (1, 0), (5, 1)]] : Fin 4 → Fin 3 → Arc) k i)))).testBit
      (name (.p ((![![(5, 0), (3, 0), (4, 0)], ![(2, 0), (3, 1), (1, 1)],
    ![(0, 0), (2, 1), (4, 1)], ![(0, 1), (1, 0), (5, 1)]] : Fin 4 → Fin 3 → Arc) k j))) = true
  decide +kernel

/-- **The near miss of the symmetric search has no embedding.** -/
theorem nearMiss_not_embeddable : ¬∃ x : Fin 30 → E, IsEmbedding nearMiss x := by
  rintro ⟨x, hx⟩
  refine not_isPlacement shape (fun r => x (name r)) ⟨fun r => hx.ne_zero _, fun r s hrs => hx.not_parallel _ _ fun e => hrs ?_,
    fun v => ?_, fun a => ?_, fun k => ⟨fun _ => hx.ne_zero _, fun i j hij => hx.orth _ _ (adj3 k i j hij), by simp⟩⟩
  · rw [← ray_name r, ← ray_name s, e]
  · exact base_of (hx.ne_zero _) (hx.ne_zero _) (hx.ne_zero _) (hx.orth _ _ (adj1 v).1) (hx.orth _ _ (adj1 v).2.1) (hx.orth _ _ (adj1 v).2.2)
  · exact base_of (hx.ne_zero _) (hx.ne_zero _) (hx.ne_zero _) (hx.orth _ _ (adj2 a).1) (hx.orth _ _ (adj2 a).2.1) (hx.orth _ _ (adj2 a).2.2)

/-- The graph has 66 edges, counted as 132 ordered pairs; 22 bases have 22 · 3 = 66 right angles. -/
theorem nearMiss_edges : (Finset.univ.filter fun p : Fin 30 × Fin 30 => (nb p.1).testBit p.2 = true).card = 132 := by decide +kernel

/-! ### Control: different rays are needed -/

/-- A shape with the split orientation. -/
noncomputable def splitShape : Shape where
  target a := (![![1, 4], ![2, 5], ![0, 3], ![1, 5], ![2, 3], ![0, 4]] : Fin 6 → Fin 2 → Fin 6) a.1 a.2
  loopless := by decide
  simple := by decide
  no_opposite := by decide
  indegree := by decide
  last := Equiv.ofBijective (fun k : Fin 4 × Fin 3 =>
    (![![(0, 1), (2, 0), (0, 0)], ![(1, 0), (2, 1), (3, 0)], ![(1, 1), (3, 1), (5, 0)], ![(4, 0), (4, 1), (5, 1)]] :
      Fin 4 → Fin 3 → Arc) k.1 k.2) (by decide +kernel)

theorem splitShape_split : ∀ v w, splitShape.adj v w = spl v w := by
  have : ∀ v w : Fin 6, decide (∃ i, (![![1, 4], ![2, 5], ![0, 3], ![1, 5], ![2, 3], ![0, 4]] : Fin 6 → Fin 2 → Fin 6) v i = w) =
    spl v w := by decide
  exact this

/-- An axis for every ray. -/
def ax : Ray → Fin 3
  | .c v => (![0, 0, 1, 2, 1, 2] : Fin 6 → Fin 3) v
  | .n a => (![![1, 2], ![2, 1], ![2, 0], ![1, 0], ![2, 0], ![1, 0]] : Fin 6 → Fin 2 → Fin 3) a.1 a.2
  | .p a => (![![2, 0], ![0, 0], ![1, 1], ![2, 1], ![0, 1], ![2, 2]] : Fin 6 → Fin 2 → Fin 3) a.1 a.2

/-- Without "different lines" the theorem is false: the 22 bases of this shape can be three axes. -/
theorem axes : ∃ x : Ray → E, (∀ r, x r ≠ 0) ∧ (∀ v, IsBase ![x (.c v), x (.n (v, 0)), x (.n (v, 1))]) ∧
    (∀ a, IsBase ![x (.c (splitShape.target a)), x (.n a), x (.p a)]) ∧ ∀ k, IsBase fun j => x (.p (splitShape.last (k, j))) := by
  have nz : ∀ i : Fin 3, (EuclideanSpace.single i 1 : E) ≠ 0 := fun i => by simp
  have o : ∀ i j : Fin 3, i ≠ j → ⟪(EuclideanSpace.single i 1 : E), EuclideanSpace.single j 1⟫_ℝ = 0 := fun i j h => by
    rw [EuclideanSpace.inner_single_left]; simp [h]
  refine ⟨fun r => EuclideanSpace.single (ax r) 1, fun r => nz _, fun v => ?_, fun a => ?_, fun k => ⟨fun _ => nz _, fun i j hij => o _ _ ?_, by simp⟩⟩
  · have : ∀ v : Fin 6, ax (.c v) ≠ ax (.n (v, 0)) ∧ ax (.c v) ≠ ax (.n (v, 1)) ∧ ax (.n (v, 0)) ≠ ax (.n (v, 1)) := by decide +kernel
    exact base_of (nz _) (nz _) (nz _) (o _ _ (this v).1) (o _ _ (this v).2.1) (o _ _ (this v).2.2)
  · have : ∀ a : Arc, ax (.c ((![![1, 4], ![2, 5], ![0, 3], ![1, 5], ![2, 3], ![0, 4]] : Fin 6 → Fin 2 → Fin 6) a.1 a.2)) ≠ ax (.n a) ∧
      ax (.c ((![![1, 4], ![2, 5], ![0, 3], ![1, 5], ![2, 3], ![0, 4]] : Fin 6 → Fin 2 → Fin 6) a.1 a.2)) ≠ ax (.p a) ∧
      ax (.n a) ≠ ax (.p a) := by decide +kernel
    exact base_of (nz _) (nz _) (nz _) (o _ _ (this a).1) (o _ _ (this a).2.1) (o _ _ (this a).2.2)
  · have : ∀ k : Fin 4, ∀ i j : Fin 3, i ≠ j → ax (.p ((![![(0, 1), (2, 0), (0, 0)], ![(1, 0), (2, 1), (3, 0)], ![(1, 1), (3, 1), (5, 0)],
      ![(4, 0), (4, 1), (5, 1)]] : Fin 4 → Fin 3 → Arc) k i)) ≠ ax (.p ((![![(0, 1), (2, 0), (0, 0)], ![(1, 0), (2, 1), (3, 0)],
      ![(1, 1), (3, 1), (5, 0)], ![(4, 0), (4, 1), (5, 1)]] : Fin 4 → Fin 3 → Arc) k j)) := by decide +kernel
    exact this k i j hij

end TightFrame.Examples
