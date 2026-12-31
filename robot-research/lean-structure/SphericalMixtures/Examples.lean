import SphericalMixtures.Main

/-! # Controls

* The three sharp families are `eight_sharp`, `ten_sharp`, `eleven_sharp` in `Sharp.lean`.
* No family is known here that satisfies all hypotheses of `coupling`: that would be an uncolourable family that falls into colourable pieces with every base inside a piece. -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares Finset
open SevenAndThree (RealRays NoSquare)

namespace SphericalMixtures.Examples
open Num

/-- The hypotheses of `defectZero` are met by the eleven rays, and there `d_D` is not zero: the implication costs at least one restriction. -/
theorem eleven_defect : Mixture (orthGraph fun a => toE (eleven a)) (fun _ => 1 / 3) ∧ defect (fun a => toE (eleven a)) ≠ 0 := by
  have col : (orthGraph fun a => toE (eleven a)).Colorable 3 := by
    refine ⟨SimpleGraph.Coloring.mk ![0, 1, 0, 1, 0, 2, 2, 1, 1, 2, 0] fun {a b} h => ?_⟩
    have e : dot (eleven a) (eleven b) = ((dot (eleven a) (eleven b)).1, 0, 0, 0) := by clear h; revert a b; decide +kernel
    rw [orthGraph_adj, inner_toE, e, ev_whole] at h
    have h' : a ≠ b ∧ (dot (eleven a) (eleven b)).1 = 0 := ⟨h.1, by exact_mod_cast h.2⟩
    clear h e; revert a b; decide +kernel
  have u := uniform_of_colorable col
  refine ⟨u, fun h => ?_⟩
  obtain ⟨s, hs, w⟩ := (defectZero _ _ eleven_rays u).1 h
  exact absurd (eleven_sharp w) (not_le.2 hs)

/-- **`Uncolourable` is needed in `coupling`**: one base in one piece meets all other hypotheses (with `s = 0`), and has no crossing. -/
theorem uncolourable_needed : ∃ (x : Fin 3 → E) (piece : Fin 3 → Unit), RealRays x ∧ BasesInside x piece ∧ (∀ i, PieceWorks x piece i 0) ∧ crossings x piece = ∅ := by
  let v : Fin 3 → Vec := ![whole 1 0 0, whole 0 1 0, whole 0 0 1]
  have hx : RealRays fun a => toE (v a) := rays v (by decide +kernel) (by decide +kernel)
  refine ⟨fun a => toE (v a), fun _ => (), hx, fun t _ => ⟨(), fun _ _ => rfl⟩, fun i => ⟨le_rfl, zero_le_one, fun u _ => ?_⟩, ?_⟩
  · have e : noisy (part (fun a => toE (v a)) (fun _ => ()) i) 0 u = fun _ => 1 / 3 := by ext v; simp [noisy]
    rw [e]
    exact @uniform_of_colorable _ (_) _ ⟨SimpleGraph.Coloring.mk (fun w => w.1) fun {a b} h => fun q => h.1 (Subtype.ext q)⟩
  · ext e
    rw [mem_crossings]
    simp only [notMem_empty, iff_false, not_and, not_not]
    intro _; induction e with | _ a b => exact rfl

/-- **The pentagon inequality is needed in `Rules`**: on a listed graph with eight vertices, weight 1/2 on a pentagon meets the base and edge conditions, but is no mixture of colourings. -/
theorem pentagon_needed : ∃ g ∈ listed, ∃ p : Fin g.1 → ℝ, (∀ v, 0 ≤ p v) ∧ (∀ u v w, (graphOf g.1 g.2).Adj u v → (graphOf g.1 g.2).Adj u w → (graphOf g.1 g.2).Adj v w → p u + p v + p w = 1) ∧
    (∀ v w, (graphOf g.1 g.2).Adj v w → p v + p w ≤ 1) ∧ ¬Mixture (graphOf g.1 g.2) p := by
  let e : List (ℕ × ℕ) := [(0, 3), (0, 5), (0, 6), (1, 4), (1, 6), (1, 7), (2, 5), (2, 7), (3, 6), (4, 7), (5, 7)]
  let q : Fin 8 → ℚ := ![1 / 2, 1 / 2, 0, 0, 0, 1 / 2, 1 / 2, 1 / 2]
  have adj : ∀ i j : Fin 8, (graphOf 8 e).Adj i j ↔ i ≠ j ∧ ((i.1, j.1) ∈ e ∨ (j.1, i.1) ∈ e) := fun _ _ => Iff.rfl
  have q0 : ∀ v, 0 ≤ q v := by decide +kernel
  let c : Fin 8 → Fin 8 → Bool := fun i j => i != j && (e.contains (i.1, j.1) || e.contains (j.1, i.1))
  have hc : ∀ {i j : Fin 8}, (graphOf 8 e).Adj i j → c i j = true := fun {i j} h => by
    simp only [c, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, List.contains_iff_mem]; exact h
  have q1 : ∀ u v w, c u v = true → c u w = true → c v w = true → q u + q v + q w = 1 := by decide +kernel
  have q2 : ∀ v w, c v w = true → q v + q w ≤ 1 := by decide +kernel
  refine ⟨(8, e), by decide +kernel, fun v => (q v : ℝ), fun v => ?_, fun u v w h1 h2 h3 => ?_, fun v w h => ?_, fun h => ?_⟩
  · have := q0 v; dsimp only; exact_mod_cast this
  · have := q1 u v w (hc h1) (hc h2) (hc h3); dsimp only; exact_mod_cast this
  · have := q2 v w (hc h); dsimp only; exact_mod_cast this
  · have := (rules_of_mixture h).pentagon ![0, 5, 7, 1, 6] (by decide) fun i => (adj _ _).2 (by revert i; decide +kernel)
    simp [Fin.sum_univ_five, q] at this
    norm_num at this

end SphericalMixtures.Examples
