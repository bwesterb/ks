import ElevenThrough28.Main
import Exchange.Examples

/-!
# Controls

* `uncolourable_exists`: 31 rays (Conway and Kochen) have no colouring in the sense of `Colourable28`, so a bound on the bases or a smaller number of
  rays is needed: `bound_needed`.
* `pent_met`: the hypotheses of `Pent` hold for ten integer vectors.
* `check_bites_*`: without its listed outputs the check of the four exceptional graphs fails, and with a number of missing contacts one lower too.
* `noTransverse_bites`: three disjoint bases with an orthogonal triple across them do not satisfy `NoTransverse`.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace ElevenThrough28.Examples

open EndPrices

theorem uncolourable_exists : ∃ x : Fin 31 → E, IsKS x ∧ ¬∃ c, IsColouring x c := by
  refine ⟨Exchange.Examples.ck, Exchange.Examples.ck_isKS, fun ⟨c, hc⟩ => ?_⟩
  obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, n1, n2, n3⟩ := Exchange.Examples.ck_isKS.uncolourable c hc.noPair
  obtain ⟨a, ha, hac⟩ := hc.hits _ (base_of ⟨uv, o1⟩ ⟨uw, o2⟩ ⟨vw, o3⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl <;> contradiction

/-- `Colourable28` with 31 rays and without the bound on the bases is false. -/
theorem bound_needed : ¬∀ {V : Type} [Fintype V] (x : V → E), (∀ v, x v ≠ 0) → (∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) → Fintype.card V ≤ 31 →
    ∃ c, IsColouring x c := fun h => by
  obtain ⟨x, hx, hn⟩ := uncolourable_exists
  exact hn (h x hx.ne_zero hx.not_parallel (by simp))

/-! ### The check -/

theorem check_bites_5 : graphOk (dec 5 (gr lv5 5)) (ce5.getD 5 (0, 0, [])) [] = false := by decide +kernel
theorem check_bites_6 : graphOk (dec 5 (gr lv5 6)) (ce5.getD 6 (0, 0, [])) [] = false := by decide +kernel
theorem check_bites_10 : graphOk (dec 5 (gr lv5 10)) (ce5.getD 10 (0, 0, [])) [] = false := by decide +kernel
theorem check_bites_15 : graphOk (dec 15 (gr lv15 0)) (ce15.getD 0 (0, 0, [])) [] = false := by decide +kernel
theorem check_bites_low : graphOk (dec 5 (gr lv5 6)) (ce5.getD 6 (0, 0, [])) [([(2, 0), (2, 0), (2, 0), (2, 0), (2, 0)], 3)] = false := by decide +kernel

/-! ### The pentagon -/

/-- Five vectors in a ring, `x i ⟂ x (i+1)`, and the five vectors that complete the bases. -/
noncomputable def p10 : Fin 10 → E := ![!₂[1, 0, 0], !₂[0, 1, 1], !₂[1, 1, -1], !₂[1, 0, 1], !₂[0, 1, 0], !₂[0, -1, 1], !₂[-2, 1, -1], !₂[1, -2, -1],
  !₂[-1, 0, 1], !₂[0, 0, -1]]

theorem pent_met : Pent (orthGraph p10) (![0, 1, 2, 3, 4] : Fin 5 → Fin 10) ![5, 6, 7, 8, 9] := by
  refine ⟨fun i => ?_, by decide, by decide⟩
  fin_cases i <;> refine base_of ⟨by decide, ?_⟩ ⟨by decide, ?_⟩ ⟨by decide, ?_⟩ <;>
    simp [p10, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

/-! ### Transverse triples -/

/-- Three bases: the coordinate axes `e₀, e₁, e₂`, each completed in its own plane. -/
noncomputable def t9 : Fin 9 → E := ![!₂[1, 0, 0], !₂[0, 1, 1], !₂[0, 1, -1], !₂[0, 1, 0], !₂[1, 0, 1], !₂[1, 0, -1], !₂[0, 0, 1], !₂[1, 1, 0], !₂[1, -1, 0]]

theorem noTransverse_bites : ({0, 1, 2} : Finset (Fin 9)) ∈ bases (orthGraph t9) ∧ {3, 4, 5} ∈ bases (orthGraph t9) ∧ {6, 7, 8} ∈ bases (orthGraph t9) ∧
    ¬NoTransverse t9 {{0, 1, 2}, {3, 4, 5}, {6, 7, 8}} := by
  refine ⟨?_, ?_, ?_, fun h => ?_⟩
  · refine mem_bases.2 (SimpleGraph.is3Clique_triple_iff.2 ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩) <;> simp [t9, PiLp.inner_apply, Fin.sum_univ_three]
  · refine mem_bases.2 (SimpleGraph.is3Clique_triple_iff.2 ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩) <;> simp [t9, PiLp.inner_apply, Fin.sum_univ_three]
  · refine mem_bases.2 (SimpleGraph.is3Clique_triple_iff.2 ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩) <;> simp [t9, PiLp.inner_apply, Fin.sum_univ_three]
  · refine h {0, 1, 2} (by simp) {3, 4, 5} (by simp) {6, 7, 8} (by simp) (by simp) (by simp) (by simp) 0 (by simp) 3 (by simp) 6 (by simp) ⟨?_, ?_, ?_⟩ <;>
      simp [t9, PiLp.inner_apply, Fin.sum_univ_three]

end ElevenThrough28.Examples
