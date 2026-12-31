import OddTransversal.Main1
import SignField.Examples

/-! # Controls for section 1 -/

open scoped InnerProductSpace
open TriangleRules SevenPairs PathsGenerate

namespace OddTransversal.Examples

/-- **The hypotheses can be met**: the Conway-Kochen system (31 rays) is ray-critical, it has a proper four-colouring, and the union `S` of two colours meets every odd cycle, is not
everything, and generates. -/
theorem met : OneCut.RayCritical Exchange.Examples.ck ∧ ∃ S : Set (Fin 31), MeetsOddCycles (orthGraph Exchange.Examples.ck) S ∧ S ≠ Set.univ ∧ reached Exchange.Examples.ck S = Set.univ := by
  have hc := SignField.Examples.ck_hypotheses.1
  obtain ⟨l⟩ := four_colouring hc.ks
  refine ⟨hc, ?_⟩
  -- some colour `m` is used; take two others
  let m := l 0
  obtain ⟨i, j, ij, im, jm⟩ : ∃ i j : Fin 4, i ≠ j ∧ m ≠ i ∧ m ≠ j := by generalize m = m; revert m; decide
  obtain ⟨p, q, h⟩ : ∃ p q : Fin 4, ∀ k, (k = i ∨ k = j) ↔ ¬(k = p ∨ k = q) := by clear im jm; revert i j; decide
  refine ⟨{v | l v = i ∨ l v = j}, odd_cycles_iff.2 ?_, fun e => ?_, generation_colours hc l ij⟩
  · have e : {v | l v = i ∨ l v = j} = ({v | l v = p} ∪ {v | l v = q})ᶜ := by ext v; exact h (l v)
    rw [e]
    exact bipartite_of_two (fun v hv w hw k => l.valid k (hv.trans hw.symm)) fun v hv w hw k => l.valid k (hv.trans hw.symm)
  · have : (0 : Fin 31) ∈ {v | l v = i ∨ l v = j} := e ▸ Set.mem_univ _
    rcases this with k | k
    exacts [im k, jm k]

/-- **False without "no colouring"**: one triangle, `S` one vertex.  The rest is an edge, every other hypothesis holds, but nothing new is reached. -/
theorem needs_uncolourable : ∃ (G : SimpleGraph (Fin 3)) (T : Set (Finset (Fin 3))) (S : Set (Fin 3)), (∀ t ∈ T, G.IsClique t ∧ 3 ≤ t.card) ∧
    (∀ q, ∃ c : Set (Fin 3), (∀ v ∈ c, ∀ w ∈ c, ¬G.Adj v w) ∧ ∀ t ∈ T, q ∉ t → ∃ v ∈ t, v ∈ c) ∧ MeetsOddCycles G S ∧ ¬Generates G S := by
  refine ⟨⊤, {Finset.univ}, {0}, ?_, fun q => ⟨∅, by simp, ?_⟩, odd_cycles_iff.2 ?_, fun g => ?_⟩
  · rintro t rfl; exact ⟨fun a _ b _ ab => ab, by simp⟩
  · rintro t rfl k; exact absurd (Finset.mem_univ q) k
  · refine ⟨SimpleGraph.Coloring.mk (fun v => if v.1 = 1 then 0 else 1) ?_⟩
    rintro ⟨v, hv⟩ ⟨w, hw⟩ vw
    have : v ≠ w := vw
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hv hw
    revert v w; decide
  · have := (generates_iff.1 g) {0} (by rintro v a b rfl rfl ab; exact absurd rfl ab) subset_rfl
    exact absurd (this ▸ Set.mem_univ (1 : Fin 3)) (by simp)

/-- The complete graph on `0, 1, 2, 3` and an isolated vertex `4`. -/
def K : SimpleGraph (Fin 5) where
  Adj a b := a ≠ b ∧ a ≠ 4 ∧ b ≠ 4
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **False without criticality**: `K` has no colouring for its four triangles, the rest of `S = {0, 1}` is bipartite, but the isolated vertex is not reached. -/
theorem needs_critical : ∃ (T : Set (Finset (Fin 5))) (S : Set (Fin 5)), (∀ t ∈ T, K.IsClique t ∧ 3 ≤ t.card) ∧
    (∀ c : Set (Fin 5), (∀ v ∈ c, ∀ w ∈ c, ¬K.Adj v w) → ∃ t ∈ T, ∀ v ∈ t, v ∉ c) ∧ MeetsOddCycles K S ∧ ¬Generates K S := by
  refine ⟨{t | t.card = 3 ∧ 4 ∉ t}, {0, 1}, ?_, fun c hc => ?_, odd_cycles_iff.2 ?_, fun g => ?_⟩
  · rintro t ⟨h3, h4⟩
    exact ⟨fun a ha b hb ab => ⟨ab, fun e => h4 (e ▸ ha), fun e => h4 (e ▸ hb)⟩, h3.ge⟩
  · by_cases k : ∃ v ∈ c, v ≠ 4
    · obtain ⟨v, vc, v4⟩ := k
      refine ⟨{0, 1, 2, 3} \ {v}, ⟨by revert v4; clear vc; revert v; decide, by clear vc; revert v; decide⟩, fun w hw wc => ?_⟩
      have : w ≠ v ∧ w ≠ 4 := by clear wc vc; revert v w; decide
      exact hc w wc v vc ⟨this.1, this.2, v4⟩
    · push Not at k
      exact ⟨{0, 1, 2}, ⟨by decide, by decide⟩, fun w hw wc => absurd (k w wc) (by clear wc; revert w; decide)⟩
  · refine ⟨SimpleGraph.Coloring.mk (fun v => if v.1 = 2 then 0 else 1) ?_⟩
    rintro ⟨v, hv⟩ ⟨w, hw⟩ vw
    have tab : ∀ v w : Fin 5, ¬(v = 0 ∨ v = 1) → ¬(w = 0 ∨ w = 1) → (v ≠ w ∧ v ≠ 4 ∧ w ≠ 4) → (if v = 2 then (0 : Fin 2) else 1) ≠ if w = 2 then 0 else 1 := by decide
    exact tab v w hv hw vw
  · have := (generates_iff.1 g) {v | v ≠ 4} (fun v a b _ _ _ h _ => h.2.1) (by rintro v (rfl | rfl) <;> decide)
    exact absurd (this ▸ Set.mem_univ (4 : Fin 5)) (by simp)

end OddTransversal.Examples
