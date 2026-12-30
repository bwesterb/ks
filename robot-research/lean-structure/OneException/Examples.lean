import OneException.Main
import Cutting.Examples

/-!
# Controls

* `triangle_exposed`, `edge_not_exposed`: in a triangle every vertex is exposed, in a single edge none.
* `path_exposed`: in a path of three vertices the two ends are exposed and the middle is not: exposed vertices can be independent.
* `met`: the 31 rays of Conway and Kochen have no colouring and two different extra rays (shown directly): the conclusion of
  `TwoExtraBipartite` and `TwoExtraOrCycle` is not absurd.
* `needs_minimal`: two bases with a common ray satisfy all other hypotheses of `ThirtyRays`, with five rays: uncolourability is
  needed.  They have no extra ray, so it is needed in the two statements on extra rays as well.

No instance of `Setup` or `Tight` is given.  A list as in `Tight` would be a list of at most 30 rays without a colouring; none is
known, and `EqualityCase`, `Omission`, `EqualitySizes` are steps towards excluding it.
-/

open Classical
open TriangleRules Exchange Cutting Exchange.Examples SharedDegree

namespace OneException.Examples

theorem triangle_exposed (a : Fin 3) : Exposed (⊤ : SimpleGraph (Fin 3)) Finset.univ a := by
  refine ⟨by simp, Finset.univ.erase a, ⟨by simp, ⟨fun b => -(a + b), ?_⟩, fun M _ hM => ?_⟩, by simp⟩
  · simp only [SimpleGraph.top_adj, Finset.mem_erase, Finset.mem_univ, and_true]
    revert a; decide
  · have h1 := Finset.card_le_univ M
    have h2 := even_of_matchable hM
    rw [Finset.card_erase_of_mem (by simp), Finset.card_univ]
    simp only [Fintype.card_fin] at h1 ⊢
    obtain ⟨k, hk⟩ := h2
    omega

theorem pair_matchable {W : Type*} [DecidableEq W] {H : SimpleGraph W} {a b : W} (e : H.Adj a b) : Matchable H {a, b} := by
  convert matchable_add matchable_empty (by simp) (by simp) e
  ext; simp

/-- Two joined vertices are not exposed when there is nothing else. -/
theorem pair_not_exposed {W : Type*} [DecidableEq W] {H : SimpleGraph W} {a b : W} (e : H.Adj a b) (c : W) : ¬Exposed H {a, b} c := by
  rintro ⟨hc, M, hM, hcM⟩
  have h1 := hM.2.2 {a, b} subset_rfl (pair_matchable e)
  exact hcM (Finset.eq_of_subset_of_card_le hM.1 h1 ▸ hc)

theorem edge_not_exposed (c : Fin 2) : ¬Exposed (⊤ : SimpleGraph (Fin 2)) {0, 1} c :=
  pair_not_exposed (show (0 : Fin 2) ≠ 1 by decide) c

/-- The path `0 - 1 - 2`. -/
def path3 : SimpleGraph (Fin 3) where
  Adj a b := (a = 1 ∧ b ≠ 1) ∨ (a ≠ 1 ∧ b = 1)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

theorem path_exposed : Exposed path3 Finset.univ 0 ∧ Exposed path3 Finset.univ 2 ∧ ¬Exposed path3 Finset.univ 1 ∧
    ExposedIndependent path3 Finset.univ := by
  have bound : ∀ M : Finset (Fin 3), Matchable path3 M → M.card ≤ 2 := fun M hM => by
    have h1 := Finset.card_le_univ M
    obtain ⟨k, hk⟩ := even_of_matchable hM
    simp only [Fintype.card_fin] at h1
    omega
  have m1 : Matchable path3 {0, 1} := pair_matchable (by unfold path3; decide)
  have m2 : Matchable path3 {2, 1} := pair_matchable (by unfold path3; decide)
  have e1 : ¬Exposed path3 Finset.univ 1 := by
    rintro ⟨-, M, ⟨-, ⟨m, hm⟩, h1⟩, h2⟩
    have h3 := h1 _ (by simp) m1
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by decide) h3)
    obtain ⟨h4, h5, -⟩ := hm a ha
    rcases h5 with ⟨h, -⟩ | ⟨-, h⟩
    · exact h2 (h ▸ ha)
    · exact h2 (h ▸ h4)
  refine ⟨⟨by simp, _, ⟨by simp, m2, fun M _ hM => (bound M hM).trans (by decide)⟩, by decide⟩,
    ⟨by simp, _, ⟨by simp, m1, fun M _ hM => (bound M hM).trans (by decide)⟩, by decide⟩, e1, fun a b ha hb e => ?_⟩
  rcases e with ⟨rfl, -⟩ | ⟨-, rfl⟩
  · exact e1 ha
  · exact e1 hb

theorem met : IsKS ck ∧ SevenCaps.Uncolourable ck (bases ck) ∧ (Partial.raysOf (bases ck)).card ≤ 31 ∧
    IsExtra ck (bases ck) 15 ∧ IsExtra ck (bases ck) 0 := by
  have b : ∀ {a b d : Fin 31}, good (a, b, d) = true → ({a, b, d} : Finset (Fin 31)) ∈ bases ck := fun h =>
    mem_bases.2 (Cutting.Examples.ck_base h)
  refine ⟨ck_isKS, fun c hc => ?_, (Finset.card_le_univ _).trans (by simp), ?_, ?_⟩
  · obtain ⟨u, v, w, n1, n2, n3, o1, o2, o3, u1, u2, u3⟩ := ck_isKS.uncolourable c hc
    refine ⟨{u, v, w}, mem_bases.2 (SimpleGraph.is3Clique_triple_iff.2 ⟨⟨n1, o1⟩, ⟨n2, o2⟩, ⟨n3, o3⟩⟩), fun a ha => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  · exact ⟨{0, 3, 15}, b (by decide +kernel), {1, 7, 15}, b (by decide +kernel), by decide, by decide, by decide, {2, 4, 15},
      b (by decide +kernel), 2, by decide, (ck_orth.2 (by decide +kernel)), by decide, by decide⟩
  · exact ⟨{0, 3, 15}, b (by decide +kernel), {0, 10, 20}, b (by decide +kernel), by decide, by decide, by decide, {0, 24, 27},
      b (by decide +kernel), 24, by decide, (ck_orth.2 (by decide +kernel)), by decide, by decide⟩

theorem needs_minimal : ∃ (T : Finset (Finset (Fin 31))) (h : Fin 31), IsRays ck ∧ (∀ t ∈ T, IsBase ck t) ∧ OnlyException ck T h ∧
    ExposedIndependent (ordGraph h) T ∧ ExposedIndependent (ordGraph h) (unmarked T h) ∧ (Partial.raysOf T).card = 5 ∧
    ∀ v, ¬IsExtra ck T v := by
  have none : ∀ v, ¬IsExtra ck {{1, 7, 15}, {2, 4, 15}} v := by
    rintro v ⟨A, hA, B, hB, hne, hvA, hvB, C, hC, w, hw, -, hwA, hwB⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB hC
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> rcases hC with rfl | rfl <;>
      first | exact hne rfl | exact hwA hw | exact hwB hw
  have ne : ∀ c, ¬Exposed (ordGraph (0 : Fin 31)) {{1, 7, 15}, {2, 4, 15}} c :=
    fun c => pair_not_exposed (H := ordGraph (0 : Fin 31)) (a := {1, 7, 15}) (b := {2, 4, 15}) ⟨by decide, 15, by decide, by decide, by decide⟩ c
  refine ⟨{{1, 7, 15}, {2, 4, 15}}, 0, ⟨ck_isKS.ne_zero, ck_isKS.not_parallel⟩, ?_, ?_, fun a _ h => absurd h (ne a), ?_, ?_, none⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> exact Cutting.Examples.ck_base (by decide +kernel)
  · intro A hA B hB n v _ h1 h2 C hC w hw e
    by_contra! hcon
    exact none v ⟨A, hA, B, hB, n, h1, h2, C, hC, w, hw, e, hcon.1, hcon.2⟩
  · have : unmarked ({{1, 7, 15}, {2, 4, 15}} : Finset (Finset (Fin 31))) 0 = {{1, 7, 15}, {2, 4, 15}} := by
      ext A
      rw [mem_unmarked]
      refine ⟨fun H => H.1, fun hA => ⟨hA, ?_⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl <;> decide
    rw [this]; exact fun a _ h => absurd h (ne a)
  · have : Partial.raysOf ({{1, 7, 15}, {2, 4, 15}} : Finset (Finset (Fin 31))) = {1, 7, 15, 2, 4} := by
      ext v; rw [mem_rays]
      simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]; tauto
    rw [this]; rfl

end OneException.Examples
