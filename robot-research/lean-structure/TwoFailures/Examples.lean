import TwoFailures.DataD
import TwoFailures.Counts
import CoincidentFailures.Examples

/-!
# Controls

* `rules_met`: for each of the four rows an explicit graph on 29 vertices with exactly twelve bases satisfies ALL rules, with whole numbers for the logarithms, and has a colouring.  So the rules are not
  contradictory, and "no colouring" cannot be left out of the search (`colouring_needed`).  Nothing says that these graphs are the right angles of real rays.
* `counts_needed`: with 44 rays and 22 bases (085d) the theorem is false: three orthogonal poles that all miss the same base.
-/

set_option maxRecDepth 100000

open scoped InnerProductSpace
open TriangleRules (GraphUncolourable orthGraph E IsKS)
open TwoThreefold hiding sides triples weight
open TwoHighStars.Control (Dat lg sid)

namespace TwoFailures.Control

/-- A colouring: no right angle in `c`, every base is met. -/
def colOK (D : Dat 29) (c : Finset (Fin 29)) : Prop := (∀ v ∈ c, ∀ w ∈ c, D.A v w = false) ∧ ∀ t ∈ D.B, ∃ v ∈ t, v ∈ c

theorem coloured {D : Dat 29} (H : Chk D) {c : Finset (Fin 29)} (h : colOK D c) : ¬GraphUncolourable (graph H) (bases (graph H)) := fun hU => by
  obtain ⟨t, ht, m⟩ := hU {v | v ∈ c} fun v hv w hw o => by
    have o : D.A v w = true := o
    rw [h.1 v hv w hw] at o; cases o
  rw [bases_eq] at ht
  obtain ⟨v, h1, h2⟩ := h.2 t ht
  exact m v h1 h2

theorem okA : colOK datA colA := by
  refine ⟨by decide +kernel, fun t ht => ?_⟩
  simp only [datA, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem okB : colOK datB colB := by
  refine ⟨by decide +kernel, fun t ht => ?_⟩
  simp only [datB, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem okC : colOK datC colC := by
  refine ⟨by decide +kernel, fun t ht => ?_⟩
  simp only [datC, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem okD : colOK datD colD := by
  refine ⟨by decide +kernel, fun t ht => ?_⟩
  simp only [datD, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- What a control says: all rules hold and there is a colouring. -/
def Met (s : Fin 3 → ℕ) : Prop := ∃ (G : SimpleGraph (Fin 29)) (place : Fin 29 → Place) (p : Fin 3 → Fin 29) (l : Fin 3 → Fin 29 → ℝ), Rules G place p l s ∧ ¬GraphUncolourable G (bases G)

/-- **All rules can be met in each of the four rows**, if a colouring is allowed. -/
theorem rules_met : Met ![3, 3, 3] ∧ Met ![3, 3, 4] ∧ Met ![3, 3, 5] ∧ Met ![3, 4, 4] :=
  ⟨⟨_, _, _, _, rules chkA (by decide +kernel) (Or.inl rfl), coloured chkA okA⟩, ⟨_, _, _, _, rules chkB (by decide +kernel) (Or.inr (Or.inl rfl)), coloured chkB okB⟩,
    ⟨_, _, _, _, rules chkC (by decide +kernel) (Or.inr (Or.inr (Or.inl rfl))), coloured chkC okC⟩, ⟨_, _, _, _, rules chkD (by decide +kernel) (Or.inr (Or.inr (Or.inr rfl))), coloured chkD okD⟩⟩

/-- So "no colouring" is needed. -/
theorem colouring_needed : ¬∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ) (s : Fin 3 → ℕ), ¬Rules G place p l s := fun h => by
  obtain ⟨G, place, p, l, R, -⟩ := rules_met.1
  exact h G place p l _ R

open Classical in
theorem mem_clique {V : Type} [Fintype V] {G : SimpleGraph V} {t : Finset V} : t ∈ bases G ↔ G.IsNClique 3 t := SimpleGraph.mem_cliqueFinset_iff

open CoincidentFailures in
/-- **The two numbers are needed**: an uncolourable system of 44 rays (22 bases, all right angles and all bases count) and three orthogonal poles that all miss the same base. -/
theorem counts_needed : ∃ (x : Fin 44 → E) (q : Fin 3 → E) (F : Finset (Fin 44)), IsKS x ∧ (bases (orthGraph x)).card = 22 ∧ (∀ i, q i ≠ 0) ∧ (∀ i j, i ≠ j → ⟪q i, q j⟫_ℝ = 0) ∧
    ∀ i, Misses x (bases (orthGraph x)) (q i) F := by
  have R := two_systems.2
  have e : bases (orthGraph (ray rows44 : Fin 44 → E)) = list 44 (need44 ++ spare44) := by
    ext t; rw [← R.all t]; exact mem_clique
  have sub : list 44 need44 ⊆ list 44 (need44 ++ spare44) := (R.minimal _ (Finset.Subset.refl _)).1 R.setting.uncolourable
  refine ⟨ray rows44, fun i => vec1 (poles i), base 44 (6, 35, 36), ⟨R.setting.rays.ne_zero, R.setting.rays.not_parallel, fun c hc => ?_⟩, ?_, R.poles.1, R.poles.2, fun i => ?_⟩
  · obtain ⟨t, ht, h⟩ := R.setting.uncolourable c fun v hv w hw a => hc v hv w hw a.1 a.2
    obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := Finset.card_eq_three.1 (R.setting.bases t ht).card_eq
    have k := (R.setting.bases _ ht).isClique
    exact ⟨a, b, d, ab, ad, bd, (k (by simp) (by simp) ab).2, (k (by simp) (by simp) ad).2, (k (by simp) (by simp) bd).2, h a (by simp), h b (by simp), h d (by simp)⟩
  · rw [e, R.card.1]; decide
  · have := R.misses _ (Finset.Subset.refl _) sub i
    rw [e]; convert this using 2; fin_cases i <;> rfl

end TwoFailures.Control
