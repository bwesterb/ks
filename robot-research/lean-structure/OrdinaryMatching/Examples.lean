import OrdinaryMatching.DataC
import OrdinaryMatching.Frame

/-!
# Controls

* `rules_met`: for each of the three rows an explicit graph on 29 vertices with exactly twelve bases satisfies ALL rules of 066i (`LinkRules`, so `Rules` too), with whole numbers for the logarithms, and has a
  colouring.  So the rules are not contradictory, and "no colouring" cannot be left out of the searches (`colouring_needed`, for the search of 066i).
* `long_end`: in these graphs an extra pair of ordinary rays has an end with `k = 4`, so no small end (`small_load`): the theorem is not a consequence of the local rules.
-/

set_option maxRecDepth 100000

open TriangleRules (GraphUncolourable)
open TwoThreefold hiding sides triples weight
open TwoHighStars.Control (Dat lg sid)

namespace OrdinaryMatching.Control

/-- A colouring: no right angle in `c`, every base is met. -/
def colOK {n : ℕ} (D : Dat n) (c : Finset (Fin n)) : Prop := (∀ v ∈ c, ∀ w ∈ c, D.A v w = false) ∧ ∀ t ∈ D.B, ∃ v ∈ t, v ∈ c

theorem coloured {n : ℕ} {D : Dat n} (H : Chk D) {c : Finset (Fin n)} (h : colOK D c) : ¬GraphUncolourable (graph H) (bases (graph H)) := fun hU => by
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

/-- What a control says: all rules hold, `k(y) = 4`, and there is a colouring. -/
def Met (s : Fin 3 → ℕ) : Prop := ∃ (G : SimpleGraph (Fin 29)) (place : Fin 29 → Place) (l : Fin 3 → Fin 29 → ℝ) (x y : Fin 29), LinkRules G place l x y s ∧ load G y = 4 ∧ ¬GraphUncolourable G (bases G)

/-- **All rules can be met in each of the three rows**, if a colouring is allowed. -/
theorem rules_met : Met ![1, 2, 0] ∧ Met ![1, 2, 1] ∧ Met ![2, 2, 0] := by
  refine ⟨⟨_, _, _, _, _, link_rules chkA (by decide +kernel) (Or.inl rfl), ?_, coloured chkA okA⟩,
    ⟨_, _, _, _, _, link_rules chkB (by decide +kernel) (Or.inr (Or.inl rfl)), ?_, coloured chkB okB⟩,
    ⟨_, _, _, _, _, link_rules chkC (by decide +kernel) (Or.inr (Or.inr rfl)), ?_, coloured chkC okC⟩⟩
  all_goals rw [load_eq]; decide +kernel

/-- So "no colouring" is needed: the rules alone are not contradictory. -/
theorem colouring_needed : ¬∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (l : Fin 3 → V → ℝ) (x y : V) (s : Fin 3 → ℕ), ¬LinkRules G place l x y s := fun h => by
  obtain ⟨G, place, l, x, y, R, -⟩ := rules_met.1
  exact h G place l x y _ R

/-- **The local rules do not give the theorem**: in each row there is an extra pair of rays in two bases with an end with `k = 4`; at a small end `k = 3`. -/
theorem long_end {s : Fin 3 → ℕ} (h : Met s) : ∃ (G : SimpleGraph (Fin 29)) (x y : Fin 29), CommonMate.Extra G x y ∧ mul G x = 2 ∧ mul G y = 2 ∧ load G y = 4 := by
  obtain ⟨G, place, l, x, y, R, h4, -⟩ := h
  exact ⟨G, x, y, R.toFrame.extra, R.two.1, R.two.2, h4⟩

theorem small_load {V : Type} [Fintype V] {G : SimpleGraph V} {v : V} (h : SmallEnd G v) : EndPrices.kk G v = 3 := by
  unfold EndPrices.kk; rcases h with h | h <;> omega

end OrdinaryMatching.Control
