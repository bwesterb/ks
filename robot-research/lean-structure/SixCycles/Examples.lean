import SixCycles.General
import ReflectedRepairs.Examples

/-!
# Controls

* `savings_met`: the hypotheses of `LocalSavings` can be met (repeated rays as in `ReflectedRepairs.Examples`).  Whether those of the main theorem can be
  met is not shown: no uncolourable list of 14 bases of 29 or 30 *different* rays with every ray in at most two of them is known to this file.
* `hexagon_near_sharp`: a ring of six with the sum below `0.935`.
* `four_valid`: each of the four graphs has the degrees and no triangle and no four-cycle, so none is superfluous for the graph argument.
* `four_different`: no two of the four graphs are the same up to the numbering.
-/

open scoped InnerProductSpace

namespace SixCycles.Examples

open TriangleRules
open WeightedWinners (Fd)
open FlatBudget (Flat numExtra numPairs numShared)
open ReflectedRepairs (priv)

theorem savings_met : ∃ (V : Type) (_ : Fintype V) (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)),
    TakeOver.Position G x ∧ (∀ t ∈ T, G.IsNClique 3 t) ∧ Flat T ∧ GraphUncolourable G T := by
  obtain ⟨V, i, x, G, T, h1, h2, -, h4, h5⟩ := ReflectedRepairs.Examples.hypotheses_met
  exact ⟨V, i, x, G, T, h1, h2, h4, h5⟩

/-- Six rays. -/
noncomputable def six₀ : Fin 6 → E := ![!₂[2, 4, -1], !₂[16, -5, 12], !₂[-1, 4, 3], !₂[-1, 2, -3], !₂[1, 2, 1], !₂[-2, 1, 0]]

/-- **The number `0.920` cannot be `0.935`.** -/
theorem hexagon_near_sharp : ∃ r : ZMod 6 → E, (∀ i, r i ≠ 0) ∧ (∀ i, ⟪r i, r (i + 1)⟫_ℝ = 0) ∧ ∑ i, Fd (r (i - 1)) (r (i + 1)) < 0.935 := by
  refine ⟨six₀, ?_, ?_, ?_⟩
  · intro i h
    have h0 := congrArg (fun v : E => v 0) h
    change Fin 6 at i
    fin_cases i <;> exact absurd h0 (by norm_num [six₀])
  · intro i
    change Fin 6 at i
    fin_cases i
    · change ⟪six₀ 0, six₀ 1⟫_ℝ = 0; simp [six₀, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · change ⟪six₀ 1, six₀ 2⟫_ℝ = 0; simp [six₀, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · change ⟪six₀ 2, six₀ 3⟫_ℝ = 0; simp [six₀, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · change ⟪six₀ 3, six₀ 4⟫_ℝ = 0; simp [six₀, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · change ⟪six₀ 4, six₀ 5⟫_ℝ = 0; simp [six₀, PiLp.inner_apply, Fin.sum_univ_three]
    · change ⟪six₀ 5, six₀ 0⟫_ℝ = 0; simp [six₀, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · have e : ∑ i : ZMod 6, Fd (six₀ (i - 1 : ZMod 6)) (six₀ (i + 1 : ZMod 6)) = Fd (six₀ 5) (six₀ 1) + Fd (six₀ 0) (six₀ 2) + Fd (six₀ 1) (six₀ 3) +
        Fd (six₀ 2) (six₀ 4) + Fd (six₀ 3) (six₀ 5) + Fd (six₀ 4) (six₀ 0) := Fin.sum_univ_six (fun i : ZMod 6 => Fd (six₀ (i - 1 : ZMod 6)) (six₀ (i + 1 : ZMod 6)))
    refine lt_of_eq_of_lt e ?_
    unfold WeightedWinners.Fd WeightedWinners.cosq
    simp only [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three]
    simp [six₀]
    norm_num

/-! ### The four graphs -/

/-- Degrees two and three, four of the former, no two of these joined, no triangle, no four-cycle, 13 edges. -/
theorem four_valid : ∀ g : Fin 4, (∀ i, dj g i = if i.1 < 6 then 3 else 2) ∧ (∀ i j : Fin 10, 6 ≤ i.1 → 6 ≤ j.1 → ¬Joined g i j) ∧
    (∀ i j k, Joined g i j → Joined g j k → ¬Joined g k i) ∧ (∀ i j k l, i ≠ k → j ≠ l → Joined g i j → Joined g j k → Joined g k l → ¬Joined g l i) := by
  have a : ∀ g : Fin 4, (∀ i, dj g i = if i.1 < 6 then 3 else 2) ∧ (∀ i j : Fin 10, 6 ≤ i.1 → 6 ≤ j.1 → ¬Joined g i j) := by decide +kernel
  have b : ∀ (g : Fin 4) (i j k : Fin 10), Joined g i j → Joined g j k → ¬Joined g k i := by decide +kernel
  have c : ∀ (g : Fin 4) (i k : Fin 10), i ≠ k → ∀ j, Joined g i j → Joined g j k → ∀ l, j ≠ l → Joined g k l → ¬Joined g l i := by decide +kernel
  exact fun g => ⟨(a g).1, (a g).2, b g, fun i j k l ik jl h1 h2 h3 => c g i k ik j h1 h2 l jl h3⟩

/-- The number of vertices joined to `i` that have degree two. -/
def low (g : Fin 4) (i : Fin 10) : ℕ := (Finset.univ.filter fun j => Joined g i j ∧ dj g j = 2).card
/-- The number of vertices of degree three with two such neighbours. -/
def leaves (g : Fin 4) : ℕ := (Finset.univ.filter fun i => dj g i = 3 ∧ low g i = 2).card
/-- The number of vertices of degree two with two such neighbours. -/
def links (g : Fin 4) : ℕ := (Finset.univ.filter fun i => dj g i = 2 ∧ (Finset.univ.filter fun j => Joined g i j ∧ low g j = 2).card = 2).card

/-- **The four graphs are different**, whatever the numbering. -/
theorem four_different (g h : Fin 4) (σ : Fin 10 ≃ Fin 10) (hσ : ∀ i j, Joined g i j ↔ Joined h (σ i) (σ j)) : g = h := by
  have tr : ∀ (p q : Fin 10 → Prop) [DecidablePred p] [DecidablePred q], (∀ i, p i ↔ q (σ i)) → (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
    intro p q _ _ h
    refine Finset.card_bij (fun i _ => σ i) (fun i hi => ?_) (fun i _ j _ e => σ.injective e) (fun j hj => ⟨σ.symm j, ?_, by simp⟩)
    · simpa [← h] using hi
    · simpa [h] using hj
  have d : ∀ i, dj g i = dj h (σ i) := fun i => tr _ _ fun j => hσ i j
  have l : ∀ i, low g i = low h (σ i) := fun i => tr _ _ fun j => by rw [hσ i j, d j]
  have e1 : leaves g = leaves h := tr _ _ fun i => by rw [d i, l i]
  have e2 : links g = links h := tr _ _ fun i => by
    rw [d i, show (Finset.univ.filter fun j => Joined g i j ∧ low g j = 2).card = (Finset.univ.filter fun j => Joined h (σ i) j ∧ low h j = 2).card from
      tr _ _ fun j => by rw [hσ i j, l j]]
  have : ∀ g h : Fin 4, leaves g = leaves h → links g = links h → g = h := by decide +kernel
  exact this g h e1 e2

end SixCycles.Examples
