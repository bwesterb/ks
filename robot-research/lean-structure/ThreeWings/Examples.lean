import ThreeWings.Data
import Exchange.Examples

/-!
# Controls

* `rules_met`: an explicit incidence structure on 29 rays with exactly twelve bases satisfies ALL rules of the search, with fifteen interior rays, three
  ordinary mates of `X`, and whole numbers in place of the logarithms, and has a colouring.  So `Rules` is not contradictory, and in `WingSearch` the condition
  "no colouring" cannot be left out (`colouring_needed`).
* `geometry_met`: the rules of the frame, 051l for the two other axes, and "no colouring" do not exclude each other: the 31 rays of Conway and Kochen in the
  frame of any of their bases.
-/

set_option maxRecDepth 100000

open TriangleRules (GraphUncolourable)
open TwoThreefold

namespace ThreeWings.Control

theorem chk : Chk dat := by
  constructor
  case sub | degrees | rule_B | single | best =>
    intro t ht
    simp only [dat, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  all_goals decide +kernel

lemma col_free : ∀ v ∈ col, ∀ w ∈ col, dat.A v w = false := by decide +kernel
lemma col_hits : ∀ t ∈ dat.B, ∃ v ∈ t, v ∈ col := by
  intro t ht
  simp only [dat, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- **All rules can be met**, by a structure with a colouring. -/
theorem rules_met : ∃ (G : SimpleGraph (Fin 29)) (place : Fin 29 → Place) (p : Fin 3 → Fin 29) (l : Fin 3 → Fin 29 → ℝ),
    Rules G place p l 3 15 ∧ ¬GraphUncolourable G (bases G) :=
  ⟨graph chk, _, _, _, rules chk (by norm_num), fun hU => by
    obtain ⟨t, ht, m⟩ := hU {v | v ∈ col} fun v hv w hw o => by
      have o : dat.A v w = true := o
      rw [col_free v hv w hw] at o; cases o
    rw [bases_eq] at ht
    obtain ⟨v, h1, h2⟩ := col_hits t ht
    exact m v h1 h2⟩

/-- **"No colouring" cannot be left out of `WingSearch`.** -/
theorem colouring_needed : ¬∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ), ¬Rules G place p l 3 15 :=
  fun h => by obtain ⟨G, place, p, l, R, -⟩ := rules_met; exact h G place p l R

end ThreeWings.Control

open Classical in
/-- **The geometric rules and "no colouring" do not exclude each other**: the 31 rays of Conway and Kochen, in the frame of any base. -/
theorem ThreeWings.geometry_met {e : Fin 3 → TriangleRules.E} {p : Fin 3 → _} (he : Orthonormal ℝ e)
    (hp : ∀ i, SixResidual.OnLine Exchange.Examples.ck (e i) (p i)) :
    let G := TriangleRules.orthGraph Exchange.Examples.ck
    let place := placeOf Exchange.Examples.ck e
    Placed G place p (logOf Exchange.Examples.ck e) ∧ GraphUncolourable G (bases G) ∧
      ∀ i : Fin 3, ∑ s, ∑ s', |(ThreeWings.signed G place p (i + 1) s : ℤ) - ThreeWings.signed G place p (i + 2) s'| ≤ 2 * ((free G (p i)).card - 4) :=
  ⟨placed_of (SixResidual.ks_rays Exchange.Examples.ck_isKS) he hp, unc Exchange.Examples.ck_isKS, ThreeWings.axes_bound Exchange.Examples.ck_isKS he hp⟩
