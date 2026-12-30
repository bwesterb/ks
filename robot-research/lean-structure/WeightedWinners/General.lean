import WeightedWinners.Main

/-!
# More general forms, for other structures

* `selection_any`: the selection with weights in any dimension, for bases of any sizes.
* `Bows.total_plain` (`Count.lean`): the inequality of 026 for `s ≥ 4` bow-ties and `11 - 2 s` loose bases.
* `hit_single`, `hit_pair`, `centre_protected`, `centre_plain`, `private_plain` (`Local.lean`): the shares of
  single rays, for any graph.
* `two_bow_ties`: the gains at the right angles between two bow-ties, for any graph without a colouring condition.
-/

open MeasureTheory
open Classical TriangleRules

namespace WeightedWinners

open EndPrices
open TakeOver (Position)
open SharedWinner (Shared)

/-- **[LEAN] Selection with weights, any dimension**, bases of any sizes with at most one shared ray each. -/
theorem selection_any {V : Type} [Finite V] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] {G : SimpleGraph V} {T : Finset (Finset V)}
    {x : V → H} {ω : V → V → ℝ} (hω : ∀ v u, 0 < ω v u) (hx : Position G x) (hG : GraphUncolourable G T)
    (hc : ∀ t ∈ T, t.Nonempty ∧ G.IsClique t)
    (h1 : ∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, Shared T v → Shared T w → v = w) :
    ∀ᵐ p ∂(volume : Measure H), ∃ v, p ∈ BeatenW G T x ω v :=
  selection_ae_w hω hx hG hc h1

/-- **[LEAN] Two bow-ties** `X`, `Y` without common rays, in any graph with an embedding (its other parts and
colourings do not matter): `r` right angles between their mates, `i` of a centre with a mate of the other.  The
sum of `F = (1 - 2 cos²)²` over all ends at mates is at least `λ (r - 2) + 0.333 i` for each `λ` between 0.177
and 0.333. -/
theorem two_bow_ties {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E} (hx : IsEmbedding G x) {X Y : V}
    {w u : Fin 2 → Fin 2 → V} (H : Two G X Y w u) (hX : IsShared G X) (hY : IsShared G Y) {L : ℝ}
    (L0 : 177 ≤ L) (L1 : L ≤ 333) :
    L * ((RR G X Y).card - 2) + 333 * ((Arr G X Y).card + (Arr G Y X).card) ≤
      1000 * (TT G x (fun _ _ => False) X Y + TT G x (fun _ _ => False) Y X) := by
  have h := pair_gain (Om := fun _ _ => False) hx H (fun _ _ h => h.elim) hX hY L0 L1
  have o : ∀ X Y, om G (fun _ _ => False) X Y = 0 := fun X Y => by unfold om; simp
  rw [o, o] at h
  simpa using h

end WeightedWinners
