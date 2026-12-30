import PromotedCentres.Main

/-!
# General forms

Already general: `winner_point`, `winner_ae`, `winnerRule` (any dimension, any bases, any two families of weights);
`loss_le` (any weights, any numbers of bases and blockers); `one_share`, `one_const`, `one_single`, `two_share` (from
tables and checked lists to a share, any weights and blockers); `priv_loss`, `centre_loss` (from rays to azimuths).
-/

open Classical TriangleRules

namespace PromotedCentres

open TakeOver (Position)
open SharedWinner (Shared Extra)

/-- With at most one shared ray per base, only extra pairs are charged. -/
theorem rival_iff_extra {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)}
    (h1 : ∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, Shared T v → Shared T w → v = w) {v u : V} : Rival G T v u ↔ Extra G T v u := by
  refine ⟨fun h => ⟨h.1, fun ⟨t, ht, a, b⟩ => h.1.ne ?_⟩, fun h => ⟨h.1, fun t ht a b => absurd ⟨t, ht, a, b⟩ h.2⟩⟩
  obtain ⟨p, q⟩ := h.2 t ht a b
  exact h1 t ht v a u b p q

/-- The winner sum for bases with at most one shared ray, one weight `ρ` for winning and one weight `ω` per ray for
charging, as in the text. -/
theorem winnerSum_extra {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (ρ ω : V → ℝ)
    (hρ : ∀ v, 0 < ρ v) (hω : ∀ v, 0 < ω v) (hx : Position G x) (hG : GraphUncolourable G T)
    (hc : ∀ t ∈ T, t.Nonempty ∧ G.IsClique t) (h1 : ∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, Shared T v → Shared T w → v = w) :
    1 ≤ ∑ v, PatternRule.dir.real {p | (∃ t ∈ T, WinsW ρ x p t v) ∧
      ∃ u, Extra G T v u ∧ ω v ^ 2 * TakeOver.share p (x v) < ω u ^ 2 * TakeOver.share p (x u)} := by
  have := winnerSum G T x ρ (fun v _ => ω v) hρ (fun v _ => hω v) hx hG hc
  simpa only [Charged, rival_iff_extra h1] using this

/-- **For other patterns**: if the event of each ray is bounded by `B v`, then the numbers `B v` add up to 1 or more. -/
theorem bounds_sum {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E} {ρ : V → ℝ} {ω : V → V → ℝ}
    (hρ : ∀ v, 0 < ρ v) (hω : ∀ v u, 0 < ω v u) (hx : Position G x) (hG : GraphUncolourable G T)
    (hc : ∀ t ∈ T, t.Nonempty ∧ G.IsClique t) {B : V → ℝ} (hB : ∀ v, PatternRule.dir.real (Charged G T x ρ ω v) ≤ B v) :
    1 ≤ ∑ v, B v := (winnerSum G T x ρ ω hρ hω hx hG hc).trans (Finset.sum_le_sum fun v _ => hB v)

end PromotedCentres
