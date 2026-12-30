import PromotedCentres.Statement
import WeightedWinners.Select

/-!
# The winner rule with two separate weights  (math-model 043, section 1)

Chosen: every shared ray that wins a base, and the winner of each base in which no chosen shared ray lies.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace PromotedCentres

open TakeOver (share Position)
open SharedWinner (Shared eq_of_not_shared)

section
variable {V : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → H} {p : H}

lemma WinsW.unique {ρ : V → ℝ} {t : Finset V} {v w : V} (h : WinsW ρ x p t v) (h' : WinsW ρ x p t w) : v = w := by
  by_contra hne
  exact lt_asymm (h.2 w h'.1 (Ne.symm hne)) (h'.2 v h.1 hne)

/-- The chosen rays. -/
def picked (T : Finset (Finset V)) (x : V → H) (ρ : V → ℝ) (p : H) : Set V :=
  {v | ∃ t ∈ T, WinsW ρ x p t v ∧ (Shared T v ∨ ∀ w ∈ t, Shared T w → ¬∃ s ∈ T, WinsW ρ x p s w)}

/-- **The winner rule at one direction**, in any inner product space. -/
theorem winner_point (ρ : V → ℝ) (ω : V → V → ℝ) (hG : GraphUncolourable G T)
    (hc : ∀ t ∈ T, t.Nonempty ∧ G.IsClique t)
    (tie : ∀ v u, G.Adj v u → ρ v ^ 2 * share p (x v) ≠ ρ u ^ 2 * share p (x u))
    (tie' : ∀ v u, G.Adj v u → ω v u ^ 2 * share p (x v) ≠ ω u v ^ 2 * share p (x u)) :
    ∃ v, p ∈ Charged G T x ρ ω v := by
  have win : ∀ t ∈ T, ∃ v, WinsW ρ x p t v := by
    intro t ht
    obtain ⟨v, hv, hm⟩ := t.exists_max_image (fun v => ρ v ^ 2 * share p (x v)) (hc t ht).1
    exact ⟨v, hv, fun w hw hwv => (hm w hw).lt_of_ne (tie w v ((hc t ht).2 hw hv hwv))⟩
  have : ∃ v ∈ picked T x ρ p, ∃ w ∈ picked T x ρ p, G.Adj v w := by
    by_contra hn
    push Not at hn
    obtain ⟨t, ht, hm⟩ := hG (picked T x ρ p) hn
    obtain ⟨v, hv⟩ := win t ht
    have := hm v hv.1
    simp only [picked, Set.mem_ofPred_eq, not_exists, not_and, not_or] at this
    obtain ⟨-, h3⟩ := this t ht hv
    push Not at h3
    obtain ⟨w, hw, hws, s, hs, hsw⟩ := h3
    exact hm w hw ⟨s, hs, hsw, Or.inl hws⟩
  obtain ⟨v, ⟨s, hs, hsv, kv⟩, w, ⟨t, ht, htw, kw⟩, hvw⟩ := this
  have both : ∀ r ∈ T, v ∈ r → w ∈ r → Shared T v ∧ Shared T w := by
    intro r hr hv hw
    by_cases sv : Shared T v <;> by_cases sw : Shared T w
    · exact ⟨sv, sw⟩
    · obtain rfl := eq_of_not_shared sw ht hr htw.1 hw
      exact absurd ⟨s, hs, hsv⟩ (kw.resolve_left sw v hv sv)
    · obtain rfl := eq_of_not_shared sv hs hr hsv.1 hv
      exact absurd ⟨t, ht, htw⟩ (kv.resolve_left sv w hw sw)
    · obtain rfl := eq_of_not_shared sw ht hr htw.1 hw
      obtain rfl := eq_of_not_shared sv hs hr hsv.1 hv
      exact absurd (hsv.unique htw) hvw.ne
  rcases lt_or_gt_of_ne (tie' v w hvw) with h | h
  · exact ⟨v, ⟨s, hs, hsv⟩, w, ⟨hvw, both⟩, h⟩
  · exact ⟨w, ⟨t, ht, htw⟩, v, ⟨hvw.symm, fun r hr h1 h2 => (both r hr h2 h1).symm⟩, h⟩

/-- **The winner rule, any dimension.** -/
theorem winner_ae [Finite V] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] {ρ : V → ℝ}
    {ω : V → V → ℝ} (hρ : ∀ v, 0 < ρ v) (hω : ∀ v u, 0 < ω v u) (hx : Position G x) (hG : GraphUncolourable G T)
    (hc : ∀ t ∈ T, t.Nonempty ∧ G.IsClique t) : ∀ᵐ p ∂(volume : Measure H), ∃ v, p ∈ Charged G T x ρ ω v := by
  have h : ∀ (r s : V → V → ℝ), (∀ v u, 0 < r v u) → (∀ v u, 0 < s v u) →
      ∀ᵐ p ∂(volume : Measure H), ∀ v u, G.Adj v u → r v u ^ 2 * share p (x v) ≠ s v u ^ 2 * share p (x u) := by
    intro r s hr hs
    rw [ae_all_iff]; intro v
    rw [ae_all_iff]; intro u
    by_cases hvu : G.Adj v u
    · have := WeightedWinners.ties_null_w (hx.ne_zero v) (hx.ne_zero u) (hx.orth v u hvu) (hr v u) (hs v u)
      rw [ae_iff]
      simpa [hvu] using this
    · simp [hvu]
  filter_upwards [h (fun v _ => ρ v) (fun _ u => ρ u) (fun v _ => hρ v) (fun _ u => hρ u),
    h ω (fun v u => ω u v) hω fun v u => hω u v] with p hp hp'
  exact winner_point ρ ω hG hc hp hp'

end

theorem winnerRule : WinnerRule := fun _ _ _ _ _ hρ hω hx hG hc => winner_ae hρ hω hx hG hc

theorem winnerSum : WinnerSum := by
  intro V _ G T x ρ ω hρ hω hx hG hc
  have h : ∀ᵐ p ∂PatternRule.dir, p ∈ ⋃ v ∈ (Finset.univ : Finset V), Charged G T x ρ ω v := by
    filter_upwards [TakeOver.dir_ac.ae_le (winner_ae hρ hω hx hG hc)] with p ⟨v, hv⟩
    simpa using ⟨v, hv⟩
  have e : PatternRule.dir.real (⋃ v ∈ (Finset.univ : Finset V), Charged G T x ρ ω v) = 1 :=
    (measureReal_congr (Filter.eventuallyEqSet_univ.2 h)).trans probReal_univ
  exact e.symm.le.trans (measureReal_biUnion_finset_le _ _)

end PromotedCentres
