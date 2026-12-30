import TurnsHarmonic.Statement
import WeightedWinners.Select

/-!
# The selection with several centres in one base  (031b, section 3 of 040b)

Every centre that wins a base is chosen, then the private winners of the bases without a winning centre.  Two chosen
rays at a right angle are an extra pair, or two centres of one base.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace TurnsHarmonic

open TakeOver (share Position)
open SharedWinner WeightedWinners

variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E} {p : E}

/-- `u` is a blocker of `v`: an extra neighbour, or both are centres at a right angle. -/
def Blocks (G : SimpleGraph V) (T : Finset (Finset V)) (v u : V) : Prop :=
  G.Adj v u ∧ ((¬∃ t ∈ T, v ∈ t ∧ u ∈ t) ∨ (Shared T v ∧ Shared T u))

theorem Blocks.symm {v u : V} (h : Blocks G T v u) : Blocks G T u v :=
  ⟨h.1.symm, h.2.imp (fun h ⟨t, ht, h1, h2⟩ => h ⟨t, ht, h2, h1⟩) fun h => ⟨h.2, h.1⟩⟩

/-- **The event of `v`**: it wins some base, and some blocker beats it in the weighted comparison. -/
def BeatB (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (ω : V → V → ℝ) (v : V) : Set E :=
  {p | (∃ t ∈ T, Wins x p t v) ∧ ∃ u, Blocks G T v u ∧ ω v u ^ 2 * share p (x v) < ω u v ^ 2 * share p (x u)}

theorem selection_point_b (ω : V → V → ℝ) (hG : GraphUncolourable G T)
    (hc : ∀ t ∈ T, t.Nonempty ∧ G.IsClique t)
    (tie : ∀ v u, G.Adj v u → share p (x v) ≠ share p (x u))
    (tie' : ∀ v u, G.Adj v u → ω v u ^ 2 * share p (x v) ≠ ω u v ^ 2 * share p (x u)) :
    ∃ v, p ∈ BeatB G T x ω v := by
  have win : ∀ t ∈ T, ∃ v, Wins x p t v := by
    intro t ht
    obtain ⟨v, hv, hm⟩ := t.exists_max_image (fun v => share p (x v)) (hc t ht).1
    exact ⟨v, hv, fun w hw hwv => (hm w hw).lt_of_ne (tie w v ((hc t ht).2 hw hv hwv))⟩
  have : ∃ v ∈ chosen T x p, ∃ w ∈ chosen T x p, G.Adj v w := by
    by_contra hn
    push Not at hn
    obtain ⟨t, ht, hm⟩ := hG (chosen T x p) hn
    obtain ⟨v, hv⟩ := win t ht
    have := hm v hv.1
    simp only [chosen, Set.mem_ofPred_eq, not_exists, not_and, not_or] at this
    obtain ⟨-, h3⟩ := this t ht hv
    push Not at h3
    obtain ⟨w, hw, hws, s, hs, hsw⟩ := h3
    exact hm w hw ⟨s, hs, hsw, Or.inl hws⟩
  obtain ⟨v, ⟨s, hs, hsv, kv⟩, w, ⟨t, ht, htw, kw⟩, hvw⟩ := this
  have no : (¬∃ r ∈ T, v ∈ r ∧ w ∈ r) ∨ (Shared T v ∧ Shared T w) := by
    by_contra hn
    push Not at hn
    obtain ⟨⟨r, hr, hv, hw⟩, hss⟩ := hn
    by_cases sv : Shared T v <;> by_cases sw : Shared T w
    · exact hss sv sw
    · obtain rfl := eq_of_not_shared sw ht hr htw.1 hw
      exact (kw.resolve_left sw) v hv sv s hs hsv
    · obtain rfl := eq_of_not_shared sv hs hr hsv.1 hv
      exact (kv.resolve_left sv) w hw sw t ht htw
    · obtain rfl := eq_of_not_shared sw ht hr htw.1 hw
      obtain rfl := eq_of_not_shared sv hs hr hsv.1 hv
      exact hvw.ne (hsv.unique htw)
  have b : Blocks G T v w := ⟨hvw, no⟩
  rcases lt_or_gt_of_ne (tie' v w hvw) with h | h
  · exact ⟨v, ⟨s, hs, hsv⟩, w, b, h⟩
  · exact ⟨w, ⟨t, ht, htw⟩, v, b.symm, h⟩

/-- **The shares of the events add up to at least 1**, for any positive weights. -/
theorem shares_ge_one_b [Fintype V] {ω : V → V → ℝ} (hω : ∀ v u, 0 < ω v u) (hx : Position G x)
    (hG : GraphUncolourable G T) (hc : ∀ t ∈ T, G.IsNClique 3 t) :
    1 ≤ ∑ v, PatternRule.dir.real (BeatB G T x ω v) := by
  have h : ∀ (r s : V → V → ℝ), (∀ v u, 0 < r v u) → (∀ v u, 0 < s v u) →
      ∀ᵐ p ∂(volume : Measure E), ∀ v u, G.Adj v u → r v u ^ 2 * share p (x v) ≠ s v u ^ 2 * share p (x u) := by
    intro r s hr hs
    rw [ae_all_iff]; intro v
    rw [ae_all_iff]; intro u
    by_cases hvu : G.Adj v u
    · have := ties_null_w (hx.ne_zero v) (hx.ne_zero u) (hx.orth v u hvu) (hr v u) (hs v u)
      rw [ae_iff]
      simpa [hvu] using this
    · simp [hvu]
  have s : ∀ᵐ p ∂(volume : Measure E), ∃ v, p ∈ BeatB G T x ω v := by
    filter_upwards [h (fun _ _ => 1) (fun _ _ => 1) (by simp) (by simp), h ω (fun v u => ω u v) hω fun v u => hω u v]
      with p hp hp'
    exact selection_point_b ω hG (fun t ht => ⟨Finset.card_pos.1 (by rw [(hc t ht).card_eq]; norm_num),
      (hc t ht).isClique⟩) (by simpa using hp) hp'
  have h : ∀ᵐ p ∂PatternRule.dir, p ∈ ⋃ v ∈ (Finset.univ : Finset V), BeatB G T x ω v := by
    filter_upwards [TakeOver.dir_ac.ae_le s] with p ⟨v, hv⟩
    simpa using ⟨v, hv⟩
  have e : PatternRule.dir.real (⋃ v ∈ (Finset.univ : Finset V), BeatB G T x ω v) = 1 :=
    (measureReal_congr (Filter.eventuallyEqSet_univ.2 h)).trans probReal_univ
  exact e.symm.le.trans (measureReal_biUnion_finset_le _ _)

end TurnsHarmonic
