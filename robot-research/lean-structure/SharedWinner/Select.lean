import SharedWinner.Statement
import TakeOver.Main

/-! # The selection: shared winners first, then private winners -/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace SharedWinner

open TakeOver (share Position)

section
variable {V : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → H} {p : H}

lemma mem_basesAt {t : Finset V} {v : V} : t ∈ basesAt T v ↔ t ∈ T ∧ v ∈ t := by simp [basesAt]

lemma eq_of_not_shared {v : V} (h : ¬Shared T v) {s t : Finset V} (hs : s ∈ T) (ht : t ∈ T)
    (h1 : v ∈ s) (h2 : v ∈ t) : s = t := by
  have : (basesAt T v).card ≤ 1 := by unfold Shared at h; omega
  exact Finset.card_le_one.1 this s (mem_basesAt.2 ⟨hs, h1⟩) t (mem_basesAt.2 ⟨ht, h2⟩)

lemma Wins.unique {t : Finset V} {v w : V} (h1 : Wins x p t v) (h2 : Wins x p t w) : v = w := by
  by_contra h
  exact lt_asymm (h1.2 w h2.1 fun e => h e.symm) (h2.2 v h1.1 h)

/-- The 1s: the shared winners, and the private winners of the bases without a shared winner. -/
def chosen (T : Finset (Finset V)) (x : V → H) (p : H) : Set V :=
  {v | ∃ t ∈ T, Wins x p t v ∧
    (Shared T v ∨ ∀ w ∈ t, Shared T w → ∀ s ∈ T, ¬Wins x p s w)}

/-- **Selection at one direction**, in any inner product space: if at `p` no two joined vertices are
equally near, then `p` lies in the event of some ray. -/
theorem selection_point (hG : GraphUncolourable G T) (hc : ∀ t ∈ T, t.Nonempty ∧ G.IsClique t)
    (h1 : ∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, Shared T v → Shared T w → v = w)
    (tie : ∀ v u, G.Adj v u → share p (x v) ≠ share p (x u)) : ∃ v, p ∈ Beaten G T x v := by
  -- every base has a winner
  have win : ∀ t ∈ T, ∃ v, Wins x p t v := by
    intro t ht
    obtain ⟨v, hv, hm⟩ := t.exists_max_image (fun v => share p (x v)) (hc t ht).1
    exact ⟨v, hv, fun w hw hwv => (hm w hw).lt_of_ne (tie w v ((hc t ht).2 hw hv hwv))⟩
  -- no base is without a chosen ray, so two chosen rays are joined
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
  -- they have no common base
  have no : ¬∃ r ∈ T, v ∈ r ∧ w ∈ r := by
    rintro ⟨r, hr, hv, hw⟩
    by_cases sv : Shared T v <;> by_cases sw : Shared T w
    · exact hvw.ne (h1 r hr v hv w hw sv sw)
    · obtain rfl := eq_of_not_shared sw ht hr htw.1 hw
      exact (kw.resolve_left sw) v hv sv s hs hsv
    · obtain rfl := eq_of_not_shared sv hs hr hsv.1 hv
      exact (kv.resolve_left sv) w hw sw t ht htw
    · obtain rfl := eq_of_not_shared sw ht hr htw.1 hw
      obtain rfl := eq_of_not_shared sv hs hr hsv.1 hv
      exact hvw.ne (hsv.unique htw)
  rcases lt_or_gt_of_ne (tie v w hvw) with h | h
  · exact ⟨v, ⟨s, hs, hsv⟩, w, ⟨hvw, no⟩, h⟩
  · exact ⟨w, ⟨t, ht, htw⟩, v, ⟨hvw.symm, fun ⟨r, hr, h2, h3⟩ => no ⟨r, hr, h3, h2⟩⟩, h⟩

/-- **Selection, any dimension**, bases of any sizes. -/
theorem selection_ae [Finite V] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (hx : Position G x) (hG : GraphUncolourable G T) (hc : ∀ t ∈ T, t.Nonempty ∧ G.IsClique t)
    (h1 : ∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, Shared T v → Shared T w → v = w) :
    ∀ᵐ p ∂(volume : Measure H), ∃ v, p ∈ Beaten G T x v := by
  have h : ∀ᵐ p ∂(volume : Measure H), ∀ v u, G.Adj v u → share p (x v) ≠ share p (x u) := by
    rw [ae_all_iff]; intro v
    rw [ae_all_iff]; intro u
    by_cases hvu : G.Adj v u
    · have := TakeOver.ties_null (hx.ne_zero v) (hx.ne_zero u) (hx.orth v u hvu)
      rw [ae_iff]
      simpa [hvu] using this
    · simp [hvu]
  filter_upwards [h] with p hp
  exact selection_point hG hc h1 hp

end

theorem selectionTheorem : SelectionTheorem := by
  intro V _ G T x hx hG hc h1
  refine TakeOver.dir_ac.ae_le (selection_ae hx hG (fun t ht => ⟨?_, (hc t ht).isClique⟩) h1)
  exact Finset.card_pos.1 (by rw [(hc t ht).card_eq]; norm_num)

end SharedWinner
