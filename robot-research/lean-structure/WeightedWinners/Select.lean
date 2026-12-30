import WeightedWinners.Statement
import SharedWinner.Main

/-!
# The selection with weights  (math-model 026)

Each ordered pair of rays has a positive weight `ω v u`.  In a conflict of two chosen rays without a common
base the ray with the smaller `ω v u · |cos|` has lost.  The choice of the rays does not use the weights.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace WeightedWinners

open TakeOver (share Position)
open SharedWinner

section
variable {V : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → H} {p : H}

/-- **Selection with weights at one direction**, in any inner product space, for bases of any sizes. -/
theorem selection_point_w (ω : V → V → ℝ) (hG : GraphUncolourable G T)
    (hc : ∀ t ∈ T, t.Nonempty ∧ G.IsClique t)
    (h1 : ∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, Shared T v → Shared T w → v = w)
    (tie : ∀ v u, G.Adj v u → share p (x v) ≠ share p (x u))
    (tie' : ∀ v u, G.Adj v u → ω v u ^ 2 * share p (x v) ≠ ω u v ^ 2 * share p (x u)) :
    ∃ v, p ∈ BeatenW G T x ω v := by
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
  rcases lt_or_gt_of_ne (tie' v w hvw) with h | h
  · exact ⟨v, ⟨s, hs, hsv⟩, w, ⟨hvw, no⟩, h⟩
  · exact ⟨w, ⟨t, ht, htw⟩, v, ⟨hvw.symm, fun ⟨r, hr, h2, h3⟩ => no ⟨r, hr, h3, h2⟩⟩, h⟩

/-- Almost no direction is a weighted tie of two orthogonal rays. -/
theorem ties_null_w [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] {u v : H}
    (hu : u ≠ 0) (hv : v ≠ 0) (h : ⟪u, v⟫_ℝ = 0) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (volume : Measure H) {p | r ^ 2 * share p u = s ^ 2 * share p v} = 0 := by
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have key : ∀ y : ℝ, (r * ‖v‖) • u + y • v ≠ 0 := fun y h0 => by
    have := congrArg (fun z => ⟪z, u⟫_ℝ) h0
    simp only [inner_add_left, real_inner_smul_left, real_inner_comm u v, h,
      real_inner_self_eq_norm_sq, inner_zero_left, mul_zero, add_zero] at this
    have : 0 < r * ‖v‖ * ‖u‖ ^ 2 := by positivity
    linarith
  refine measure_mono_null (fun p hp => ?_)
    (measure_union_null (TakeOver.hyperplane_null (key (-(s * ‖u‖)))) (TakeOver.hyperplane_null (key (s * ‖u‖))))
  have hp' : r ^ 2 * share p u = s ^ 2 * share p v := hp
  rw [share, share, mul_div_assoc', mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)] at hp'
  have : ⟪p, (r * ‖v‖) • u + (-(s * ‖u‖)) • v⟫_ℝ * ⟪p, (r * ‖v‖) • u + (s * ‖u‖) • v⟫_ℝ = 0 := by
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right]
    linear_combination hp'
  exact mul_eq_zero.1 this

/-- **Selection with weights, any dimension**, bases of any sizes. -/
theorem selection_ae_w [Finite V] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {ω : V → V → ℝ} (hω : ∀ v u, 0 < ω v u)
    (hx : Position G x) (hG : GraphUncolourable G T) (hc : ∀ t ∈ T, t.Nonempty ∧ G.IsClique t)
    (h1 : ∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, Shared T v → Shared T w → v = w) :
    ∀ᵐ p ∂(volume : Measure H), ∃ v, p ∈ BeatenW G T x ω v := by
  have h : ∀ (r s : V → V → ℝ), (∀ v u, 0 < r v u) → (∀ v u, 0 < s v u) →
      ∀ᵐ p ∂(volume : Measure H), ∀ v u, G.Adj v u → r v u ^ 2 * share p (x v) ≠ s v u ^ 2 * share p (x u) := by
    intro r s hr hs
    rw [ae_all_iff]; intro v
    rw [ae_all_iff]; intro u
    by_cases hvu : G.Adj v u
    · have := ties_null_w (hx.ne_zero v) (hx.ne_zero u) (hx.orth v u hvu) (hr v u) (hs v u)
      rw [ae_iff]
      simpa [hvu] using this
    · simp [hvu]
  filter_upwards [h (fun _ _ => 1) (fun _ _ => 1) (by simp) (by simp), h ω (fun v u => ω u v) hω fun v u => hω u v]
    with p hp hp'
  exact selection_point_w ω hG hc h1 (by simpa using hp) hp'

end

/-- The shares of the weighted events add up to at least 1. -/
theorem shares_ge_one_w {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}
    {ω : V → V → ℝ} (hω : ∀ v u, 0 < ω v u) (hx : Position G x) (hG : GraphUncolourable G T)
    (hc : ∀ t ∈ T, G.IsNClique 3 t)
    (h1 : ∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, Shared T v → Shared T w → v = w) :
    1 ≤ ∑ v, PatternRule.dir.real (BeatenW G T x ω v) := by
  have s := selection_ae_w hω hx hG (fun t ht => ⟨Finset.card_pos.1 (by rw [(hc t ht).card_eq]; norm_num),
    (hc t ht).isClique⟩) h1
  have h : ∀ᵐ p ∂PatternRule.dir, p ∈ ⋃ v ∈ (Finset.univ : Finset V), BeatenW G T x ω v := by
    filter_upwards [TakeOver.dir_ac.ae_le s] with p ⟨v, hv⟩
    simpa using ⟨v, hv⟩
  have e : PatternRule.dir.real (⋃ v ∈ (Finset.univ : Finset V), BeatenW G T x ω v) = 1 :=
    (measureReal_congr (Filter.eventuallyEqSet_univ.2 h)).trans probReal_univ
  exact e.symm.le.trans (measureReal_biUnion_finset_le _ _)

end WeightedWinners
