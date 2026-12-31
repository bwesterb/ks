import AngularCost.Arcs

/-! Turning round the pole: a set of rays that cannot be switched off leaves arcs that cover the circle. -/

open scoped InnerProductSpace
open Classical TriangleRules Exchange Cutting QuadrantSwitches MeasureTheory

namespace AngularCost

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {A : Set V} {p a b : E}

/-- The directions at which no unmarked ray of `t` is selected. -/
def missed (x : V → E) (A : Set V) (p a b : E) (t : Finset V) : Set Real.Angle := (⋃ v ∈ t.filter (· ∉ A), arc p a b (x v))ᶜ

theorem mem_missed {t : Finset V} {ψ : Real.Angle} : ψ ∈ missed x A p a b t ↔ ∀ v ∈ t, v ∉ A → ψ ∉ arc p a b (x v) := by
  unfold missed; simp

theorem arcs_measurable (t : Finset V) : MeasurableSet (⋃ v ∈ t.filter (· ∉ A), arc p a b (x v)) :=
  (isOpen_biUnion fun v _ => arc_open p a b (x v)).measurableSet

theorem missed_measurable (t : Finset V) : MeasurableSet (missed x A p a b t) :=
  (arcs_measurable t).compl

/-- **The missed length of a base.** -/
theorem missed_length (hp : ‖p‖ = 1) (X : Axes p a b) (hx : ∀ v, x v ≠ 0) {t : Finset V} (ht : ∀ u ∈ t, ∀ w ∈ t, u ≠ w → ⟪x u, x w⟫_ℝ = 0) :
    volume.real (missed x A p a b t) = 2 * (Real.pi - ∑ v ∈ t with v ∉ A, (Real.pi / 2 - tilt p (x v))) := by
  unfold missed
  rw [measureReal_compl (arcs_measurable t), circle_length, measureReal_biUnion_finset
    (fun u hu w hw n => arc_disjoint hp X (ht u (Finset.mem_filter.1 hu).1 w (Finset.mem_filter.1 hw).1 n)) fun v _ => (arc_open p a b (x v)).measurableSet]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun v _ => by rw [arc_measure hp X (hx v)]; ring

theorem cover (hp : ‖p‖ = 1) (X : Axes p a b) (h : ¬CanSwitchOff x T A) (ψ : Real.Angle) : ∃ t ∈ T, ψ ∈ missed x A p a b t := by
  by_contra! c
  refine h ⟨{v | v ∉ A ∧ ψ ∈ arc p a b (x v)}, fun u hu w hw _ o => ?_, fun s hs k => k.1 hs, fun t ht => ?_⟩
  · exact Set.disjoint_left.1 (arc_disjoint hp X o) hu.2 hw.2
  · have := c t ht
    rw [mem_missed] at this; push Not at this
    obtain ⟨v, h1, h2, h3⟩ := this
    exact ⟨v, h1, h2, h3⟩

/-- The loss of a base: half of its missed length. -/
noncomputable def loss (x : V → E) (A : Set V) (p : E) (t : Finset V) : ℝ := Real.pi - ∑ v ∈ t with v ∉ A, (Real.pi / 2 - tilt p (x v))

theorem unit_ne (hp : ‖p‖ = 1) : p ≠ 0 := by rintro rfl; simp at hp

/-- **The general bound**: any marked rays `A`, anywhere; any finite list `T` of sets of pairwise perpendicular rays, of any size, marked or not. -/
theorem spin_bound (hp : ‖p‖ = 1) (hx : ∀ v, x v ≠ 0) (hT : ∀ t ∈ T, ∀ u ∈ t, ∀ w ∈ t, u ≠ w → ⟪x u, x w⟫_ℝ = 0) (h : ¬CanSwitchOff x T A) :
    Real.pi ≤ ∑ t ∈ T, loss x A p t := by
  obtain ⟨a, b, X⟩ := exists_axes (unit_ne hp)
  have h1 : volume.real (Set.univ : Set Real.Angle) ≤ ∑ t ∈ T, volume.real (missed x A p a b t) := by
    rw [← show (⋃ t ∈ T, missed x A p a b t) = Set.univ from Set.eq_univ_of_forall fun ψ => by simpa using cover hp X h ψ]
    exact measureReal_biUnion_finset_le _ _
  rw [circle_length, Finset.sum_congr rfl fun t ht => missed_length hp X hx (hT t ht), ← Finset.mul_sum] at h1
  unfold loss; linarith

theorem loss_nonneg (hp : ‖p‖ = 1) (hx : ∀ v, x v ≠ 0) {t : Finset V} (ht : ∀ u ∈ t, ∀ w ∈ t, u ≠ w → ⟪x u, x w⟫_ℝ = 0) : 0 ≤ loss x A p t := by
  obtain ⟨a, b, X⟩ := exists_axes (unit_ne hp)
  have := missed_length (A := A) hp X hx ht
  have h2 : 0 ≤ volume.real (missed x A p a b t) := measureReal_nonneg
  unfold loss; linarith

/-- **At equality the missed sets tile the circle**: every open set of directions contains one that is missed by exactly one base, and that base has a positive loss. -/
theorem tiling (hp : ‖p‖ = 1) (X : Axes p a b) (hx : ∀ v, x v ≠ 0) (hT : ∀ t ∈ T, ∀ u ∈ t, ∀ w ∈ t, u ≠ w → ⟪x u, x w⟫_ℝ = 0) (h : ¬CanSwitchOff x T A)
    (eq : ∑ t ∈ T, loss x A p t = Real.pi) {O : Set Real.Angle} (hO : IsOpen O) (ne : O.Nonempty) :
    ∃ ψ ∈ O, ∃ t ∈ T, ψ ∈ missed x A p a b t ∧ 0 < loss x A p t ∧ ∀ t' ∈ T, ψ ∈ missed x A p a b t' → t' = t := by
  have len : ∀ t ∈ T, volume.real (missed x A p a b t) = 2 * loss x A p t := fun t ht => missed_length hp X hx (hT t ht)
  have pair : ∀ t ∈ T, ∀ t' ∈ T, t' ≠ t → volume (missed x A p a b t ∩ missed x A p a b t') = 0 := by
    intro t ht t' ht' n
    have e1 : (Set.univ : Set Real.Angle) ⊆ (missed x A p a b t ∪ missed x A p a b t') ∪ ⋃ s ∈ (T.erase t).erase t', missed x A p a b s := by
      intro ψ _
      obtain ⟨s, hs, hψ⟩ := cover hp X h ψ
      by_cases c : s = t
      · exact Or.inl (Or.inl (c ▸ hψ))
      by_cases c' : s = t'
      · exact Or.inl (Or.inr (c' ▸ hψ))
      exact Or.inr (Set.mem_biUnion (by simp [c, c', hs]) hψ)
    have h1 := (measureReal_mono (μ := volume) e1 (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    have h2 := measureReal_biUnion_finset_le (μ := volume) ((T.erase t).erase t') (missed x A p a b)
    have h3 := measureReal_union_add_inter (μ := volume) (s := missed x A p a b t) (missed_measurable (x := x) (A := A) (p := p) (a := a) (b := b) t')
    have h4 : ∑ s ∈ T, volume.real (missed x A p a b s) = 2 * Real.pi := by rw [Finset.sum_congr rfl len, ← Finset.mul_sum, eq]
    rw [← Finset.add_sum_erase T _ ht, ← Finset.add_sum_erase (T.erase t) _ (Finset.mem_erase.2 ⟨n, ht'⟩)] at h4
    rw [circle_length] at h1
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (le_antisymm (by linarith) measureReal_nonneg)
  let N : Set Real.Angle := (⋃ t ∈ T, ⋃ t' ∈ T.erase t, missed x A p a b t ∩ missed x A p a b t') ∪ ⋃ t ∈ T.filter (fun t => ¬0 < loss x A p t), missed x A p a b t
  have hN : volume N = 0 := by
    refine measure_union_null ?_ ?_
    · refine (measure_biUnion_null_iff T.countable_toSet).2 fun t ht => (measure_biUnion_null_iff (T.erase t).countable_toSet).2 fun t' ht' => ?_
      obtain ⟨n, ht'⟩ := Finset.mem_erase.1 ht'
      exact pair t ht t' ht' n
    · refine (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun t ht => ?_
      obtain ⟨ht, k⟩ := Finset.mem_filter.1 ht
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (le_antisymm (by rw [len t ht]; linarith) measureReal_nonneg)
  obtain ⟨ψ, h1, h2⟩ : ∃ ψ ∈ O, ψ ∉ N := by
    by_contra! c
    exact (hO.measure_pos volume ne).ne' (measure_mono_null c hN)
  obtain ⟨t, ht, hψ⟩ := cover hp X h ψ
  refine ⟨ψ, h1, t, ht, hψ, ?_, fun t' ht' h' => ?_⟩
  · by_contra k; exact h2 (Or.inr (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨ht, k⟩)) hψ))
  · by_contra n
    exact h2 (Or.inl (Set.mem_biUnion (Finset.mem_coe.2 ht) (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨n, ht'⟩)) ⟨hψ, h'⟩)))

end AngularCost
