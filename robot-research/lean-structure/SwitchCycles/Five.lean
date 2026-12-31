import SwitchCycles.Groups
import SwitchCycles.Generic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Section 4: five untouched bases. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches
set_option linter.unusedSectionVars false

namespace SwitchCycles

section lists
variable {N A : Type} {s t : A → N}

theorem cycle_rotate {l₁ l₂ : List A} (h : IsCycle s t (l₁ ++ l₂)) : IsCycle s t (l₂ ++ l₁) := by
  obtain ⟨h1, h2, u, h3⟩ := h
  obtain ⟨v, k1, k2⟩ := walk_append.1 h3
  refine ⟨fun h => h1 ?_, ?_, v, walk_append.2 ⟨u, k2, k1⟩⟩
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h; rfl
  · rw [List.map_append] at h2 ⊢; exact List.nodup_append_comm.1 h2

/-- Whole numbers `≥ 0` with sum 1: one is 1, the others are 0. -/
theorem one_of_sum (f : A → ℤ) {l : List A} (h0 : ∀ a ∈ l, 0 ≤ f a) (h : (l.map f).sum = 1) :
    ∃ l₁ a l₂, l = l₁ ++ a :: l₂ ∧ f a = 1 ∧ ∀ b ∈ l₂ ++ l₁, f b = 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons] at h
    have n1 := h0 a List.mem_cons_self
    have h0' : ∀ b ∈ l, 0 ≤ f b := fun b hb => h0 b (List.mem_cons_of_mem _ hb)
    have n2 : 0 ≤ (l.map f).sum := List.sum_nonneg fun z hz => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz; exact h0' b hb
    by_cases c : f a = 0
    · obtain ⟨l₁, b, l₂, rfl, h1, h2⟩ := ih h0' (by linarith)
      refine ⟨a :: l₁, b, l₂, rfl, h1, fun d hd => ?_⟩
      simp only [List.mem_append, List.mem_cons] at hd h2
      rcases hd with hd | rfl | hd
      · exact h2 d (Or.inl hd)
      · exact c
      · exact h2 d (Or.inr hd)
    · refine ⟨[], a, l, rfl, by omega, fun d hd => ?_⟩
      rw [List.append_nil] at hd
      have := List.single_le_sum (l := l.map f) (fun z hz => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz; exact h0' b hb) (f d) (List.mem_map_of_mem hd)
      have := h0' d hd
      omega

theorem walk_increasing (d : N → ℝ) {l : List A} : ∀ {u v : N}, IsWalk s t u l v → (∀ a ∈ l, d (s a) < d (t a)) →
    (d u :: l.map fun a => d (t a)).Pairwise (· < ·) := by
  induction l with
  | nil => intro u v _ _; simp
  | cons a l ih =>
    intro u v h hd
    have k := ih h.2 fun b hb => hd b (List.mem_cons_of_mem _ hb)
    have k0 := hd a List.mem_cons_self
    rw [h.1] at k0
    rw [List.map_cons]
    refine List.pairwise_cons.2 ⟨fun r hr => ?_, k⟩
    rcases List.mem_cons.1 hr with rfl | hr
    · exact k0
    · exact k0.trans ((List.pairwise_cons.1 k).1 r hr)

/-- A property that passes along the arrows of a cycle and holds at one vertex holds at all. -/
theorem all_of_step (Q : N → Prop) {l : List A} (h : IsCycle s t l) (hQ : ∀ a ∈ l, Q (s a) → Q (t a)) {g : N} (hg : g ∈ l.map s)
    (h0 : Q g) : ∀ g' ∈ l.map s, Q g' := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
  obtain ⟨-, -, u, hw⟩ := cycle_rotate h
  have w : ∀ {l : List A} {u v : N}, IsWalk s t u l v → (∀ a ∈ l, Q (s a) → Q (t a)) → Q u → ∀ a ∈ l, Q (s a) := by
    intro l
    induction l with
    | nil => intro u v _ _ _ a ha; simp at ha
    | cons b l ih =>
      intro u v h hq hu a ha
      have hb : Q (s b) := by rw [h.1]; exact hu
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hb
      · exact ih h.2 (fun a ha => hq a (List.mem_cons_of_mem _ ha)) (hq b List.mem_cons_self hb) a ha
  intro g' hg'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hg'
  refine w hw (fun a ha => hQ a ?_) (by rw [← hw.1]; exact h0) c ?_
  · simp only [List.mem_append, List.mem_cons] at ha ⊢; tauto
  · simp only [List.mem_append, List.mem_cons] at hc ⊢; tauto

/-- **Cutting a cycle.**  Deleting `k ≥ 1` vertices from a graph leaves at most `k` components that contain a vertex of a given
simple cycle. -/
theorem components_le [Fintype N] (Γ : SimpleGraph N) {l : List A} (h : IsCycle s t l) (hΓ : ∀ a ∈ l, Γ.Adj (s a) (t a))
    (S : Finset N) (hS : 1 ≤ S.card) :
    {C : (Γ.induce {g | g ∉ S}).ConnectedComponent | ∃ g, ∃ hg : g ∉ S, g ∈ l.map s ∧
      C = (Γ.induce {g | g ∉ S}).connectedComponentMk ⟨g, hg⟩}.ncard ≤ S.card := by
  have nd : (l.map t).Nodup := by
    obtain ⟨-, h2, u, h3⟩ := h; exact (walk_perm h3).nodup_iff.2 h2
  have step : ∀ a ∈ l, ∀ h1 : s a ∉ S, ∀ h2 : t a ∉ S, (Γ.induce {g | g ∉ S}).connectedComponentMk ⟨s a, h1⟩ =
      (Γ.induce {g | g ∉ S}).connectedComponentMk ⟨t a, h2⟩ := fun a ha h1 h2 =>
    SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (by simpa using hΓ a ha))
  by_cases hc : ∃ a ∈ l, t a ∈ S
  · -- every component is the component before a deleted vertex
    let F : N → Option (Γ.induce {g | g ∉ S}).ConnectedComponent := fun z =>
      if q : ∃ a ∈ l, t a = z ∧ s a ∉ S then some ((Γ.induce {g | g ∉ S}).connectedComponentMk ⟨s q.choose, q.choose_spec.2.2⟩) else none
    have hF : ∀ a ∈ l, ∀ h1 : s a ∉ S, F (t a) = some ((Γ.induce {g | g ∉ S}).connectedComponentMk ⟨s a, h1⟩) := by
      intro a ha h1
      have q : ∃ b ∈ l, t b = t a ∧ s b ∉ S := ⟨a, ha, rfl, h1⟩
      have e : q.choose = a := List.inj_on_of_nodup_map nd q.choose_spec.1 ha q.choose_spec.2.1
      simp only [F]
      rw [dite_eq_left q]
      congr 3
      rw [e]
    have sub : some '' {C : (Γ.induce {g | g ∉ S}).ConnectedComponent | ∃ g, ∃ hg : g ∉ S, g ∈ l.map s ∧
        C = (Γ.induce {g | g ∉ S}).connectedComponentMk ⟨g, hg⟩} ⊆ ((S.image F : Finset _) : Set (Option _)) := by
      rintro _ ⟨C, ⟨g, hg, hgl, rfl⟩, rfl⟩
      by_contra hn
      have key := all_of_step (fun z => ∃ hz : z ∉ S, (Γ.induce {g | g ∉ S}).connectedComponentMk ⟨z, hz⟩ =
        (Γ.induce {g | g ∉ S}).connectedComponentMk ⟨g, hg⟩) h (fun a ha ⟨hz, e⟩ => by
          by_cases h2 : t a ∈ S
          · refine absurd ?_ hn
            rw [Finset.coe_image]
            exact ⟨t a, h2, by rw [hF a ha hz, e]⟩
          · exact ⟨h2, by rw [← step a ha hz h2, e]⟩) hgl ⟨hg, rfl⟩
      obtain ⟨a, ha, haS⟩ := hc
      obtain ⟨u, hw⟩ := h.2.2
      obtain ⟨hz, -⟩ := key (t a) ((walk_perm hw).mem_iff.1 (List.mem_map_of_mem ha))
      exact hz haS
    calc _ = (some '' _).ncard := (Set.ncard_image_of_injective _ (Option.some_injective _)).symm
      _ ≤ ((S.image F : Finset _) : Set (Option _)).ncard := Set.ncard_le_ncard sub (Finset.finite_toSet _)
      _ = (S.image F).card := Set.ncard_coe_finset _
      _ ≤ S.card := Finset.card_image_le
  · push Not at hc
    refine le_trans ?_ hS
    rw [Set.ncard_le_one_iff]
    rintro _ _ ⟨g, hg, hgl, rfl⟩ ⟨g', hg', hgl', rfl⟩
    have key := all_of_step (fun z => ∃ hz : z ∉ S, (Γ.induce {g | g ∉ S}).connectedComponentMk ⟨z, hz⟩ =
        (Γ.induce {g | g ∉ S}).connectedComponentMk ⟨g, hg⟩) h (fun a ha ⟨hz, e⟩ =>
          ⟨hc a ha, by rw [← step a ha hz (hc a ha), e]⟩) hgl ⟨hg, rfl⟩
    exact (key g' hgl').2.symm

end lists

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p a b : E}

/-- **Section 4.**  If exactly five bases of the list are untouched and at least two groups have count 1, 2, 3 or 5, then one simple
cycle of right angles between groups visits all these groups.  Written from a suitable place, it is `e :: l` with
* `ℓ e = 1` and `ℓ = 0` for the arrows of `l`,
* the angles modulo 90 degrees of the groups, in the order of the cycle from the end of `e` on, strictly increasing,
* the sum of (turn - 90 degrees) over all steps equal to 90 degrees. -/
theorem five_cycle (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (X : Axes p a b)
    (h5 : (untouched x T p).card = 5) (two : ∃ g ∈ positive x T p, ∃ g' ∈ positive x T p, g ≠ g') :
    ∃ (e : Arrow (group x p) (ActiveOrth x p)) (l : List (Arrow (group x p) (ActiveOrth x p))),
      IsCycle from' to' (e :: l) ∧ (∀ g ∈ positive x T p, g ∈ (e :: l).map from') ∧
      stepCost (colour x p a b) e = 1 ∧ (∀ e' ∈ l, stepCost (colour x p a b) e' = 0) ∧
      ((e :: l).map fun e' => phase p a b (x e'.1.2)).Pairwise (· < ·) ∧
      ((e :: l).map fun e' => turn p a b (x e'.1.1) (x e'.1.2) - Real.pi / 2).sum = Real.pi / 2 := by
  obtain ⟨L, ⟨c1, c2⟩, c3⟩ := groups_cover hx hT hp hB X
  rw [h5] at c3
  have ge : ∀ l ∈ L, 1 ≤ cost (price (stepCost (colour x p a b))) l := by
    intro l hl
    rcases loop_alone (c1 l hl) with ⟨g, rfl⟩ | ⟨l', rfl, h'⟩
    · simp [cost, price]
    · have := (cycle_price hx hp X h').2
      have e : cost (price (stepCost (colour x p a b))) (l'.map (Sum.inl : _ → _ ⊕ Set V)) = cost (stepCost (colour x p a b)) l' := by
        unfold cost; rw [List.map_map]; rfl
      rw [e]; exact this
  have len : (L.length : ℤ) ≤ totalCost (price (stepCost (colour x p a b))) L := by
    have := List.sum_le_sum (f := fun _ : List (Arrow (group x p) (ActiveOrth x p) ⊕ Set V) => (1 : ℤ)) ge
    simpa [totalCost] using this
  have vis : ∀ g ∈ positive x T p, 1 ≤ visits (src from') L g := by
    rintro _ ⟨⟨u, rfl⟩, hu⟩
    rw [← ((demand_five hx hT hp hB X h5 u).2.1).1 hu]; exact c2 _
  obtain ⟨g, hg, g', hg', ne⟩ := two
  obtain ⟨l, rfl⟩ : ∃ l, L = [l] := by
    rcases L with _ | ⟨l, _ | ⟨l', L⟩⟩
    · have := vis g hg; simp [visits] at this
    · exact ⟨l, rfl⟩
    · simp only [List.length_cons] at len; push_cast at len c3; linarith
  have vis' : ∀ g ∈ positive x T p, g ∈ l.map (src from') := fun g hg => by
    have := vis g hg
    simp only [visits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
    exact List.one_le_count_iff.1 this
  rcases loop_alone (c1 l List.mem_cons_self) with ⟨z, rfl⟩ | ⟨l', rfl, h'⟩
  · have h1 := vis' g hg; have h2 := vis' g' hg'
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at h1 h2
    exact absurd (h1.trans h2.symm) ne
  have vis'' : ∀ g ∈ positive x T p, g ∈ l'.map from' := fun g hg => by
    have := vis' g hg; rwa [List.map_map] at this
  have one : cost (stepCost (colour x p a b)) l' = 1 := by
    have h1 := (cycle_price hx hp X h').2
    have e : totalCost (price (stepCost (colour x p a b))) [l'.map (Sum.inl : _ → _ ⊕ Set V)] = cost (stepCost (colour x p a b)) l' := by
      simp only [totalCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      unfold cost; rw [List.map_map]; rfl
    rw [e] at c3; push_cast at c3; linarith
  obtain ⟨l₁, e, l₂, rfl, e1, e2⟩ := one_of_sum _ (fun a _ => stepCost_nonneg (groups_proper hp X) a) one
  have hc : IsCycle from' to' (e :: (l₂ ++ l₁)) := cycle_rotate h'
  have mm : ∀ {B : Type} (f : _ → B) z, z ∈ (l₁ ++ e :: l₂).map f → z ∈ (e :: (l₂ ++ l₁)).map f := by
    intro B f z hz
    simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hz ⊢; tauto
  refine ⟨e, l₂ ++ l₁, hc, fun g hg => mm _ _ (vis'' g hg), e1, e2, ?_, ?_⟩
  · obtain ⟨-, -, u, hw⟩ := hc
    have k := walk_increasing (groupPhase x p a b) hw.2 fun e' he' => by
      have := arrow_price hx hp X e'
      rw [this.1, e2 e' he'] at this
      have := this.2; push_cast at this; linarith
    have q : ∀ e' : Arrow (group x p) (ActiveOrth x p), groupPhase x p a b (to' e') = phase p a b (x e'.1.2) :=
      fun e' => groupPhase_eq hx hp X e'.2.1.2.1
    simpa only [q, List.map_cons] using k
  · have k := (cycle_price hx hp X hc).1
    have c : cost (stepCost (colour x p a b)) (e :: (l₂ ++ l₁)) = 1 := by
      unfold cost
      rw [List.map_cons, List.sum_cons, e1, List.sum_eq_zero]; · rfl
      intro z hz; obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz; exact e2 b hb
    rw [c] at k
    have pp := Real.pi_pos
    have : ∀ l : List (Arrow (group x p) (ActiveOrth x p)), (l.map fun e' => turn p a b (x e'.1.1) (x e'.1.2) - Real.pi / 2).sum =
        (l.map fun e' => edgePrice p a b (x e'.1.1) (x e'.1.2)).sum * (Real.pi / 2) := by
      intro l; induction l with
      | nil => simp
      | cons e l ih =>
        simp only [List.map_cons, List.sum_cons, ih, add_mul]
        congr 1; unfold edgePrice; field_simp
    rw [this, k]; push_cast; ring

/-- **Deleting `k ≥ 1` groups** leaves at most `k` components of the graph on the groups that contain a group with count 1, 2, 3 or 5. -/
theorem five_components (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    (h5 : (untouched x T p).card = 5) (S : Finset (Set V)) (hS : 1 ≤ S.card) :
    {C : ((groupGraph x p).induce {g | g ∉ S}).ConnectedComponent | ∃ g, ∃ hg : g ∉ S, g ∈ positive x T p ∧
      C = ((groupGraph x p).induce {g | g ∉ S}).connectedComponentMk ⟨g, hg⟩}.ncard ≤ S.card := by
  by_cases two : ∃ g ∈ positive x T p, ∃ g' ∈ positive x T p, g ≠ g'
  · obtain ⟨a, b, X⟩ := exists_axes hp
    obtain ⟨e, l, h1, h2, -⟩ := five_cycle hx hT hp hB X h5 two
    refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (components_le (groupGraph x p) h1
      (fun e _ => ⟨e.2.2, e.1.1, e.1.2, e.2.1, rfl, rfl⟩) S hS)
    rintro C ⟨g, hg, hp, rfl⟩
    exact ⟨g, hg, h2 g hp, rfl⟩
  · push Not at two
    refine le_trans ?_ hS
    rw [Set.ncard_le_one_iff]
    rintro _ _ ⟨g, hg, h, rfl⟩ ⟨g', hg', h', rfl⟩
    obtain rfl := two g h g' h'
    rfl

end SwitchCycles
