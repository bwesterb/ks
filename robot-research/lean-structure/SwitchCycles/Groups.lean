import SwitchCycles.Exact
import SwitchCycles.Angle
import QuadrantSwitches.Main

/-! Sections 1 and 3 for a pole with horizontal rays: the groups of 051l. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches
set_option linter.unusedSectionVars false

namespace SwitchCycles

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p a b : E}

theorem group_eq (hx : IsRays x) (hp : p ≠ 0) {u w : V} (hu : Active x p u) : group x p w = group x p u ↔ SameGroup x p u w := by
  constructor
  · intro h
    have : w ∈ group x p u := by rw [← h]; exact Or.inl rfl
    rcases this with rfl | h
    · exact SameGroup.refl hu
    · exact h
  · intro h
    ext z
    constructor
    · rintro (rfl | k)
      · exact Or.inr h
      · exact Or.inr (h.trans hx hp k)
    · rintro (rfl | k)
      · exact Or.inr h.symm
      · exact Or.inr (h.symm.trans hx hp k)

/-- **Section 1**: shift the colours by an integer `h g` in every group `g`.  If this keeps the active right angles proper, then for
every colour `j` the active rays of (new) colour `j` can be completed by horizontal rays to a choice of 1s, none on the line of `p`, no two
at a right angle, that meets every base with a horizontal ray. -/
theorem groups_selection (hx : IsRays x) (hp : p ≠ 0) (X : Axes p a b) {h : Set V → ℤ}
    (hP : ProperOn (ActiveOrth x p) (shifted (group x p) (colour x p a b) h)) (j : ZMod 4) :
    ∃ c : Set V, (∀ u ∈ c, ∀ w ∈ c, u ≠ w → ⟪x u, x w⟫_ℝ ≠ 0) ∧ (∀ u ∈ c, ∀ r : ℝ, x u ≠ r • p) ∧
      (∀ u, Active x p u → (u ∈ c ↔ shifted (group x p) (colour x p a b) h u = j)) ∧
      ∀ t, (orthGraph x).IsNClique 3 t → (∃ u ∈ t, Horizontal x p u) → ∃ u ∈ t, u ∈ c := by
  obtain ⟨f0, -⟩ := quadrant_fits hx hp X
  let S : V → ℤ := fun u => if Active x p u then h (group x p u) else
    if q : ∃ w, Active x p w ∧ ∃ h', Mates x p u h' ∧ Orth x h' w then h (group x p q.choose) else 0
  have S1 : ∀ {u}, Active x p u → S u = h (group x p u) := fun hu => ite_eq_left hu
  have S2 : ∀ {k w h'}, Active x p w → Mates x p k h' → Orth x h' w → S k = h (group x p w) := by
    intro k w h' hw m o
    have q : ∃ w, Active x p w ∧ ∃ h', Mates x p k h' ∧ Orth x h' w := ⟨w, hw, h', m, o⟩
    have : S k = h (group x p q.choose) := by
      simp only [S]; rw [ite_eq_right (fun hk => hk.1 m.1), dite_eq_left q]
    rw [this]
    obtain ⟨hw', h'', m', o'⟩ := q.choose_spec
    rw [(group_eq hx hp hw).2 ⟨hw, hw', Or.inr ⟨h', h'', m.symm.trans hx hp m', o, o'⟩⟩]
  have S3 : ∀ {k u}, Horizontal x p k → (Horizontal x p u ∨ Active x p u) → Orth x k u → S u = S k := by
    intro k u hk hu o
    rcases hu with hu | hu
    · have m : Mates x p k u := ⟨hk, hu, Or.inr o⟩
      by_cases q : ∃ w, Active x p w ∧ ∃ h', Mates x p u h' ∧ Orth x h' w
      · obtain ⟨w, hw, h', m', o'⟩ := q
        rw [S2 hw m' o', S2 hw (m.trans hx hp m') o']
      · have q' : ¬∃ w, Active x p w ∧ ∃ h', Mates x p k h' ∧ Orth x h' w := fun ⟨w, hw, h', m', o'⟩ =>
          q ⟨w, hw, h', m.symm.trans hx hp m', o'⟩
        simp only [S]
        rw [ite_eq_right (fun c => c.1 hu), ite_eq_right (fun c => c.1 hk), dite_eq_right q, dite_eq_right q']
    · rw [S1 hu, S2 hu (Mates.refl hk) o]
  have F : Fits x p fun u => colour x p a b u - (S u : ZMod 4) := by
    constructor
    · intro k u hk hu o
      rw [S3 hk hu o]
      rcases f0.hor k u hk hu o with e | e
      · left; change quadrant p a b (x u) - _ = quadrant p a b (x k) - _ + 1; rw [e]; ring
      · right; change quadrant p a b (x u) - _ = quadrant p a b (x k) - _ + 3; rw [e]; ring
    · intro k u w hk hu hw o o1 o2 e
      rw [S3 hk (Or.inr hu) o1, S3 hk (Or.inr hw) o2, sub_left_inj] at e
      exact f0.act k u w hk hu hw o o1 o2 e
  obtain ⟨c, h1, h2, h3, h4⟩ := selection hx hp F (j := j) fun u w hu hw o e e' => by
    refine hP u w ⟨hu, hw, o⟩ ?_
    rw [S1 hu] at e; rw [S1 hw] at e'
    exact e.trans e'.symm
  refine ⟨c, h1, h2, fun u hu => ?_, h4⟩
  rw [h3 u hu, S1 hu]; rfl

/-- **Consequence**: after any such shift every colour is missed by an untouched base, if no choice of 1s off the line of `p` meets all bases. -/
theorem groups_stuck (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (X : Axes p a b) :
    Stuck (group x p) (ActiveOrth x p) (colour x p a b) (untouched x T p) := by
  intro h hP j
  obtain ⟨c, h1, h2, h3, h4⟩ := groups_selection hx hp X hP j
  obtain ⟨t, ht, hm⟩ := hB c h1 h2
  have htu : t ∈ untouched x T p := by
    refine mem_untouched.2 ⟨ht, fun u hu h0 => ?_⟩
    obtain ⟨w, hw, hwc⟩ := h4 t (hT t ht) ⟨u, hu, h0⟩
    exact hm w hw hwc
  exact ⟨t, htu, fun u hu e => hm u hu ((h3 u (active_of_untouched hx hT htu hu)).2 e)⟩

theorem groups_proper (hp : p ≠ 0) (X : Axes p a b) : ProperOn (ActiveOrth x p) (colour x p a b) :=
  fun _ _ h => (geo_obtuse hp X h.1 h.2.1 h.2.2).1

theorem groups_cliques (hx : IsRays x) (hT : Bases x T) : Cliques (ActiveOrth x p) (untouched x T p) :=
  fun t ht _ hu _ hw n => ⟨active_of_untouched hx hT ht hu, active_of_untouched hx hT ht hw,
    base_orth (hT t (mem_untouched.1 ht).1) hu hw n⟩

theorem active_symm {u w : V} (h : ActiveOrth x p u w) : ActiveOrth x p w u := ⟨h.2.1, h.1, osymm h.2.2⟩

theorem sum_untouched (hT : Bases x T) : ∑ t ∈ untouched x T p, (t.card : ℤ) = 3 * (untouched x T p).card := by
  rw [Finset.sum_congr rfl fun t ht => by rw [(hT t (mem_untouched.1 ht).1).2], Finset.sum_const, nsmul_eq_mul]; push_cast; ring

/-- **Section 3 for a ray `v` that cannot be zero**, or any pole `p`: the demands of the groups are covered by simple cycles of
total cost at most `t - 4`, where `t` is the number of untouched bases. -/
theorem groups_cover (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (X : Axes p a b) :
    ∃ L : List (List (Arrow (group x p) (ActiveOrth x p) ⊕ Set V)),
      IsCover (src from') (tgt to') (demand (group x p) (colour x p a b) (untouched x T p)) L ∧
      totalCost (price (stepCost (colour x p a b))) L + 4 ≤ (untouched x T p).card := by
  obtain ⟨L, h1, h2⟩ := board_cover (grp := group x p) (fun _ _ => active_symm) (groups_cliques hx hT) (groups_proper hp X)
    (groups_stuck hx hT hp hB X)
  rw [sum_untouched hT] at h2
  exact ⟨L, h1, by push_cast at h2; linarith⟩

/-- **The exact dual statement for the groups.**  If every cover of the demands costs more than `t - 4`, then there are a dual `h`, `z` and a
colour `i` such that the shifts `h + extra i` give a choice `c` of 1s, none on the line of `p`, that meets all bases of the list: `v` can be zero. -/
theorem groups_witness (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (X : Axes p a b)
    (big : ∀ L : List (List (Arrow (group x p) (ActiveOrth x p) ⊕ Set V)),
      IsCover (src from') (tgt to') (demand (group x p) (colour x p a b) (untouched x T p)) L →
      ((untouched x T p).card : ℤ) - 4 < totalCost (price (stepCost (colour x p a b))) L) :
    ∃ (h z : Set V → ℤ) (i : ZMod 4),
      IsDual (from' (grp := group x p) (adj := ActiveOrth x p)) to' (stepCost (colour x p a b)) h z ∧
      ∃ c : Set V, (∀ u ∈ c, ∀ w ∈ c, u ≠ w → ⟪x u, x w⟫_ℝ ≠ 0) ∧ (∀ u ∈ c, ∀ r : ℝ, x u ≠ r • p) ∧
        (∀ u, Active x p u → (u ∈ c ↔ shifted (group x p) (colour x p a b)
          (fun g => h g + extra (group x p) (shifted (group x p) (colour x p a b) h) (untouched x T p) z i g) u = i)) ∧
        ∀ t ∈ T, ∃ u ∈ t, u ∈ c := by
  obtain ⟨h, z, i, h1, h2, h3⟩ := witness (grp := group x p) (fun _ _ => active_symm) (groups_cliques hx hT) (groups_proper hp X)
    fun L hL => by
      have := big L hL
      rw [sum_untouched hT]; push_cast; linarith
  obtain ⟨c, k1, k2, k3, k4⟩ := groups_selection hx hp X h2 i
  refine ⟨h, z, i, h1, c, k1, k2, k3, fun t ht => ?_⟩
  by_cases q : t ∈ untouched x T p
  · obtain ⟨u, hu, e⟩ := h3 t q
    exact ⟨u, hu, (k3 u (active_of_untouched hx hT q hu)).2 e⟩
  · refine k4 t (hT t ht) ?_
    by_contra! n
    exact q (mem_untouched.2 ⟨ht, n⟩)

/-- The angle modulo 90 degrees as a function of the group. -/
noncomputable def groupPhase (x : V → E) (p a b : E) (g : Set V) : ℝ :=
  if h : ∃ u, Active x p u ∧ g = group x p u then phase p a b (x h.choose) else 0

theorem groupPhase_eq (hx : IsRays x) (hp : p ≠ 0) (X : Axes p a b) {u : V} (hu : Active x p u) :
    groupPhase x p a b (group x p u) = phase p a b (x u) := by
  have h : ∃ w, Active x p w ∧ group x p u = group x p w := ⟨u, hu, rfl⟩
  unfold groupPhase
  rw [dite_eq_left h]
  unfold phase
  rw [angle_group hx hp X ((group_eq hx hp h.choose_spec.1).1 h.choose_spec.2)]

theorem walk_sum' {N A : Type} {s t : A → N} (d : N → ℝ) {l : List A} : ∀ {u v : N}, IsWalk s t u l v →
    (l.map fun a => d (t a) - d (s a)).sum = d v - d u := by
  induction l with
  | nil => intro u v h; rw [show u = v from h]; simp
  | cons a l ih =>
    intro u v h
    rw [List.map_cons, List.sum_cons, ih h.2, h.1]; ring

/-- The price of an arrow between groups is `ℓ` plus the difference of the angles of the groups. -/
theorem arrow_price (hx : IsRays x) (hp : p ≠ 0) (X : Axes p a b) (e : Arrow (group x p) (ActiveOrth x p)) :
    edgePrice p a b (x e.1.1) (x e.1.2) = stepCost (colour x p a b) e + (groupPhase x p a b (to' e) - groupPhase x p a b (from' e)) ∧
      0 < edgePrice p a b (x e.1.1) (x e.1.2) := by
  obtain ⟨⟨u, w⟩, ⟨hu, hw, o⟩, n⟩ := e
  have k := edgePrice_eq hp X hu.1 hw.1 o
  refine ⟨?_, k.2.1⟩
  simp only [from', to']
  rw [groupPhase_eq hx hp X hu, groupPhase_eq hx hp X hw]

  rw [k.1]; unfold stepCost step colour; push_cast; ring

/-- **Formula (1) telescopes**: the prices along a closed walk of groups add up to its cost. -/
theorem cycle_price (hx : IsRays x) (hp : p ≠ 0) (X : Axes p a b) {l : List (Arrow (group x p) (ActiveOrth x p))}
    (hl : IsCycle from' to' l) : (l.map fun e => edgePrice p a b (x e.1.1) (x e.1.2)).sum = (cost (stepCost (colour x p a b)) l : ℝ) ∧
      1 ≤ cost (stepCost (colour x p a b)) l := by
  obtain ⟨h1, -, u, h3⟩ := hl
  have e : (l.map fun e => edgePrice p a b (x e.1.1) (x e.1.2)).sum = (cost (stepCost (colour x p a b)) l : ℝ) := by
    have k := walk_sum' (groupPhase x p a b) h3
    rw [sub_self] at k
    rw [← add_zero ((cost _ l : ℤ) : ℝ), ← k]
    unfold cost
    clear k h3 h1
    induction l with
    | nil => simp
    | cons e l ih => simp only [List.map_cons, List.sum_cons, ih, (arrow_price hx hp X e).1]; push_cast; ring
  refine ⟨e, ?_⟩
  have : 0 < (l.map fun e => edgePrice p a b (x e.1.1) (x e.1.2)).sum := by
    refine List.sum_pos _ ?_ (by simpa using h1)
    intro r hr
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hr
    exact (arrow_price hx hp X e).2
  rw [e] at this
  exact_mod_cast this

/-! ### Demands -/

theorem wt_group (hx : IsRays x) (hp : p ≠ 0) {u : V} (hu : Active x p u) (i : ZMod 4) :
    wt (group x p) (colour x p a b) (untouched x T p) (group x p u) i = weight x T p a b u i := by
  unfold wt weight
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr (group_eq hx hp hu) Iff.rfl

set_option linter.unusedVariables false in
theorem groupCount_eq (hx : IsRays x) (hp : p ≠ 0) {u : V} (hu : Active x p u) :
    groupCount x T p (group x p u) = ∑ i, weight x T p a b u i := by
  unfold groupCount weight
  have : (Finset.univ.filter fun w => w ∈ group x p u) = Finset.univ.filter fun w => SameGroup x p u w := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.elim (by rintro rfl; exact SameGroup.refl hu) id, Or.inr⟩
  rw [this, ← Finset.sum_fiberwise (Finset.univ.filter fun w => SameGroup x p u w) (fun w => quadrant p a b (x w))]
  simp only [Finset.filter_filter]

/-- A group with a count other than 0 is the group of a ray of an untouched base. -/
theorem used_of_count (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) {u : V} (h : groupCount x T p (group x p u) ≠ 0) :
    ∃ w, w ∈ usedRays x T p ∧ Active x p w ∧ group x p u = group x p w := by
  obtain ⟨w, hw, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have aw := mult_active hx hT n
  refine ⟨w, mem_used.2 n, aw, ?_⟩
  rcases (Finset.mem_filter.1 hw).2 with rfl | h
  · rfl
  · exact (group_eq hx hp aw).2 h.symm

/-- **Five untouched bases**: the count of a group is at most 5, and its demand is 1 if the count is 1, 2, 3 or 5. -/
theorem demand_five (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (X : Axes p a b)
    (h5 : (untouched x T p).card = 5) (u : V) : groupCount x T p (group x p u) ≤ 5 ∧
      (groupCount x T p (group x p u) ∈ ({1, 2, 3, 5} : Set ℕ) ↔ demand (group x p) (colour x p a b) (untouched x T p) (group x p u) = 1) ∧
      demand (group x p) (colour x p a b) (untouched x T p) (group x p u) ≤ 1 := by
  by_cases h : groupCount x T p (group x p u) = 0
  · have z : ∀ i, wt (group x p) (colour x p a b) (untouched x T p) (group x p u) i = 0 := by
      intro i
      refine Finset.sum_eq_zero fun w hw => ?_
      have hw := (Finset.mem_filter.1 hw).2.1
      refine (Finset.sum_eq_zero_iff.1 h) w (Finset.mem_filter.2 ⟨Finset.mem_univ w, ?_⟩)
      rw [← hw]; exact Or.inl rfl
    have : demand (group x p) (colour x p a b) (untouched x T p) (group x p u) = 0 := by unfold demand; simp [z]
    rw [h, this]; simp
  · obtain ⟨w, hw, aw, e⟩ := used_of_count hx hT hp h
    obtain ⟨q, hq⟩ := weights_five hx hT hp hB X h5 hw
    rw [e]
    have d : demand (group x p) (colour x p a b) (untouched x T p) (group x p w) = ∑ i, (weight x T p a b w (i + 1) - weight x T p a b w i) := by
      unfold demand; simp only [wt_group hx hp aw]
    rw [d, groupCount_eq (a := a) (b := b) hx hp aw, steps_turned q, sum_turned q]
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq
    rcases hq with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
      rw [h1, h2, h3, h4] <;> simp

end SwitchCycles
