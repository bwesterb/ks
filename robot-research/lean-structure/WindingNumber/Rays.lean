import WindingNumber.Compare
import WindingNumber.Pole
import WindingNumber.Switch.Groups

/-! Sections 3 and 4 for the rays seen from a pole of the system. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches
set_option linter.unusedSectionVars false

namespace WindingNumber

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p a b : E}

/-- **One slot in every group**: if the active rays in the slots `h g` are pairwise not perpendicular, they miss an untouched base.  (The horizontal rays are
completed as in 051l; here only the one chosen selection has to be free of right angles.) -/
theorem groups_free (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (X : Axes p a b) (h : Set V → ZMod 4)
    (hP : ∀ u w, ActiveOrth x p u w → ¬(colour x p a b u = h (group x p u) ∧ colour x p a b w = h (group x p w))) :
    ∃ t ∈ untouched x T p, ∀ u ∈ t, colour x p a b u ≠ h (group x p u) := by
  obtain ⟨f0, -⟩ := quadrant_fits hx hp X
  let S : V → ZMod 4 := fun u => if Active x p u then h (group x p u) else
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
  have F : Fits x p fun u => colour x p a b u - S u := by
    constructor
    · intro k u hk hu o
      rw [S3 hk hu o]
      rcases f0.hor k u hk hu o with e | e
      · left; change quadrant p a b (x u) - _ = quadrant p a b (x k) - _ + 1; rw [e]; ring
      · right; change quadrant p a b (x u) - _ = quadrant p a b (x k) - _ + 3; rw [e]; ring
    · intro k u w hk hu hw o o1 o2 e
      rw [S3 hk (Or.inr hu) o1, S3 hk (Or.inr hw) o2, sub_left_inj] at e
      exact f0.act k u w hk hu hw o o1 o2 e
  obtain ⟨t, ht, n⟩ := missed hx hT hp hB F (j := 0) fun u w hu hw o e e' => by
    rw [S1 hu, sub_eq_zero] at e; rw [S1 hw, sub_eq_zero] at e'
    exact hP u w ⟨hu, hw, o⟩ ⟨e, e'⟩
  refine ⟨t, ht, fun u hu e => n u hu ?_⟩
  rw [S1 (active_of_untouched hx hT ht hu), sub_eq_zero]; exact e

theorem mem_activeGroups {u : V} (hu : Active x p u) : group x p u ∈ activeGroups x p := by
  unfold activeGroups; exact Finset.mem_image_of_mem _ (by simpa using hu)

/-- The rays seen from the pole have all the properties used in sections 3 and 4. -/
theorem dial (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (X : Axes p a b) :
    Dial (activeGraph x p) (group x p) (colour x p a b) (untouched x T p) (activeGroups x p) (groupPhase x p a b) where
  two_le := by norm_num
  mem_adj _ _ h := mem_activeGroups h.1
  mem_base _ ht _ hu := mem_activeGroups (active_of_untouched hx hT ht hu)
  cliques _ ht _ hu _ hw n := groups_cliques hx hT _ ht _ hu _ hw n
  proper := groups_proper hp X
  turn_pos u w h n := by
    have := arrow_price hx hp X (⟨(u, w), h, n⟩ : Arrow (group x p) (ActiveOrth x p))
    rw [this.1] at this; exact this.2

theorem clock (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (X : Axes p a b) :
    Clock (activeGraph x p) (group x p) (colour x p a b) (untouched x T p) (activeGroups x p) (groupPhase x p a b) :=
  { dial hx hT hp X with stuck := groups_free hx hT hp hB X }

/-- **The exact dual of section 3**: if every cover of the slots winds more than `g + t - 1` times, there is a choice `c` of 1s with no right angle and no 1 on the line of the pole
that meets every base of `T`: the pole can be zero.  The active 1s are the rays in one slot `j g` of every group. -/
theorem zero_from_slots (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (X : Axes p a b)
    (big : ∀ L : List (List (Slot (activeGroups x p) 4)),
      RingCover (slotGraph (activeGraph x p) (group x p) (colour x p a b) (activeGroups x p)) (fun s => 1 + occ x T p a b s.1 s.2) L →
      ((activeGroups x p).card : ℝ) + (untouched x T p).card - 1 < (L.map (winding (slotAngle (groupPhase x p a b)))).sum) :
    (∃ j : Set V → ZMod 4, (∀ u w, ActiveOrth x p u w → ¬(colour x p a b u = j (group x p u) ∧ colour x p a b w = j (group x p w))) ∧
      ∀ t ∈ untouched x T p, ∃ u ∈ t, colour x p a b u = j (group x p u)) ∧
    ∃ c : Set V, (∀ u ∈ c, ∀ w ∈ c, u ≠ w → ⟪x u, x w⟫_ℝ ≠ 0) ∧ (∀ u ∈ c, ∀ r : ℝ, x u ≠ r • p) ∧ ∀ t ∈ T, ∃ u ∈ t, u ∈ c := by
  obtain ⟨-, -, j, -, -, h1, h2⟩ := slot_witness (dial hx hT hp X) big
  refine ⟨⟨j, h1, h2⟩, ?_⟩
  by_contra! c
  obtain ⟨t, ht, n⟩ := groups_free hx hT hp (fun d d1 d2 => c d d1 d2) X j h1
  obtain ⟨u, hu, e⟩ := h2 t ht
  exact n u hu e

theorem untouched_three (hT : Bases x T) : ∑ t ∈ untouched x T p, (t.card : ℝ) = 3 * (untouched x T p).card := by
  have := sum_untouched (p := p) hT; exact_mod_cast this

/-- **Section 3.**  For a pole `p` such that no choice of 1s off the line of `p` meets all bases of `T` (in the text: a ray `v` that cannot be zero): the slots of the groups, four
for each, are covered to their weights `1 + w` by simple rings of the graph on the slots, with total winding at most `g + t - 1`, and
(3) price plus excess visits at most `t - 4`. -/
theorem slots_from_pole (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (X : Axes p a b) :
    ∃ L : List (List (Slot (activeGroups x p) 4)),
      RingCover (slotGraph (activeGraph x p) (group x p) (colour x p a b) (activeGroups x p)) (fun s => 1 + occ x T p a b s.1 s.2) L ∧
      (L.map (winding (slotAngle (groupPhase x p a b)))).sum ≤ (activeGroups x p).card + (untouched x T p).card - 1 ∧
      ∑ s, ((ringVisits L s : ℝ) - (1 + occ x T p a b s.1 s.2 : ℕ)) + total (slotPrice (groupPhase x p a b)) L ≤ (untouched x T p).card - 4 := by
  obtain ⟨L, h1, h2, h3⟩ := slot_cover (clock hx hT hp hB X)
  refine ⟨L, h1, by linarith, ?_⟩
  rw [untouched_three hT] at h3
  push_cast at h3
  have : ∀ s : Slot (activeGroups x p) 4, (slotWeight (group x p) (colour x p a b) (untouched x T p) s : ℝ) = (1 + occ x T p a b s.1 s.2 : ℕ) := fun _ => rfl
  simp only [this] at h3
  linarith

/-- The price of a contact between slots is the price `(θ - 90°)/90°` of any two rays that supply it. -/
theorem slot_edgePrice (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (X : Axes p a b) {u w : V} (h : ActiveOrth x p u w)
    (n : group x p u ≠ group x p w) : slotPrice (groupPhase x p a b) (⟨_, mem_activeGroups h.1⟩, colour x p a b u)
      ((⟨_, mem_activeGroups h.2.1⟩, colour x p a b w) : Slot (activeGroups x p) 4) = edgePrice p a b (x u) (x w) := by
  have c := clock hx hT hp hB X
  rw [(slot_step c.toDial (Or.inr ⟨fun h => n (congrArg Subtype.val h), u, w, h, ⟨rfl, rfl⟩, rfl, rfl⟩)).1]
  exact (arrow_price hx hp X (⟨(u, w), h, n⟩ : Arrow (group x p) (ActiveOrth x p))).1.symm

/-! ### Five untouched bases -/

theorem moves_iff_count (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (X : Axes p a b)
    (h5 : (untouched x T p).card = 5) (u : V) : Moves x T p a b (group x p u) ↔ groupCount x T p (group x p u) ∈ ({1, 2, 3, 5} : Set ℕ) := by
  obtain ⟨-, h1, h2⟩ := demand_five hx hT hp hB X h5 u
  rw [h1]; exact (moving_iff _).trans (by omega)

theorem run_core : ∀ (I O : ZMod 4) (w0 w1 w2 w3 : ℕ), O ≠ I - 1 →
    ((w0 : ℤ) - w1 = (if O = 0 then 1 else 0) - if I = 1 then 1 else 0) → ((w1 : ℤ) - w2 = (if O = 1 then 1 else 0) - if I = 2 then 1 else 0) →
    ((w2 : ℤ) - w3 = (if O = 2 then 1 else 0) - if I = 3 then 1 else 0) → ((w3 : ℤ) - w0 = (if O = 3 then 1 else 0) - if I = 0 then 1 else 0) →
    ∃ c, (w0 = c + if (0 - I).val ≤ (O - I).val then 1 else 0) ∧ (w1 = c + if (1 - I).val ≤ (O - I).val then 1 else 0) ∧
      (w2 = c + if (2 - I).val ≤ (O - I).val then 1 else 0) ∧ w3 = c + if (3 - I).val ≤ (O - I).val then 1 else 0 := by
  have all : ∀ {P : ZMod 4 → Prop}, P 0 → P 1 → P 2 → P 3 → ∀ i, P i := by
    intro P p0 p1 p2 p3 i; fin_cases i <;> assumption
  refine all ?_ ?_ ?_ ?_ <;> refine all ?_ ?_ ?_ ?_ <;> intro w0 w1 w2 w3 c h0 h1 h2 h3 <;>
    first
    | exact absurd (by decide) c
    | (refine ⟨min (min w0 w1) (min w2 w3), ?_⟩
       simp (decide := true) only [ite_true, ite_false] at h0 h1 h2 h3 ⊢
       omega)

/-- The jumps of the weights determine them: a run from `I` to `O`. -/
theorem run_of_jumps {w : ZMod 4 → ℕ} {I O : ZMod 4} (h : ∀ i, (w i : ℤ) - w (i + 1) = (if O = i then 1 else 0) - if I = i + 1 then 1 else 0) :
    (O = I - 1 ∧ ∀ i j, w i = w j) ∨ IsRun w I O := by
  have z : (3 : ZMod 4) + 1 = 0 := by decide
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  rw [show (0 : ZMod 4) + 1 = 1 by decide] at h0; rw [show (1 : ZMod 4) + 1 = 2 by decide] at h1
  rw [show (2 : ZMod 4) + 1 = 3 by decide] at h2; rw [z] at h3
  have all : ∀ {P : ZMod 4 → Prop}, P 0 → P 1 → P 2 → P 3 → ∀ i, P i := by
    intro P p0 p1 p2 p3 i; fin_cases i <;> assumption
  by_cases c : O = I - 1
  · left
    refine ⟨c, ?_⟩
    have e : ∀ i, w i = w 0 := by
      subst c
      have k : ∀ i : ZMod 4, (I - 1 = i) = (I = i + 1) := fun i => propext sub_eq_iff_eq_add
      simp only [k, sub_self] at h
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      rw [show (0 : ZMod 4) + 1 = 1 by decide] at h0; rw [show (1 : ZMod 4) + 1 = 2 by decide] at h1
      rw [show (2 : ZMod 4) + 1 = 3 by decide] at h2
      exact all rfl (by omega) (by omega) (by omega)
    exact fun i j => (e i).trans (e j).symm
  · right
    obtain ⟨d, c0, c1, c2, c3⟩ := run_core I O _ _ _ _ c h0 h1 h2 (by simpa only [eq_comm] using h3)
    exact ⟨c, d, all c0 c1 c2 c3⟩

/-- Two rays of one group in neighbouring quadrants: the group comes from two perpendicular horizontal rays, one for each of the two. -/
theorem pair_of_odd (hx : IsRays x) (hp : p ≠ 0) (X : Axes p a b) {u u' : V} (hu : Active x p u) (hg : group x p u = group x p u')
    (o : colour x p a b u' = colour x p a b u - 1) :
    ∃ h h', Horizontal x p h ∧ Horizontal x p h' ∧ Orth x h h' ∧ Orth x h u ∧ Orth x h' u' := by
  obtain ⟨f0, -⟩ := quadrant_fits hx hp X
  have s : SameGroup x p u u' := (group_eq hx hp hu).1 hg.symm
  obtain ⟨-, hu', rfl | ⟨h, h', ⟨m1, m2, m3⟩, o1, o2⟩⟩ := s
  · exact absurd (sub_eq_self.1 o.symm) (by decide)
  · rcases m3 with rfl | m3
    · exfalso
      have e1 : colour x p a b u = colour x p a b h + 1 ∨ colour x p a b u = colour x p a b h + 3 := f0.hor h u m1 (Or.inr hu) o1
      have e2 : colour x p a b u' = colour x p a b h + 1 ∨ colour x p a b u' = colour x p a b h + 3 := f0.hor h u' m1 (Or.inr hu') o2
      have : ∀ q i j : ZMod 4, (i = q + 1 ∨ i = q + 3) → (j = q + 1 ∨ j = q + 3) → j ≠ i - 1 := by decide
      exact this _ _ _ e1 e2 o
    · exact ⟨h, h', m1, m2, m3, o1, o2⟩

/-- **Section 4.**  Five untouched bases, and at least two groups move.  There is one simple cycle of right angles between groups such that
* it visits every moving group;
* if `e` arrives at a group and `e'` leaves it: either the group moves, `e` arrives in the first slot of the run and `e'` leaves from the last one; or the group does not move,
  `e'` leaves one quarter turn before the place where `e` arrives, and the group comes from two perpendicular horizontal rays `h ⟂` (arriving ray), `h' ⟂` (leaving ray);
* the turns exceed 90 degrees by 90 degrees in all; every turn is `90° + δ` with `0 < δ < 90°`, where `δ` is the positive gap between the angles modulo 90 degrees of
  the two groups, and `sin δ = ρ ρ'` for the two rays of the contact. -/
theorem five_contacts (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (X : Axes p a b) (h5 : (untouched x T p).card = 5)
    (two : ∃ g g', g ≠ g' ∧ Moves x T p a b g ∧ Moves x T p a b g') :
    ∃ l : List (Arrow (group x p) (ActiveOrth x p)), IsCycle from' to' l ∧ (∀ g, Moves x T p a b g → g ∈ l.map from') ∧
      (∀ e ∈ l, ∀ e' ∈ l, to' e = from' e' →
        (Moves x T p a b (to' e) ∧ IsRun (occ x T p a b (to' e)) (colour x p a b e.1.2) (colour x p a b e'.1.1)) ∨
        (¬Moves x T p a b (to' e) ∧ colour x p a b e'.1.1 = colour x p a b e.1.2 - 1 ∧
          ∃ h h', Horizontal x p h ∧ Horizontal x p h' ∧ Orth x h h' ∧ Orth x h e.1.2 ∧ Orth x h' e'.1.1)) ∧
      (l.map fun e => turn p a b (x e.1.1) (x e.1.2) - Real.pi / 2).sum = Real.pi / 2 ∧
      ∀ e ∈ l, ∃ δ, turn p a b (x e.1.1) (x e.1.2) = Real.pi / 2 + δ ∧ 0 < δ ∧ δ < Real.pi / 2 ∧
        δ = Real.pi / 2 * Int.fract (groupPhase x p a b (to' e) - groupPhase x p a b (from' e)) ∧
        Real.sin δ = slope p a b (x e.1.1) * slope p a b (x e.1.2) := by
  have pp := Real.pi_pos
  have ent : ∃ l : List (Arrow (group x p) (ActiveOrth x p)), IsCycle from' to' l ∧ cost (stepCost (colour x p a b)) l = 1 ∧
      (∀ g, Moves x T p a b g → g ∈ l.map from') ∧ ∀ e ∈ l, ∀ e' ∈ l, to' e = from' e' → ∀ i, (occ x T p a b (to' e) i : ℤ) - occ x T p a b (to' e) (i + 1) =
        (if colour x p a b e'.1.1 = i then 1 else 0) - if colour x p a b e.1.2 = i + 1 then 1 else 0 :=
    entries (clock hx hT hp hB X) (by have := sum_untouched (p := p) hT; rw [this, h5]; norm_num) two
  obtain ⟨l, h1, h2, h3, h4⟩ := ent
  have l1 : IsCycle (from' (grp := group x p) (adj := ActiveOrth x p)) to' l := h1
  obtain ⟨c1, -⟩ := cycle_price hx hp X l1
  have c1 : (l.map fun e => edgePrice p a b (x e.1.1) (x e.1.2)).sum = 1 := by rw [c1]; exact_mod_cast h2
  have tp : ∀ y z : E, turn p a b y z - Real.pi / 2 = edgePrice p a b y z * (Real.pi / 2) := fun y z => by unfold edgePrice; field_simp
  have pos := fun e : Arrow (group x p) (ActiveOrth x p) => arrow_price hx hp X e
  -- no contact has the whole price
  have lt : ∀ e ∈ l, edgePrice p a b (x e.1.1) (x e.1.2) < 1 := by
    intro e he
    by_contra! c
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem he
    have nn : ∀ l : List (Arrow (group x p) (ActiveOrth x p)), l ≠ [] → 0 < (l.map fun e => edgePrice p a b (x e.1.1) (x e.1.2)).sum := fun l hl =>
      List.sum_pos _ (fun r hr => by obtain ⟨e, -, rfl⟩ := List.mem_map.1 hr; exact (pos e).2) (by simpa using hl)
    have e1 : l₁ = [] := by
      by_contra n
      have := nn l₁ n
      rcases eq_or_ne l₂ [] with rfl | n'
      · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at c1; linarith
      · have := nn l₂ n'
        simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at c1; linarith
    have e2 : l₂ = [] := by
      by_contra n
      have := nn l₂ n
      subst e1
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at c1; linarith
    subst e1; subst e2
    obtain ⟨-, -, u, hw⟩ := l1
    exact e.2.2 (hw.1.trans hw.2.symm)
  refine ⟨l, l1, h3, fun e he e' he' q => ?_, ?_, fun e he => ?_⟩
  · have j := h4 e he e' he' q
    rcases run_of_jumps j with ⟨c, w⟩ | c
    · refine Or.inr ⟨fun ⟨i, j, n⟩ => n (w i j), c, ?_⟩
      exact pair_of_odd hx hp X e.2.1.2.1 q c
    · refine Or.inl ⟨?_, c⟩
      obtain ⟨n, c, w⟩ := c
      have I := w (colour x p a b e.1.2)
      have O := w (colour x p a b e.1.2 - 1)
      have k : ∀ I O : ZMod 4, O ≠ I - 1 → (I - I).val ≤ (O - I).val ∧ ¬(I - 1 - I).val ≤ (O - I).val := by decide
      obtain ⟨k1, k2⟩ := k _ _ n
      rw [ite_eq_left k1] at I; rw [ite_eq_right k2] at O
      exact ⟨colour x p a b e.1.2, colour x p a b e.1.2 - 1, by omega⟩
  · have : (l.map fun e => turn p a b (x e.1.1) (x e.1.2) - Real.pi / 2).sum = (l.map fun e => edgePrice p a b (x e.1.1) (x e.1.2) * (Real.pi / 2)).sum :=
      congrArg _ (List.map_congr_left fun e _ => tp _ _)
    rw [this, List.sum_map_mul_right, c1, one_mul]
  · have h0 := (pos e).2
    have hl := lt e he
    refine ⟨edgePrice p a b (x e.1.1) (x e.1.2) * (Real.pi / 2), by rw [← tp]; ring, by positivity, by nlinarith, ?_, ?_⟩
    · have : Int.fract (groupPhase x p a b (to' e) - groupPhase x p a b (from' e)) = edgePrice p a b (x e.1.1) (x e.1.2) := by
        rw [Int.fract_eq_iff]
        exact ⟨h0.le, hl, -stepCost (colour x p a b) e, by rw [(pos e).1]; push_cast; ring⟩
      rw [this]; ring
    · obtain ⟨-, -, -, c⟩ := turn_eq hp X e.2.1.1.1 e.2.1.2.1.1 e.2.1.2.2
      rw [← tp, Real.sin_sub_pi_div_two, c, neg_neg]

/-- **Six rays outside.**  If a group with the two perpendicular horizontals `h`, `h'` has no occurrence in an untouched base, and both `u ⟂ h`, `u' ⟂ h'` of the group lie in bases of `T`:
then there are six different rays `h, u, y, h', u', y'` in no untouched base, with `{h, u, y}` and `{h', u', y'}` two bases. -/
theorem six_outside (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) {h h' u u' : V} (hh : Horizontal x p h) (hh' : Horizontal x p h') (o : Orth x h h')
    (hu : Active x p u) (hu' : Active x p u') (o1 : Orth x h u) (o2 : Orth x h' u') (z : ∀ w, SameGroup x p u w → mult x T p w = 0)
    (c : ∃ t ∈ T, u ∈ t) (c' : ∃ t ∈ T, u' ∈ t) :
    ∃ y y', ({h, u, y} : Finset V) ∈ T ∧ ({h', u', y'} : Finset V) ∈ T ∧ [h, u, y, h', u', y'].Nodup ∧
      ∀ w ∈ [h, u, y, h', u', y'], w ∉ usedRays x T p := by
  have side : ∀ {k v : V}, Horizontal x p k → Active x p v → Orth x k v → mult x T p v = 0 → (∃ t ∈ T, v ∈ t) →
      ∃ y, ({k, v, y} : Finset V) ∈ T ∧ Active x p y ∧ Orth x k y ∧ v ≠ y := by
    intro k v hk hv o m ⟨t, ht, hvt⟩
    have nt : t ∉ untouched x T p := fun h => by
      have := Finset.card_eq_zero.1 m
      exact absurd (Finset.mem_filter.2 ⟨h, hvt⟩) (by rw [this]; simp)
    have : ∃ k' ∈ t, ⟪p, x k'⟫_ℝ = 0 := by
      by_contra! c; exact nt (mem_untouched.2 ⟨ht, c⟩)
    obtain ⟨k', hk', hz⟩ := this
    have n : k' ≠ v := by rintro rfl; exact hv.1 hz
    have := foot_unique hx hp hv hz hk (base_orth (hT t ht) hk' hvt n) o
    subst this
    obtain ⟨y, w, a1, a2, a3, e⟩ := tri_mem (hT t ht) hk'
    have key : ∀ y, y ∈ t → y ≠ k' → y ≠ v → Active x p y ∧ Orth x k' y ∧ v ≠ y := by
      intro y hy n1 n2
      have oy := base_orth (hT t ht) hk' hy n1.symm
      have ov := base_orth (hT t ht) hvt hy n2.symm
      refine ⟨⟨fun h0 => n1 (foot_unique hx hp hv h0 hz (osymm ov) o), fun r e => ?_⟩, oy, n2.symm⟩
      exact hv.1 (on_axis hx e (osymm ov))
    rw [e] at hvt
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvt
    rcases hvt with rfl | rfl | rfl
    · exact absurd rfl n
    · obtain ⟨b1, b2, b3⟩ := key w (by rw [e]; simp) a2.ne' a3.ne'
      exact ⟨w, by rw [← e]; exact ht, b1, b2, b3⟩
    · obtain ⟨b1, b2, b3⟩ := key y (by rw [e]; simp) a1.ne' a3.ne
      exact ⟨y, by rw [Finset.pair_comm v y, ← e]; exact ht, b1, b2, b3⟩
  have su : SameGroup x p u u' := ⟨hu, hu', Or.inr ⟨h, h', ⟨hh, hh', Or.inr o⟩, o1, o2⟩⟩
  obtain ⟨y, t1, a1, b1, n1⟩ := side hh hu o1 (z u (SameGroup.refl hu)) c
  obtain ⟨y', t2, a2, b2, n2⟩ := side hh' hu' o2 (z u' su) c'
  have sy : SameGroup x p u y := ⟨hu, a1, Or.inr ⟨h, h, ⟨hh, hh, Or.inl rfl⟩, o1, b1⟩⟩
  have sy' : SameGroup x p u y' := ⟨hu, a2, Or.inr ⟨h, h', ⟨hh, hh', Or.inr o⟩, o1, b2⟩⟩
  have hhne : h ≠ h' := orth_ne hx o
  have ha : ∀ {k v : V}, Horizontal x p k → Active x p v → k ≠ v := by rintro k v hk hv rfl; exact hv.1 hk
  have cross : ∀ {v v' : V}, Active x p v → Orth x h v → Orth x h' v' → v ≠ v' := by
    rintro v v' hv q q' rfl; exact hhne (foot_unique hx hp hv hh hh' q q')
  refine ⟨y, y', t1, t2, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨ha hh hu, ha hh a1, hhne, ha hh hu', ha hh a2⟩, ⟨n1, (ha hh' hu).symm, cross hu o1 o2, cross hu o1 b2⟩,
      ⟨(ha hh' a1).symm, cross a1 b1 o2, cross a1 b1 b2⟩, ⟨ha hh' hu', ha hh' a2⟩, n2⟩
  · have nh : ∀ {k}, Horizontal x p k → k ∉ usedRays x T p := fun hk hu => (mult_active hx hT (mem_used.1 hu)).1 hk
    have nz : ∀ {v}, SameGroup x p u v → v ∉ usedRays x T p := fun hv hu => (mem_used.1 hu) (z _ hv)
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact nh hh
    · exact nz (SameGroup.refl hu)
    · exact nz sy
    · exact nh hh'
    · exact nz su
    · exact nz sy'

/-- **Comparison with 051m, for the rays**: from every cover of the slots, a cover of the demands of 051m that costs at most price plus excess. -/
theorem old_from_new (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (X : Axes p a b) {L : List (List (Slot (activeGroups x p) 4))}
    (hL : RingCover (slotGraph (activeGraph x p) (group x p) (colour x p a b) (activeGroups x p)) (fun s => 1 + occ x T p a b s.1 s.2) L) :
    ∃ L' : List (List (Arrow (group x p) (ActiveOrth x p) ⊕ Set V)),
      IsCover (src from') (tgt to') (demand (group x p) (colour x p a b) (untouched x T p)) L' ∧
      (totalCost (price (stepCost (colour x p a b))) L' : ℝ) =
        ∑ s, ((ringVisits L s : ℝ) - (1 + occ x T p a b s.1 s.2 : ℕ)) + total (slotPrice (groupPhase x p a b)) L := by
  obtain ⟨L', h1, h2⟩ := old_cover (clock hx hT hp hB X) hL
  exact ⟨L', h1, h2.trans (add_comm _ _)⟩

end WindingNumber
