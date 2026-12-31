import FiveBowties.Slopes

/-! # Arrows between the centres, and the simultaneous move (sections 1, 2 and 5) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting LinkedWings LinearRelations

namespace FiveBowties

variable {V ι : Type} {W : ι → Type} {x : V → E} {p : ι → V} {m : ∀ i, W i → Bool → V}

theorem differ (h : IsRays x) {a b : V} (hab : a ≠ b) : Differ (x a) (x b) := fun r => h.not_parallel a b hab r

theorem parallel_eq (h : IsRays x) {a b : V} {q r : E} (q0 : q ≠ 0) (d : Differ q r) (h1 : ⟪x a, q⟫_ℝ = 0) (h2 : ⟪x a, r⟫_ℝ = 0) (h3 : ⟪x b, q⟫_ℝ = 0)
    (h4 : ⟪x b, r⟫_ℝ = 0) : a = b := by
  by_contra hab
  exact no_square q0 (h.ne_zero a) d (differ h hab) h1 h2 h3 h4

/-- An arrow `i → j`: a mate of the centre `i` is at a right angle to the centre `j`. -/
def Arr (x : V → E) (p : ι → V) (m : ∀ i, W i → Bool → V) (i j : ι) : Prop := j ≠ i ∧ ∃ w s, ⟪x (m i w s), x (p j)⟫_ℝ = 0

namespace Bowties

variable (H : Bowties x p m)
include H

theorem mate' (i : ι) (w : W i) (s : Bool) : ⟪x (m i w s), x (p i)⟫_ℝ = 0 := sw (H.mate i w s)

theorem opp (i : ι) (w : W i) (s : Bool) : ⟪x (m i w s), x (m i w (!s))⟫_ℝ = 0 := by
  cases s
  · exact H.pair i w
  · exact sw (H.pair i w)

theorem dp {i j : ι} (h : i ≠ j) : Differ (x (p i)) (x (p j)) := differ H.rays (H.centres.ne h)

theorem mate_eq {i j : ι} {w : W i} {s : Bool} {w' : W j} {s' : Bool} (h : m i w s = m j w' s') : (⟨i, w, s⟩ : Σ i, W i × Bool) = ⟨j, w', s'⟩ :=
  H.mates (a₁ := ⟨i, w, s⟩) (a₂ := ⟨j, w', s'⟩) h

theorem slot_eq {i : ι} {w w' : W i} {s s' : Bool} (h : m i w s = m i w' s') : w = w' ∧ s = s' := by
  have := H.mate_eq h
  simpa using this

/-- Two centres have at most one common perpendicular among the mates. -/
theorem slot {i j : ι} (hij : i ≠ j) {w w' : W i} {s s' : Bool} (h : ⟪x (m i w s), x (p j)⟫_ℝ = 0) (h' : ⟪x (m i w' s'), x (p j)⟫_ℝ = 0) :
    w = w' ∧ s = s' :=
  H.slot_eq (parallel_eq H.rays (H.rays.ne_zero _) (H.dp hij) (H.mate' ..) h (H.mate' ..) h')

theorem asymm {i j : ι} (h : Arr x p m i j) : ¬Arr x p m j i := by
  rintro ⟨-, w', s', h'⟩
  obtain ⟨hij, w, s, h⟩ := h
  have e := H.mate_eq (parallel_eq H.rays (H.rays.ne_zero _) (H.dp hij) h (H.mate' ..) (H.mate' ..) h')
  exact hij (congrArg Sigma.fst e).symm

/-- Mates in different wings of one centre are not at a right angle. -/
theorem wings {i : ι} {w w' : W i} (h : w ≠ w') (s s' : Bool) : ⟪x (m i w s), x (m i w' s')⟫_ℝ ≠ 0 := by
  intro k
  have d : p i ≠ m i w s := H.other _ _ _ _
  have := H.slot_eq (parallel_eq H.rays (H.rays.ne_zero _) (differ H.rays d) (H.mate' i w (!s)) (sw (H.opp i w s)) (H.mate' ..) (sw k))
  exact h this.1

theorem mate_ne {i j : ι} (h : i ≠ j) (w : W i) (s : Bool) (w' : W j) (s' : Bool) : m i w s ≠ m j w' s' := fun k =>
  h (congrArg Sigma.fst (H.mate_eq k))

/-- **(1)** at the centre `i`, when the two mates of a wing point to `j` and `k`. -/
theorem proj {i j k : ι} (hj : j ≠ i) (hk : k ≠ i) {w : W i} {s : Bool} (h : ⟪x (m i w s), x (p j)⟫_ℝ = 0) (h' : ⟪x (m i w (!s)), x (p k)⟫_ℝ = 0) :
    Proj (x (p j)) (x (p k)) (x (p i)) :=
  proj_of_base (H.rays.ne_zero _) (H.rays.ne_zero _) (H.rays.ne_zero _) (H.mate i w s) (H.mate i w (!s)) (H.opp i w s) (H.dp hj.symm) (H.dp hk.symm)
    (sw h) (sw h')

/-- Selections made of centres and mates. -/
theorem selection_of {P : ι → Prop} {f : ∀ i, W i → Bool} (h1 : ∀ i j, ¬P i → P j → ∀ w, ⟪x (m i w (f i w)), x (p j)⟫_ℝ ≠ 0)
    (h2 : ∀ i j, i ≠ j → ¬P i → ¬P j → ∀ w w', ⟪x (m i w (f i w)), x (m j w' (f j w'))⟫_ℝ ≠ 0) :
    ∃ c, Selection x p m c ∧ ∀ i, p i ∈ c ↔ P i := by
  refine ⟨{a | (∃ i, P i ∧ a = p i) ∨ ∃ i w, ¬P i ∧ a = m i w (f i w)}, ⟨?_, fun i w => ?_⟩, fun i => ⟨?_, fun h => Or.inl ⟨i, h, rfl⟩⟩⟩
  · rintro a (⟨i, hi, rfl⟩ | ⟨i, w, hi, rfl⟩) b (⟨j, hj, rfl⟩ | ⟨j, w', hj, rfl⟩) hab
    · exact H.apart i j (fun h => hab (by rw [h]))
    · exact fun k => h1 j i hj hi w' (sw k)
    · exact h1 i j hi hj w
    · by_cases hij : i = j
      · subst hij
        exact H.wings (fun h => hab (by rw [h])) _ _
      · exact h2 i j hij hi hj w w'
  · by_cases hi : P i
    · exact Or.inl (Or.inl ⟨i, hi, rfl⟩)
    · exact Or.inr ⟨f i w, Or.inr ⟨i, w, hi, rfl⟩⟩
  · rintro (⟨j, hj, e⟩ | ⟨j, w, -, e⟩)
    · rwa [H.centres e]
    · exact absurd e (H.other _ _ _ _)

/-- **Section 1**: a centre that cannot be omitted has a wing whose two mates point to two different centres. -/
theorem fixed_wing {i : ι} (h : ¬Omits x p m i) : ∃ w j k, j ≠ k ∧ j ≠ i ∧ k ≠ i ∧ ⟪x (m i w false), x (p j)⟫_ℝ = 0 ∧ ⟪x (m i w true), x (p k)⟫_ℝ = 0 := by
  by_contra hn
  have key : ∀ w, ∃ s, ∀ j, j ≠ i → ⟪x (m i w s), x (p j)⟫_ℝ ≠ 0 := fun w => by
    by_contra h'; push Not at h'
    obtain ⟨j, hj, h1⟩ := h' false
    obtain ⟨k, hk, h2⟩ := h' true
    refine hn ⟨w, j, k, ?_, hj, hk, h1, h2⟩
    rintro rfl
    exact Bool.false_ne_true (H.slot hj.symm h1 h2).2
  choose f hf using key
  classical
  obtain ⟨c, hc, hP⟩ := H.selection_of (P := fun j => j ≠ i) (f := fun j => if h : j = i then h ▸ f else fun _ => false) (fun j k hj hk w => by
    rw [not_not] at hj; subst hj
    simpa using hf w k hk) (fun j k hjk hj hk => absurd ((not_not.1 hj).trans (not_not.1 hk).symm) hjk)
  exact h ⟨c, hc, fun h => (hP i).1 h rfl, i, fun j hj _ => (hP j).2 hj⟩

/-- **The simultaneous move**: remove `z` and `i`, select the mate `m i w s` at a right angle to `p z`, and compatible mates in all other wings at `i` and `z`.
All arrows from `i` come from the wing `w`, and those from `m i w s` go to `z` only.  All arrows from `z` come from the mates opposite to `t₁` and `t₂`. -/
theorem move {z i : ι} (hzi : z ≠ i) {w : W i} {s : Bool} (hz : ⟪x (m i w s), x (p z)⟫_ℝ = 0)
    (only : ∀ w' s' j, j ≠ i → ⟪x (m i w' s'), x (p j)⟫_ℝ = 0 → w' = w ∧ (s' = s → j = z)) {w₁ w₂ : W z} {s₁ s₂ : Bool}
    (avail : ∀ w' s' j, j ≠ z → ⟪x (m z w' s'), x (p j)⟫_ℝ = 0 → (w' = w₁ ∧ s' = !s₁) ∨ (w' = w₂ ∧ s' = !s₂))
    (hne : ⟪x (m z w₁ s₁), x (m z w₂ s₂)⟫_ℝ ≠ 0)
    (hn : ¬Between (x (m z w₁ s₁)) (x (m z w₂ s₂)) (x (p i)) (x (m i w s))) : Omits x p m i := by
  obtain ⟨f, h, f1, f2, hfh⟩ := choose_two (A := W z) (B := {w' : W i // w' ≠ w}) (a := fun w s => x (m z w s)) (b := fun w s => x (m i w.1 s))
    (H.apart z i hzi) (H.dp hzi) (H.rays.ne_zero (m i w s)) hz (H.mate' ..) (fun _ _ => H.mate ..) (fun _ _ => H.mate ..)
    (fun _ _ => differ H.rays (H.mate_ne hzi.symm _ _ _ _)) (fun j _ => differ H.rays fun k => j.2 (H.slot_eq k).1.symm) (fun _ _ => H.opp ..)
    (fun _ _ => H.opp ..) hne hn
  classical
  let F : ∀ j, W j → Bool := fun j => if hj : j = i then hj ▸ (fun w' => if hw : w' = w then s else h ⟨w', hw⟩) else if hj : j = z then hj ▸ f else fun _ => false
  have Fi : ∀ w', F i w' = if hw : w' = w then s else h ⟨w', hw⟩ := fun w' => by simp [F]
  have Fz : ∀ w', F z w' = f w' := fun w' => by simp [F, hzi]
  have zi : ∀ w' w'', ⟪x (m z w' (f w')), x (m i w'' (F i w''))⟫_ℝ ≠ 0 := fun w' w'' => by
    rw [Fi]
    split_ifs with hw
    · subst hw
      intro k
      exact H.mate_ne hzi _ _ _ _ (parallel_eq H.rays (H.rays.ne_zero _) (differ H.rays (H.other z z w' (f w'))) (H.mate' z w' (!f w')) (sw (H.opp ..))
        hz (sw k))
    · exact hfh w' ⟨w'', hw⟩
  obtain ⟨c, hc, hP⟩ := H.selection_of (P := fun j => j ≠ i ∧ j ≠ z) (f := F) (fun j k hj hk w' h0 => by
    by_cases e : j = i
    · subst e
      rw [Fi] at h0
      split_ifs at h0 with hw
      · exact hk.2 ((only _ _ k hk.1 h0).2 rfl)
      · exact hw (only _ _ k hk.1 h0).1
    · obtain rfl : j = z := by by_contra h; exact hj ⟨e, h⟩
      rw [Fz] at h0
      rcases avail _ _ k hk.2 h0 with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · rw [f1] at h; cases s₁ <;> simp at h
      · rw [f2] at h; cases s₂ <;> simp at h) (fun j k hjk hj hk w' w'' => by
    have cs : ∀ {l}, ¬(l ≠ i ∧ l ≠ z) → l = i ∨ l = z := fun h => by by_contra k; push Not at k; exact h k
    rcases cs hj with rfl | rfl <;> rcases cs hk with rfl | rfl
    · exact absurd rfl hjk
    · rw [Fz]; exact fun k => zi _ _ (sw k)
    · rw [Fz]; exact zi _ _
    · exact absurd rfl hjk)
  exact ⟨c, hc, fun h => ((hP i).1 h).1 rfl, z, fun j hj hj' => (hP j).2 ⟨hj, hj'⟩⟩

end Bowties

open Classical in
/-- The number of arrows from `i`. -/
noncomputable def deg [Fintype ι] (x : V → E) (p : ι → V) (m : ∀ i, W i → Bool → V) (i : ι) : ℕ := (Finset.univ.filter (Arr x p m i)).card

namespace Bowties

variable [Fintype ι] (H : Bowties x p m)
include H

theorem two_le {i : ι} (h : ¬Omits x p m i) : 2 ≤ deg x p m i := by
  classical
  obtain ⟨w, j, k, hjk, hj, hk, h1, h2⟩ := H.fixed_wing h
  rw [deg, ← Finset.card_pair hjk]
  refine Finset.card_le_card fun l hl => ?_
  rcases Finset.mem_insert.1 hl with rfl | hl
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, w, _, h1⟩
  · rw [Finset.mem_singleton] at hl; subst hl
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hk, w, _, h2⟩

/-- A fixed centre with exactly two arrows: they come from the two mates of one wing. -/
theorem pointing {i : ι} (h : ¬Omits x p m i) (h2 : deg x p m i = 2) {z : ι} (hz : Arr x p m i z) :
    ∃ w s, ⟪x (m i w s), x (p z)⟫_ℝ = 0 ∧ ∀ w' s' j, j ≠ i → ⟪x (m i w' s'), x (p j)⟫_ℝ = 0 → w' = w ∧ (s' = s → j = z) := by
  classical
  obtain ⟨w, j, k, hjk, hj, hk, h1, h1'⟩ := H.fixed_wing h
  have e : ({j, k} : Finset ι) = Finset.univ.filter (Arr x p m i) := by
    refine Finset.eq_of_subset_of_card_le (fun l hl => ?_) (by rw [Finset.card_pair hjk]; exact h2.le)
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, w, _, h1⟩
    · rw [Finset.mem_singleton] at hl; subst hl
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hk, w, _, h1'⟩
  have mem : ∀ {l}, Arr x p m i l → l = j ∨ l = k := fun {l} hl => by
    have : l ∈ ({j, k} : Finset ι) := by rw [e]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩
    simpa using this
  rcases mem hz with rfl | rfl
  · refine ⟨w, false, h1, fun w' s' l hl h' => ?_⟩
    rcases mem ⟨hl, w', s', h'⟩ with rfl | rfl
    · exact ⟨(H.slot hl.symm h' h1).1, fun _ => rfl⟩
    · obtain ⟨a, b⟩ := H.slot hl.symm h' h1'
      exact ⟨a, fun c => by rw [b] at c; simp at c⟩
  · refine ⟨w, true, h1', fun w' s' l hl h' => ?_⟩
    rcases mem ⟨hl, w', s', h'⟩ with rfl | rfl
    · obtain ⟨a, b⟩ := H.slot hl.symm h' h1
      exact ⟨a, fun c => by rw [b] at c; simp at c⟩
    · exact ⟨(H.slot hl.symm h' h1').1, fun _ => rfl⟩

/-- (1) at a fixed centre with exactly two arrows. -/
theorem proj_two {i j k : ι} (h : ¬Omits x p m i) (h2 : deg x p m i = 2) (hj : Arr x p m i j) (hk : Arr x p m i k) (hjk : j ≠ k) :
    Proj (x (p j)) (x (p k)) (x (p i)) := by
  obtain ⟨w, s, h1, only⟩ := H.pointing h h2 hj
  obtain ⟨w', s', h'⟩ := hk.2
  obtain ⟨rfl, hs⟩ := only w' s' k hk.1 h'
  have : s' = !s := by cases s <;> cases s' <;> simp_all
  subst this
  exact H.proj hj.1 hk.1 h1 h'

/-- **The end of the first case of section 2**: `z` has at most one arrow. -/
theorem small {i z : ι} (h : ¬Omits x p m i) (h2 : deg x p m i = 2) (hz : Arr x p m i z) (hd : deg x p m z ≤ 1) : False := by
  classical
  obtain ⟨w, s, h1, only⟩ := H.pointing h h2 hz
  obtain ⟨w₁, s₁, avail⟩ : ∃ (w₁ : W z) (s₁ : Bool), ∀ w' s' j, j ≠ z → ⟪x (m z w' s'), x (p j)⟫_ℝ = 0 → w' = w₁ ∧ s' = !s₁ := by
    by_cases ha : ∃ j, Arr x p m z j
    · obtain ⟨j, hj, w₁, s₁, h3⟩ := ha
      refine ⟨w₁, !s₁, fun w' s' l hl h4 => ?_⟩
      have : l = j := Finset.card_le_one.1 hd l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl, w', s', h4⟩) j
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, w₁, s₁, h3⟩)
      subst this
      rw [Bool.not_not]; exact H.slot hl.symm h4 h3
    · obtain ⟨w₁⟩ := H.wing z
      exact ⟨w₁, false, fun w' s' j hj h3 => absurd ⟨j, hj, w', s', h3⟩ ha⟩
  refine h (H.move hz.1 h1 only (w₁ := w₁) (s₁ := s₁) (w₂ := w₁) (s₂ := s₁) (fun w' s' j hj k => Or.inl (avail w' s' j hj k))
    (inner_self_ne_zero.2 (H.rays.ne_zero _)) fun hb => ?_)
  have := hb.2
  have k1 : 0 ≤ ⟪x (m z w₁ s₁), x (m z w₁ s₁)⟫_ℝ := real_inner_self_nonneg
  linarith [mul_nonneg k1 (mul_self_nonneg ⟪x (m z w₁ s₁), x (m i w s)⟫_ℝ)]

/-- **The end of section 2** (section 5 for more wings): `z` has two arrows.  Either (1) holds at `z`, or for each fixed `i → z` with two arrows the projection of
`p i` is between the mates opposite to the two mates with arrows. -/
theorem large {z j k : ι} (hd : deg x p m z = 2) (hj : Arr x p m z j) (hk : Arr x p m z k) (hjk : j ≠ k)
    (hf : ∃ i, ¬Omits x p m i ∧ deg x p m i = 2 ∧ Arr x p m i z) :
    Proj (x (p j)) (x (p k)) (x (p z)) ∨ ∃ w₁ s₁ w₂ s₂, ⟪x (m z w₁ (!s₁)), x (p j)⟫_ℝ = 0 ∧ ⟪x (m z w₂ (!s₂)), x (p k)⟫_ℝ = 0 ∧
      ∀ i, ¬Omits x p m i → deg x p m i = 2 → Arr x p m i z → ∃ w s, ⟪x (m i w s), x (p z)⟫_ℝ = 0 ∧
        Between (x (m z w₁ s₁)) (x (m z w₂ s₂)) (x (p i)) (x (m i w s)) := by
  classical
  obtain ⟨-, w₁, s₁, h1⟩ := id hj
  obtain ⟨-, w₂, s₂, h2⟩ := id hk
  have e : ({j, k} : Finset ι) = Finset.univ.filter (Arr x p m z) := by
    refine Finset.eq_of_subset_of_card_le (fun l hl => ?_) (by rw [Finset.card_pair hjk]; exact hd.le)
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
    · rw [Finset.mem_singleton] at hl; subst hl
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩
  have avail : ∀ w' s' l, l ≠ z → ⟪x (m z w' s'), x (p l)⟫_ℝ = 0 → (w' = w₁ ∧ s' = !!s₁) ∨ (w' = w₂ ∧ s' = !!s₂) := fun w' s' l hl h' => by
    have : l ∈ ({j, k} : Finset ι) := by rw [e]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hl, w', s', h'⟩
    rw [Bool.not_not, Bool.not_not]
    rcases Finset.mem_insert.1 this with rfl | hl'
    · exact Or.inl (H.slot hl.symm h' h1)
    · rw [Finset.mem_singleton] at hl'; subst hl'
      exact Or.inr (H.slot hl.symm h' h2)
  by_cases hw : w₁ = w₂
  · subst hw
    by_cases hs : s₁ = s₂
    · subst hs
      obtain ⟨i, hi, hi2, hiz⟩ := hf
      obtain ⟨w, s, h3, only⟩ := H.pointing hi hi2 hiz
      refine absurd (H.move hiz.1 h3 only avail (inner_self_ne_zero.2 (H.rays.ne_zero _)) fun hb => ?_) hi
      have := hb.2
      have k1 : 0 ≤ ⟪x (m z w₁ (!s₁)), x (m z w₁ (!s₁))⟫_ℝ := real_inner_self_nonneg
      linarith [mul_nonneg k1 (mul_self_nonneg ⟪x (m z w₁ (!s₁)), x (m i w s)⟫_ℝ)]
    · have : s₂ = !s₁ := by cases s₁ <;> cases s₂ <;> simp_all
      subst this
      exact Or.inl (H.proj hj.1 hk.1 h1 h2)
  · refine Or.inr ⟨w₁, !s₁, w₂, !s₂, by rwa [Bool.not_not], by rwa [Bool.not_not], fun i hi hi2 hiz => ?_⟩
    obtain ⟨w, s, h3, only⟩ := H.pointing hi hi2 hiz
    refine ⟨w, s, h3, ?_⟩
    by_contra hb
    exact hi (H.move hiz.1 h3 only avail (H.wings hw _ _) hb)

end Bowties

end FiveBowties
