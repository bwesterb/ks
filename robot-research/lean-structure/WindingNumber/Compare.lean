import WindingNumber.Contract

/-! The end of section 4: the new price is at least the least cost of 051m, for the same colours; contacts between slots as contacts of rays. -/

open Classical TriangleRules
attribute [-instance] Sum.instBEq instDecidableEqSum instBEqProd instDecidableEqProd Subtype.instDecidableEq
set_option linter.unusedSectionVars false

namespace WindingNumber

section maps
variable {N N' B B' : Type} {s t : B → N} {s' t' : B' → N'} {f : B → B'} {ι : N → N'}

theorem walk_map (hs : ∀ a, s' (f a) = ι (s a)) (ht : ∀ a, t' (f a) = ι (t a)) {l : List B} : ∀ {u v}, IsWalk s t u l v →
    IsWalk s' t' (ι u) (l.map f) (ι v) := by
  induction l with
  | nil => intro u v h; rw [show u = v from h]; rfl
  | cons a l ih => intro u v h; exact ⟨by rw [hs, h.1], by rw [ht]; exact ih h.2⟩

theorem cycle_map (hs : ∀ a, s' (f a) = ι (s a)) (ht : ∀ a, t' (f a) = ι (t a)) (hι : Function.Injective ι) {l : List B}
    (h : IsCycle s t l) : IsCycle s' t' (l.map f) := by
  obtain ⟨h1, h2, u, h3⟩ := h
  refine ⟨by simpa using h1, ?_, ι u, walk_map hs ht h3⟩
  have : (l.map f).map s' = (l.map s).map ι := by rw [List.map_map, List.map_map]; exact List.map_congr_left fun a _ => hs a
  rw [this]; exact h2.map hι

theorem count_map_of (hs : ∀ a, s' (f a) = ι (s a)) (hι : Function.Injective ι) (l : List B) (g : N) :
    ((l.map f).map s').count (ι g) = (l.map s).count g := by
  have : (l.map f).map s' = (l.map s).map ι := by rw [List.map_map, List.map_map]; exact List.map_congr_left fun a _ => hs a
  rw [this]; exact List.count_map_of_injective _ _ hι _

end maps

variable {R H : Type} [Fintype R] {m : ℕ} [NeZero m] {A : SimpleGraph R} {grp : R → H} {k : R → ZMod m} {T : Finset (Finset R)}
  {Γ : Finset H} {φ : H → ℝ}

/-- Every contact between slots is supplied by two joined rays. -/
theorem contact_ray (e : Contact A grp k Γ) : ∃ r : Arrow grp A.Adj, (grp r.1.1 = e.1.1.1 ∧ k r.1.1 = e.1.1.2) ∧ grp r.1.2 = e.1.2.1 ∧ k r.1.2 = e.1.2.2 := by
  rcases e.2.1 with ⟨h, -⟩ | ⟨n, u, w, a, h1, h2⟩
  · exact absurd h e.2.2
  · exact ⟨⟨(u, w), a, fun h => n (Subtype.ext (h1.1.symm.trans (h.trans h2.1)))⟩, h1, h2⟩

/-- The rays that supply a contact. -/
noncomputable def rayOf (e : Contact A grp k Γ) : Arrow grp A.Adj := (contact_ray e).choose
theorem rayOf_spec (e : Contact A grp k Γ) : (grp (rayOf e).1.1 = e.1.1.1 ∧ k (rayOf e).1.1 = e.1.1.2) ∧
    grp (rayOf e).1.2 = e.1.2.1 ∧ k (rayOf e).1.2 = e.1.2.2 := (contact_ray e).choose_spec

theorem rayOf_cost (e : Contact A grp k Γ) : stepCost k (rayOf e) = stepCost Prod.snd e := by
  obtain ⟨⟨-, h1⟩, -, h2⟩ := rayOf_spec e
  unfold stepCost step; rw [h1, h2]

theorem rayOf_cycle {l : List (Contact A grp k Γ)} (h : IsCycle from' to' l) : IsCycle from' to' (l.map rayOf) :=
  cycle_map (s' := from') (t' := to') (f := rayOf) (ι := Subtype.val) (fun e => (rayOf_spec e).1.1) (fun e => (rayOf_spec e).2.1) Subtype.val_injective h

theorem demand_outside (hm : ∀ t ∈ T, ∀ u ∈ t, grp u ∈ Γ) {g : H} (hg : g ∉ Γ) (i : ZMod m) : wt grp k T g i = 0 :=
  Finset.sum_eq_zero fun u hu => by
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t ht hut => hg ?_)
    rw [← (Finset.mem_filter.1 hu).2.1]; exact hm t ht u hut

/-- **Comparison with 051m.**  From any cover of the slots one gets a cover of the demands of 051m (by simple cycles of groups and return loops of cost one)
whose total cost is at most the new price: the turns plus the excess visits. -/
theorem old_cover (hC : Clock A grp k T Γ φ) {L : List (List (Slot Γ m))} (hL : RingCover (slotGraph A grp k Γ) (slotWeight grp k T) L) :
    ∃ L' : List (List (Arrow grp A.Adj ⊕ H)), IsCover (src from') (tgt to') (demand grp k T) L' ∧
      (totalCost (price (stepCost k)) L' : ℝ) = total (slotPrice φ) L + ∑ a, ((ringVisits L a : ℝ) - slotWeight grp k T a) := by
  obtain ⟨M, m1, m2⟩ := contract hL.1
  have loops : ∀ S : Finset {g // g ∈ Γ}, ∃ P : List (List (Arrow grp A.Adj ⊕ H)), (∀ l ∈ P, IsCycle (src from') (tgt to') l) ∧
      (∀ g ∈ S, own grp k T L g ≤ visits (src from') P g) ∧ totalCost (price (stepCost k)) P = ∑ g ∈ S, own grp k T L g := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨[], by simp, by simp, by simp [totalCost]⟩
    | insert g S hg ih =>
      obtain ⟨P, h1, h2, h3⟩ := ih
      have o := Int.toNat_of_nonneg (own_nonneg hL g)
      have c : IsCycle (src from') (tgt to') ([Sum.inr (g : H)] : List (Arrow grp A.Adj ⊕ H)) := ⟨by simp, by simp, g, rfl, rfl⟩
      have ev : ∀ g' : H, visits (src from') (List.replicate (own grp k T L g).toNat [Sum.inr (g : H)] ++ P) g' =
          (own grp k T L g).toNat * (([Sum.inr (g : H)] : List (Arrow grp A.Adj ⊕ H)).map (src from')).count g' + visits (src from') P g' := fun g' => by
        simp [visits]
      refine ⟨List.replicate (own grp k T L g).toNat [Sum.inr (g : H)] ++ P, fun l hl => ?_, fun g' hg' => ?_, ?_⟩
      · rcases List.mem_append.1 hl with hl | hl
        · rw [List.eq_of_mem_replicate hl]; exact c
        · exact h1 l hl
      · rw [ev]; push_cast
        rcases Finset.mem_insert.1 hg' with rfl | hg'
        · have : (([Sum.inr (g' : H)] : List (Arrow grp A.Adj ⊕ H)).map (src from')).count (g' : H) = 1 := by simp [src]
          rw [this, o]; push_cast; linarith [Int.natCast_nonneg (visits (src from') P (g' : H))]
        · have := h2 g' hg'
          have k0 : (0 : ℤ) ≤ ((own grp k T L g).toNat : ℤ) * (((([Sum.inr (g : H)] : List (Arrow grp A.Adj ⊕ H)).map (src from')).count (g' : H) : ℕ) : ℤ) := by positivity
          linarith
      · rw [Finset.sum_insert hg, ← h3]
        unfold totalCost
        rw [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate]
        have : cost (price (stepCost k)) ([Sum.inr (g : H)] : List (Arrow grp A.Adj ⊕ H)) = 1 := by simp [cost, price]
        rw [this, nsmul_eq_mul, mul_one, o]
  obtain ⟨P, p1, p2, p3⟩ := loops Finset.univ
  let F : List (Contact A grp k Γ) → List (Arrow grp A.Adj ⊕ H) := fun l => l.map fun e => Sum.inl (rayOf e)
  have F1 : ∀ l ∈ M, IsCycle (src from') (tgt to') (F l) := fun l hl =>
    cycle_map (s' := src from') (t' := tgt to') (f := fun e => Sum.inl (rayOf e)) (ι := Subtype.val) (fun e => (rayOf_spec e).1.1) (fun e => (rayOf_spec e).2.1) Subtype.val_injective (m1 l hl)
  have F2 : ∀ g : {g // g ∈ Γ}, visits (src from') (M.map F) (g : H) = visits from' M g := fun g => by
    unfold visits
    rw [List.map_map]
    exact congrArg _ (List.map_congr_left fun l _ =>
      count_map_of (ι := Subtype.val) (s' := src (from' (grp := grp) (adj := A.Adj))) (f := fun e => Sum.inl (rayOf e)) (fun e => (rayOf_spec e).1.1) Subtype.val_injective l g)
  have F3 : totalCost (price (stepCost k)) (M.map F) = totalCost (stepCost Prod.snd) M := by
    unfold totalCost
    rw [List.map_map]
    refine congrArg _ (List.map_congr_left fun l _ => ?_)
    unfold cost
    change ((l.map fun e => Sum.inl (rayOf e)).map _).sum = _
    rw [List.map_map]
    exact congrArg _ (List.map_congr_left fun e _ => rayOf_cost e)
  have ap : ∀ g : H, visits (src from') (M.map F ++ P) g = visits (src from') (M.map F) g + visits (src from') P g := fun g => by simp [visits]
  refine ⟨M.map F ++ P, ⟨fun l hl => ?_, fun g => ?_⟩, ?_⟩
  · rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl; exact F1 l0 hl0
    · exact p1 l hl
  · by_cases hg : g ∈ Γ
    · have h1 := demand_le hL ⟨g, hg⟩
      have h2 := p2 ⟨g, hg⟩ (Finset.mem_univ _)
      have h3 := F2 ⟨g, hg⟩
      rw [visits_contract hL.1 m2] at h3
      rw [ap]
      have h3 : ((visits (src from') (M.map F) g : ℕ) : ℤ) = ∑ i, (leave L (⟨g, hg⟩, i) : ℤ) := by exact_mod_cast h3
      have : (demand grp k T g : ℤ) ≤ visits (src from') (M.map F) g + visits (src from') P g := by rw [h3]; exact h1.trans (by linarith)
      exact_mod_cast this
    · have : demand grp k T g = 0 := Finset.sum_eq_zero fun i _ => by rw [demand_outside hC.mem_base hg]; simp
      rw [this]; exact Nat.zero_le _
  · rw [budget hC hL.1 m2, ← p3, ← F3]
    unfold totalCost; rw [List.map_append, List.sum_append]

/-! ### Entries and exits of a cycle -/

section entries
variable {l : List (Contact A grp k Γ)}

theorem nodup_enter (h : IsCycle from' to' l) : (l.map to').Nodup := by
  obtain ⟨-, h2, u, h3⟩ := h; exact (closed_perm h3).nodup_iff.2 h2

theorem count_slot (r : Contact A grp k Γ → Slot Γ m) (h : (l.map fun e => (r e).1).Nodup) {e : Contact A grp k Γ} (he : e ∈ l) (i : ZMod m) :
    (l.map r).count ((r e).1, i) = if (r e).2 = i then 1 else 0 := by
  have only : ∀ e' ∈ l, (r e').1 = (r e).1 → e' = e := fun e' he' h' => List.inj_on_of_nodup_map h he' he h'
  split_ifs with c
  · have : ((r e).1, i) = r e := by rw [← c]
    rw [this]
    refine List.count_eq_one_of_mem ?_ (List.mem_map_of_mem he)
    have : (l.map fun e => (r e).1) = (l.map r).map Prod.fst := by rw [List.map_map]; rfl
    rw [this] at h; exact List.Nodup.of_map _ h
  · refine List.count_eq_zero.2 fun hm => ?_
    obtain ⟨e', he', q⟩ := List.mem_map.1 hm
    have := only e' he' (congrArg Prod.fst q :)
    subst this
    exact c (congrArg Prod.snd q)

theorem count_none (r : Contact A grp k Γ → Slot Γ m) {g : {g // g ∈ Γ}} (h : g ∉ l.map fun e => (r e).1) (i : ZMod m) :
    (l.map r).count (g, i) = 0 := by
  refine List.count_eq_zero.2 fun hm => h ?_
  obtain ⟨e', he', q⟩ := List.mem_map.1 hm
  exact List.mem_map.2 ⟨e', he', congrArg Prod.fst q⟩

end entries

/-- **The cycle in terms of its entries and exits.**  With the budget one and two moving groups: a simple cycle of contacts, total cost one, that visits every
moving group; if it arrives at the group `g` in slot `I` and leaves from slot `O`, then `w i - w (i+1) = [i = O] - [i + 1 = I]`. -/
theorem entries (hC : Clock A grp k T Γ φ) (h1 : (m : ℤ) * T.card = m + ∑ t ∈ T, (t.card : ℤ) + 1)
    (two : ∃ g g', g ≠ g' ∧ Moving grp k T g ∧ Moving grp k T g') :
    ∃ l : List (Arrow grp A.Adj), IsCycle from' to' l ∧ cost (stepCost k) l = 1 ∧ (∀ g, Moving grp k T g → g ∈ l.map from') ∧
      ∀ e ∈ l, ∀ e' ∈ l, to' e = from' e' → ∀ i, (wt grp k T (to' e) i : ℤ) - wt grp k T (to' e) (i + 1) =
        (if k e'.1.1 = i then 1 else 0) - if k e.1.2 = i + 1 then 1 else 0 := by
  obtain ⟨l, h2, h3, -, h4⟩ := one_cycle hC h1 two
  refine ⟨l.map rayOf, rayOf_cycle h2, ?_, fun g hg => ?_, fun e he e' he' q i => ?_⟩
  · rw [← h3]; unfold cost; rw [List.map_map]; exact congrArg _ (List.map_congr_left fun e _ => rayOf_cost e)
  · have gΓ : g ∈ Γ := by
      by_contra c
      obtain ⟨i, j, n⟩ := hg
      exact n (by rw [demand_outside hC.mem_base c, demand_outside hC.mem_base c])
    have : (⟨g, gΓ⟩ : {g // g ∈ Γ}) ∈ l.map from' := by
      by_contra c
      have c' : (⟨g, gΓ⟩ : {g // g ∈ Γ}) ∉ l.map to' := by
        obtain ⟨-, -, u, hw⟩ := h2; rwa [(closed_perm hw).mem_iff]
      have e : ∀ i, wt grp k T g (i + 1) = wt grp k T g i := fun i => by
        have := h4 ⟨g, gΓ⟩ i
        rw [count_none (fun e : Contact A grp k Γ => e.1.1) c, count_none (fun e : Contact A grp k Γ => e.1.2) c'] at this
        simp only [Nat.cast_zero, sub_zero] at this
        omega
      exact (moving_iff g).1 hg (Finset.sum_eq_zero fun i _ => by rw [e i, Nat.sub_self])
    obtain ⟨e, he, q⟩ := List.mem_map.1 this
    refine List.mem_map.2 ⟨rayOf e, List.mem_map_of_mem he, ?_⟩
    exact (rayOf_spec e).1.1.trans (congrArg Subtype.val q)
  · obtain ⟨e, h0, rfl⟩ := List.mem_map.1 he
    obtain ⟨e', h0', rfl⟩ := List.mem_map.1 he'
    obtain ⟨-, r1, r2⟩ := rayOf_spec e
    obtain ⟨⟨r3, r4⟩, -⟩ := rayOf_spec e'
    have g1 : to' (rayOf e) = (e.1.2.1 : H) := r1
    have g2 : from' (rayOf e') = (e'.1.1.1 : H) := r3
    rw [g1, g2] at q
    have q : e.1.2.1 = e'.1.1.1 := Subtype.ext q
    have := h4 e.1.2.1 i
    rw [count_slot (fun e : Contact A grp k Γ => e.1.2) (nodup_enter h2) h0 (i + 1)] at this
    rw [q, count_slot (fun e : Contact A grp k Γ => e.1.1) h2.2.1 h0' i] at this
    rw [g1, q, r2, r4, this]
    push_cast; rfl

end WindingNumber
