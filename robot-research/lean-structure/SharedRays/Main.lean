import SharedRays.Statement

/-! # A bound on the shared rays (math-model 096c) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SevenApart
open Classical

namespace SharedRays

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {S : Finset V}

theorem mem_missed {t : Finset V} : t ∈ missed F S ↔ t ∈ F ∧ ∀ a ∈ t, a ∉ S := by simp [missed]

theorem base_orth {t : Finset V} (ht : IsBase x t) {a b : V} (ha : a ∈ t) (hb : b ∈ t) (n : a ≠ b) : ⟪x a, x b⟫_ℝ = 0 :=
  (ht.isClique ha hb n).2

/-- A selection has at most one ray in a base. -/
theorem Sel.one (hS : Sel x S) {t : Finset V} (ht : IsBase x t) {a b : V} (ha : a ∈ S) (hb : b ∈ S) (at' : a ∈ t) (bt : b ∈ t) : a = b := by
  by_contra n
  exact hS a ha b hb n (base_orth ht at' bt n)

/-- **The count**: the lists hit by the members of `S` are disjoint, so `Σ r(s)` and the missed bases add up to `T`. -/
theorem count (hF : ∀ t ∈ F, IsBase x t) (hS : Sel x S) : ∑ s ∈ S, mult F s + (missed F S).card = F.card := by
  have h1 : ∑ s ∈ S, mult F s = (F.filter fun t => ¬∀ a ∈ t, a ∉ S).card := by
    unfold mult
    rw [← Finset.card_biUnion]
    · congr 1
      ext t
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨s, hs, ht, st⟩; exact ⟨ht, fun h => h s st hs⟩
      · rintro ⟨ht, h⟩; push Not at h; obtain ⟨s, st, hs⟩ := h; exact ⟨s, hs, ht, st⟩
    · intro a ha b hb n
      rw [Function.onFun, Finset.disjoint_left]
      intro t h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact n (hS.one (hF t h1.1) ha hb h1.2 h2.2)
  rw [h1, missed, add_comm]
  exact Finset.card_filter_add_card_filter_not _

/-- Adding an available ray. -/
theorem Sel.insert (hS : Sel x S) {v : V} (hv : Available x S v) : Sel x (insert v S) := by
  intro a ha b hb n
  rw [Finset.mem_coe, Finset.mem_insert] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact absurd rfl n
  · exact hv b hb
  · rw [real_inner_comm]; exact hv a ha
  · exact hS a ha b hb n

/-- In an uncolourable system every selection misses a base. -/
theorem System.miss (h : System x F) (hS : Sel x S) : (missed F S).Nonempty := by
  obtain ⟨t, ht, h1⟩ := h.uncol (S : Set V) hS
  exact ⟨t, mem_missed.2 ⟨ht, h1⟩⟩

/-- An axis of a missed base that is not available has a blocker in `S`; different axes have different blockers. -/
theorem blockers_differ (hx : IsRays x) {t : Finset V} (ht : IsBase x t) (hm : ∀ a ∈ t, a ∉ S) {a b s s' : V} (ha : a ∈ t) (hb : b ∈ t) (n : a ≠ b)
    (hs : s ∈ S) (h1 : ⟪x a, x s⟫_ℝ = 0) (h2 : ⟪x b, x s'⟫_ℝ = 0) : s ≠ s' := by
  rintro rfl
  exact n (separate hx ht (fun h => hm s h hs) ha hb (by rw [real_inner_comm]; exact h1) (by rw [real_inner_comm]; exact h2))

/-- At most two choices can be extended by an axis of any missed base. -/
theorem exists_available (hx : IsRays x) {t : Finset V} (ht : IsBase x t) (hm : ∀ a ∈ t, a ∉ S) (h2 : S.card ≤ 2) : ∃ v ∈ t, Available x S v := by
  by_contra hc
  have key : ∀ v ∈ t, ∃ s, s ∈ S ∧ ⟪x v, x s⟫_ℝ = 0 := by
    intro v hv
    by_contra h'
    push Not at h'
    exact hc ⟨v, hv, h'⟩
  haveI : Nonempty V := by
    obtain ⟨v, -⟩ := Finset.card_pos.1 (by rw [ht.card_eq]; norm_num : 0 < t.card); exact ⟨v⟩
  choose! f hf using key
  have := Finset.card_le_card_of_injOn f (fun v hv => (hf v hv).1) (by
    intro a ha b hb e
    by_contra n
    exact blockers_differ hx ht hm ha hb n (hf a ha).1 (hf a ha).2 (hf b hb).2 e)
  rw [ht.card_eq] at this
  omega

/-- Adding an available axis of a missed base: one ray more and fewer missed bases. -/
theorem missed_insert {t : Finset V} (ht : t ∈ missed F S) {v : V} (hv : v ∈ t) :
    (insert v S).card = S.card + 1 ∧ (missed F (insert v S)).card < (missed F S).card := by
  have h := mem_missed.1 ht
  refine ⟨Finset.card_insert_of_notMem (h.2 v hv), Finset.card_lt_card ?_⟩
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨t, ht, fun h' => (mem_missed.1 h').2 v hv (by simp)⟩
  · intro u hu
    have := mem_missed.1 hu
    exact mem_missed.2 ⟨this.1, fun a ha h' => this.2 a ha (by simp [h'])⟩

/-- **The size of a selection and the number of bases that it misses add up to at least seven.** -/
theorem seven (h5 : FiveMissTwo) (h4 : FourMissThree) (h3 : ThreeMissFour) (h : System x F) (hS : Sel x S) :
    7 ≤ S.card + (missed F S).card := by
  have big : ∀ S : Finset V, Sel x S → 3 ≤ S.card → 7 ≤ S.card + (missed F S).card := by
    intro S hS hc
    have h1 := Finset.card_pos.2 (h.miss hS)
    rcases (by omega : S.card = 3 ∨ S.card = 4 ∨ S.card = 5 ∨ 6 ≤ S.card) with e | e | e | e
    · have := h3 V x F h S hS e; omega
    · have := h4 V x F h S hS e; omega
    · have := h5 V x F h S hS e; omega
    · omega
  have up : ∀ k (S : Finset V), Sel x S → S.card + k = 3 → 7 ≤ S.card + (missed F S).card := by
    intro k
    induction k with
    | zero => exact fun S hS e => big S hS (by omega)
    | succ k ih =>
      intro S hS e
      obtain ⟨t, ht⟩ := h.miss hS
      have ht' := mem_missed.1 ht
      obtain ⟨v, hv, av⟩ := exists_available h.rays (h.base t ht'.1) ht'.2 (by omega)
      obtain ⟨e1, e2⟩ := missed_insert ht hv
      have := ih _ (hS.insert av) (by omega)
      omega
  rcases Nat.lt_or_ge S.card 3 with hc | hc
  · exact up (3 - S.card) S hS (by omega)
  · exact big S hS hc

/-- The weight `Σ (r - 1)` of a selection of used rays, its size and the missed bases. -/
theorem weight_eq (hF : ∀ t ∈ F, IsBase x t) (hS : Sel x S) (used : ∀ s ∈ S, 1 ≤ mult F s) :
    ∑ s ∈ S, (mult F s - 1) + (S.card + (missed F S).card) = F.card := by
  rw [← count hF hS, ← add_assoc]
  congr 1
  rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s hs => Nat.sub_add_cancel (used s hs)

/-- **Theorem (1) of 096c**: in an uncolourable system of `T` bases every selection has `Σ (r - 1) ≤ T - 7`
(a ray in no base or one base counts 0). -/
theorem shared_bound (h5 : FiveMissTwo) (h4 : FourMissThree) (h3 : ThreeMissFour) (h : System x F) (hS : Sel x S) :
    ∑ s ∈ S, (mult F s - 1) + 7 ≤ F.card := by
  have hR : Sel x (S.filter fun s => 1 ≤ mult F s) := fun a ha b hb => hS a (Finset.mem_of_mem_filter a ha) b (Finset.mem_of_mem_filter b hb)
  have h1 := weight_eq h.base hR fun s hs => (Finset.mem_filter.1 hs).2
  have h2 := seven h5 h4 h3 h hR
  have h3 : ∑ s ∈ S.filter (fun s => 1 ≤ mult F s), (mult F s - 1) = ∑ s ∈ S, (mult F s - 1) := by
    apply Finset.sum_filter_of_ne
    intro s _ h'; omega
  omega

/-- The rays in the listed bases. -/
noncomputable def rays (F : Finset (Finset V)) : Finset V := F.biUnion id

theorem mem_rays {v : V} : v ∈ rays F ↔ 1 ≤ mult F v := by
  simp only [rays, mult, Finset.mem_biUnion, id, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
  exact ⟨fun ⟨t, h⟩ => ⟨t, Finset.mem_filter.2 h⟩, fun ⟨t, h⟩ => ⟨t, Finset.mem_filter.1 h⟩⟩

/-- The total weight is `3T - N`. -/
theorem total (hF : ∀ t ∈ F, IsBase x t) : ∑ v ∈ rays F, (mult F v - 1) + (rays F).card = 3 * F.card := by
  rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun v hv => Nat.sub_add_cancel (mem_rays.1 hv)]
  unfold mult
  have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := rays F) (t := F) fun v t => v ∈ t
  refine this.trans ?_
  rw [Finset.sum_congr rfl (g := fun _ => 3), Finset.sum_const, smul_eq_mul, mul_comm]
  intro t ht
  rw [← (hF t ht).card_eq]
  congr 1
  ext v
  simp only [Finset.bipartiteBelow, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_biUnion.2 ⟨t, ht, h⟩, h⟩⟩

/-- **The form with vertex covers**: if `C` contains an end of every right angle between rays in at least two
bases, its weight is at least `2T + 7 - N`, where `N` counts the rays in the bases. -/
theorem cover_bound (h5 : FiveMissTwo) (h4 : FourMissThree) (h3 : ThreeMissFour) (h : System x F) {C : Finset V}
    (hC : ∀ a b, 2 ≤ mult F a → 2 ≤ mult F b → a ≠ b → ⟪x a, x b⟫_ℝ = 0 → a ∈ C ∨ b ∈ C) :
    2 * F.card + 7 ≤ ∑ v ∈ C, (mult F v - 1) + (rays F).card := by
  have hS : Sel x ((rays F).filter fun v => 2 ≤ mult F v ∧ v ∉ C) := by
    intro a ha b hb n e
    have ha := (Finset.mem_filter.1 ha).2
    have hb := (Finset.mem_filter.1 hb).2
    rcases hC a b ha.1 hb.1 n e with h' | h'
    exacts [ha.2 h', hb.2 h']
  have h1 := shared_bound h5 h4 h3 h hS
  have h2 := total h.base
  have h6 : ∑ v ∈ rays F, (mult F v - 1) ≤ ∑ v ∈ (rays F).filter (fun v => 2 ≤ mult F v ∧ v ∉ C), (mult F v - 1) + ∑ v ∈ C, (mult F v - 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not (rays F) fun v => 2 ≤ mult F v ∧ v ∉ C]
    gcongr 1
    rw [← Finset.sum_filter_of_ne (p := fun v => v ∈ C)]
    · exact Finset.sum_le_sum_of_subset fun v hv => (Finset.mem_filter.1 hv).2
    · intro v hv h'
      have := (Finset.mem_filter.1 hv).2
      by_contra hn
      exact this ⟨by omega, hn⟩
  omega

/-- **Stars and separate bases**: bases through the members of a selection `S`, together with the bases of a list
`G`, are all the bases: then `|S| + |G| ≥ 7`. -/
theorem stars_and_bases (h5 : FiveMissTwo) (h4 : FourMissThree) (h3 : ThreeMissFour) (h : System x F) (hS : Sel x S)
    {G : Finset (Finset V)} (hG : ∀ t ∈ F, (∃ s ∈ S, s ∈ t) ∨ t ∈ G) : 7 ≤ S.card + G.card := by
  refine (seven h5 h4 h3 h hS).trans (Nat.add_le_add_left (Finset.card_le_card fun t ht => ?_) _)
  obtain ⟨h1, h2⟩ := mem_missed.1 ht
  rcases hG t h1 with ⟨s, hs, st⟩ | h'
  · exact absurd hs (h2 s st)
  · exact h'

/-- **How a violation looks** (any list of bases, colourable or not).  A selection of shared rays with
`Σ (r - 1) > T - 7` has at most five rays, **or** it has six and hits every base.  (The text omits the second case.) -/
theorem witness (hF : ∀ t ∈ F, IsBase x t) (hS : Sel x S) (sh : ∀ s ∈ S, 2 ≤ mult F s) (viol : F.card < ∑ s ∈ S, (mult F s - 1) + 7) :
    S.card ≤ 5 ∨ S.card = 6 ∧ missed F S = ∅ := by
  have := weight_eq hF hS fun s hs => (by have := sh s hs; omega)
  rcases Nat.lt_or_ge 5 S.card with h | h
  · exact Or.inr ⟨by omega, Finset.card_eq_zero.1 (by omega)⟩
  · exact Or.inl h

/-! ### Equality (par. 2) -/

/-- Equality in the bound, for a selection of used rays. -/
structure Tight (x : V → E) (F : Finset (Finset V)) (S : Finset V) : Prop where
  sel : Sel x S
  eq : S.card + (missed F S).card = 7

theorem tight_iff (hF : ∀ t ∈ F, IsBase x t) (hS : Sel x S) (used : ∀ s ∈ S, 1 ≤ mult F s) :
    Tight x F S ↔ ∑ s ∈ S, (mult F s - 1) + 7 = F.card := by
  have := weight_eq hF hS used
  exact ⟨fun h => by have := h.eq; omega, fun h => ⟨hS, by omega⟩⟩

/-- Adding a ray of a missed base to a selection with equality: again equality, and the ray is in one base only. -/
theorem Tight.insert (h5 : FiveMissTwo) (h4 : FourMissThree) (h3 : ThreeMissFour) (h : System x F) (T : Tight x F S)
    {t : Finset V} (ht : t ∈ missed F S) {v : V} (hv : v ∈ t) (av : Available x S v) : Tight x F (insert v S) ∧ mult F v = 1 := by
  obtain ⟨e1, e2⟩ := missed_insert ht hv
  have h1 := seven h5 h4 h3 h (T.sel.insert av)
  have h2 := T.eq
  have h3 := count h.base T.sel
  have h4 := count h.base (T.sel.insert av)
  rw [Finset.sum_insert ((mem_missed.1 ht).2 v hv)] at h4
  exact ⟨⟨T.sel.insert av, by omega⟩, by omega⟩

/-- **Every shared ray outside `S` is at a right angle to a member of `S`.** -/
theorem Tight.dominates (h5 : FiveMissTwo) (h4 : FourMissThree) (h3 : ThreeMissFour) (h : System x F) (T : Tight x F S)
    {v : V} (hv : v ∉ S) (sh : 2 ≤ mult F v) : ∃ s ∈ S, ⟪x v, x s⟫_ℝ = 0 := by
  by_contra hc
  push Not at hc
  have h1 := seven h5 h4 h3 h (T.sel.insert hc)
  have h2 := T.eq
  have h3 := count h.base T.sel
  have h4 := count h.base (T.sel.insert hc)
  rw [Finset.sum_insert hv] at h4
  rw [Finset.card_insert_of_notMem hv] at h1
  omega

/-- A shared ray all of whose bases are missed has an **extra** right angle with `S`: one in no listed base. -/
theorem Tight.extra (h5 : FiveMissTwo) (h4 : FourMissThree) (h3 : ThreeMissFour) (h : System x F) (T : Tight x F S)
    {v : V} (sh : 2 ≤ mult F v) (ms : ∀ t ∈ F, v ∈ t → t ∈ missed F S) :
    ∃ s ∈ S, ⟪x v, x s⟫_ℝ = 0 ∧ ∀ t ∈ F, ¬(v ∈ t ∧ s ∈ t) := by
  have hv : v ∉ S := by
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (show 0 < (F.filter fun t => v ∈ t).card by unfold mult at sh; omega)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    exact (mem_missed.1 (ms t h1 h2)).2 v h2
  obtain ⟨s, hs, e⟩ := T.dominates h5 h4 h3 h hv sh
  exact ⟨s, hs, e, fun t ht h' => (mem_missed.1 (ms t ht h'.1)).2 s h'.2 hs⟩

/-- **Exchange**: a selection `R` of rays outside `S`, at no right angle to the members of `S` outside `A`, has at
most the weight of `A ⊆ S`. -/
theorem Tight.exchange (h5 : FiveMissTwo) (h4 : FourMissThree) (h3 : ThreeMissFour) (h : System x F) (T : Tight x F S)
    (used : ∀ s ∈ S, 1 ≤ mult F s) {A R : Finset V} (hA : A ⊆ S) (hR : Sel x R) (out : Disjoint R S)
    (free : ∀ r ∈ R, ∀ s ∈ S, s ∉ A → ⟪x r, x s⟫_ℝ ≠ 0) : ∑ r ∈ R, (mult F r - 1) ≤ ∑ a ∈ A, (mult F a - 1) := by
  have hS : Sel x (R ∪ S \ A) := by
    intro a ha b hb n
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_sdiff] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hR a ha b hb n
    · exact free a ha b hb.1 hb.2
    · rw [real_inner_comm]; exact free b hb a ha.1 ha.2
    · exact T.sel a ha.1 b hb.1 n
  have h1 := shared_bound h5 h4 h3 h hS
  have h2 := (tight_iff h.base T.sel used).1 T
  rw [Finset.sum_union (out.mono_right Finset.sdiff_subset)] at h1
  have := Finset.sum_sdiff (f := fun s => mult F s - 1) hA
  omega

/-- The example of the text: the shared rays that only the twice used ray `a ∈ S` blocks are in two bases each and
mutually at right angles. -/
theorem Tight.exchange_one (h5 : FiveMissTwo) (h4 : FourMissThree) (h3 : ThreeMissFour) (h : System x F) (T : Tight x F S)
    (used : ∀ s ∈ S, 1 ≤ mult F s) {a b c : V} (ha : a ∈ S) (a2 : mult F a = 2) (hb : b ∉ S) (hc : c ∉ S)
    (sb : 2 ≤ mult F b) (sc : 2 ≤ mult F c) (fb : ∀ s ∈ S, s ≠ a → ⟪x b, x s⟫_ℝ ≠ 0) (fc : ∀ s ∈ S, s ≠ a → ⟪x c, x s⟫_ℝ ≠ 0) :
    mult F b = 2 ∧ (b ≠ c → ⟪x b, x c⟫_ℝ = 0) := by
  have hA : ({a} : Finset V) ⊆ S := by simpa using ha
  constructor
  · have := T.exchange h5 h4 h3 h used (A := {a}) (R := {b}) hA (by intro p hp q hq n; simp at hp hq; exact absurd (hp.trans hq.symm) n)
      (by simpa using hb) (by intro r hr s hs n; simp at hr n; exact hr ▸ fb s hs n)
    simp only [Finset.sum_singleton] at this
    omega
  · intro n
    by_contra e
    have := T.exchange h5 h4 h3 h used (A := {a}) (R := {b, c}) hA (by
        intro p hp q hq n'
        simp at hp hq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact absurd rfl n'
        · exact e
        · rw [real_inner_comm]; exact e
        · exact absurd rfl n')
      (by rw [Finset.disjoint_left]; intro r hr; simp at hr; rcases hr with rfl | rfl <;> assumption)
      (by intro r hr s hs n'; simp at hr n'; rcases hr with rfl | rfl; exacts [fb s hs n', fc s hs n'])
    rw [Finset.sum_pair n, Finset.sum_singleton] at this
    omega

/-- **The deterministic test.**  Start from equality with at least three rays and keep adding the axis of a missed base
with exactly one available axis, in any order.  Equality persists, so there are never more than six rays, each added ray
is in one base only, and as long as no missed base has all axes blocked there is a next step. -/
theorem forced_steps (h5 : FiveMissTwo) (h4 : FourMissThree) (h3 : ThreeMissFour) (h : System x F) (T : Tight x F S) (c3 : 3 ≤ S.card)
    {S' : Finset V} (r : Relation.ReflTransGen (Step x F) S S') :
    Tight x F S' ∧ S ⊆ S' ∧ S'.card ≤ 6 ∧ (∀ v ∈ S', v ∉ S → mult F v = 1) ∧
      ((∃ t ∈ missed F S', ∀ v ∈ t, ¬Available x S' v) ∨ ∃ S'', Step x F S' S'') := by
  have h1 : Tight x F S' ∧ S ⊆ S' ∧ ∀ v ∈ S', v ∉ S → mult F v = 1 := by
    induction r with
    | refl => exact ⟨T, subset_rfl, fun v hv h' => absurd hv h'⟩
    | tail _ st ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      obtain ⟨t, ht, v, hv, av, -, rfl⟩ := st
      obtain ⟨j1, j2⟩ := i1.insert h5 h4 h3 h ht hv av
      refine ⟨j1, i2.trans (Finset.subset_insert _ _), fun w hw hn => ?_⟩
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact j2
      · exact i3 w hw hn
  obtain ⟨T', sub, priv⟩ := h1
  have hm := Finset.card_pos.2 (h.miss T'.sel)
  have he := T'.eq
  have hc := Finset.card_le_card sub
  refine ⟨T', sub, by omega, priv, ?_⟩
  by_contra hn
  push Not at hn
  obtain ⟨n1, n2⟩ := hn
  obtain ⟨c, c1, c2, c3⟩ := four_triples (noSquare h.rays) (missed F S') (fun t ht => h.base t (mem_missed.1 ht).1) (by omega)
    {v | Available x S' v} (by
      intro t ht
      obtain ⟨a, ha, av⟩ := n1 t ht
      by_contra hno
      push Not at hno
      exact n2 (insert a S') ⟨t, ht, a, ha, av, fun w hw aw => by
        by_contra hne
        exact hno a ha w hw (Ne.symm hne) av aw, rfl⟩)
  obtain ⟨t, ht, hmiss⟩ := h.uncol ((S' : Set V) ∪ c) (by
    rintro a (ha | ha) b (hb | hb) n
    · exact T'.sel a ha b hb n
    · rw [real_inner_comm]; exact c1 hb a ha
    · exact c1 ha b hb
    · exact fun e => c2 a ha b hb ⟨n, e⟩)
  obtain ⟨a, ha, hac⟩ := c3 t (mem_missed.2 ⟨ht, fun a ha h' => hmiss a ha (Or.inl h')⟩)
  exact hmiss a ha (Or.inr hac)

/-- So a fully blocked base is reached, with at most `6 - |S|` added rays. -/
theorem reaches_blocked (h5 : FiveMissTwo) (h4 : FourMissThree) (h3 : ThreeMissFour) (h : System x F) (T : Tight x F S) (c3 : 3 ≤ S.card) :
    ∃ S', Relation.ReflTransGen (Step x F) S S' ∧ S'.card ≤ 6 ∧ ∃ t ∈ missed F S', ∀ v ∈ t, ¬Available x S' v := by
  have key : ∀ k (S' : Finset V), Relation.ReflTransGen (Step x F) S S' → S'.card + k = 6 →
      ∃ S', Relation.ReflTransGen (Step x F) S S' ∧ S'.card ≤ 6 ∧ ∃ t ∈ missed F S', ∀ v ∈ t, ¬Available x S' v := by
    intro k
    induction k with
    | zero =>
      intro S' r e
      obtain ⟨-, -, h1, -, h2 | ⟨S'', st⟩⟩ := forced_steps h5 h4 h3 h T c3 r
      · exact ⟨S', r, h1, h2⟩
      · have h3 := (forced_steps h5 h4 h3 h T c3 (r.tail st)).2.2.1
        obtain ⟨t, ht, v, hv, -, -, rfl⟩ := st
        have := (missed_insert ht hv).1; omega
    | succ k ih =>
      intro S' r e
      obtain ⟨-, -, h1, -, h2 | ⟨S'', st⟩⟩ := forced_steps h5 h4 h3 h T c3 r
      · exact ⟨S', r, h1, h2⟩
      · refine ih S'' (r.tail st) ?_
        obtain ⟨t, ht, v, hv, -, -, rfl⟩ := st
        have := (missed_insert ht hv).1; omega
  have := (forced_steps h5 h4 h3 h T c3 Relation.ReflTransGen.refl).2.2.1
  exact key (6 - S.card) S Relation.ReflTransGen.refl (by omega)

/-! ### Thirteen, fourteen and fifteen bases (par. 3)

That the rays in question can be selected together comes from 092 and 092b in the text (for at most 30 rays); here it is
the hypothesis `Sel`. -/

/-- Thirteen bases, three rays in three bases each that can be selected together: every other shared ray is at a right
angle to one of them; and if all its bases avoid the three, it has such a right angle in no listed base. -/
theorem thirteen_three (h5 : FiveMissTwo) (h4 : FourMissThree) (h3 : ThreeMissFour) (h : System x F) (hT : F.card = 13) (hS : Sel x S)
    (c3 : S.card = 3) (m3 : ∀ s ∈ S, mult F s = 3) :
    Tight x F S ∧ (missed F S).card = 4 ∧ (∀ v ∉ S, 2 ≤ mult F v → ∃ s ∈ S, ⟪x v, x s⟫_ℝ = 0) ∧
      ∀ v, 2 ≤ mult F v → (∀ t ∈ F, v ∈ t → t ∈ missed F S) → ∃ s ∈ S, ⟪x v, x s⟫_ℝ = 0 ∧ ∀ t ∈ F, ¬(v ∈ t ∧ s ∈ t) := by
  have h1 := count h.base hS
  rw [Finset.sum_congr rfl m3, Finset.sum_const, c3, hT, smul_eq_mul] at h1
  have T : Tight x F S := ⟨hS, by omega⟩
  exact ⟨T, by omega, fun v hv sh => T.dominates h5 h4 h3 h hv sh, fun v sh ms => T.extra h5 h4 h3 h sh ms⟩

/-- Thirteen bases, two compatible rays in three bases each: at most two further shared rays can be selected with them. -/
theorem thirteen_two (h5 : FiveMissTwo) (h4 : FourMissThree) (h3 : ThreeMissFour) (h : System x F) (hT : F.card = 13) {a b : V} (n : a ≠ b)
    (ha : mult F a = 3) (hb : mult F b = 3) {R : Finset V} (aR : a ∉ R) (bR : b ∉ R) (hS : Sel x (insert a (insert b R)))
    (sh : ∀ r ∈ R, 2 ≤ mult F r) : R.card ≤ 2 := by
  have h1 := shared_bound h5 h4 h3 h hS
  rw [Finset.sum_insert (by simp [n, aR]), Finset.sum_insert bR, ha, hb, hT] at h1
  have h2 : R.card ≤ ∑ r ∈ R, (mult F r - 1) := by
    rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun r hr => by have := sh r hr; omega
  omega

/-- Fourteen bases, a ray in four of them and a selection of rays in three, all compatible: at most two of the latter,
and with two there is equality (so they dominate the other shared rays). -/
theorem fourteen (h5 : FiveMissTwo) (h4 : FourMissThree) (h3 : ThreeMissFour) (h : System x F) (hT : F.card = 14) {a : V} (ha : mult F a = 4)
    {R : Finset V} (aR : a ∉ R) (hS : Sel x (insert a R)) (m3 : ∀ r ∈ R, mult F r = 3) :
    R.card ≤ 2 ∧ (R.card = 2 → Tight x F (insert a R) ∧ ∀ v ∉ insert a R, 2 ≤ mult F v → ∃ s ∈ insert a R, ⟪x v, x s⟫_ℝ = 0) := by
  have h1 := shared_bound h5 h4 h3 h hS
  have h2 := count h.base hS
  rw [Finset.sum_insert aR, ha, Finset.sum_congr rfl fun r hr => by rw [m3 r hr], Finset.sum_const, hT, smul_eq_mul] at h1
  rw [Finset.sum_insert aR, ha, Finset.sum_congr rfl m3, Finset.sum_const, hT, smul_eq_mul] at h2
  refine ⟨by omega, fun e => ?_⟩
  have T : Tight x F (insert a R) := ⟨hS, by rw [Finset.card_insert_of_notMem aR]; omega⟩
  exact ⟨T, fun v hv sh => T.dominates h5 h4 h3 h hv sh⟩

/-- Fifteen bases: of the rays in four bases at most two can be selected together; and two of them with a compatible
ray in three bases have equality. -/
theorem fifteen (h5 : FiveMissTwo) (h4 : FourMissThree) (h3 : ThreeMissFour) (h : System x F) (hT : F.card = 15) {R : Finset V} (hS : Sel x R)
    (m4 : ∀ r ∈ R, mult F r = 4) : R.card ≤ 2 ∧ (R.card = 2 → ∀ b ∉ R, mult F b = 3 → Available x R b → Tight x F (insert b R)) := by
  have h1 := shared_bound h5 h4 h3 h hS
  rw [Finset.sum_congr rfl fun r hr => by rw [m4 r hr], Finset.sum_const, hT, smul_eq_mul] at h1
  refine ⟨by omega, fun e b hb b3 av => ⟨hS.insert av, ?_⟩⟩
  have h2 := count h.base (hS.insert av)
  rw [Finset.sum_insert hb, b3, Finset.sum_congr rfl m4, Finset.sum_const, hT, smul_eq_mul] at h2
  rw [Finset.card_insert_of_notMem hb]; omega

end SharedRays
