import ExceptionalTurn.Contacts
import TwoAverages.Count

/-!
# Section 4 of 057v, by counting: (6) `2 R ≤ D`, and `b ≤ 4`

(6) is proved for any set of discarded occurrences, each with a kept one with the same ray and the same marks; neither
`m = 2` nor `r = 2` is needed.
-/

open scoped InnerProductSpace
open TriangleRules Classical

namespace ExceptionalTurn

open TwoAverages (partners marks numContacts repeats unique_angle separate_of_rays marks_le_partners)

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

theorem mem_marks {A : Finset V} {v y : V} : y ∈ marks x T A v ↔ (orthGraph x).Adj v y ∧ ∃ B ∈ T, Disjoint A B ∧ y ∈ B := by
  unfold marks
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨-, B, h1, -, h2⟩ := h; exact Finset.mem_biUnion.2 ⟨B, h1, h2⟩, h⟩⟩

theorem mem_partners {A B : Finset V} {v : V} : B ∈ partners x T A v ↔ B ∈ T ∧ Disjoint A B ∧ ∃ y ∈ B, (orthGraph x).Adj v y :=
  Finset.mem_filter

/-- Two bases with a right angle between rays outside the other base are disjoint. -/
theorem disj_of (hx : BowTies.IsRays x) (hT : Turns.Bases x T) {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) {a b : V}
    (ha : a ∈ A) (hb : b ∈ B) (hab : (orthGraph x).Adj a b) (h1 : a ∉ B) (h2 : b ∉ A) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro z zA zB
  have hbz : b ≠ z := fun h => h2 (h ▸ zA)
  exact h1 (separate_of_rays hx hT A hA b h2 a ha z zA hab.symm ((hT B hB).isClique hb zB hbz) ▸ zB)

/-- One occurrence `(B, y)`: a set of superfluous partners has at most `m - r` elements. -/
theorem local_dup {α β : Type} (P X : Finset α) (M : Finset β) (f : α → β) (hX : X ⊆ P)
    (h : ∀ v ∈ M, ∃ A ∈ P, A ∉ X ∧ f A = v) : X.card ≤ P.card - M.card := by
  have h1 : M ⊆ (P \ X).image f := by
    intro v hv
    obtain ⟨A, hA, hn, e⟩ := h v hv
    exact Finset.mem_image.2 ⟨A, Finset.mem_sdiff.2 ⟨hA, hn⟩, e⟩
  have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
  have h3 := Finset.card_sdiff_add_card_eq_card hX
  omega

/-- **(6), general form.**  `X` a set of occurrences; every `(A, v)` in it has a partner occurrence `(A', v)` outside `X` with
the same marks.  Then the numbers of marks, summed over `X`, are at most `D`. -/
theorem dup_general (hx : BowTies.IsRays x) (hT : Turns.Bases x T) (X : Finset ((_ : Finset V) × V))
    (hX : X ⊆ T.sigma fun A => A)
    (h : ∀ o ∈ X, ∃ A', (⟨A', o.2⟩ : (_ : Finset V) × V) ∉ X ∧ A' ∈ T ∧ o.2 ∈ A' ∧ marks x T A' o.2 = marks x T o.1 o.2) :
    ∑ o ∈ X, (marks x T o.1 o.2).card ≤ repeats x T := by
  -- the superfluous partners of `(B, y)`
  let S : Finset V → V → Finset (Finset V) := fun B y => (partners x T B y).filter fun A =>
    ∃ v ∈ A, (orthGraph x).Adj y v ∧ (⟨A, v⟩ : (_ : Finset V) × V) ∈ X
  have le : ∀ B ∈ T, ∀ y ∈ B, (S B y).card ≤ (partners x T B y).card - (marks x T B y).card := by
    intro B hB y hy
    -- the mark in a partner
    have ex : ∀ A, ∃ v, A ∈ partners x T B y → v ∈ A ∧ (orthGraph x).Adj y v := by
      intro A
      by_cases hA : A ∈ partners x T B y
      · obtain ⟨-, -, v, h1, h2⟩ := mem_partners.1 hA; exact ⟨v, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨y, fun h => absurd h hA⟩
    choose f hf using ex
    refine local_dup _ _ _ f (Finset.filter_subset _ _) fun v hv => ?_
    obtain ⟨e, A, hA, d, hvA⟩ := mem_marks.1 hv
    have uni : ∀ A' ∈ partners x T B y, v ∈ A' → f A' = v := fun A' h' hv' =>
      (unique_angle hx hT hB (mem_partners.1 h').1 (mem_partners.1 h').2.1 hy hy (hf A' h').1 hv' (hf A' h').2 e).2
    have hAP : A ∈ partners x T B y := mem_partners.2 ⟨hA, d, v, hvA, e⟩
    by_cases hd : A ∈ S B y
    · obtain ⟨-, v', hv', e', hXm⟩ := Finset.mem_filter.1 hd
      have : v' = v := (unique_angle hx hT hB hA d hy hy hv' hvA e' e).2
      subst this
      obtain ⟨A', h1, h2, h3, h4⟩ := h _ hXm
      dsimp only at h1 h2 h3 h4
      have ym : y ∈ marks x T A' v' := by rw [h4]; exact mem_marks.2 ⟨e.symm, B, hB, d.symm, hy⟩
      have yA' : y ∉ A' := by
        obtain ⟨-, C, -, d', hyC⟩ := mem_marks.1 ym
        exact fun h => Finset.disjoint_left.1 d' h hyC
      have vB : v' ∉ B := fun h => Finset.disjoint_left.1 d h hvA
      have hP' : A' ∈ partners x T B y := mem_partners.2 ⟨h2, disj_of hx hT hB h2 hy h3 e yA' vB, v', h3, e⟩
      refine ⟨A', hP', fun hd' => ?_, uni A' hP' h3⟩
      obtain ⟨-, w, hw, e'', hw'⟩ := Finset.mem_filter.1 hd'
      have : w = v' := (unique_angle hx hT hB h2 (mem_partners.1 hP').2.1 hy hy hw h3 e'' e).2
      subst this; exact h1 hw'
    · exact ⟨A, hAP, hd, uni A hAP hvA⟩
  have tot : ∑ B ∈ T, ∑ y ∈ B, (S B y).card ≤ repeats x T :=
    Finset.sum_le_sum fun B hB => Finset.sum_le_sum fun y hy => le B hB y hy
  refine le_trans ?_ tot
  -- every pair (discarded occurrence, mark) gives a superfluous partner
  rw [Finset.sum_sigma', ← Finset.card_sigma, ← Finset.card_sigma]
  have ex : ∀ (o : (_ : Finset V) × V) (y : V), ∃ B, y ∈ marks x T o.1 o.2 → B ∈ T ∧ Disjoint o.1 B ∧ y ∈ B := by
    intro o y
    by_cases hy : y ∈ marks x T o.1 o.2
    · obtain ⟨-, B, h1, h2, h3⟩ := mem_marks.1 hy; exact ⟨B, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨∅, fun h => absurd h hy⟩
  choose g hg using ex
  refine Finset.card_le_card_of_injOn (fun q => ⟨⟨g q.1 q.2, q.2⟩, q.1.1⟩) ?_ ?_
  · rintro ⟨o, y⟩ hq
    obtain ⟨ho, hy⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hq)
    dsimp only at ho hy
    obtain ⟨h1, h2, h3⟩ := hg o y hy
    obtain ⟨hA, hv⟩ := Finset.mem_sigma.1 (hX ho)
    have e := (mem_marks.1 hy).1
    refine Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨Finset.mem_sigma.2 ⟨h1, h3⟩, ?_⟩)
    exact Finset.mem_filter.2 ⟨mem_partners.2 ⟨hA, h2.symm, o.2, hv, e.symm⟩, o.2, hv, e.symm, ho⟩
  · rintro ⟨⟨A, v⟩, y⟩ hq ⟨⟨A', v'⟩, y'⟩ hq' he
    obtain ⟨ho, hy⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hq)
    obtain ⟨ho', hy'⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hq')
    dsimp only at ho hy ho' hy'
    simp only [Sigma.mk.injEq, heq_eq_eq] at he
    obtain ⟨⟨eg, rfl⟩, rfl⟩ := he
    obtain ⟨h1, h2, h3⟩ := hg ⟨A, v⟩ y hy
    obtain ⟨hA, hv⟩ := Finset.mem_sigma.1 (hX ho)
    obtain ⟨-, hv'⟩ := Finset.mem_sigma.1 (hX ho')
    have := (unique_angle hx hT hA h1 h2 hv hv' h3 h3 (mem_marks.1 hy).1 (mem_marks.1 hy').1).1
    subst this; rfl

/-! ### At most four sharing occurrences with perpendicular marks -/

/-- The number of bases of `T` through `v`. -/
noncomputable def deg (T : Finset (Finset V)) (v : V) : ℕ := (T.filter fun B => v ∈ B).card

/-- Few repeated occurrences: the number of incidences minus the number of rays. -/
theorem sum_deg (hT : Turns.Bases x T) : ∑ v ∈ T.biUnion id, deg T v = 3 * T.card := by
  unfold deg
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ B ∈ T, (∑ v ∈ T.biUnion id, if v ∈ B then 1 else 0) = 3 := by
    intro B hB
    rw [← Finset.card_filter, ← (hT B hB).card_eq]
    congr 1; ext v
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_biUnion.2 ⟨B, hB, h⟩, h⟩⟩
  rw [Finset.sum_congr rfl this]; simp [mul_comm]

theorem excess (hT : Turns.Bases x T) (h4 : 3 * T.card ≤ (T.biUnion id).card + 4) {S : Finset V} (hS : S ⊆ T.biUnion id) :
    ∑ v ∈ S, (deg T v - 1) ≤ 4 := by
  have h1 : ∑ v ∈ T.biUnion id, (deg T v - 1) + (T.biUnion id).card = 3 * T.card := by
    rw [← sum_deg hT, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨B, hB, hv⟩ := Finset.mem_biUnion.1 hv
    have : 0 < deg T v := Finset.card_pos.2 ⟨B, Finset.mem_filter.2 ⟨hB, hv⟩⟩
    omega
  have h2 := Finset.sum_le_sum_of_subset (f := fun v => deg T v - 1) hS
  omega

theorem cnt_eq (P : Finset V → V → Prop) : cnt T P = ∑ A ∈ T, ∑ v ∈ A, if P A v then 1 else 0 := by
  unfold cnt; exact Finset.sum_congr rfl fun A _ => Finset.card_filter _ _

/-- An occurrence counted by `b`. -/
def Bocc (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v : V) : Prop :=
  Perp x T A v ∧ insert v (marks x T A v) ∈ T

/-- "The listed triple `A'` has all three rays shared." -/
theorem all_shared {A : Finset V} {v : V} (hA : A ∈ T) (hv : v ∈ A) (h : insert v (marks x T A v) ∈ T) :
    A ≠ insert v (marks x T A v) ∨ marks x T A v = ∅ := by
  by_cases h0 : marks x T A v = ∅
  · exact Or.inr h0
  · obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.2 h0
    refine Or.inl fun e => ?_
    obtain ⟨-, B, -, d, hyB⟩ := mem_marks.1 hy
    exact Finset.disjoint_left.1 d (e ▸ Finset.mem_insert_of_mem hy) hyB

theorem two_le_deg {v : V} {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) (hv : v ∈ A) (hv' : v ∈ B) (h : A ≠ B) : 2 ≤ deg T v := by
  have : ({A, B} : Finset (Finset V)) ⊆ T.filter fun B => v ∈ B := by
    intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;> exact Finset.mem_filter.2 ⟨by assumption, by assumption⟩
  have := Finset.card_le_card this
  rwa [Finset.card_pair h] at this

theorem triple_shared {A : Finset V} {v : V} (hA : A ∈ T) (hv : v ∈ A) (h : Bocc x T A v) :
    ∀ w ∈ insert v (marks x T A v), 2 ≤ deg T w := by
  obtain ⟨⟨-, h2, -⟩, hB⟩ := h
  have ne : A ≠ insert v (marks x T A v) := by
    rcases all_shared hA hv hB with h | h
    · exact h
    · rw [h] at h2; simp at h2
  intro w hw
  rcases Finset.mem_insert.1 hw with rfl | hw'
  · exact two_le_deg hA hB hv hw ne
  · obtain ⟨-, B, h3, d, hwB⟩ := mem_marks.1 hw'
    refine two_le_deg h3 hB hwB hw fun e => ?_
    exact Finset.disjoint_left.1 d hv (e ▸ Finset.mem_insert_self _ _)

/-- "There is at most one such triple." -/
theorem triple_unique (hx : BowTies.IsRays x) (hT : Turns.Bases x T) (h4 : 3 * T.card ≤ (T.biUnion id).card + 4)
    {A A' : Finset V} {v v' : V} (hA : A ∈ T) (hv : v ∈ A) (h : Bocc x T A v) (hA' : A' ∈ T) (hv' : v' ∈ A')
    (h' : Bocc x T A' v') : insert v (marks x T A v) = insert v' (marks x T A' v') := by
  by_contra hne
  have s1 := triple_shared hA hv h
  have s2 := triple_shared hA' hv' h'
  have c := TurnsHarmonic.inter_le hx (hT _ h.2) (hT _ h'.2) hne
  have u := Finset.card_union_add_card_inter (insert v (marks x T A v)) (insert v' (marks x T A' v'))
  rw [(hT _ h.2).card_eq, (hT _ h'.2).card_eq] at u
  have e := excess hT h4 (S := insert v (marks x T A v) ∪ insert v' (marks x T A' v')) (by
    intro w hw
    rcases Finset.mem_union.1 hw with hw | hw
    · exact Finset.mem_biUnion.2 ⟨_, h.2, hw⟩
    · exact Finset.mem_biUnion.2 ⟨_, h'.2, hw⟩)
  have l := Finset.card_nsmul_le_sum (insert v (marks x T A v) ∪ insert v' (marks x T A' v')) (fun w => deg T w - 1) 1
    (fun w hw => by
      rcases Finset.mem_union.1 hw with hw | hw
      · have := s1 w hw; omega
      · have := s2 w hw; omega)
  rw [smul_eq_mul, mul_one] at l
  omega

/-- **`b ≤ 4`.** -/
theorem b_le (hx : BowTies.IsRays x) (hT : Turns.Bases x T) (h4 : 3 * T.card ≤ (T.biUnion id).card + 4) : bb x T ≤ 4 := by
  have hc : bb x T = ((T.sigma fun A => A).filter fun o => Bocc x T o.1 o.2).card := by
    unfold bb
    rw [cnt_eq, Finset.card_filter, Finset.sum_sigma]
    exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun v _ => by unfold Bocc; rfl
  rw [hc]
  rcases ((T.sigma fun A => A).filter fun o => Bocc x T o.1 o.2).eq_empty_or_nonempty with h0 | ⟨⟨A₀, v₀⟩, h0⟩
  · rw [h0]; simp
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h0
  obtain ⟨hA₀, hv₀⟩ := Finset.mem_sigma.1 h1
  dsimp only at h2 hA₀ hv₀
  set Q := insert v₀ (marks x T A₀ v₀) with hQ
  refine le_trans ?_ (excess hT h4 (S := Q) fun w hw => Finset.mem_biUnion.2 ⟨Q, h2.2, hw⟩)
  have e : ∑ v ∈ Q, (deg T v - 1) = (Q.sigma fun v => (T.filter fun B => v ∈ B).erase Q).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun v hv => (Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨h2.2, hv⟩)).symm
  rw [e]
  refine Finset.card_le_card_of_injOn (fun o => ⟨o.2, o.1⟩) ?_ ?_
  · rintro ⟨A, v⟩ ho
    obtain ⟨h3, h4'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ho)
    obtain ⟨hA, hv⟩ := Finset.mem_sigma.1 h3
    dsimp only at h4' hA hv
    have eQ : insert v (marks x T A v) = Q := triple_unique hx hT h4 hA hv h4' hA₀ hv₀ h2
    refine Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨eQ ▸ Finset.mem_insert_self _ _, Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨hA, hv⟩⟩⟩)
    rcases all_shared hA hv h4'.2 with h | h
    · rwa [eQ] at h
    · have := h4'.1.2.1; rw [h] at this; simp at this
  · rintro ⟨A, v⟩ _ ⟨A', v'⟩ _ he
    simp only [Sigma.mk.injEq, heq_eq_eq] at he
    obtain ⟨rfl, rfl⟩ := he; rfl

end ExceptionalTurn
