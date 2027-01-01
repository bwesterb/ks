import ExceptionalBases.Rays

/-! # Reduction outside `P`, padding, contacts (049zza, sections 1 and 2) -/

open TriangleRules BowTies BalancedCuts

namespace ExceptionalBases

open Classical

variable {X X₀ W T t : Finset Ray} {v w : Ray}

/-! ### Reduction -/

/-- `X₀` is what remains of `X` when rays outside `P` are deleted until each is needed. -/
structure Red (X X₀ : Finset Ray) : Prop where
  sub : X₀ ⊆ X
  old : old X₀ = old X
  fam : Family X₀
  needed : Essential X₀

theorem exists_red (F : Family X) : ∃ X₀, Red X X₀ := by
  have ne : (X.powerset.filter fun S => old X ⊆ S ∧ Uncol S).Nonempty := ⟨X, Finset.mem_filter.2 ⟨Finset.mem_powerset_self X, Finset.inter_subset_left, F.uncol⟩⟩
  obtain ⟨X₀, h, least⟩ := Finset.exists_min_image _ Finset.card ne
  simp only [Finset.mem_filter, Finset.mem_powerset] at h least
  obtain ⟨sub, h1, h2⟩ := h
  have eo : old X₀ = old X := Finset.Subset.antisymm (Finset.inter_subset_inter_right sub) fun v hv => mem_old.2 ⟨h1 hv, (mem_old.1 hv).2⟩
  refine ⟨X₀, sub, eo, ⟨fun v hv => h1 (mem_old.2 ⟨F.yu hv, Y_sub hv⟩), (Finset.card_le_card sub).trans F.card, (Finset.card_le_card (Finset.sdiff_subset_sdiff sub subset_rfl)).trans F.outside, h2, fun ck => ?_⟩, fun v hv => ?_⟩
  · have e : X₀ = X := Finset.eq_of_subset_of_card_le sub (by rw [ck.card]; exact F.card)
    exact F.notCK (e ▸ ck)
  · by_contra n
    have hv := mem_new.1 hv
    have := least (X₀.erase v) ⟨(Finset.erase_subset _ _).trans sub, fun w hw => Finset.mem_erase.2 ⟨fun e => hv.2 (e ▸ (mem_old.1 hw).2), h1 hw⟩, n⟩
    have := Finset.card_erase_lt_of_mem hv.1
    omega

theorem Red.bare (R : Red X X₀) : Supported X₀ v ↔ Supported X v := by unfold Supported; rw [R.old]

theorem Red.exceptional (R : Red X X₀) (h : Exceptional X₀ t) : Exceptional X t := by
  obtain ⟨v, hv, n⟩ := h.bare
  exact ⟨h.basis, fun v hv => (h.closed v hv).mono R.sub, h.new, v, hv, fun k => n (R.bare.2 k)⟩

/-- The last base: if one member is generated in the larger family, all are. -/
theorem last_closed {H : Finset Ray} (L : Last X₀ H) (s : X₀ ⊆ X) (hv : v ∈ H) (c : Closed X v) : ∀ w ∈ H, Closed X w := fun w hw => by
  by_cases e : w = v
  · exact e ▸ c
  obtain ⟨f, -, hf⟩ := L.supports
  obtain ⟨-, h2, h3, -⟩ := hf w hw
  exact .step (s (L.sub hw)) (fun k : v = f w => (L.mem v (L.sub hv)).1 hv (k.symm ▸ h2)) c (h2.mono s) (L.basis.orth hw hv e) h3

/-! ### Padding with old rays -/

/-- `P` is enlarged within `Z` to a given size. -/
theorem pad {P K : Finset Ray} (hP : P ⊆ Z) (hK : ∀ v ∈ K, v ∉ Z) {n : ℕ} (h1 : P.card + K.card ≤ n) (h2 : n ≤ 25 + K.card) : ∃ W, P ∪ K ⊆ W ∧ W.card = n ∧ new W = K ∧ P ⊆ old W := by
  obtain ⟨P', a, b, c⟩ := Finset.exists_subsuperset_card_eq (n := n - K.card) hP (by omega) (by rw [card_Z]; omega)
  obtain ⟨e1, e2⟩ := union_split b hK
  have := card_split (P' ∪ K)
  rw [e1, e2] at this
  exact ⟨P' ∪ K, Finset.union_subset_union a subset_rfl, by omega, e2, by rw [e1]; exact a⟩

/-- **The padded family of 31 rays**, if the reduced set lies in the closure of `X`. -/
structure Pad (X X₀ W : Finset Ray) : Prop where
  red : Red X X₀
  sub : X₀ ⊆ W
  card : W.card = 31
  newEq : new W = new X₀
  oldSub : old X ⊆ old W
  closed : ∀ v ∈ X₀, Closed X v

theorem exists_pad (R : Red X X₀) (c : ∀ v ∈ X₀, Closed X v) (k : 10 ≤ (new X₀).card) : ∃ W, Pad X X₀ W := by
  have cs := card_split X₀
  have := R.fam.card
  obtain ⟨W, h1, h2, h3, h4⟩ := pad (P := old X₀) (K := new X₀) Finset.inter_subset_right (fun v hv => (mem_new.1 hv).2) (n := 31) (by omega) (by omega)
  refine ⟨W, R, fun v hv => h1 ?_, h2, h3, R.old ▸ h4, c⟩
  by_cases z : v ∈ Z
  · exact Finset.mem_union_left _ (mem_old.2 ⟨hv, z⟩)
  · exact Finset.mem_union_right _ (mem_new.2 ⟨hv, z⟩)

namespace Pad

variable (D : Pad X X₀ W)
include D

theorem newMem (h : v ∈ new W) : v ∈ X₀ := (mem_new.1 (D.newEq ▸ h)).1

theorem family : Family W := by
  refine ⟨D.red.fam.yu.trans D.sub, D.card.le, by rw [D.newEq]; exact D.red.fam.outside, D.red.fam.uncol.mono D.sub, fun ck => ?_⟩
  exact D.red.fam.notCK (ck.whole D.red.fam.uncol D.sub ▸ ck)

theorem rational : ∀ v ∈ W, Rational v := fun v hv => by
  by_cases z : v ∈ Z
  · exact rational_old z
  · exact (D.closed v (D.newMem (mem_new.2 ⟨hv, z⟩))).rational

theorem noNineteen (N : NineteenFixed) : ¬Nineteen W := fun h => D.family.notCK (N W D.family.uncol D.card.le h)

theorem needed (h : v ∈ new W) : ∃ c, IsColouring ray (X₀.erase v) c := D.red.needed v (D.newEq ▸ h)

theorem onBase : ∀ v ∈ new W, ∃ t, IsBasis t ∧ v ∈ t ∧ t ⊆ X₀ := fun _ hv => needed_base D.red.fam.uncol (D.needed hv)

theorem degree : Degree W := fun v hv ⟨a, b, l⟩ => needed_degree D.red.fam.uncol (D.newMem hv) (D.needed hv) ⟨a, b, fun w hw => l w (D.sub hw)⟩

/-- A base outside `Z` with a slot without old neighbour is exceptional in `X`. -/
theorem exceptional (h : IsBasis t) (s : t ⊆ new W) (hv : v ∈ t) (n : ¬Supported W v) : Exceptional X t :=
  ⟨h, fun w hw => D.closed w (D.newMem (s hw)), fun _ hw => (mem_new.1 (s hw)).2, v, hv, fun k => n (k.mono D.oldSub)⟩

theorem down (h : Exceptional W t) : Exceptional X t := by
  obtain ⟨v, hv, n⟩ := h.bare
  exact D.exceptional h.basis (fun w hw => mem_new.2 ⟨(h.closed w hw).mem, h.new w hw⟩) hv n

end Pad

/-! ### Contacts with the base `T` -/

section
variable (hT : IsBasis T) (sub : T ⊆ new W) (un : ∀ t, IsBasis t → t ⊆ new W → t ≠ T → ∀ v ∈ t, Supported W v) (bare : ∀ v ∈ T, ¬Supported W v)
include hT sub un bare

theorem contact_once (hv : v ∈ contacts W T) {a b : Ray} (ha : a ∈ T) (hb : b ∈ T) (h1 : Orth ray v a) (h2 : Orth ray v b) : a = b := by
  by_contra n
  exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hv).1).2 (hT.third ha hb n h1 h2)

/-- **No two contacts are at a right angle**: this gives a further exceptional base or a ring of four. -/
theorem contact_apart (hv : v ∈ contacts W T) (hw : w ∈ contacts W T) : ¬Orth ray v w := fun o => by
  obtain ⟨a1, a, ha, oa⟩ := Finset.mem_filter.1 hv
  obtain ⟨b1, b, hb, ob⟩ := Finset.mem_filter.1 hw
  obtain ⟨vN, vT⟩ := Finset.mem_sdiff.1 a1
  obtain ⟨wN, wT⟩ := Finset.mem_sdiff.1 b1
  by_cases e : a = b
  · subst e
    refine bare a ha (un {v, w, a} ⟨v, w, a, ⟨o, oa, ob⟩, rfl⟩ (fun u hu => ?_) (fun k => vT (k ▸ by simp)) a (by simp))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    exacts [vN, wN, sub ha]
  · have : v = b := normal_unique rays (fun k => wT (k ▸ ha) : a ≠ w) oa o (hT.orth hb ha (Ne.symm e)) (orth_symm ob)
    exact vT (this ▸ hb)

/-- A neighbour outside `T` of a slot is a contact. -/
theorem contact_of {a : Ray} (ha : a ∈ T) (hw : w ∈ W) (n : w ∉ T) (o : Orth ray a w) : w ∈ contacts W T :=
  Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨mem_new.2 ⟨hw, fun z => bare a ha ⟨w, mem_old.2 ⟨hw, z⟩, o⟩⟩, n⟩, a, ha, orth_symm o⟩

/-- The contacts of one slot. -/
noncomputable def at' (W T : Finset Ray) (a : Ray) : Finset Ray := (contacts W T).filter fun v => Orth ray v a

omit sub un in
theorem contacts_card : (contacts W T).card = ∑ a ∈ T, (at' W T a).card := by
  rw [← Finset.card_biUnion]
  · congr 1
    ext v
    simp only [Finset.mem_biUnion, at', Finset.mem_filter]
    exact ⟨fun h => by obtain ⟨-, a, ha, o⟩ := Finset.mem_filter.1 h; exact ⟨a, ha, h, o⟩, fun ⟨_, _, h, _⟩ => h⟩
  · intro a ha b hb n
    refine Finset.disjoint_left.2 fun v h1 h2 => n ?_
    obtain ⟨h1, o1⟩ := Finset.mem_filter.1 h1
    obtain ⟨-, o2⟩ := Finset.mem_filter.1 h2
    by_contra k
    exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 h1).1).2 (hT.third ha hb k o1 o2)

/-- **The first generated slot has two contacts**, if `T` is generated from a set without rays of `T`. -/
theorem first_two {S : Finset Ray} (hS : ∀ v ∈ S, v ∉ T) (SW : S ⊆ W) (g : ∀ v ∈ T, Gen W S v) : ∃ a ∈ T, 2 ≤ (at' W T a).card := by
  by_contra k
  push Not at k
  have key : ∀ v, Gen W S v → v ∉ T := fun v h => by
    induction h with
    | base h => exact hS _ h
    | @step v a b hv n ga gb oa ob ia ib =>
      intro vT
      have ma := contact_of hT sub un bare vT (ga.mem SW) ia oa
      have mb := contact_of hT sub un bare vT (gb.mem SW) ib ob
      have : 1 < (at' W T v).card := Finset.one_lt_card.2 ⟨a, Finset.mem_filter.2 ⟨ma, orth_symm oa⟩, b, Finset.mem_filter.2 ⟨mb, orth_symm ob⟩, n⟩
      have := k v vT
      omega
  obtain ⟨a, b, c, -, e⟩ := hT
  have : a ∈ T := by rw [e]; simp
  exact key a (g a this) this

/-- **A second slot has a contact.** -/
theorem second_one {S : Finset Ray} (hS : ∀ v ∈ S, v ∉ T) (SW : S ⊆ W) (g : ∀ v ∈ T, Gen W S v) {a : Ray} (ha : a ∈ T) : ∃ b ∈ T, b ≠ a ∧ 1 ≤ (at' W T b).card := by
  by_contra k
  push Not at k
  have key : ∀ v, Gen W S v → v ∉ T ∨ v = a := fun v h => by
    induction h with
    | base h => exact Or.inl (hS _ h)
    | @step v p q hv n gp gq op oq ip iq =>
      by_contra l
      push Not at l
      have zero : ∀ p, Gen W S p → Orth ray v p → p ∉ T ∨ p = a → p = a := fun p gp op ip => ip.resolve_left fun h => by
        have : 0 < (at' W T v).card := Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨contact_of hT sub un bare l.1 (gp.mem SW) h op, orth_symm op⟩⟩
        have := k v l.1 l.2
        omega
      exact n ((zero p gp op ip).trans (zero q gq oq iq).symm)
  obtain ⟨b, c, B, e⟩ := hT.at ha
  have bT : b ∈ T := by rw [e]; simp
  exact (key b (g b bT)).elim (fun h => h bT) fun h => rays.ne_of_orth B.1 h.symm

/-- Three contacts in the forced case. -/
theorem three_contacts {S : Finset Ray} (hS : ∀ v ∈ S, v ∉ T) (SW : S ⊆ W) (g : ∀ v ∈ T, Gen W S v) : 3 ≤ (contacts W T).card := by
  obtain ⟨a, ha, h2⟩ := first_two hT sub un bare hS SW g
  obtain ⟨b, hb, ba, h1⟩ := second_one hT sub un bare hS SW g ha
  rw [contacts_card hT bare]
  have := Finset.sum_le_sum_of_subset (f := fun a => (at' W T a).card) (by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption : ({a, b} : Finset Ray) ⊆ T)
  rw [Finset.sum_pair ba.symm] at this
  omega

/-- **Four contacts in the full case**: every slot has degree at least three. -/
theorem four_contacts {S : Finset Ray} (hS : ∀ v ∈ S, v ∉ T) (SW : S ⊆ W) (g : ∀ v ∈ T, Gen W S v) (deg : Degree W) : 4 ≤ (contacts W T).card := by
  obtain ⟨a, ha, h2⟩ := first_two hT sub un bare hS SW g
  have pos : ∀ b ∈ T, 1 ≤ (at' W T b).card := fun b hb => by
    by_contra k
    obtain ⟨c, d, -, e⟩ := hT.at hb
    refine deg b (sub hb) ⟨c, d, fun w hw o => ?_⟩
    have wT : w ∈ T := by
      by_contra wT
      exact k (Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨contact_of hT sub un bare hb hw wT o, orth_symm o⟩⟩)
    rw [e] at wT
    simp only [Finset.mem_insert, Finset.mem_singleton] at wT
    exact wT.resolve_left fun k => rays.ne_of_orth o k.symm
  rw [contacts_card hT bare, ← Finset.add_sum_erase _ _ ha]
  have := Finset.sum_le_sum fun b (hb : b ∈ T.erase a) => pos b (Finset.mem_of_mem_erase hb)
  rw [Finset.sum_const, Finset.card_erase_of_mem ha, hT.card, smul_eq_mul, mul_one] at this
  omega
end

end ExceptionalBases
