import TwoFullTriples.Rays

/-!
# A list of bases that forbids a 1 gives a candidate

`exists_setup`: the slots of a list of bases; `exists_candidate`: a minimal set of contacts is a `Candidate` with `Numbers`.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting OneFullTriple

namespace TwoFullTriples

open Slot

variable {V : Type} {x : V → E} {v : V} {F : Finset (Finset V)} {k m : ℕ}

/-- A binary base: its two active rays, the longer one first, and its ray at a right angle to `v`. -/
theorem pair_base (hx : IsRays x) {t : Finset V} (ht : IsBase x t) (vt : v ∉ t) (hp : ∃ a ∈ t, ⟪x v, x a⟫_ℝ = 0) :
    ∃ a b c, a ∈ t ∧ b ∈ t ∧ c ∈ t ∧ a ≠ b ∧ ⟪x v, x a⟫_ℝ ≠ 0 ∧ ⟪x v, x b⟫_ℝ ≠ 0 ∧ ⟪x v, x c⟫_ℝ = 0 ∧ 1 ≤ ‖sl x v a‖ ∧
      sl x v b = opp (sl x v a) := by
  classical
  obtain ⟨c, hc, c0⟩ := hp
  obtain ⟨a, b, ne, hab⟩ : ∃ a b, a ≠ b ∧ t.erase c = {a, b} := by
    rw [← Finset.card_eq_two, Finset.card_erase_of_mem hc, ht.card_eq]
  have ma : a ∈ t.erase c := by rw [hab]; simp
  have mb : b ∈ t.erase c := by rw [hab]; simp
  obtain ⟨ac, at'⟩ := Finset.mem_erase.1 ma
  obtain ⟨bc, bt⟩ := Finset.mem_erase.1 mb
  have O : ∀ p ∈ t, ∀ q ∈ t, p ≠ q → ⟪x p, x q⟫_ℝ = 0 := fun p hp q hq ne => (ht.isClique hp hq ne).2
  have row := Interval.row3 (hx.ne_zero v) (hx.ne_zero a) (hx.ne_zero b) (hx.ne_zero c) (O a at' b bt ne) (O a at' c hc ac) (O b bt c hc bc)
  rw [Interval.csq_orth c0, add_zero] at row
  -- both are active: a ray is not at a right angle to all of a base, and `v` is no third ray
  have act : ∀ p q, p ∈ t → q ∈ t → p ≠ q → p ≠ c → q ≠ c → ⟪x v, x p⟫_ℝ ≠ 0 := by
    intro p q hp hq pq pc qc h0
    rcases SplitSlots.noSquare_rays hx v p q c ⟨fun e => vt (e ▸ hp), h0⟩ ⟨pq, O p hp q hq pq⟩ ⟨qc, O q hq c hc qc⟩
      ⟨fun e => vt (e ▸ hc), by rw [real_inner_comm]; exact c0⟩ with e | e
    · exact vt (e ▸ hq)
    · exact pc e
  have a0 := act a b at' bt ne ac bc
  have b0 := act b a bt at' ne.symm bc ac
  rw [Interval.csq_comm, ← sl_overlap hx a0, Interval.csq_comm (x v), ← sl_overlap hx b0] at row
  have o := eq_opp_of_sum ((sl_conflict hx a0 b0).2 (O a at' b bt ne)) row
  rcases le_total 1 ‖sl x v a‖ with h | h
  · exact ⟨a, b, c, at', bt, hc, ne, a0, b0, c0, h, o⟩
  · refine ⟨b, a, c, bt, at', hc, ne.symm, b0, a0, c0, ?_, by rw [o, opp_opp]⟩
    rw [o, norm_opp]
    refine (one_le_inv₀ (norm_pos_iff.2 fun h0 => ?_)).2 h
    have := (sl_conflict hx a0 b0).2 (O a at' b bt ne)
    unfold Conflict at this
    rw [h0, inner_zero_left] at this
    norm_num at this

open Classical in
/-- **The slots of a list of bases** that miss `v`, `k` of them full and `m` not. -/
theorem exists_setup (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hk : (F \ ActivePairs.pairs x v F).card = k)
    (hm : (ActivePairs.pairs x v F).card = m) : ∃ r B n, Setup x v F k m r B n := by
  have Pm : ∀ t, t ∈ ActivePairs.pairs x v F ↔ t ∈ F ∧ ∃ a ∈ t, ⟪x v, x a⟫_ℝ = 0 := fun t => by unfold ActivePairs.pairs; rw [Finset.mem_filter]; rfl
  have : Nonempty V := ⟨v⟩
  choose! L Sh N h1 h2 h3 h4 h5 h6 h7 h8 h9 using fun t (ht : t ∈ ActivePairs.pairs x v F) =>
    pair_base hx (hF t ((Pm t).1 ht).1).1 (hF t ((Pm t).1 ht).1).2 ((Pm t).1 ht).2
  let e0 := (Finset.equivFinOfCardEq hm).symm
  let g : Fin m → ℝ := fun i => -‖sl x v (L (e0 i).1)‖
  let e : Fin m ≃ _ := (Tuple.sort g).trans e0
  have mono : Monotone fun i => g (Tuple.sort g i) := Tuple.monotone_sort g
  let f := (Finset.equivFinOfCardEq hk).symm
  have f3 : ∀ c, IsBase x (f c).1 := fun c => (hF _ (Finset.mem_sdiff.1 (f c).2).1).1
  let q : ∀ c, Fin 3 ≃ (f c).1 := fun c => (Finset.equivFinOfCardEq (f3 c).card_eq).symm
  let r : Slot (Fin k) (Fin 3) (Fin m) → V
    | root c j => (q c j).1
    | long i => L (e i).1
    | short i => Sh (e i).1
  let B : Fin k ⊕ Fin m → Finset V
    | .inl c => (f c).1
    | .inr i => (e i).1
  refine ⟨r, B, fun i => N (e i).1, ?_⟩
  exact {
    inj := by
      rintro (c | i) (d | j) h
      · exact congrArg _ (f.injective (Subtype.ext h))
      · exact absurd (by rw [show (f c).1 = (e j).1 from h]; exact (e j).2) (Finset.mem_sdiff.1 (f c).2).2
      · exact absurd (by rw [show (f d).1 = (e i).1 from h.symm]; exact (e i).2) (Finset.mem_sdiff.1 (f d).2).2
      · exact congrArg _ (e.injective (Subtype.ext h))
    range := fun t => by
      constructor
      · intro ht
        by_cases hp : t ∈ ActivePairs.pairs x v F
        · exact ⟨.inr (e.symm ⟨t, hp⟩), by show (e _).1 = t; rw [Equiv.apply_symm_apply]⟩
        · exact ⟨.inl (f.symm ⟨t, Finset.mem_sdiff.2 ⟨ht, hp⟩⟩), by show (f _).1 = t; rw [Equiv.apply_symm_apply]⟩
      · rintro ⟨c | i, rfl⟩
        · exact (Finset.mem_sdiff.1 (f c).2).1
        · exact ((Pm _).1 (e i).2).1
    mem := by
      rintro (⟨c, j⟩ | i | i)
      · exact (q c j).2
      · exact h1 _ (e i).2
      · exact h2 _ (e i).2
    act := by
      rintro (⟨c, j⟩ | i | i)
      · intro h
        have := Finset.mem_sdiff.1 (f c).2
        exact this.2 ((Pm _).2 ⟨this.1, _, (q c j).2, h⟩)
      · exact h5 _ (e i).2
      · exact h6 _ (e i).2
    ne := by
      rintro (⟨c, j⟩ | i | i) (⟨d, j'⟩ | i' | i') hc hr
      · obtain rfl : c = d := Sum.inl_injective hc
        exact congrArg _ ((q c).injective (Subtype.ext hr))
      · exact absurd hc Sum.inl_ne_inr
      · exact absurd hc Sum.inl_ne_inr
      · exact absurd hc Sum.inr_ne_inl
      · exact congrArg _ (Sum.inr_injective hc)
      · obtain rfl : i = i' := Sum.inr_injective hc
        exact absurd hr (h4 _ (e i).2)
      · exact absurd hc Sum.inr_ne_inl
      · obtain rfl : i = i' := Sum.inr_injective hc
        exact absurd hr.symm (h4 _ (e i).2)
      · exact congrArg _ (Sum.inr_injective hc)
    nmem := fun i => h3 _ (e i).2
    north := fun i => h7 _ (e i).2
    opp := fun i => h9 _ (e i).2
    one := fun i => h8 _ (e i).2
    anti := fun i j h => neg_le_neg_iff.1 (mono h) }

/-- One slot in every context, as a formal choice. -/
theorem choice_of (g : Fin k ⊕ Fin m → Slot (Fin k) (Fin 3) (Fin m)) (hg : ∀ c, ctx (g c) = c) :
    ∃ (z : Fin k → Fin 3) (l : Fin m → Prop), ∀ s, Picked z l s → s = g (ctx s) := by
  have h1 : ∀ c : Fin k, ∃ j, g (.inl c) = root c j := by
    intro c
    have := hg (.inl c)
    generalize g (.inl c) = s at this
    cases s with
    | root d j => obtain rfl := Sum.inl_injective this; exact ⟨j, rfl⟩
    | long i => exact absurd this Sum.inr_ne_inl
    | short i => exact absurd this Sum.inr_ne_inl
  have h2 : ∀ i : Fin m, g (.inr i) = long i ∨ g (.inr i) = short i := by
    intro i
    have := hg (.inr i)
    generalize g (.inr i) = s at this
    cases s with
    | root d j => exact absurd this Sum.inl_ne_inr
    | long i => obtain rfl := Sum.inr_injective this; exact .inl rfl
    | short i => obtain rfl := Sum.inr_injective this; exact .inr rfl
  choose z hz using h1
  refine ⟨z, fun i => g (.inr i) = long i, ?_⟩
  rintro (⟨c, j⟩ | i | i) h
  · obtain rfl : z c = j := h; exact (hz c).symm
  · exact Eq.symm h
  · exact ((h2 i).resolve_left h).symm

variable {r : Slot (Fin k) (Fin 3) (Fin m) → V} {B : Fin k ⊕ Fin m → Finset V} {n : Fin m → V}

/-- If no slot choice avoids the contacts, the contacts prevent every formal choice. -/
theorem Setup.obstructs (S : Setup x v F k m r B n) (hn : ¬∃ f, SplitSlots.AvoidsAll x v F (SplitSlots.slotContact x) f) :
    Obstructs S.contacts := by
  classical
  intro z l
  let g : Fin k ⊕ Fin m → Slot (Fin k) (Fin 3) (Fin m)
    | .inl c => root c (z c)
    | .inr i => if l i then long i else short i
  have gc : ∀ c, ctx (g c) = c := by
    rintro (c | i)
    · rfl
    · show ctx (if l i then long i else short i) = _; split <;> rfl
  have gp : ∀ c, Picked z l (g c) := by
    rintro (c | i)
    · rfl
    · show Picked z l (if l i then long i else short i)
      split
      · assumption
      · assumption
  by_contra hh
  push Not at hh
  let f : Finset V → V := fun t => if h : ∃ c, B c = t then r (g h.choose) else v
  have fB : ∀ c, f (B c) = r (g c) := by
    intro c
    have h : ∃ d, B d = B c := ⟨c, rfl⟩
    have : f (B c) = r (g h.choose) := dite_eq_left h
    rw [this, S.inj h.choose_spec]
  refine hn ⟨f, fun t ht => ?_, fun s hs t ht h => ?_⟩
  · obtain ⟨c, rfl⟩ := (S.range t).1 ht
    rw [fB]
    have := S.mem (g c)
    rw [gc] at this
    exact ⟨this, S.act _⟩
  · obtain ⟨c, rfl⟩ := (S.range s).1 hs
    obtain ⟨d, rfl⟩ := (S.range t).1 ht
    rw [fB, fB] at h
    exact hh (g c) (g d) ⟨by rw [gc, gc]; exact h.1, h.2⟩ (gp c) (gp d)

/-- Every active ray of a base is a slot. -/
theorem Setup.exists_slot (S : Setup x v F k m r B n) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) :
    ∀ d, ∀ u ∈ B d, ⟪x v, x u⟫_ℝ ≠ 0 → ∃ s, ctx s = d ∧ r s = u := by
  classical
  intro d u hu au
  have card := (S.base hF d).card_eq
  cases d with
  | inl d =>
    have : Finset.univ.image (fun j => r (root d j)) = B (.inl d) := Finset.eq_of_subset_of_card_le
      (fun y hy => by obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy; exact S.mem (root d j))
      (by rw [card, Finset.card_image_of_injective _ fun i j h => by have := S.ne (root d i) (root d j) rfl h; injection this]; simp)
    rw [← this] at hu
    obtain ⟨j, -, h⟩ := Finset.mem_image.1 hu
    exact ⟨root d j, rfl, h⟩
  | inr i =>
    have n1 : r (long i) ≠ r (short i) := fun h => by have := S.ne (long i) (short i) rfl h; injection this
    have n2 : ∀ s, r s ≠ n i := fun s h => S.act s (h ▸ S.north i)
    have : ({r (long i), r (short i), n i} : Finset V) = B (.inr i) := Finset.eq_of_subset_of_card_le
      (by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨S.mem (long i), S.mem (short i), S.nmem i⟩)
      (by rw [card, Finset.card_eq_three.2 ⟨_, _, _, n1, n2 _, n2 _, rfl⟩])
    rw [← this] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨long i, rfl, rfl⟩
    · exact ⟨short i, rfl, rfl⟩
    · exact absurd (S.north i) au

/-- **Every slot has a contact in every part of the contacts that still prevents every choice**, for at most nine bases (027c = `NineRequired`). -/
theorem Setup.covered (S : Setup x v F k m r B n) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (h9 : F.card ≤ 9)
    {G : SimpleGraph (Slot (Fin k) (Fin 3) (Fin m))} (hG : G ≤ S.contacts) (hO : Obstructs G) (a : Slot (Fin k) (Fin 3) (Fin m)) :
    ∃ b, G.Adj a b := by
  classical
  by_contra hno
  push Not at hno
  have aF : B (ctx a) ∈ F := (S.range _).2 ⟨_, rfl⟩
  obtain ⟨c, c1, c2, c3⟩ := NineRequired.exists_choice (F := F.erase (B (ctx a))) hx (v := v) (fun t ht => hF t (Finset.mem_of_mem_erase ht))
    (by rw [Finset.card_erase_of_mem aF]; omega)
  have : ∀ d, ∃ s, ctx s = d ∧ (d = ctx a → s = a) ∧ (d ≠ ctx a → r s ∈ c) := by
    intro d
    by_cases hd : d = ctx a
    · exact ⟨a, hd.symm, fun _ => rfl, fun h => absurd hd h⟩
    · have dF := (S.range _).2 ⟨d, rfl⟩
      obtain ⟨u, hu, uc⟩ := c3 (B d) (Finset.mem_erase.2 ⟨fun h => hd (S.inj h), dF⟩)
      obtain ⟨s, h1, rfl⟩ := S.exists_slot hF d u hu (c1 v c2 u uc fun e => (hF _ dF).2 (e ▸ hu))
      exact ⟨s, h1, fun h => absurd h hd, fun _ => uc⟩
  choose g g1 g2 g3 using this
  obtain ⟨z, l, h⟩ := choice_of g g1
  obtain ⟨p, q, hpq, hp, hq⟩ := hO z l
  have key : ∀ {p}, Picked z l p → p ≠ a → r p ∈ c := by
    intro p hp ne
    have e := h p hp
    have : ctx p ≠ ctx a := fun hc => ne (e.trans (g2 _ hc))
    have := g3 _ this
    rwa [← e] at this
  have pa : p ≠ a := fun e => hno q (e ▸ hpq)
  have qa : q ≠ a := fun e => hno p (e ▸ hpq.symm)
  have := hG hpq
  exact c1 _ (key hp pa) _ (key hq qa) (fun e => Finset.disjoint_left.1 this.1 (S.mem p) (e ▸ S.mem q)) this.2

/-- A minimal part of the contacts that still prevents every formal choice. -/
theorem exists_minimal {κ ρ ι : Type} [Finite κ] [Finite ρ] [Finite ι] {K : SimpleGraph (Slot κ ρ ι)} (hK : Obstructs K) :
    ∃ G ≤ K, Obstructs G ∧ Irredundant G := by
  have : Finite (Slot κ ρ ι) := Finite.of_injective (β := (κ × ρ) ⊕ ι ⊕ ι)
    (fun | root c k => .inl (c, k) | long i => .inr (.inl i) | short i => .inr (.inr i)) (by
      rintro (_ | _ | _) (_ | _ | _) h <;> simp_all)
  obtain ⟨G, hG⟩ := (Set.toFinite {G : SimpleGraph (Slot κ ρ ι) | G ≤ K ∧ Obstructs G}).exists_minimal ⟨K, le_rfl, hK⟩
  refine ⟨G, hG.prop.1, hG.prop.2, fun a b hab => ?_⟩
  by_contra hh
  push Not at hh
  have : Obstructs (without G a b) := by
    intro z l
    obtain ⟨a', b', g, ha, hb⟩ := hG.prop.2 z l
    by_cases h : Picked z l a ∧ Picked z l b
    · obtain ⟨p, q, g, hp, hq, ne⟩ := hh z l h.1 h.2
      exact ⟨p, q, without_adj.2 ⟨g, ne⟩, hp, hq⟩
    · refine ⟨a', b', without_adj.2 ⟨g, fun e => h ?_⟩, ha, hb⟩
      rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨ha, hb⟩, ⟨hb, ha⟩]
  have := hG.le_of_le ⟨(G.deleteEdges_le _).trans hG.prop.1, this⟩ (G.deleteEdges_le _) hab
  exact (without_adj.1 this).2 rfl

/-- **Every minimal part `G` of the contacts is a candidate with numbers.** -/
theorem Setup.candidate (S : Setup x v F k m r B n) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (h9 : F.card ≤ 9)
    {G : SimpleGraph (Slot (Fin k) (Fin 3) (Fin m))} (hG : G ≤ S.contacts) (hO : Obstructs G) (hI : Irredundant G) :
    Candidate G ∧ ∃ q, Numbers G q :=
  ⟨{ obstructs := hO
     irredundant := hI
     across := fun a _ h e => Finset.disjoint_left.1 (hG h).1 (S.mem a) (e ▸ S.mem a)
     one := fun _ _ _ _ h h' ea eb => S.one_contact hx hF (hG h) (hG h') ea eb
     noShort := fun i j h => S.no_short hx i j (hG h)
     up := fun _ _ h => S.up hx (hG h)
     covered := S.covered hx hF h9 hG hO
     square := S.square hx hF hG }, _, S.numbers hx hF hG⟩

end TwoFullTriples
