import BalancedCuts.One
import BalancedCuts.Nine

/-! # Listing the crossing bases, counting the crossing right angles, and the passage to a critical system -/

open TriangleRules BowTies
open scoped Classical

namespace BalancedCuts

variable {V : Type} {x : V → E} {A B : Finset V}

theorem triple_mem (hx : IsRays x) {a b c : V} (T : Base x a b c) (s : Alone A B a b c) : ({a, b, c} : Finset V) ∈ crossingBases x A B := by
  have ab := hx.ne_of_orth T.1
  have ac := hx.ne_of_orth T.2.1
  have bc := hx.ne_of_orth T.2.2
  simp only [crossingBases, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨fun v hv => ?_, Finset.card_eq_three.2 ⟨a, b, c, ab, ac, bc, rfl⟩⟩, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> rcases s with s | s <;> simp only [Finset.mem_union] <;> tauto
  · intro v hv w hw vw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
    exacts [absurd rfl vw, T.1, T.2.1, orth_symm T.1, absurd rfl vw, T.2.2, orth_symm T.2.1, orth_symm T.2.2, absurd rfl vw]
  · rcases s with s | s
    exacts [⟨⟨a, by simp, s.1⟩, b, by simp, s.2.1⟩, ⟨⟨b, by simp, s.2.1⟩, a, by simp, s.1⟩]

/-- A crossing base has one ray alone on its side. -/
theorem lone_of {t : Finset V} (ht : t ∈ crossingBases x A B) : ∃ a b c, t = {a, b, c} ∧ Base x a b c ∧ Alone A B a b c := by
  simp only [crossingBases, Finset.mem_filter, Finset.mem_powersetCard] at ht
  obtain ⟨⟨h1, h2⟩, h3, ⟨u, hu, uA⟩, v, hv, vB⟩ := ht
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := Finset.card_eq_three.1 h2
  have T : Base x a b c := ⟨h3 a (by simp) b (by simp) ab, h3 a (by simp) c (by simp) ac, h3 b (by simp) c (by simp) bc⟩
  have ha := Finset.mem_union.1 (h1 (show a ∈ _ by simp))
  have hb := Finset.mem_union.1 (h1 (show b ∈ _ by simp))
  have hc := Finset.mem_union.1 (h1 (show c ∈ _ by simp))
  have e1 : ({a, b, c} : Finset V) = {b, a, c} := by ext; simp; tauto
  have e2 : ({a, b, c} : Finset V) = {c, a, b} := by ext; simp; tauto
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  have r1 : Alone A B a b c → ∃ a' b' c', ({a, b, c} : Finset V) = {a', b', c'} ∧ Base x a' b' c' ∧ Alone A B a' b' c' := fun s => ⟨a, b, c, rfl, T, s⟩
  have r2 : Alone A B b a c → ∃ a' b' c', ({a, b, c} : Finset V) = {a', b', c'} ∧ Base x a' b' c' ∧ Alone A B a' b' c' := fun s => ⟨b, a, c, e1, T.rot, s⟩
  have r3 : Alone A B c a b → ∃ a' b' c', ({a, b, c} : Finset V) = {a', b', c'} ∧ Base x a' b' c' ∧ Alone A B a' b' c' := fun s => ⟨c, a, b, e2, T.swap.rot, s⟩
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
  · rcases hv with rfl | rfl | rfl
    exacts [r1 (Or.inr ⟨vB, hb, hc⟩), r2 (Or.inr ⟨vB, ha, hc⟩), r3 (Or.inr ⟨vB, ha, hb⟩)]
  · exact r3 (Or.inr ⟨hc, ha, hb⟩)
  · exact r2 (Or.inr ⟨hb, ha, hc⟩)
  · exact r1 (Or.inl ⟨ha, hb, hc⟩)
  · exact r1 (Or.inr ⟨ha, hb, hc⟩)
  · exact r2 (Or.inl ⟨hb, ha, hc⟩)
  · exact r3 (Or.inl ⟨hc, ha, hb⟩)
  · rcases hu with rfl | rfl | rfl
    exacts [r1 (Or.inl ⟨uA, hb, hc⟩), r2 (Or.inl ⟨uA, ha, hc⟩), r3 (Or.inl ⟨uA, ha, hb⟩)]

/-- **The crossing bases as a list.** -/
theorem exists_fan (hx : IsRays x) (hd : Disjoint A B) {n : ℕ} (hn : (crossingBases x A B).card = n) : ∃ p y z : Fin n → V, Fan x A B n p y z := by
  let e := ((crossingBases x A B).equivFinOfCardEq hn).symm
  have h : ∀ i, ∃ a b c, (e i).1 = {a, b, c} ∧ Base x a b c ∧ Alone A B a b c := fun i => lone_of (e i).2
  choose p y z h1 h2 h3 using h
  refine ⟨p, y, z, h3, h2, fun a b c T s => ?_⟩
  obtain ⟨i, hi⟩ := e.surjective ⟨_, triple_mem hx T s⟩
  have hs : ({a, b, c} : Finset V) = {p i, y i, z i} := by rw [← h1 i, hi]
  refine ⟨i, ?_⟩
  have nb : ∀ {v}, v ∈ A → v ∈ B → False := fun a b => Finset.disjoint_left.1 hd a b
  have ma : a = p i ∨ a = y i ∨ a = z i := by
    have k : a ∈ ({p i, y i, z i} : Finset V) := by rw [← hs]; simp
    simpa using k
  have mb : b = p i ∨ b = y i ∨ b = z i := by
    have k : b ∈ ({p i, y i, z i} : Finset V) := by rw [← hs]; simp
    simpa using k
  have mc : c = p i ∨ c = y i ∨ c = z i := by
    have k : c ∈ ({p i, y i, z i} : Finset V) := by rw [← hs]; simp
    simpa using k
  have ab := hx.ne_of_orth T.1
  have ac := hx.ne_of_orth T.2.1
  have bc := hx.ne_of_orth T.2.2
  have t := h3 i
  have key : a = p i := by
    by_contra ne
    have ma := ma.resolve_left ne
    have : b = p i ∨ c = p i := by
      have : p i = a ∨ p i = b ∨ p i = c := by
        have k : p i ∈ ({a, b, c} : Finset V) := by rw [hs]; simp
        simpa using k
      exact (this.resolve_left fun h => ne h.symm).imp Eq.symm Eq.symm
    have side : (b ∈ A ∧ c ∈ A ∧ a ∈ B) ∨ (b ∈ B ∧ c ∈ B ∧ a ∈ A) := s.elim (fun s => Or.inr ⟨s.2.1, s.2.2, s.1⟩) fun s => Or.inl ⟨s.2.1, s.2.2, s.1⟩
    have o1 : (y i ∈ A ∧ z i ∈ A ∧ p i ∈ B) ∨ (y i ∈ B ∧ z i ∈ B ∧ p i ∈ A) := t.elim (fun s => Or.inr ⟨s.2.1, s.2.2, s.1⟩) fun s => Or.inl ⟨s.2.1, s.2.2, s.1⟩
    rcases side with ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩ <;> rcases o1 with ⟨o1, o2, o3⟩ | ⟨o1, o2, o3⟩
    · exact ma.elim (fun e => nb o1 (e ▸ s3)) fun e => nb o2 (e ▸ s3)
    · rcases this with e | e
      · rcases mc with k | k | k
        exacts [bc (e.trans k.symm), nb s2 (k ▸ o1), nb s2 (k ▸ o2)]
      · rcases mb with k | k | k
        exacts [bc (k.trans e.symm), nb s1 (k ▸ o1), nb s1 (k ▸ o2)]
    · rcases this with e | e
      · rcases mc with k | k | k
        exacts [bc (e.trans k.symm), nb (k ▸ o1) s2, nb (k ▸ o2) s2]
      · rcases mb with k | k | k
        exacts [bc (k.trans e.symm), nb (k ▸ o1) s1, nb (k ▸ o2) s1]
    · exact ma.elim (fun e => nb (e ▸ s3) o1) fun e => nb (e ▸ s3) o2
  refine ⟨key, ?_⟩
  have mb := mb.resolve_left fun h => ab (key.trans h.symm)
  have mc := mc.resolve_left fun h => ac (key.trans h.symm)
  rcases mb with e | e <;> rcases mc with e' | e'
  exacts [absurd (e.trans e'.symm) bc, Or.inl ⟨e, e'⟩, Or.inr ⟨e, e'⟩, absurd (e.trans e'.symm) bc]

/-- **Every crossing base has two crossing right angles, and these are different for different bases**: all crossing right angles are the extras and these. -/
theorem crossings_card (hx : IsRays x) (hd : Disjoint A B) : (crossings x A B).card = (extras x A B).card + 2 * (crossingBases x A B).card := by
  have nb : ∀ {v}, v ∈ A → v ∈ B → False := fun a b => Finset.disjoint_left.1 hd a b
  let P : Finset V → Finset (V × V) := fun t => (t ×ˢ t).filter fun e => e.1 ∈ A ∧ e.2 ∈ B
  have mP : ∀ {t a b}, (a, b) ∈ P t ↔ a ∈ t ∧ b ∈ t ∧ a ∈ A ∧ b ∈ B := fun {t a b} => by simp only [P, Finset.mem_filter, Finset.mem_product, and_assoc]
  have c2 : ∀ t ∈ crossingBases x A B, (P t).card = 2 := fun t ht => by
    obtain ⟨a, b, c, rfl, T, s⟩ := lone_of ht
    have bc := hx.ne_of_orth T.2.2
    rcases s with ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩
    · have : P {a, b, c} = {(a, b), (a, c)} := by
        ext ⟨u, v⟩
        rw [mP]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hu, hv, uA, vB⟩
          have hu : u = a := hu.elim id fun k => (k.elim (fun k => nb uA (k ▸ s2)) fun k => nb uA (k ▸ s3)).elim
          have hv := hv.resolve_left fun k => nb (k ▸ s1) vB
          exact hv.imp (fun k => ⟨hu, k⟩) fun k => ⟨hu, k⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          exacts [⟨Or.inl rfl, Or.inr (Or.inl rfl), s1, s2⟩, ⟨Or.inl rfl, Or.inr (Or.inr rfl), s1, s3⟩]
      rw [this, Finset.card_pair fun k => bc (congrArg Prod.snd k)]
    · have : P {a, b, c} = {(b, a), (c, a)} := by
        ext ⟨v, u⟩
        rw [mP]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hv, hu, vA, uB⟩
          have hu : u = a := hu.elim id fun k => (k.elim (fun k => nb (k ▸ s2) uB) fun k => nb (k ▸ s3) uB).elim
          have hv := hv.resolve_left fun k => nb vA (k ▸ s1)
          exact hv.imp (fun k => ⟨k, hu⟩) fun k => ⟨k, hu⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          exacts [⟨Or.inr (Or.inl rfl), Or.inl rfl, s2, s1⟩, ⟨Or.inr (Or.inr rfl), Or.inl rfl, s3, s1⟩]
      rw [this, Finset.card_pair fun k => bc (congrArg Prod.fst k)]
  have third : ∀ {t a b}, t ∈ crossingBases x A B → (a, b) ∈ P t → ∃ w, Orth x w a ∧ Orth x w b ∧ t = {a, b, w} ∧ w ∈ A ∪ B ∧ Orth x a b := fun {t a b} ht h => by
    obtain ⟨h1, h2, h3, h4⟩ := mP.1 h
    simp only [crossingBases, Finset.mem_filter, Finset.mem_powersetCard] at ht
    obtain ⟨⟨k1, k2⟩, k3, -⟩ := ht
    have ab : a ≠ b := fun e => nb h3 (e ▸ h4)
    have : (t.erase a).erase b |>.Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨ab.symm, h2⟩), Finset.card_erase_of_mem h1]; omega)
    obtain ⟨w, hw⟩ := this
    obtain ⟨wb, hw⟩ := Finset.mem_erase.1 hw
    obtain ⟨wa, hw⟩ := Finset.mem_erase.1 hw
    refine ⟨w, k3 w hw a h1 wa, k3 w hw b h2 wb, (Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_).symm, k1 hw, k3 a h1 b h2 ab⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    · rw [k2, Finset.card_eq_three.2 ⟨a, b, w, ab, wa.symm, wb.symm, rfl⟩]
  have dis : ∀ t ∈ crossingBases x A B, ∀ t' ∈ crossingBases x A B, t ≠ t' → Disjoint (P t) (P t') := fun t ht t' ht' n => Finset.disjoint_left.2 fun ⟨a, b⟩ h h' => by
    obtain ⟨w, w1, w2, w3, -, o⟩ := third ht h
    obtain ⟨w', w1', w2', w3', -⟩ := third ht' h'
    exact n (by rw [w3, w3', normal_unique hx (hx.ne_of_orth o) w1 w2 w1' w2'])
  have eq : crossings x A B = extras x A B ∪ (crossingBases x A B).biUnion P := by
    ext ⟨a, b⟩
    rw [Finset.mem_union, mem_extras, Finset.mem_biUnion]
    simp only [crossings, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨ha, hb⟩, o⟩
      by_cases k : Extra x A B a b
      · exact Or.inl ⟨ha, hb, k⟩
      · right
        have : ∃ w ∈ A ∪ B, Orth x w a ∧ Orth x w b := by by_contra k'; exact k ⟨o, k'⟩
        obtain ⟨w, hw, w1, w2⟩ := this
        rcases Finset.mem_union.1 hw with hw | hw
        · exact ⟨_, triple_mem hx ⟨orth_symm o, orth_symm w2, orth_symm w1⟩ (Or.inr ⟨hb, ha, hw⟩), mP.2 ⟨by simp, by simp, ha, hb⟩⟩
        · exact ⟨_, triple_mem hx ⟨o, orth_symm w1, orth_symm w2⟩ (Or.inl ⟨ha, hb, hw⟩), mP.2 ⟨by simp, by simp, ha, hb⟩⟩
    · rintro (⟨ha, hb, k⟩ | ⟨t, ht, k⟩)
      · exact ⟨⟨ha, hb⟩, k.1⟩
      · obtain ⟨-, -, -, -, -, o⟩ := third ht k
        exact ⟨⟨(mP.1 k).2.2.1, (mP.1 k).2.2.2⟩, o⟩
  rw [eq, Finset.card_union_of_disjoint, Finset.card_biUnion dis, Finset.sum_congr rfl c2, Finset.sum_const, smul_eq_mul, mul_comm]
  refine Finset.disjoint_left.2 fun ⟨a, b⟩ h h' => ?_
  obtain ⟨t, ht, k⟩ := Finset.mem_biUnion.1 h'
  obtain ⟨w, w1, w2, -, hw, -⟩ := third ht k
  exact (mem_extras.1 h).2.2.2 ⟨w, hw, w1, w2⟩

theorem crossings_mono {A' B' : Finset V} (hA : A' ⊆ A) (hB : B' ⊆ B) : crossings x A' B' ⊆ crossings x A B := fun e he => by
  simp only [crossings, Finset.mem_filter, Finset.mem_product] at he ⊢
  exact ⟨⟨hA he.1.1, hB he.1.2⟩, he.2⟩

theorem crossingBases_mono {A' B' : Finset V} (hA : A' ⊆ A) (hB : B' ⊆ B) : crossingBases x A' B' ⊆ crossingBases x A B := fun t ht => by
  simp only [crossingBases, Finset.mem_filter, Finset.mem_powersetCard] at ht ⊢
  obtain ⟨⟨h1, h2⟩, h3, ⟨a, ha, h4⟩, b, hb, h5⟩ := ht
  exact ⟨⟨h1.trans (Finset.union_subset_union hA hB), h2⟩, h3, ⟨a, ha, hA h4⟩, b, hb, hB h5⟩

/-- **A critical subsystem.** -/
theorem exists_setup (hx : IsRays x) (hd : Disjoint A B) (cA : A.card ≤ 16) (cB : B.card ≤ 16) (cAB : A.card + B.card ≤ 31) (hU : ∀ c, ¬IsColouring x (A ∪ B : Finset V) c) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, Setup x A' B' := by
  obtain ⟨W, hW, hmin⟩ := ((A ∪ B).powerset.filter fun W : Finset V => ∀ c, ¬IsColouring x (W : Set V) c).exists_min_image Finset.card ⟨(A ∪ B : Finset V), Finset.mem_filter.2 ⟨Finset.mem_powerset_self _, hU⟩⟩
  obtain ⟨hW, hWc⟩ := Finset.mem_filter.1 hW
  have hW := Finset.mem_powerset.1 hW
  have e : A ∩ W ∪ B ∩ W = W := by rw [← Finset.union_inter_distrib_right]; exact Finset.inter_eq_right.2 hW
  have a := Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := W))
  have b := Finset.card_le_card (Finset.inter_subset_left (s₁ := B) (s₂ := W))
  refine ⟨A ∩ W, Finset.inter_subset_left, B ∩ W, Finset.inter_subset_left, hx, hd.mono Finset.inter_subset_left Finset.inter_subset_left, by omega, by omega, by omega, by rwa [e], fun v hv => ?_⟩
  rw [e] at hv ⊢
  by_contra k
  push Not at k
  have := hmin (W.erase v) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ((Finset.erase_subset _ _).trans hW), k⟩)
  have := Finset.card_erase_lt_of_mem hv
  omega

end BalancedCuts
