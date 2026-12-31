import UnavoidablePairs.Statement
import UnavoidablePairs.Tests

/-! # What the tests at the ends of the case trees mean -/

open Classical

namespace UnavoidablePairs

open EightOutsiders (tb tb_eq force force_eq)

variable {V : Type}

/-- A family of colourings, seen from the numbers: `sp i` is the support of the vertex `i`, if it has one. -/
structure Fam (h : ℕ) (adj mr : ℕ → ℕ → Prop) (sp : ℕ → Option V) (Q : Set V) (F : Set (Set V)) (r : ℕ) : Prop where
  mem : ∀ i q, sp i = some q → q ∈ Q
  omits : ∀ X : Finset V, X.card ≤ r → ∃ c ∈ F, ∀ q ∈ X, q ∉ c
  hit : ∀ S, Safe adj mr S → ∀ c ∈ F, ∃ i < h, S.testBit i = true ∧ ∃ q, sp i = some q ∧ q ∈ c
  sup : ∀ i j, mr i j → ∃ q, sp i = some q
  same : ∀ i j, mr i j → sp i = sp j
  edge : ∀ i j q, adj i j → ¬mr i j → sp i = some q → sp j ≠ some q
  common : ∀ i j k q, i ≠ j → adj i k → adj j k → sp i = some q → sp j ≠ some q

/-- The supports of the vertices in `ex` are never selected. -/
def Never (sp : ℕ → Option V) (F : Set (Set V)) (ex : ℕ) : Prop := ∀ i q, ex.testBit i = true → sp i = some q → ∀ c ∈ F, q ∉ c

/-- The supports of `i` and `j` are not equal. -/
def Df (sp : ℕ → Option V) (i j : ℕ) : Prop := ∀ p q, sp i = some p → sp j = some q → p ≠ q

/-- The supports of `i` and `j` exist, are different, and form an unavoidable pair. -/
def Pr (sp : ℕ → Option V) (Q : Set V) (F : Set (Set V)) (i j : ℕ) : Prop :=
  ∃ p q, sp i = some p ∧ sp j = some q ∧ p ∈ Q ∧ q ∈ Q ∧ p ≠ q ∧ Unavoidable F p q

lemma Pr.symm {sp : ℕ → Option V} {Q : Set V} {F : Set (Set V)} {i j : ℕ} (h : Pr sp Q F i j) : Pr sp Q F j i := by
  obtain ⟨p, q, a, b, c, d, e, f⟩ := h
  exact ⟨q, p, b, a, d, c, e.symm, fun c hc => (f c hc).symm⟩

lemma never_zero {sp : ℕ → Option V} {F : Set (Set V)} : Never sp F 0 := by intro i q h; simp at h

lemma mem_nine {i : ℕ} : i ∈ nine ↔ i < 9 := by
  simp only [nine, List.mem_cons, List.not_mem_nil, or_false]; omega

lemma mem_els {ex S i : ℕ} : i ∈ els ex S ↔ i < 9 ∧ S.testBit i = true ∧ ex.testBit i = false := by
  simp only [els, List.mem_filter, mem_nine, tb_eq, Bool.and_eq_true, Bool.not_eq_true']

lemma forceB_eq (n : ℕ) (k : ℕ → Bool) : forceB n k = k n := by cases n <;> rfl

section
variable {h r T0 : ℕ} {vs : List ℕ} {adj mr : ℕ → ℕ → Prop} {sp : ℕ → Option V} {Q : Set V} {F : Set (Set V)} {A N M : ℕ} {SL : List ℕ}
variable (H : Sem h T0 adj mr) (hv : ∀ i, i ∈ vs ↔ i < h) (hF : Fam h adj mr sp Q F r) (hS : State adj mr A N M SL)
include H hv hF hS

omit hv in
lemma small_false {ex : ℕ} (hex : Never sp F ex) (hs : small ex r SL = true) : False := by
  simp only [small, List.any_eq_true, Nat.ble_eq] at hs
  obtain ⟨S, hSL, hle⟩ := hs
  obtain ⟨c, hc, ho⟩ := hF.omits ((els ex S).filterMap sp).toFinset
    ((List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans hle))
  obtain ⟨i, hi, hiS, q, hq, hqc⟩ := hF.hit S (hS.safe S hSL) c hc
  have h9 := H.h9
  cases e : ex.testBit i
  · exact ho q (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨i, mem_els.2 ⟨by omega, hiS, e⟩, hq⟩)) hqc
  · exact hex i q e hq c hc hqc

omit hv in
lemma pair_sound (hr : 1 ≤ r) {ex S i j : ℕ} (hex : Never sp F ex) (hSL : S ∈ SL) (he : els ex S = [i, j]) : Pr sp Q F i j := by
  have h9 := H.h9
  have key : ∀ c ∈ F, ∃ k ∈ [i, j], ∃ q, sp k = some q ∧ q ∈ c := by
    intro c hc
    obtain ⟨k, hk, hkS, q, hq, hqc⟩ := hF.hit S (hS.safe S hSL) c hc
    cases e : ex.testBit k
    · exact ⟨k, he ▸ mem_els.2 ⟨by omega, hkS, e⟩, q, hq, hqc⟩
    · exact absurd hqc (hex k q e hq c hc)
  have one : ∀ i, ∃ c ∈ F, ∀ q, sp i = some q → q ∉ c := by
    intro i
    obtain ⟨c, hc, ho⟩ := hF.omits (sp i).toFinset ((by cases sp i <;> simp : (sp i).toFinset.card ≤ 1).trans hr)
    exact ⟨c, hc, fun q hq => ho q (by simp [hq])⟩
  have k1 : ∃ q, sp j = some q := by
    obtain ⟨c, hc, ho⟩ := one i
    obtain ⟨k, hk, q, hq, hqc⟩ := key c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact absurd hqc (ho q hq)
    · exact ⟨q, hq⟩
  have k2 : ∃ q, sp i = some q := by
    obtain ⟨c, hc, ho⟩ := one j
    obtain ⟨k, hk, q, hq, hqc⟩ := key c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact ⟨q, hq⟩
    · exact absurd hqc (ho q hq)
  obtain ⟨q, hq⟩ := k1
  obtain ⟨p, hp⟩ := k2
  have un : Unavoidable F p q := by
    intro c hc
    obtain ⟨k, hk, q', hq', hqc⟩ := key c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · rw [hp] at hq'; cases hq'; exact .inl hqc
    · rw [hq] at hq'; cases hq'; exact .inr hqc
  refine ⟨p, q, hp, hq, hF.mem _ _ hp, hF.mem _ _ hq, ?_, un⟩
  rintro rfl
  obtain ⟨c, hc, ho⟩ := one i
  rcases un c hc with h | h <;> exact ho p hp h

omit hv in
lemma pairs_sound (hr : 1 ≤ r) {ex : ℕ} (hex : Never sp F ex) {p : ℕ × ℕ} (hp : p ∈ pairs ex SL) : Pr sp Q F p.1 p.2 ∧ p.1 < 16 ∧ p.2 < 16 := by
  simp only [pairs, List.mem_filterMap] at hp
  obtain ⟨S, hSL, hp⟩ := hp
  split at hp
  · rename_i i j he
    cases hp
    have hi : i ∈ els ex S := by rw [he]; simp
    have hj : j ∈ els ex S := by rw [he]; simp
    have := (mem_els.1 hi).1
    have := (mem_els.1 hj).1
    exact ⟨pair_sound H hF hS hr hex hSL he, by omega, by omega⟩
  · cases hp

omit hF in
lemma part_same (hF : Fam h adj mr sp Q F r) {i a : ℕ} (ha : a ∈ part vs M i) : a = i ∨ mr i a := by
  simp only [part, List.mem_cons, List.mem_filter, hv] at ha
  rcases ha with rfl | ⟨h1, h2⟩
  · exact .inl rfl
  · exact .inr (hS.mat _ _ (H.lt16 h1) h2)

lemma conf_sound {i j : ℕ} (hj : j < h) (hc : conf vs A M i j = true) : Df sp i j := by
  simp only [conf, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', meet_row] at hc
  obtain ⟨a, ha, b, hb, hab, hc⟩ := hc
  have ea : sp a = sp i := (part_same H hv hS hF ha).elim (fun h => by rw [h]) fun h => (hF.same _ _ h).symm
  have eb : sp b = sp j := (part_same H hv hS hF hb).elim (fun h => by rw [h]) fun h => (hF.same _ _ h).symm
  have ne : a ≠ b := by
    rintro rfl
    rw [Nat.beq_refl] at hab; cases hab
  rintro p _ hp hq rfl
  rw [← ea] at hp
  rw [← eb] at hq
  rcases hc with ⟨h1, h2⟩ | ⟨y, hy, h1, h2⟩
  · have hb16 : b < 16 := (part_same H hv hS hF hb).elim (fun h => by rw [h]; exact H.lt16 hj) fun h => H.lt16 (H.lt' (H.madj _ _ h))
    exact hF.edge a b p (hS.edge _ _ hb16 h1) (fun h => by rw [hS.all _ _ h] at h2; cases h2) hp hq
  · exact hF.common a b y p ne (hS.edge _ _ hy h1) (hS.edge _ _ hy h2) hp hq

omit H hv hF hS in
lemma bit_or {A i j a b : ℕ} (hj : j < 16) (hb : b < 16) : bit (Nat.lor A (pw (Nat.add (Nat.mul 16 i) j))) a b = true ↔ bit A a b = true ∨ (a = i ∧ b = j) := by
  change bit (A ||| (1 <<< (16 * i + j))) a b = true ↔ _
  simp only [bit_eq, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · exact .inl h
    · right; omega
  · rintro (h | ⟨rfl, rfl⟩)
    · exact .inl h
    · exact .inr rfl

omit H hv hF hS in
lemma table_sound {cf : ℕ → ℕ → Bool} : ∀ (l : List (ℕ × ℕ)) (t : ℕ), (∀ p ∈ l, p.2 < 16) → ∀ i j, j < 16 → bit (table cf l t) i j = true →
    bit t i j = true ∨ ((i, j) ∈ l ∧ cf i j = true)
  | [], t, _, i, j, _, h => .inl h
  | p :: l, t, hl, i, j, hj, h => by
    rw [table, force_eq] at h
    cases e : cf p.1 p.2
    · rw [e, Bool.cond_false] at h
      exact (table_sound l t (fun q hq => hl q (List.mem_cons_of_mem _ hq)) i j hj h).imp id fun h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩
    · rw [e, Bool.cond_true] at h
      rcases table_sound l _ (fun q hq => hl q (List.mem_cons_of_mem _ hq)) i j hj h with h | h
      · rcases (bit_or (hl p List.mem_cons_self) hj).1 h with h | ⟨rfl, rfl⟩
        · exact .inl h
        · exact .inr ⟨List.mem_cons_self, e⟩
      · exact .inr ⟨List.mem_cons_of_mem _ h.1, h.2⟩

lemma confT_sound {i j : ℕ} (hj : j < 16) (hc : bit (confT vs A M) i j = true) : Df sp i j := by
  have hm : ∀ p ∈ vs.flatMap fun i => (vs.filter fun j => !i.beq j).map fun j => (i, j), p.2 < h := by
    intro p hp
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, hv] at hp
    obtain ⟨a, _, b, hb, rfl⟩ := hp
    exact hb.1
  rcases table_sound _ _ (fun p hp => H.lt16 (hm p hp)) i j hj hc with h | h
  · rw [bit_eq] at h; simp at h
  · exact conf_sound H hv hF hS (hm _ h.1) h.2

omit H hv hF hS in
lemma addP_sound : ∀ (l : List (ℕ × ℕ)) (C : ℕ), (∀ p ∈ l, p.1 < 16 ∧ p.2 < 16) → ∀ i j, j < 16 → bit (addP l C) i j = true →
    bit C i j = true ∨ (i, j) ∈ l ∨ (j, i) ∈ l
  | [], C, _, i, j, _, h => .inl h
  | p :: l, C, hl, i, j, hj, h => by
    rw [addP, force_eq] at h
    have hp := hl p List.mem_cons_self
    rcases addP_sound l _ (fun q hq => hl q (List.mem_cons_of_mem _ hq)) i j hj h with h | h | h
    · rcases (bit_add hp.1 hp.2 hj).1 h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl h
      · exact .inr (.inl List.mem_cons_self)
      · exact .inr (.inr List.mem_cons_self)
    · exact .inr (.inl (List.mem_cons_of_mem _ h))
    · exact .inr (.inr (List.mem_cons_of_mem _ h))

lemma withD_sound (hr : 1 ≤ r) {ex : ℕ} (hex : Never sp F ex) {k : (ℕ → ℕ → Bool) → Bool} (hk : withD (confT vs A M) ex SL k = true) :
    ∃ d : ℕ → ℕ → Bool, (∀ i j, j < 16 → d i j = true → Df sp i j) ∧ k d = true := by
  rw [withD, forceB_eq] at hk
  refine ⟨_, fun i j hj h => ?_, hk⟩
  have key : ∀ i j, (i, j) ∈ pairs ex SL → Df sp i j := by
    intro i j hij
    obtain ⟨⟨p, q, hp, hq, _, _, hne, _⟩, _⟩ := pairs_sound H hF hS hr hex hij
    intro p' q' h1 h2
    rw [hp] at h1; rw [hq] at h2
    cases h1; cases h2; exact hne
  rcases addP_sound _ _ (fun p hp => (pairs_sound H hF hS hr hex hp).2) i j hj h with h | h | h
  · exact confT_sound H hv hF hS hj h
  · exact key _ _ h
  · exact fun p q hp hq e => key _ _ h q p hq hp e.symm

omit H hv hF hS in
lemma pick_sound {α : Type} {r : α → α → Bool} : ∀ (n : ℕ) (l acc : List α), acc.Pairwise (fun x y => r x y = true) → pick r n l acc = true →
    ∃ L : List α, L.length = n + acc.length ∧ (∀ x ∈ L, x ∈ l ∨ x ∈ acc) ∧ L.Pairwise fun x y => r x y = true
  | 0, l, acc, ha, _ => ⟨acc, by simp, fun x hx => .inr hx, ha⟩
  | n + 1, [], acc, _, h => absurd h (by simp [pick])
  | n + 1, p :: l, acc, ha, h => by
    rw [pick, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h
    rcases h with ⟨h1, h2⟩ | h
    · obtain ⟨L, a, b, c⟩ := pick_sound n l (p :: acc) (List.pairwise_cons.2 ⟨h1, ha⟩) h2
      refine ⟨L, by rw [a, List.length_cons]; omega, fun x hx => ?_, c⟩
      rcases b x hx with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inl List.mem_cons_self
        · exact .inr h
    · obtain ⟨L, a, b, c⟩ := pick_sound (n + 1) l acc ha h
      exact ⟨L, a, fun x hx => (b x hx).imp (List.mem_cons_of_mem _) id, c⟩

omit H hv hF hS in
lemma le_encard {α : Type} {S : Set α} {L : List α} (hn : L.Nodup) (hL : ∀ x ∈ L, x ∈ S) : (L.length : ℕ∞) ≤ S.encard := by
  rw [← List.toFinset_card_of_nodup hn, ← Set.encard_coe_eq_coe_finsetCard]
  exact Set.encard_le_encard fun x hx => hL x (by simpa using hx)

omit H hv hF hS in
/-- Pairs of numbers that are pairwise different as pairs of supports. -/
lemma count_pairs {d : ℕ → ℕ → Bool} (hd : ∀ i j, j < 16 → d i j = true → Df sp i j) : ∀ L : List (ℕ × ℕ),
    (∀ p ∈ L, Pr sp Q F p.1 p.2 ∧ p.1 < 16 ∧ p.2 < 16) → L.Pairwise (fun p q => dif d p q = true) →
    ∃ L' : List (Sym2 V), L'.length = L.length ∧ L'.Nodup ∧ ∀ x ∈ L', x ∈ unavoidablePairs Q F ∧ ∃ p ∈ L, ∃ a b, sp p.1 = some a ∧ sp p.2 = some b ∧ x = s(a, b)
  | [], _, _ => ⟨[], rfl, List.nodup_nil, by simp⟩
  | p :: L, h1, h2 => by
    rw [List.pairwise_cons] at h2
    obtain ⟨L', a1, a2, a3⟩ := count_pairs hd L (fun q hq => h1 q (List.mem_cons_of_mem _ hq)) h2.2
    obtain ⟨⟨a, b, ha, hb, aQ, bQ, ne, un⟩, _, _⟩ := h1 p List.mem_cons_self
    refine ⟨s(a, b) :: L', by simp [a1], List.nodup_cons.2 ⟨fun hm => ?_, a2⟩, fun x hx => ?_⟩
    · obtain ⟨_, q, hq, a', b', ha', hb', e⟩ := a3 _ hm
      have hq' := h1 q (List.mem_cons_of_mem _ hq)
      have := h2.1 q hq
      simp only [dif, Bool.and_eq_true, Bool.or_eq_true] at this
      rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases this.1 with h | h
        · exact hd _ _ hq'.2.1 h _ _ ha ha' rfl
        · exact hd _ _ hq'.2.2 h _ _ hb hb' rfl
      · rcases this.2 with h | h
        · exact hd _ _ hq'.2.2 h _ _ ha hb' rfl
        · exact hd _ _ hq'.2.1 h _ _ hb ha' rfl
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨⟨a, aQ, b, bQ, ne, un, rfl⟩, p, List.mem_cons_self, a, b, ha, hb, rfl⟩
      · obtain ⟨h, q, hq, h'⟩ := a3 x hx
        exact ⟨h, q, List.mem_cons_of_mem _ hq, h'⟩

omit H hv hF hS in
lemma enough_sound {d : ℕ → ℕ → Bool} (hd : ∀ i j, j < 16 → d i j = true → Df sp i j) {n : ℕ} {Ps : List (ℕ × ℕ)}
    (hP : ∀ p ∈ Ps, Pr sp Q F p.1 p.2 ∧ p.1 < 16 ∧ p.2 < 16) (he : enough d n Ps = true) : (n : ℕ∞) ≤ (unavoidablePairs Q F).encard := by
  obtain ⟨L, a, b, c⟩ := pick_sound n Ps [] List.Pairwise.nil he
  obtain ⟨L', a1, a2, a3⟩ := count_pairs hd L (fun p hp => hP p ((b p hp).resolve_right (by simp))) c
  have := le_encard a2 fun x hx => (a3 x hx).1
  rwa [a1, a, List.length_nil, add_zero] at this

omit H hv hF hS in
lemma two_of {p q : ℕ × ℕ} (hp : Pr sp Q F p.1 p.2) (hq : Pr sp Q F q.1 q.2) (h1 : Df sp p.1 q.1) (h2 : Df sp p.1 q.2) (h3 : Df sp p.2 q.1)
    (h4 : Df sp p.2 q.2) : TwoDisjoint Q F := by
  obtain ⟨a, b, ha, hb, aQ, bQ, ne, un⟩ := hp
  obtain ⟨a', b', ha', hb', aQ', bQ', ne', un'⟩ := hq
  exact ⟨a, aQ, b, bQ, a', aQ', b', bQ', ne, ne', h1 _ _ ha ha', h2 _ _ ha hb', h3 _ _ hb ha', h4 _ _ hb hb', un, un'⟩

omit H hv hF hS in
lemma disj_sound {d : ℕ → ℕ → Bool} (hd : ∀ i j, j < 16 → d i j = true → Df sp i j) {Ps : List (ℕ × ℕ)}
    (hP : ∀ p ∈ Ps, Pr sp Q F p.1 p.2 ∧ p.1 < 16 ∧ p.2 < 16) (he : disj d Ps = true) : TwoDisjoint Q F := by
  have hQ : ∀ p ∈ Ps ++ Ps.map Prod.swap, Pr sp Q F p.1 p.2 ∧ p.1 < 16 ∧ p.2 < 16 := by
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hP p hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact ⟨(hP q hq).1.symm, (hP q hq).2.2, (hP q hq).2.1⟩
  simp only [disj, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at he
  rcases he with ⟨p, hp, q, hq, ⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨p, hp, q, hq, ⟨⟨h1, h2⟩, h3⟩, q', hq', ⟨e, h4⟩, h5⟩
  · have a := hP p hp
    have b := hP q hq
    exact two_of a.1 b.1 (hd _ _ b.2.1 h1) (hd _ _ b.2.2 h2) (hd _ _ b.2.1 h3) (hd _ _ b.2.2 h4)
  · have a := hQ p hp
    have b := hQ q hq
    have b' := hQ q' hq'
    have e := Nat.eq_of_beq_eq_true e
    have h1 := hd _ _ b.2.1 h1
    have h2 := hd _ _ b.2.2 h2
    have h3 := hd _ _ b.2.1 h3
    have h4 := hd _ _ b'.2.2 h4
    have h5 := hd _ _ b'.2.2 h5
    by_cases h : Df sp p.2 q.2
    · exact two_of a.1 b.1 h1 h2 h3 h
    · have : ∃ u, sp p.2 = some u ∧ sp q.2 = some u := by
        by_contra hc
        exact h fun u v hu hv e => hc ⟨u, hu, e ▸ hv⟩
      obtain ⟨u, hu, hw⟩ := this
      rw [← e] at h1 h3
      exact two_of a.1 b'.1 h1 h4 h3 fun y y' hy hy' eq => h5 u y' hw hy' (by rw [hu] at hy; cases hy; exact eq)

end

end UnavoidablePairs
