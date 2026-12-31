import UnavoidablePairs.Ends

/-! # What `goal9` proves -/

open Classical

namespace UnavoidablePairs

open EightOutsiders (tb tb_eq force force_eq)

variable {V : Type}

/-- What a true test `goal9` says about nine outsiders and a family that omits any two vertices. -/
structure Good9 (adj mr : ℕ → ℕ → Prop) (sp : ℕ → Option V) (F : Set (Set V)) : Prop where
  support : ∀ i < 9, ∃ q, sp i = some q ∧ ∃ c ∈ F, q ∈ c
  six : ∃ L : List ℕ, L.length = 6 ∧ (∀ i ∈ L, i < 9) ∧ L.Pairwise (Df sp)
  touch : ∀ i j, mr i j → ∃ a b c, adj a b ∧ adj a c ∧ adj b c ∧ (a = i ∨ a = j)
  tri : ∃ L : List (ℕ × ℕ × ℕ), L.Nodup ∧ (∀ t, t ∈ L ↔ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ adj t.1 t.2.1 ∧ adj t.1 t.2.2 ∧ adj t.2.1 t.2.2) ∧
    (L.length = 3 ∨ L.length = 4) ∧ (L.length = 3 → ∀ i < 9, ∀ j < 9, i ≠ j → ¬mr i j → Df sp i j)

lemma tris_nodup {vs : List ℕ} (hn : vs.Nodup) (A : ℕ) : (tris vs A).Nodup := by
  have key : ∀ i j, ∀ t ∈ (bif Nat.ble j i || !bit A i j then [] else
      vs.filterMap fun k => bif Nat.ble k j || !bit A i k || !bit A j k then none else some (i, j, k)), t.1 = i ∧ t.2.1 = j := by
    intro i j t ht
    cases e : (Nat.ble j i || !bit A i j)
    · rw [e, Bool.cond_false] at ht
      obtain ⟨k, _, hk⟩ := List.mem_filterMap.1 ht
      cases e' : (Nat.ble k j || !bit A i k || !bit A j k)
      · rw [e', Bool.cond_false] at hk; cases hk; exact ⟨rfl, rfl⟩
      · rw [e', Bool.cond_true] at hk; cases hk
    · rw [e, Bool.cond_true] at ht; cases ht
  rw [tris, List.nodup_flatMap]
  refine ⟨fun i _ => ?_, hn.imp fun {i i'} hii => ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun j _ => ?_, hn.imp fun {j j'} hjj => ?_⟩
    · cases e : (Nat.ble j i || !bit A i j)
      · rw [Bool.cond_false]
        refine hn.filterMap ?_
        intro k k' t h1 h2
        rw [Option.mem_def] at h1 h2
        cases e1 : (Nat.ble k j || !bit A i k || !bit A j k) <;> cases e2 : (Nat.ble k' j || !bit A i k' || !bit A j k') <;> rw [e1] at h1 <;> rw [e2] at h2
        · simp only [Bool.cond_false, Option.some.injEq] at h1 h2
          rw [← h2] at h1
          simpa using h1
        all_goals simp at h1 h2
      · rw [Bool.cond_true]; exact List.nodup_nil
    · intro t h1 h2
      exact hjj ((key i j t h1).2.symm.trans (key i j' t h2).2)
  · intro t h1 h2
    obtain ⟨j, _, h1⟩ := List.mem_flatMap.1 h1
    obtain ⟨j', _, h2⟩ := List.mem_flatMap.1 h2
    exact hii ((key i j t h1).1.symm.trans (key i' j' t h2).1)

lemma skip_off {i j : ℕ} {x : Bool} : (Nat.ble j i || !x) = false ↔ i < j ∧ x = true := by
  rw [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.eq_false_iff, Ne, Nat.ble_eq, not_le]

section
variable {T0 : ℕ} {vs : List ℕ} {adj mr : ℕ → ℕ → Prop} {sp : ℕ → Option V} {Q : Set V} {F : Set (Set V)} {A N M : ℕ} {SL : List ℕ}
variable (H : Sem 9 T0 adj mr) (hv : ∀ i, i ∈ vs ↔ i < 9) (hS : State adj mr A N M SL)
include H hv hS

lemma mem_tris (hf : full vs A N = true) (t : ℕ × ℕ × ℕ) :
    t ∈ tris vs A ↔ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ adj t.1 t.2.1 ∧ adj t.1 t.2.2 ∧ adj t.2.1 t.2.2 := by
  obtain ⟨i, j, k⟩ := t
  have hb := fun {i j : ℕ} (hi : i < 9) (hj : j < 9) => full_iff H hv hS hf hi hj
  simp only [tris, List.mem_flatMap, hv]
  constructor
  · rintro ⟨i', hi', j', hj', h⟩
    cases e : (Nat.ble j' i' || !bit A i' j')
    · rw [e, Bool.cond_false] at h
      obtain ⟨k', hk', h⟩ := List.mem_filterMap.1 h
      rw [hv] at hk'
      cases e' : (Nat.ble k' j' || !bit A i' k' || !bit A j' k')
      · rw [e', Bool.cond_false] at h
        cases h
        rw [Bool.or_eq_false_iff, Bool.not_eq_false', skip_off, hb hi' hk', hb hj' hk'] at e'
        rw [skip_off, hb hi' hj'] at e
        exact ⟨e.1, e'.1.1, e.2, e'.1.2, e'.2⟩
      · rw [e', Bool.cond_true] at h; cases h
    · rw [e, Bool.cond_true] at h; cases h
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hi := H.lt _ _ h3
    have hj := H.lt' h3
    have hk := H.lt' h4
    refine ⟨i, hi, j, hj, ?_⟩
    have e : (Nat.ble j i || !bit A i j) = false := by
      rw [Bool.or_eq_false_iff]
      exact ⟨by rw [Bool.eq_false_iff, Ne, Nat.ble_eq]; exact not_le.2 h1, by rw [(hb hi hj).2 h3]; rfl⟩
    rw [e, Bool.cond_false]
    refine List.mem_filterMap.2 ⟨k, (hv k).2 hk, ?_⟩
    have e' : (Nat.ble k j || !bit A i k || !bit A j k) = false := by
      rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff]
      exact ⟨⟨by rw [Bool.eq_false_iff, Ne, Nat.ble_eq]; exact not_le.2 h2, by rw [(hb hi hk).2 h4]; rfl⟩, by rw [(hb hj hk).2 h5]; rfl⟩
    rw [e', Bool.cond_false]

variable (hF : Fam 9 adj mr sp Q F 2)
include hF

omit hv in
/-- The members of a safe set of at most three vertices: each support exists and is selected in some member of the family; they are different. -/
lemma three_sound {S : ℕ} (hSL : S ∈ SL) (h3 : (els 0 S).length ≤ 3) {a : ℕ} (ha9 : a < 9) (ha : S.testBit a = true) :
    (∃ q, sp a = some q ∧ ∃ c ∈ F, q ∈ c) ∧ ∀ b < 9, b ≠ a → S.testBit b = true → Df sp a b := by
  have me : ∀ {i}, i < 9 → S.testBit i = true → i ∈ els 0 S := fun h1 h2 => mem_els.2 ⟨h1, h2, by simp⟩
  have key : ∀ l : List ℕ, l.length ≤ 2 → ∃ c ∈ F, ∃ i < 9, S.testBit i = true ∧ i ∉ l ∧ ∃ q, sp i = some q ∧ q ∈ c ∧ ∀ j ∈ l, sp j ≠ some q := by
    intro l hl
    obtain ⟨c, hc, ho⟩ := hF.omits (l.filterMap sp).toFinset ((List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans hl))
    obtain ⟨i, hi, hiS, q, hq, hqc⟩ := hF.hit S (hS.safe S hSL) c hc
    have hno : ∀ j ∈ l, sp j ≠ some q := fun j hj hq' => ho q (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨j, hj, hq'⟩)) hqc
    exact ⟨c, hc, i, hi, hiS, fun hm => hno i hm hq, q, hq, hqc, hno⟩
  have two : ((els 0 S).erase a).length ≤ 2 := by
    rw [List.length_erase_of_mem (me ha9 ha)]; omega
  refine ⟨?_, fun b hb9 hba hb p q hp hq e => ?_⟩
  · obtain ⟨c, hc, i, hi, hiS, hn, q, hq, hqc, _⟩ := key _ two
    have : i = a := by
      by_contra hne
      exact hn ((List.mem_erase_of_ne hne).2 (me hi hiS))
    subst this
    exact ⟨q, hq, c, hc, hqc⟩
  · subst e
    -- omit all but `b`; then `a` or `b` is hit, but `a` has the support of `b`
    have hbm : b ∈ (els 0 S).erase a := (List.mem_erase_of_ne hba).2 (me hb9 hb)
    obtain ⟨c, hc, i, hi, hiS, hn, q, hq', hqc, hno⟩ := key ((els 0 S).erase a) two
    have : i = a := by
      by_contra hne
      exact hn ((List.mem_erase_of_ne hne).2 (me hi hiS))
    subst this
    exact hno b hbm (by rw [hq, ← hp, hq'])

lemma D9_sound (h3 : ∀ S ∈ SL, (els 0 S).length ≤ 3) {i j : ℕ} (hj : j < 9) (hd : D9 vs M (confT vs A M) SL i j = true) (hi : i < 9) : Df sp i j := by
  rw [D9, Bool.or_eq_true] at hd
  rcases hd with hd | hd
  · exact confT_sound H hv hF hS (H.lt16 hj) hd
  · simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', tb_eq] at hd
    obtain ⟨a, ha, b, hb, hab, S, hSL, ha', hb'⟩ := hd
    have lt : ∀ {i a}, i < 9 → a ∈ part vs M i → a < 9 ∧ sp a = sp i := fun hi ha =>
      (part_same H hv hS hF ha).elim (fun h => by subst h; exact ⟨hi, rfl⟩) fun h => ⟨H.lt' (H.madj _ _ h), (hF.same _ _ h).symm⟩
    have ne : b ≠ a := by rintro rfl; rw [Nat.beq_refl] at hab; cases hab
    have := (three_sound H hS hF hSL (h3 S hSL) (lt hi ha).1 ha').2 b (lt hj hb).1 ne hb'
    intro p q hp hq
    exact this p q (by rw [(lt hi ha).2, hp]) (by rw [(lt hj hb).2, hq])

theorem goal9_sound (hn : vs.Nodup) (hg : goal9 vs A N M SL = true) : Good9 adj mr sp F := by
  rw [goal9, Bool.or_eq_true] at hg
  replace hg := hg.resolve_left fun hs => small_false H hF hS never_zero hs
  simp only [Bool.and_eq_true, forceB_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨hf, h3⟩, t3⟩, t4⟩, hsup⟩, htouch⟩, hpick, hdist⟩ := hg
  have h3 : ∀ S ∈ SL, (els 0 S).length ≤ 3 := fun S hSL => Nat.le_of_ble_eq_true (List.all_eq_true.1 h3 S hSL)
  have t3 := Nat.le_of_ble_eq_true t3
  have t4 := Nat.le_of_ble_eq_true t4
  refine ⟨fun i hi => ?_, ?_, fun i j hij => ?_, tris vs A, tris_nodup hn A, mem_tris H hv hS hf, by omega, fun hl i hi j hj hij hm => ?_⟩
  · rw [List.all_eq_true] at hsup
    have := hsup i ((hv i).2 hi)
    simp only [List.any_eq_true, tb_eq] at this
    obtain ⟨a, ha, S, hSL, haS⟩ := this
    rcases part_same H hv hS hF ha with rfl | h
    · exact (three_sound H hS hF hSL (h3 S hSL) hi haS).1
    · rw [hF.same _ _ h]
      exact (three_sound H hS hF hSL (h3 S hSL) (H.lt' (H.madj _ _ h)) haS).1
  · obtain ⟨L, a, b, c⟩ := pick_sound 6 vs [] List.Pairwise.nil hpick
    have b' : ∀ x ∈ L, x < 9 := fun x hx => (hv x).1 ((b x hx).resolve_right (by simp))
    exact ⟨L, by simpa using a, b', c.imp_of_mem fun {x y} hx hy h => D9_sound H hv hS hF h3 (b' y hy) h (b' x hx)⟩
  · simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', hv, List.any_eq_true] at htouch
    rcases htouch i (H.lt _ _ (H.madj _ _ hij)) j (H.lt' (H.madj _ _ hij)) with h | ⟨a, ha, t, ht, h⟩
    · rw [hS.all _ _ hij] at h; cases h
    · have haij : a = i ∨ a = j := (part_same H hv hS hF ha).imp id fun h => H.mfun _ _ _ h hij
      obtain ⟨_, _, h1, h2, h3⟩ := (mem_tris H hv hS hf t).1 ht
      rcases h with (h | h) | h
      · have e := Nat.eq_of_beq_eq_true h
        exact ⟨t.1, t.2.1, t.2.2, h1, h2, h3, by rw [e]; exact haij⟩
      · have e := Nat.eq_of_beq_eq_true h
        exact ⟨t.2.1, t.1, t.2.2, H.symm _ _ h1, h3, h2, by rw [e]; exact haij⟩
      · have e := Nat.eq_of_beq_eq_true h
        exact ⟨t.2.2, t.1, t.2.1, H.symm _ _ h2, H.symm _ _ h3, h1, by rw [e]; exact haij⟩
  · rw [Bool.or_eq_true, Nat.ble_eq] at hdist
    have hdist := hdist.resolve_left (by omega)
    simp only [List.all_eq_true, Bool.or_eq_true, hv, Nat.ble_eq] at hdist
    have key : ∀ i j, i < j → j < 9 → ¬mr i j → Df sp i j := by
      intro i j hij hj hm
      rcases hdist i (hij.trans hj) j hj with (h | h) | h
      · omega
      · exact absurd (hS.mat _ _ (H.lt16 hj) h) hm
      · exact D9_sound H hv hS hF h3 hj h (hij.trans hj)
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h hj hm
    · exact fun p q hp hq e => key j i h hi (fun h => hm (H.msymm _ _ h)) q p hq hp e.symm

/-- Three omissions are not all needed: no family omits any three vertices. -/
theorem goal9_three (hF' : Fam 9 adj mr sp Q F 3) (hg : goal9 vs A N M SL = true) : False := by
  rw [goal9, Bool.or_eq_true] at hg
  replace hg := hg.resolve_left fun hs => small_false H hF hS never_zero hs
  simp only [Bool.and_eq_true, forceB_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨hf, h3⟩, t3⟩, t4⟩, hsup⟩, htouch⟩, hpick, hdist⟩ := hg
  rw [List.all_eq_true] at hsup
  have := hsup 0 ((hv 0).2 (by norm_num))
  simp only [List.any_eq_true] at this
  obtain ⟨a, ha, S, hSL, haS⟩ := this
  exact small_false H hF' hS never_zero (List.any_eq_true.2 ⟨S, hSL, List.all_eq_true.1 h3 S hSL⟩)

end

end UnavoidablePairs
