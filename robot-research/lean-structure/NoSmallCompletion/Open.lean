import NoSmallCompletion.Conf

/-! # No triangle of outside rays -/

open NineTriples

namespace NoSmallCompletion.Conf

variable {W : Type} {C : Conf W}

/-- `n` names suffice for a set of at most `n` elements. -/
lemma names [DecidableEq W] [Nonempty W] (n : ℕ) (t : Finset W) (h : t.card ≤ n) : ∃ L : Fin n → W, ∀ w ∈ t, ∃ i, L i = w := by
  classical
  refine ⟨fun i => if h : i.val < t.card then (t.equivFin.symm ⟨i, h⟩ : W) else Classical.arbitrary W, fun w hw => ?_⟩
  refine ⟨⟨(t.equivFin ⟨w, hw⟩).val, (t.equivFin ⟨w, hw⟩).isLt.trans_le h⟩, ?_⟩
  simp

lemma cov [Fintype W] [DecidableEq W] (h5 : Fintype.card W ≤ 5) (s : Finset W) (hs : s.Nonempty) (n : ℕ) (hn : 5 ≤ s.card + n) :
    ∃ L : Fin n → W, ∀ w, w ∈ s ∨ ∃ i, L i = w := by
  haveI : Nonempty W := ⟨hs.choose⟩
  obtain ⟨L, hL⟩ := names n sᶜ (by rw [Finset.card_compl]; omega)
  exact ⟨L, fun w => (em (w ∈ s)).imp_right fun h => hL w (Finset.mem_compl.2 h)⟩

lemma f6none (o p : Option (Fin 22)) : ∃ c ∈ cs, ht o c = true ∧ ht p c = true := by
  obtain ⟨c, hc, h⟩ := get (f6 none o p)
  have k : ∀ o, wx none o = false := fun o => by cases o <;> rfl
  simp only [k, zr, Bool.true_and, Bool.false_or, Bool.and_eq_true] at h
  exact ⟨c, hc, h⟩

lemma ht_some {o : Option (Fin 22)} {e : Fin 22} {c : ℕ} (h : ht o c = true) (ho : o = some e) : c.testBit (ae e) = true ∨ c.testBit (be e) = true := by
  rw [ho] at h; simpa [ht] using h

section star

variable (noT : ∀ u v w, C.H u v → C.H u w → C.H v w → False)
include noT

/-- All bases with one old ray contain `j`: `j` gets 0, its mates get the opposite of the old ray. -/
lemma starCore {j : W} (leaf : ∀ u b, C.H u j → C.S u b → C.S j b → C.Sml u) (all : ∀ u v b, C.H u v → C.S u b → C.S v b → u = j ∨ v = j)
    {c : ℕ} (hc : c ∈ cs) (nd : ∀ w e, C.ed w = some e → (e = 3 ∨ ∃ u b, C.H w u ∧ C.H u j ∧ C.S u b ∧ C.S j b ∧ c.testBit b = false) →
      c.testBit (ae e) = true ∨ c.testBit (be e) = true) : C.Ex := by
  refine ext hc (fun u => ∃ b, C.H u j ∧ C.S u b ∧ C.S j b ∧ c.testBit b = false) ?_ ?_ ?_ ?_ ?_
  · rintro u v ⟨b, h1, -⟩ ⟨b', h2, -⟩ h
    exact noT u v j h h1 h2
  · rintro u a ⟨b, h1, h2, h3, h4⟩ ha
    obtain ⟨s, hs⟩ := leaf u b h1 h2 h3
    have : a = b := Option.some.inj (((hs a).1 ha).symm.trans ((hs b).1 h2))
    rw [this]; exact h4
  · exact fun u v w h1 h2 h3 => (noT u v w h1 h2 h3).elim
  · intro u v a h h1 h2
    by_cases k : c.testBit a = true
    · exact Or.inl k
    have k : c.testBit a = false := by simpa using k
    rcases all u v a h h1 h2 with e | e
    · subst e; exact Or.inr (Or.inr ⟨a, C.sym h, h2, h1, k⟩)
    · subst e; exact Or.inr (Or.inl ⟨a, h, h1, h2, k⟩)
  · rintro w e he - (h | ⟨u, hu, b, h⟩)
    · exact nd w e he (Or.inl h)
    · exact nd w e he (Or.inr ⟨u, b, hu, h⟩)

lemma star {i j : W} {a : Fin 26} (hij : C.H i j) (hi : C.S i a) (hj : C.S j a) (si : C.Sml i) (all : ∀ u v b, C.H u v → C.S u b → C.S v b → u = j ∨ v = j)
    {k1 k2 k3 : W} (cv : ∀ w, w = i ∨ w = j ∨ w = k1 ∨ w = k2 ∨ w = k3) : C.Ex := by
  have leaf : ∀ u b, C.H u j → C.S u b → C.S j b → C.Sml u := fun u b h h1 h2 => by
    rcases msmall h h1 h2 with s | ⟨s, hs⟩
    · exact s
    · have : b = a := Option.some.inj (((hs b).1 h2).symm.trans ((hs a).1 hj))
      subst this
      rw [C.o5 (C.sym h) (C.sym hij) h2 h1 hi]; exact si
  by_cases one : ∀ u b, C.H u j → C.S u b → C.S j b → u = i
  · have ab : ∀ b, C.S i b → b = a := fun b hb => by
      obtain ⟨s, hs⟩ := si
      exact Option.some.inj (((hs b).1 hb).symm.trans ((hs a).1 hi))
    by_cases aX : a = X
    · obtain ⟨c, hc, h⟩ := get (f2 (C.ed k1) (C.ed k2) (C.ed k3))
      simp only [Bool.and_eq_true] at h
      refine starCore noT leaf all hc fun w e he hn => ?_
      have hn' : e = 3 ∨ ∃ u, C.H w u ∧ ∀ a', some X = some a' → C.S u a' := hn.imp_right fun ⟨u, b, h1, h2, h3, h4, _⟩ =>
        ⟨u, h1, fun a' ha' => by cases ha'; rw [one u b h2 h3 h4, ← aX]; exact hi⟩
      rcases cv w with rfl | rfl | rfl | rfl | rfl
      · exact (sml_ed si he).elim
      · have := (m_anchor hij hi hj he).2
        rw [aX] at this; exact absurd this (by decide)
      · exact hv h.1.1 he he hn'
      · exact hv h.1.2 he he hn'
      · exact hv h.2 he he hn'
    · obtain ⟨c, hc, h⟩ := get (f1 a aX)
      simp only [Bool.and_eq_true] at h
      refine starCore noT leaf all hc fun w e he hn => ?_
      rcases hn with rfl | ⟨u, b, -, h2, h3, h4, h5⟩
      · exact ht_some h.2 rfl
      · rw [one u b h2 h3 h4] at h3
        rw [ab b h3, h.1] at h5; cases h5
  · push Not at one
    obtain ⟨i2, b, h1, h2, h3, n⟩ := one
    have nj : ∀ e, C.ed j ≠ some e := fun e he => by
      have r := (m_anchor hij hi hj he).2; have r' := (m_anchor h1 h2 h3 he).2
      subst r; subst r'
      exact n (C.o5 (C.sym h1) (C.sym hij) h3 h2 hi)
    have fin : ∀ p q : W, (∀ w, w = i ∨ w = j ∨ w = i2 ∨ w = p ∨ w = q) → C.Ex := fun p q cv' => by
      obtain ⟨c, hc, r1, r2⟩ := f6none (C.ed p) (C.ed q)
      refine starCore noT leaf all hc fun w e he _ => ?_
      rcases cv' w with rfl | rfl | rfl | rfl | rfl
      · exact (sml_ed si he).elim
      · exact (nj e he).elim
      · exact (sml_ed (leaf _ b h1 h2 h3) he).elim
      · exact ht_some r1 he
      · exact ht_some r2 he
    rcases cv i2 with r | r | r | r | r
    · exact (n r).elim
    · rw [r] at h1; exact (C.irr h1).elim
    · refine fin k2 k3 fun w => ?_
      rcases cv w with h | h | h | h | h <;> simp [h, r]
    · refine fin k1 k3 fun w => ?_
      rcases cv w with h | h | h | h | h <;> simp [h, r]
    · refine fin k1 k2 fun w => ?_
      rcases cv w with h | h | h | h | h <;> simp [h, r]

/-- Two separate bases with one old ray, and no third. -/
lemma two {i j p q k : W} {a b : Fin 26} (hij : C.H i j) (hi : C.S i a) (hj : C.S j a) (si : C.Sml i) (hpq : C.H p q) (hp : C.S p b) (hq : C.S q b) (sp : C.Sml p)
    (jp : j ≠ p) (all : ∀ u v d, C.H u v → C.S u d → C.S v d → (u = i ∧ v = j ∨ u = j ∧ v = i) ∨ (u = p ∧ v = q ∨ u = q ∧ v = p))
    (cv : ∀ w, w = i ∨ w = j ∨ w = p ∨ w = q ∨ w = k) : C.Ex := by
  have ua : ∀ d, C.S i d → d = a := fun d hd => by
    obtain ⟨s, hs⟩ := si; exact Option.some.inj (((hs d).1 hd).symm.trans ((hs a).1 hi))
  have ub : ∀ d, C.S p d → d = b := fun d hd => by
    obtain ⟨s, hs⟩ := sp; exact Option.some.inj (((hs d).1 hd).symm.trans ((hs b).1 hp))
  have core : ∀ c ∈ cs, (c.testBit a = false → c.testBit b = false → ¬C.H i p) →
      (∀ e, C.ed j = some e ∨ C.ed q = some e → c.testBit (ae e) = true ∨ c.testBit (be e) = true) →
      (∀ e, C.ed k = some e → (e = 3 ∨ (C.H k i ∧ c.testBit a = false) ∨ (C.H k p ∧ c.testBit b = false)) → c.testBit (ae e) = true ∨ c.testBit (be e) = true) → C.Ex := by
    intro c hc h1 h2 h3
    refine ext hc (fun u => (u = i ∧ c.testBit a = false) ∨ (u = p ∧ c.testBit b = false)) ?_ ?_ ?_ ?_ ?_
    · rintro u v (⟨rfl, x⟩ | ⟨rfl, x⟩) (⟨rfl, y⟩ | ⟨rfl, y⟩) h
      · exact C.irr h
      · exact h1 x y h
      · exact h1 y x (C.sym h)
      · exact C.irr h
    · rintro u d (⟨rfl, x⟩ | ⟨rfl, x⟩) hd
      · rw [ua d hd]; exact x
      · rw [ub d hd]; exact x
    · exact fun u v w h1 h2 h3 => (noT u v w h1 h2 h3).elim
    · intro u v d h hu hv'
      by_cases kk : c.testBit d = true
      · exact Or.inl kk
      have kk : c.testBit d = false := by simpa using kk
      rcases all u v d h hu hv' with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨rfl, by rw [← ua d hu]; exact kk⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, by rw [← ua d hv']; exact kk⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨rfl, by rw [← ub d hu]; exact kk⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, by rw [← ub d hv']; exact kk⟩))
    · rintro w e he - hn
      rcases cv w with rfl | rfl | rfl | rfl | rfl
      · exact (sml_ed si he).elim
      · exact h2 e (Or.inl he)
      · exact (sml_ed sp he).elim
      · exact h2 e (Or.inr he)
      · refine h3 e he (hn.imp_right ?_)
        rintro ⟨u, hu, ⟨rfl, x⟩ | ⟨rfl, x⟩⟩
        exacts [Or.inl ⟨hu, x⟩, Or.inr ⟨hu, x⟩]
  by_cases ab : a = b
  · subst ab
    by_cases aX : a = X
    · obtain ⟨c, hc, h⟩ := get (f2 (C.ed k) none none)
      simp only [Bool.and_eq_true] at h
      refine core c hc (fun _ _ h => jp (C.o5 hij h hi hj hp)) (fun e he => ?_) fun e he hn => ?_
      · have : a = 21 := by rcases he with he | he; exacts [(m_anchor hij hi hj he).2, (m_anchor hpq hp hq he).2]
        rw [aX] at this; exact absurd this (by decide)
      · refine hv h.1.1 he he (hn.imp_right ?_)
        rintro (⟨h, -⟩ | ⟨h, -⟩)
        · exact ⟨i, h, fun a' ha' => by cases ha'; rw [← aX]; exact hi⟩
        · exact ⟨p, h, fun a' ha' => by cases ha'; rw [← aX]; exact hp⟩
    · obtain ⟨c, hc, h⟩ := get (f1 a aX)
      simp only [Bool.and_eq_true] at h
      refine core c hc (fun x => by rw [h.1] at x; cases x) (fun e he => ?_) fun e he hn => ?_
      · have : e = 3 := by rcases he with he | he; exacts [(m_anchor hij hi hj he).1, (m_anchor hpq hp hq he).1]
        exact ht_some h.2 (by rw [this])
      · rcases hn with rfl | ⟨-, x⟩ | ⟨-, x⟩
        · exact ht_some h.2 rfl
        · rw [h.1] at x; cases x
        · rw [h.1] at x; cases x
  · have spc : ∀ c : ℕ, (!(C.ed k == some 3 || a == 21 || b == 21) || ht (some 3) c) = true →
        (∀ e, C.ed j = some e ∨ C.ed q = some e → c.testBit (ae e) = true ∨ c.testBit (be e) = true) ∧
        (C.ed k = some 3 → c.testBit (ae 3) = true ∨ c.testBit (be 3) = true) := by
      intro c h
      refine ⟨fun e he => ?_, fun he => ?_⟩
      · have : e = 3 ∧ (a = 21 ∨ b = 21) := by
          rcases he with he | he
          · have := m_anchor hij hi hj he; exact ⟨this.1, Or.inl this.2⟩
          · have := m_anchor hpq hp hq he; exact ⟨this.1, Or.inr this.2⟩
        have t : (C.ed k == some 3 || a == 21 || b == 21) = true := by rcases this.2 with r | r <;> simp [r]
        rw [t, Bool.not_true, Bool.false_or] at h
        exact ht_some h (by rw [this.1])
      · rw [he] at h
        exact ht_some (by simpa using h) rfl
    have h := f5 a b (C.ed k) ab
    rw [Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · obtain ⟨c, hc, h⟩ := get h
      simp only [Bool.and_eq_true] at h
      have s := spc c h.2
      refine core c hc (fun x => by rw [h.1.1] at x; cases x) s.1 fun e he hn => ?_
      rcases hn with rfl | ⟨-, x⟩ | ⟨-, x⟩
      · exact s.2 he
      · rw [h.1.1] at x; cases x
      · rw [h.1.2] at x; cases x
    · obtain ⟨c, hc, h⟩ := get h
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      have s := spc c h.2
      refine core c hc (fun x => by rw [h.1.1] at x; cases x) s.1 fun e he hn => ?_
      rcases hn with rfl | ⟨-, x⟩ | ⟨x, -⟩
      · exact s.2 he
      · rw [h.1.1] at x; cases x
      · exact hv h.1.2 he he (Or.inr ⟨p, x, fun a' ha' => by cases ha'; exact hp⟩)
    · obtain ⟨c, hc, h⟩ := get h
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      have s := spc c h.2
      refine core c hc (fun _ x => by rw [h.1.1] at x; cases x) s.1 fun e he hn => ?_
      rcases hn with rfl | ⟨x, -⟩ | ⟨-, x⟩
      · exact s.2 he
      · exact hv h.1.2 he he (Or.inr ⟨i, x, fun a' ha' => by cases ha'; exact hi⟩)
      · rw [h.1.1] at x; cases x

/-- Three bases with one old ray: `j` with the mates `i`, `k`, and `p`, `q`. -/
lemma three {i j p q k : W} {a b d : Fin 26} (hij : C.H i j) (hi : C.S i a) (hj : C.S j a) (si : C.Sml i) (hpq : C.H p q) (hp : C.S p b) (hq : C.S q b) (sp : C.Sml p)
    (iq : i ≠ q) (kq : k ≠ q) (jp : j ≠ p) (hjk : C.H k j) (hk : C.S k d) (hj' : C.S j d) (ik : i ≠ k)
    (all : ∀ u v d, C.H u v → C.S u d → C.S v d → (u = i ∧ v = j ∨ u = j ∧ v = i) ∨ (u = p ∧ v = q ∨ u = q ∧ v = p) ∨ (u = k ∧ v = j ∨ u = j ∧ v = k))
    (cv : ∀ w, w = i ∨ w = j ∨ w = p ∨ w = q ∨ w = k) : C.Ex := by
  have sk : C.Sml k := by
    rcases msmall hjk hk hj' with s | ⟨s, hs⟩
    · exact s
    · have : d = a := Option.some.inj (((hs d).1 hj').symm.trans ((hs a).1 hj))
      subst this
      exact (ik (C.o5 (C.sym hij) (C.sym hjk) hj hi hk)).elim
  have uq : ∀ {u : W} {a : Fin 26}, C.Sml u → C.S u a → ∀ d, C.S u d → d = a := fun ⟨s, hs⟩ hi d hd =>
    Option.some.inj (((hs d).1 hd).symm.trans ((hs _).1 hi))
  have nj : ∀ e, C.ed j ≠ some e := fun e he => by
    have r := (m_anchor hij hi hj he).2; have r' := (m_anchor hjk hk hj' he).2
    subst r; subst r'
    exact ik (C.o5 (C.sym hij) (C.sym hjk) hj hi hk)
  have core : ∀ c ∈ cs, (c.testBit b = false → (C.H p i → c.testBit a = true) ∧ (C.H p k → c.testBit d = true)) →
      (∀ e, C.ed q = some e → c.testBit (ae e) = true ∨ c.testBit (be e) = true) → C.Ex := by
    intro c hc h1 h2
    refine ext hc (fun u => (u = i ∧ c.testBit a = false) ∨ (u = p ∧ c.testBit b = false) ∨ (u = k ∧ c.testBit d = false)) ?_ ?_ ?_ ?_ ?_
    · have f : ∀ {x : Bool}, x = false → x = true → False := fun h h' => by rw [h] at h'; cases h'
      rintro u v (⟨rfl, x⟩ | ⟨rfl, x⟩ | ⟨rfl, x⟩) (⟨rfl, y⟩ | ⟨rfl, y⟩ | ⟨rfl, y⟩) h
      · exact C.irr h
      · exact f x ((h1 y).1 (C.sym h))
      · exact noT _ _ j h hij hjk
      · exact f y ((h1 x).1 h)
      · exact C.irr h
      · exact f y ((h1 x).2 h)
      · exact noT _ _ j h hjk hij
      · exact f x ((h1 y).2 (C.sym h))
      · exact C.irr h
    · rintro u d' (⟨rfl, x⟩ | ⟨rfl, x⟩ | ⟨rfl, x⟩) hd
      · rw [uq si hi d' hd]; exact x
      · rw [uq sp hp d' hd]; exact x
      · rw [uq sk hk d' hd]; exact x
    · exact fun u v w h1 h2 h3 => (noT u v w h1 h2 h3).elim
    · intro u v d' h hu hv'
      by_cases kk : c.testBit d' = true
      · exact Or.inl kk
      have kk : c.testBit d' = false := by simpa using kk
      rcases all u v d' h hu hv' with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨rfl, by rw [← uq si hi d' hu]; exact kk⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, by rw [← uq si hi d' hv']; exact kk⟩))
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨rfl, by rw [← uq sp hp d' hu]; exact kk⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [← uq sp hp d' hv']; exact kk⟩)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨rfl, by rw [← uq sk hk d' hu]; exact kk⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by rw [← uq sk hk d' hv']; exact kk⟩)))
    · rintro w e he - -
      rcases cv w with rfl | rfl | rfl | rfl | rfl
      · exact (sml_ed si he).elim
      · exact (nj e he).elim
      · exact (sml_ed sp he).elim
      · exact h2 e he
      · exact (sml_ed sk he).elim
  by_cases bX : b = X
  · have nq : ∀ e, C.ed q ≠ some e := fun e he => by
      have := (m_anchor hpq hp hq he).2; rw [bX] at this; exact absurd this (by decide)
    by_cases h1 : C.H p i
    · have aX : a ≠ X := fun aX => iq (C.o5 h1 hpq hp (by rw [bX, ← aX]; exact hi) hq)
      obtain ⟨c, hc, h⟩ := get (f1 a aX)
      rw [Bool.and_eq_true] at h
      exact core c hc (fun _ => ⟨fun _ => h.1, fun h2 => (ik (C.o1 jp (C.sym hij) h1 (C.sym hjk) h2)).elim⟩) fun e he => (nq e he).elim
    · by_cases h2 : C.H p k
      · have dX : d ≠ X := fun dX => kq (C.o5 h2 hpq hp (by rw [bX, ← dX]; exact hk) hq)
        obtain ⟨c, hc, h⟩ := get (f1 d dX)
        rw [Bool.and_eq_true] at h
        exact core c hc (fun _ => ⟨fun h => (h1 h).elim, fun _ => h.1⟩) fun e he => (nq e he).elim
      · obtain ⟨c, hc, -⟩ := get (f1 0 (by decide))
        exact core c hc (fun _ => ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩) fun e he => (nq e he).elim
  · obtain ⟨c, hc, h⟩ := get (f1 b bX)
    rw [Bool.and_eq_true] at h
    exact core c hc (fun x => by rw [h.1] at x; cases x) fun e he => ht_some h.2 (by rw [(m_anchor hpq hp hq he).1])

end star

set_option maxHeartbeats 2000000 in
theorem no_triangle [Fintype W] [DecidableEq W] (h5 : Fintype.card W ≤ 5) (noT : ∀ u v w, C.H u v → C.H u w → C.H v w → False) : C.Ex := by
  by_cases hM : ∃ i j a, C.H i j ∧ C.S i a ∧ C.S j a
  · obtain ⟨i, j, a, hij, hi, hj, si⟩ : ∃ i j a, C.H i j ∧ C.S i a ∧ C.S j a ∧ C.Sml i := by
      obtain ⟨i, j, a, h, h1, h2⟩ := hM
      rcases msmall h h1 h2 with s | s
      exacts [⟨i, j, a, h, h1, h2, s⟩, ⟨j, i, a, C.sym h, h2, h1, s⟩]
    have uq : ∀ {u : W} {a : Fin 26}, C.Sml u → C.S u a → ∀ d, C.S u d → d = a := fun ⟨s, hs⟩ hi d hd =>
      Option.some.inj (((hs d).1 hd).symm.trans ((hs _).1 hi))
    -- a small ray has one mate
    have mate : ∀ {i j v : W} {a d : Fin 26}, C.Sml i → C.H i j → C.S i a → C.S j a → C.H i v → C.S i d → C.S v d → v = j := by
      intro i j v a d si h h1 h2 h' h3 h4
      have := uq si h1 d h3
      subst this
      exact C.o5 h' h h1 h4 h2
    by_cases all : ∀ u v b, C.H u v → C.S u b → C.S v b → u = j ∨ v = j
    · obtain ⟨L, hL⟩ := cov h5 {i, j} ⟨i, by simp⟩ 3 (by rw [Finset.card_pair (ne_of hij)])
      refine star noT hij hi hj si all (k1 := L 0) (k2 := L 1) (k3 := L 2) fun w => ?_
      rcases hL w with h | ⟨n, rfl⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h; tauto
      · fin_cases n <;> simp
    · push Not at all
      obtain ⟨p, q, b, hpq, hp, hq, pj, qj, sp⟩ : ∃ p q b, C.H p q ∧ C.S p b ∧ C.S q b ∧ p ≠ j ∧ q ≠ j ∧ C.Sml p := by
        obtain ⟨p, q, b, h, h1, h2, h3, h4⟩ := all
        rcases msmall h h1 h2 with s | s
        exacts [⟨p, q, b, h, h1, h2, h3, h4, s⟩, ⟨q, p, b, C.sym h, h2, h1, h4, h3, s⟩]
      have ip : i ≠ p := fun e => by subst e; exact qj (mate si hij hi hj hpq hp hq)
      have iq : i ≠ q := fun e => by subst e; exact pj (mate si hij hi hj (C.sym hpq) hq hp)
      have cd : ({i, j, p, q} : Finset W).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [ne_of hij, ip, iq]), Finset.card_insert_of_notMem (by simp [pj.symm, qj.symm]), Finset.card_pair (ne_of hpq)]
      obtain ⟨L, hL⟩ := cov h5 {i, j, p, q} ⟨i, by simp⟩ 1 (by rw [cd])
      have cv : ∀ w, w = i ∨ w = j ∨ w = p ∨ w = q ∨ w = L 0 := fun w => by
        rcases hL w with h | ⟨n, rfl⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h; tauto
        · fin_cases n; simp
      generalize L 0 = k at cv
      -- which pairs form a base with an old ray
      have njq : ∀ d, C.H j q → C.S j d → C.S q d → False := fun d h h1 h2 => by
        rcases msmall h h1 h2 with s | s
        · exact iq (mate s h h1 h2 (C.sym hij) hj hi)
        · exact pj (mate s (C.sym h) h2 h1 (C.sym hpq) hq hp)
      have cl : ∀ u v d, C.H u v → C.S u d → C.S v d → (u = i ∧ v = j ∨ u = j ∧ v = i) ∨ (u = p ∧ v = q ∨ u = q ∧ v = p) ∨ (u = k ∧ v = j ∨ u = j ∧ v = k) ∨
          (u = k ∧ v = q ∨ u = q ∧ v = k) := by
        intro u v d h h1 h2
        rcases cv u with r | r | r | r | r
        · subst r; exact Or.inl (Or.inl ⟨rfl, mate si hij hi hj h h1 h2⟩)
        · rcases cv v with r' | r' | r' | r' | r'
          · exact Or.inl (Or.inr ⟨r, r'⟩)
          · rw [r, r'] at h; exact (C.irr h).elim
          · rw [r'] at h h2; rw [r] at h h1; exact (qj (mate sp (C.sym h) h2 h1 hpq hp hq)).elim
          · subst r; subst r'; exact (njq d h h1 h2).elim
          · tauto
        · subst r; exact Or.inr (Or.inl (Or.inl ⟨rfl, mate sp hpq hp hq h h1 h2⟩))
        · rcases cv v with r' | r' | r' | r' | r'
          · subst r; subst r'; exact (qj (mate si hij hi hj (C.sym h) h2 h1)).elim
          · subst r; subst r'; exact (njq d (C.sym h) h2 h1).elim
          · tauto
          · rw [r, r'] at h; exact (C.irr h).elim
          · tauto
        · rcases cv v with r' | r' | r' | r' | r'
          · subst r'; exact Or.inl (Or.inr ⟨mate si hij hi hj (C.sym h) h2 h1, rfl⟩)
          · tauto
          · subst r'; exact Or.inr (Or.inl (Or.inr ⟨mate sp hpq hp hq (C.sym h) h2 h1, rfl⟩))
          · tauto
          · rw [r, r'] at h; exact (C.irr h).elim
      by_cases t1 : ∃ d, C.H k j ∧ C.S k d ∧ C.S j d ∧ i ≠ k
      · obtain ⟨d, h, h1, h2, ik⟩ := t1
        have kq : k ≠ q := fun e => by subst e; exact njq d (C.sym h) h2 h1
        refine three noT hij hi hj si hpq hp hq sp iq kq pj.symm h h1 h2 ik (fun u v d' h' h1' h2' => ?_) cv
        have sk : C.Sml k := by
          rcases msmall h h1 h2 with s | s
          · exact s
          · exact (ik (mate s (C.sym h) h2 h1 (C.sym hij) hj hi)).elim
        rcases cl u v d' h' h1' h2' with r | r | r | ⟨r, r'⟩ | ⟨r, r'⟩
        · exact Or.inl r
        · exact Or.inr (Or.inl r)
        · exact Or.inr (Or.inr r)
        · subst r; subst r'; exact (qj (mate sk h h1 h2 h' h1' h2')).elim
        · subst r; subst r'; exact (qj (mate sk h h1 h2 (C.sym h') h2' h1')).elim
      · by_cases t2 : ∃ d, C.H k q ∧ C.S k d ∧ C.S q d ∧ p ≠ k
        · obtain ⟨d, h, h1, h2, pk⟩ := t2
          have kj : k ≠ j := fun e => by subst e; exact njq d h h1 h2
          refine three noT hpq hp hq sp hij hi hj si pj kj iq.symm h h1 h2 pk (fun u v d' h' h1' h2' => ?_) (fun w => by rcases cv w with r | r | r | r | r <;> tauto)
          rcases cl u v d' h' h1' h2' with r | r | r | r
          · exact Or.inr (Or.inl r)
          · exact Or.inl r
          · by_cases e : i = k
            · subst e; exact Or.inr (Or.inl r)
            · exfalso; rcases r with ⟨r, r'⟩ | ⟨r, r'⟩
              · subst r; subst r'; exact t1 ⟨d', h', h1', h2', e⟩
              · subst r; subst r'; exact t1 ⟨d', C.sym h', h2', h1', e⟩
          · exact Or.inr (Or.inr r)
        · refine two noT hij hi hj si hpq hp hq sp pj.symm (fun u v d' h' h1' h2' => ?_) cv
          rcases cl u v d' h' h1' h2' with r | r | r | r
          · exact Or.inl r
          · exact Or.inr r
          · by_cases e : i = k
            · subst e; exact Or.inl r
            · exfalso; rcases r with ⟨r, r'⟩ | ⟨r, r'⟩
              · subst r; subst r'; exact t1 ⟨d', h', h1', h2', e⟩
              · subst r; subst r'; exact t1 ⟨d', C.sym h', h2', h1', e⟩
          · by_cases e : p = k
            · subst e; exact Or.inr r
            · exfalso; rcases r with ⟨r, r'⟩ | ⟨r, r'⟩
              · subst r; subst r'; exact t2 ⟨d', h', h1', h2', e⟩
              · subst r; subst r'; exact t2 ⟨d', C.sym h', h2', h1', e⟩
  · obtain ⟨c, hc, h⟩ := get (f1 0 (by decide))
    rw [Bool.and_eq_true] at h
    refine ext hc (fun _ => False) (fun _ _ h => h.elim) (fun _ _ h => h.elim) (fun u v w h1 h2 h3 => (noT u v w h1 h2 h3).elim)
      (fun u v a h1 h2 h3 => (hM ⟨u, v, a, h1, h2, h3⟩).elim) ?_
    rintro w e he - (rfl | ⟨u, -, h⟩)
    · exact ht_some h.2 rfl
    · exact h.elim

end NoSmallCompletion.Conf
