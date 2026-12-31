import NoSmallCompletion.Open

/-! # A triangle of outside rays; exactly five outside rays -/

open NineTriples

namespace NoSmallCompletion.Conf

variable {W : Type} {C : Conf W}

/-- `p`, `q` and an old ray form a base. -/
def Att (C : Conf W) (p q : W) : Prop := ∃ d, C.H p q ∧ C.S p d ∧ C.S q d

lemma Att.symm {p q : W} (h : C.Att p q) : C.Att q p := by obtain ⟨d, h, a, b⟩ := h; exact ⟨d, C.sym h, b, a⟩

lemma uq {u : W} {a : Fin 26} (h : C.Sml u) (hi : C.S u a) (d : Fin 26) (hd : C.S u d) : d = a := by
  obtain ⟨s, hs⟩ := h; exact Option.some.inj (((hs d).1 hd).symm.trans ((hs _).1 hi))

/-- `t u v` is the only triangle of outside rays, `l`, `m` are the two others. -/
structure Tr (C : Conf W) (t u v l m : W) : Prop where
  tu : C.H t u
  tv : C.H t v
  uv : C.H u v
  tl : t ≠ l
  ul : u ≠ l
  vl : v ≠ l
  tm : t ≠ m
  um : u ≠ m
  vm : v ≠ m
  lm : l ≠ m
  U : ∀ p q r, C.H p q → C.H p r → C.H q r → (t = p ∨ t = q ∨ t = r) ∧ (u = p ∨ u = q ∨ u = r) ∧ (v = p ∨ v = q ∨ v = r)
  cv : ∀ w, w = t ∨ w = u ∨ w = v ∨ w = l ∨ w = m

namespace Tr

variable {t u v l m : W}

lemma swap (T : Tr C t u v l m) : Tr C t v u l m :=
  ⟨T.tv, T.tu, C.sym T.uv, T.tl, T.vl, T.ul, T.tm, T.vm, T.um, T.lm, fun p q r a b c => by have := T.U p q r a b c; exact ⟨this.1, this.2.2, this.2.1⟩,
    fun w => by rcases T.cv w with h | h | h | h | h <;> simp [h]⟩
lemma rot (T : Tr C t u v l m) : Tr C u v t l m :=
  ⟨T.uv, C.sym T.tu, C.sym T.tv, T.ul, T.vl, T.tl, T.um, T.vm, T.tm, T.lm, fun p q r a b c => by have := T.U p q r a b c; exact ⟨this.2.1, this.2.2, this.1⟩,
    fun w => by rcases T.cv w with h | h | h | h | h <;> simp [h]⟩
lemma flip (T : Tr C t u v l m) : Tr C t u v m l :=
  ⟨T.tu, T.tv, T.uv, T.tm, T.um, T.vm, T.tl, T.ul, T.vl, T.lm.symm, T.U, fun w => by rcases T.cv w with h | h | h | h | h <;> simp [h]⟩
/-- `t` and `u` exchanged. -/
lemma sw (T : Tr C t u v l m) : Tr C u t v l m := T.rot.swap

lemma l1 (T : Tr C t u v l m) (h : C.H l t) (h' : C.H l u) : False := by
  rcases (T.U l t u h h' T.tu).2.2 with e | e | e
  exacts [T.vl e, ne_of T.tv e.symm, ne_of T.uv e.symm]
lemma l2 (T : Tr C t u v l m) (h : C.H l t) (h' : C.H l v) : False := T.swap.l1 h h'
lemma l3 (T : Tr C t u v l m) (h : C.H l u) (h' : C.H l v) : False := T.rot.l1 h h'
lemma lmr (T : Tr C t u v l m) (h : C.H l t) (h' : C.H m t) : ¬C.H l m := fun k => by
  rcases (T.U l m t k h h').2.1 with e | e | e
  exacts [T.ul e, T.um e, ne_of T.tu e.symm]
/-- no square `l t u m` -/
lemma sq (T : Tr C t u v l m) (h : C.H l t) (h' : C.H m u) : ¬C.H l m := fun k =>
  T.tm (C.o1 T.ul.symm h (C.sym T.tu) k (C.sym h'))

lemma ntu (T : Tr C t u v l m) : ¬C.Att t u := fun ⟨_, _, a, b⟩ => C.o2 (ne_of T.tu) T.tv T.uv a b
lemma ntv (T : Tr C t u v l m) : ¬C.Att t v := T.swap.ntu
lemma nuv (T : Tr C t u v l m) : ¬C.Att u v := T.rot.ntu

/-- Extension when `I` contains a member of the triangle. -/
lemma ext (T : Tr C t u v l m) {c : ℕ} (hc : c ∈ cs) (I : W → Prop) (hI : I t ∨ I u ∨ I v) (ind : ∀ p q, I p → I q → ¬C.H p q)
    (zero : ∀ p a, I p → C.S p a → c.testBit a = false)
    (glt : ∀ d, C.H l t → C.S l d → C.S t d → c.testBit d = true ∨ I l ∨ I t) (glu : ∀ d, C.H l u → C.S l d → C.S u d → c.testBit d = true ∨ I l ∨ I u)
    (glv : ∀ d, C.H l v → C.S l d → C.S v d → c.testBit d = true ∨ I l ∨ I v) (gmt : ∀ d, C.H m t → C.S m d → C.S t d → c.testBit d = true ∨ I m ∨ I t)
    (gmu : ∀ d, C.H m u → C.S m d → C.S u d → c.testBit d = true ∨ I m ∨ I u) (gmv : ∀ d, C.H m v → C.S m d → C.S v d → c.testBit d = true ∨ I m ∨ I v)
    (glm : ∀ d, C.H l m → C.S l d → C.S m d → c.testBit d = true ∨ I l ∨ I m)
    (nd : ∀ w e, C.ed w = some e → ¬I w → (e = 3 ∨ ∃ u, C.H w u ∧ I u) → c.testBit (ae e) = true ∨ c.testBit (be e) = true) : C.Ex := by
  refine Conf.ext hc I ind zero (fun p q r a b d => ?_) (fun p q d h h1 h2 => ?_) nd
  · obtain ⟨r1, r2, r3⟩ := T.U p q r a b d
    rcases hI with h | h | h
    · rcases r1 with e | e | e <;> subst e <;> simp [h]
    · rcases r2 with e | e | e <;> subst e <;> simp [h]
    · rcases r3 with e | e | e <;> subst e <;> simp [h]
  · have sw' : ∀ {A B D : Prop}, A ∨ B ∨ D → A ∨ D ∨ B := fun h => h.imp_right Or.symm
    rcases T.cv p with e | e | e | e | e <;> rcases T.cv q with e' | e' | e' | e' | e' <;> subst e <;> subst e'
    · exact (C.irr h).elim
    · exact (T.ntu ⟨d, h, h1, h2⟩).elim
    · exact (T.ntv ⟨d, h, h1, h2⟩).elim
    · exact sw' (glt d (C.sym h) h2 h1)
    · exact sw' (gmt d (C.sym h) h2 h1)
    · exact (T.ntu ⟨d, C.sym h, h2, h1⟩).elim
    · exact (C.irr h).elim
    · exact (T.nuv ⟨d, h, h1, h2⟩).elim
    · exact sw' (glu d (C.sym h) h2 h1)
    · exact sw' (gmu d (C.sym h) h2 h1)
    · exact (T.ntv ⟨d, C.sym h, h2, h1⟩).elim
    · exact (T.nuv ⟨d, C.sym h, h2, h1⟩).elim
    · exact (C.irr h).elim
    · exact sw' (glv d (C.sym h) h2 h1)
    · exact sw' (gmv d (C.sym h) h2 h1)
    · exact glt d h h1 h2
    · exact glu d h h1 h2
    · exact glv d h h1 h2
    · exact (C.irr h).elim
    · exact glm d h h1 h2
    · exact gmt d h h1 h2
    · exact gmu d h h1 h2
    · exact gmv d h h1 h2
    · exact sw' (glm d (C.sym h) h2 h1)
    · exact (C.irr h).elim

end Tr

/-- No base `p q d`: nothing to check. -/
lemma na {p q : W} (h : ¬C.Att p q) {A : Fin 26 → Prop} : ∀ d, C.H p q → C.S p d → C.S q d → A d := fun d a b c => (h ⟨d, a, b, c⟩).elim

lemma ff {x : Bool} (h : x = false) (h' : x = true) : False := by rw [h] at h'; cases h'

/-- An anchor other than number 3 that `c` misses can get 1. -/
lemma miss_zero {u : W} {e : Fin 22} {c : ℕ} (he : C.ed u = some e) (n : e ≠ 3) (h1 : c.testBit (ae e) = false) (h2 : c.testBit (be e) = false) {a : Fin 26}
    (ha : C.S u a) : c.testBit a = false := by
  rcases C.ed_third he ha with r | r | ⟨r, -⟩
  exacts [r ▸ h1, r ▸ h2, (n r).elim]

lemma hit_or_miss (u : W) (c : ℕ) : (∀ e, C.ed u = some e → c.testBit (ae e) = true ∨ c.testBit (be e) = true) ∨
    ∃ e, C.ed u = some e ∧ c.testBit (ae e) = false ∧ c.testBit (be e) = false := by
  by_cases h : ∀ e, C.ed u = some e → c.testBit (ae e) = true ∨ c.testBit (be e) = true
  · exact Or.inl h
  · push Not at h
    obtain ⟨e, he, h1, h2⟩ := h
    exact Or.inr ⟨e, he, by simpa using h1, by simpa using h2⟩

/-- For two orthogonal rays with two old neighbours each: a colouring that is 0 on all old neighbours of the first, and hits `(2, 8)`. -/
lemma avoid {u v : W} (h : C.H u v) (bu : C.Big u) (bv : C.Big v) : ∃ c ∈ cs, ht (some 3) c = true ∧ ∀ a, C.S u a → c.testBit a = false := by
  obtain ⟨p, q, npq, hp, hq⟩ := bu
  obtain ⟨r, s, nrs, hr, hs⟩ := bv
  obtain ⟨i, ki, ⟨k1, e1⟩, -, ⟨l1, e3⟩, ⟨l2, e4⟩⟩ := C.pairs h hp hq npq hr hs nrs
  obtain ⟨c, hc, h'⟩ := get (f8 i)
  simp only [Bool.and_eq_true] at h'
  have z : ∀ k, c.testBit (bA i k) = false := by
    intro k; fin_cases k
    · simpa [zr] using h'.1.1.1
    · simpa [zr] using h'.1.1.2
    · simpa [zr] using h'.1.2
  refine ⟨c, hc, h'.2, fun a ha => ?_⟩
  by_cases e : p = a
  · rw [← e, ← e1]; exact z k1
  · obtain ⟨j, kj, -, ⟨k2, e5⟩, ⟨l3, e6⟩, ⟨l4, e7⟩⟩ := C.pairs h hp ha e hr hs nrs
    have : i = j := d4' i j l1 l2 l3 l4 (ki.trans kj.symm) (by rw [e3, e4]; exact nrs) (e3.trans e6.symm) (e4.trans e7.symm)
    subst this
    rw [← e5]; exact z k2

variable {t u v l m : W}

/-! ### No base with an old and two outside rays -/

lemma L0a (T : Tr C t u v l m) (n1 : ¬C.Att l t) (n2 : ¬C.Att l u) (n3 : ¬C.Att l v) (n4 : ¬C.Att m t) (n5 : ¬C.Att m u) (n6 : ¬C.Att m v) (n7 : ¬C.Att l m)
    (h3 : C.ed t = some 3) (h : ¬C.H l u) : C.Ex := by
  have su : C.Sml u := (sml_or_big u).resolve_right fun b => sp_nobig (C.sym T.tu) b h3
  have sv : C.Sml v := (sml_or_big v).resolve_right fun b => sp_nobig (C.sym T.tv) b h3
  obtain ⟨s, hs⟩ := su
  obtain ⟨c, hc, h'⟩ := get (f6 s (some 3) (C.ed m))
  simp only [Bool.and_eq_true] at h'
  refine T.ext hc (fun w => w = u) (Or.inr (Or.inl rfl)) (by rintro _ _ rfl rfl; exact C.irr) (by rintro _ a rfl ha; exact zr_zero hs h'.1.1 ha)
    (na n1) (na n2) (na n3) (na n4) (na n5) (na n6) (na n7) ?_
  rintro w e he hw hn
  have hn' : e = 3 ∨ ∃ p, C.H w p ∧ ∀ a, s = some a → C.S p a := hn.imp_right fun ⟨p, h1, h2⟩ => ⟨p, h1, fun a ha => by rw [h2]; exact (hs a).2 ha⟩
  rcases T.cv w with rfl | rfl | rfl | rfl | rfl
  · have : e = 3 := Option.some.inj (he.symm.trans h3)
    subst this; exact hx h'.1.2 he rfl hn'
  · exact (hw rfl).elim
  · exact (sml_ed sv he).elim
  · rcases hn with rfl | ⟨p, h1, rfl⟩
    · exact (T.tl (sp_unique h3 he)).elim
    · exact (h h1).elim
  · exact hx h'.2 he he hn'

lemma L0b (T : Tr C t u v l m) (n1 : ¬C.Att l t) (n2 : ¬C.Att l u) (n3 : ¬C.Att l v) (n4 : ¬C.Att m t) (n5 : ¬C.Att m u) (n6 : ¬C.Att m v) (n7 : ¬C.Att l m)
    (st : C.Sml t) (h1 : C.ed l ≠ some 3) (h2 : ¬C.H l t) : C.Ex := by
  obtain ⟨s, hs⟩ := id st
  obtain ⟨o, ou, ov, -⟩ := pick2 T.uv
  obtain ⟨c, hc, h'⟩ := get (f6 s o (C.ed m))
  simp only [Bool.and_eq_true] at h'
  refine T.ext hc (fun w => w = t) (Or.inl rfl) (by rintro _ _ rfl rfl; exact C.irr) (by rintro _ a rfl ha; exact zr_zero hs h'.1.1 ha)
    (na n1) (na n2) (na n3) (na n4) (na n5) (na n6) (na n7) ?_
  rintro w e he hw hn
  have hn' : e = 3 ∨ ∃ p, C.H w p ∧ ∀ a, s = some a → C.S p a := hn.imp_right fun ⟨p, h1, h2⟩ => ⟨p, h1, fun a ha => by rw [h2]; exact (hs a).2 ha⟩
  rcases T.cv w with rfl | rfl | rfl | rfl | rfl
  · exact (hw rfl).elim
  · exact hx h'.1.2 he (ou e he) hn'
  · exact hx h'.1.2 he (ov e he) hn'
  · rcases hn with rfl | ⟨p, h3, rfl⟩
    exacts [(h1 he).elim, (h2 h3).elim]
  · exact hx h'.2 he he hn'

lemma L0c (T : Tr C t u v l m) (n1 : ¬C.Att l t) (n2 : ¬C.Att l u) (n3 : ¬C.Att l v) (n4 : ¬C.Att m t) (n5 : ¬C.Att m u) (n6 : ¬C.Att m v) (n7 : ¬C.Att l m)
    (st : C.Sml t) (hu : C.ed u ≠ some 3) (hv' : C.ed v ≠ some 3) : C.Ex := by
  by_cases a : C.ed l ≠ some 3 ∧ ¬C.H l t
  · exact L0b T n1 n2 n3 n4 n5 n6 n7 st a.1 a.2
  by_cases b : C.ed m ≠ some 3 ∧ ¬C.H m t
  · exact L0b T.flip n4 n5 n6 n1 n2 n3 (fun h => n7 h.symm) st b.1 b.2
  have a : C.ed l = some 3 ∨ C.H l t := by tauto
  have b : C.ed m = some 3 ∨ C.H m t := by tauto
  obtain ⟨s, hs⟩ := id st
  obtain ⟨c, hc, h'⟩ := get (f6 s (C.ed l) (C.ed m))
  simp only [Bool.and_eq_true] at h'
  have need : ∀ w, C.ed w = some 3 ∨ C.H w t → ∀ e, C.ed w = some e → e = 3 ∨ ∃ p, C.H w p ∧ ∀ a, s = some a → C.S p a := by
    rintro w (h | h) e he
    · exact Or.inl (Option.some.inj (he.symm.trans h))
    · exact Or.inr ⟨t, h, fun a ha => (hs a).2 ha⟩
  have gl : ∀ e, C.ed l = some e → c.testBit (ae e) = true ∨ c.testBit (be e) = true := fun e he => hx h'.1.2 he he (need l a e he)
  have gm : ∀ e, C.ed m = some e → c.testBit (ae e) = true ∨ c.testBit (be e) = true := fun e he => hx h'.2 he he (need m b e he)
  rcases hit_or_miss (C := C) u c with gu | ⟨f, hf, z1, z2⟩
  · rcases hit_or_miss (C := C) v c with gv | ⟨f, hf, z1, z2⟩
    · refine T.ext hc (fun w => w = t) (Or.inl rfl) (by rintro _ _ rfl rfl; exact C.irr) (by rintro _ a rfl ha; exact zr_zero hs h'.1.1 ha)
        (na n1) (na n2) (na n3) (na n4) (na n5) (na n6) (na n7) ?_
      rintro w e he hw -
      rcases T.cv w with rfl | rfl | rfl | rfl | rfl
      exacts [(hw rfl).elim, gu e he, gv e he, gl e he, gm e he]
    · refine T.ext hc (fun w => w = v) (Or.inr (Or.inr rfl)) (by rintro _ _ rfl rfl; exact C.irr)
        (by rintro _ a rfl ha; exact miss_zero hf (fun e => hv' (by rw [hf, e])) z1 z2 ha)
        (na n1) (na n2) (na n3) (na n4) (na n5) (na n6) (na n7) ?_
      rintro w e he hw -
      rcases T.cv w with rfl | rfl | rfl | rfl | rfl
      exacts [(sml_ed st he).elim, gu e he, (hw rfl).elim, gl e he, gm e he]
  · refine T.ext hc (fun w => w = u) (Or.inr (Or.inl rfl)) (by rintro _ _ rfl rfl; exact C.irr)
      (by rintro _ a rfl ha; exact miss_zero hf (fun e => hu (by rw [hf, e])) z1 z2 ha)
      (na n1) (na n2) (na n3) (na n4) (na n5) (na n6) (na n7) ?_
    rintro w e he hw -
    rcases T.cv w with rfl | rfl | rfl | rfl | rfl
    exacts [(sml_ed st he).elim, (hw rfl).elim, (noBoth T.uv hf he).elim, gl e he, gm e he]

/-- Of three pairwise orthogonal outside rays one has at most one old neighbour. -/
lemma Tr.small (T : Tr C t u v l m) : C.Sml t ∨ C.Sml u ∨ C.Sml v := by
  rcases sml_or_big (C := C) t with h | a
  · exact Or.inl h
  rcases sml_or_big (C := C) u with h | b
  · exact Or.inr (Or.inl h)
  rcases sml_or_big (C := C) v with h | d
  · exact Or.inr (Or.inr h)
  exact (ne_of T.uv (nbig T.tu T.tv a b d)).elim

lemma L0 (T : Tr C t u v l m) (n1 : ¬C.Att l t) (n2 : ¬C.Att l u) (n3 : ¬C.Att l v) (n4 : ¬C.Att m t) (n5 : ¬C.Att m u) (n6 : ¬C.Att m v) (n7 : ¬C.Att l m) : C.Ex := by
  have sp : ∀ {t u v}, Tr C t u v l m → ¬C.Att l t → ¬C.Att l u → ¬C.Att l v → ¬C.Att m t → ¬C.Att m u → ¬C.Att m v → C.ed t = some 3 → C.Ex := by
    intro t u v T n1 n2 n3 n4 n5 n6 h3
    by_cases h : C.H l u
    · exact L0a T.swap n1 n3 n2 n4 n6 n5 n7 h3 fun h' => T.l3 h h'
    · exact L0a T n1 n2 n3 n4 n5 n6 n7 h3 h
  by_cases a : C.ed t = some 3
  · exact sp T n1 n2 n3 n4 n5 n6 a
  by_cases b : C.ed u = some 3
  · exact sp T.rot n2 n3 n1 n5 n6 n4 b
  by_cases d : C.ed v = some 3
  · exact sp T.rot.rot n3 n1 n2 n6 n4 n5 d
  rcases T.small with s | s | s
  · exact L0c T n1 n2 n3 n4 n5 n6 n7 s b d
  · exact L0c T.rot n2 n3 n1 n5 n6 n4 n7 s d a
  · exact L0c T.rot.rot n3 n1 n2 n6 n4 n5 n7 s a b

/-! ### One such base, at the triangle -/

lemma L1a (T : Tr C t u v l m) {a : Fin 26} (h : C.H l t) (hl : C.S l a) (ha : C.S t a) (st : C.Sml t) (n2 : ¬C.Att l u) (n3 : ¬C.Att l v) (n4 : ¬C.Att m t)
    (n5 : ¬C.Att m u) (n6 : ¬C.Att m v) (n7 : ¬C.Att l m) : C.Ex := by
  obtain ⟨o, ou, ov, -⟩ := pick2 T.uv
  have hs : ∀ d, C.S t d ↔ some a = some d := fun d => ⟨fun hd => by rw [uq st ha d hd], fun e => by cases e; exact ha⟩
  have main : ∀ c ∈ cs, zr (some a) c = true → (wx (some a) o || ht o c) = true → (wx (some a) (C.ed m) || ht (C.ed m) c) = true →
      (C.ed l = some 3 → ht (some 3) c = true) → C.Ex := by
    intro c hc z h1 h2 h3
    refine T.ext hc (fun w => w = t) (Or.inl rfl) (by rintro _ _ rfl rfl; exact C.irr) (by rintro _ d rfl hd; exact zr_zero hs z hd)
      (fun _ _ _ _ => Or.inr (Or.inr rfl)) (na n2) (na n3) (na n4) (na n5) (na n6) (na n7) ?_
    rintro w e he hw hn
    have hn' : e = 3 ∨ ∃ p, C.H w p ∧ ∀ d, some a = some d → C.S p d := hn.imp_right fun ⟨p, h1, h2⟩ => ⟨p, h1, fun d hd => by rw [h2]; exact (hs d).2 hd⟩
    rcases T.cv w with rfl | rfl | rfl | rfl | rfl
    · exact (hw rfl).elim
    · exact hx h1 he (ou e he) hn'
    · exact hx h1 he (ov e he) hn'
    · have := (m_anchor (C.sym h) ha hl he).1
      subst this; exact ht_some (h3 he) rfl
    · exact hx h2 he he hn'
  by_cases h3 : C.ed l = some 3
  · have := (m_anchor (C.sym h) ha hl h3).2
    subst this
    obtain ⟨c, hc, h'⟩ := get (f6s o (C.ed m))
    simp only [Bool.and_eq_true] at h'
    exact main c hc h'.1.1.1 h'.1.1.2 h'.1.2 fun _ => h'.2
  · obtain ⟨c, hc, h'⟩ := get (f6 (some a) o (C.ed m))
    simp only [Bool.and_eq_true] at h'
    exact main c hc h'.1.1 h'.1.2 h'.2 fun k => (h3 k).elim

lemma hX : ∀ (h : Fin 26) (e : Fin 22), 20 ≤ h → h = ae e ∨ h = be e → be e = X := by decide

lemma L1b (T : Tr C t u v l m) {a : Fin 26} (h : C.H l t) (hl : C.S l a) (ha : C.S t a) (bt : C.Big t) (su : C.Sml u) (n2 : ¬C.Att l u) (n3 : ¬C.Att l v)
    (n4 : ¬C.Att m t) (n5 : ¬C.Att m u) (n6 : ¬C.Att m v) (n7 : ¬C.Att l m) : C.Ex := by
  have sl : C.Sml l := (msmall h hl ha).resolve_right bt.not_sml
  have nlu : ¬C.H l u := T.l1 h
  have nlv : ¬C.H l v := T.l2 h
  obtain ⟨o, ot, ov, oo⟩ := pick2 T.tv
  obtain ⟨s, hs⟩ := id su
  have main : ∀ c ∈ cs, zr s c = true → (∀ e, C.ed t = some e ∨ C.ed v = some e → c.testBit (ae e) = true ∨ c.testBit (be e) = true) →
      (∀ e, C.ed m = some e → (e = 3 ∨ C.H m u ∨ C.H m l ∧ c.testBit a = false) → c.testBit (ae e) = true ∨ c.testBit (be e) = true) → C.Ex := by
    intro c hc z h1 h2
    refine T.ext hc (fun w => w = u ∨ (w = l ∧ c.testBit a = false)) (Or.inr (Or.inl (Or.inl rfl))) ?_ ?_ (fun d h3 h4 h5 => ?_) (na n2) (na n3) (na n4) (na n5) (na n6)
      (na n7) ?_
    · rintro p q (rfl | ⟨rfl, -⟩) (rfl | ⟨rfl, -⟩) k
      exacts [C.irr k, nlu (C.sym k), nlu k, C.irr k]
    · rintro p d (rfl | ⟨rfl, x⟩) hd
      · exact zr_zero hs z hd
      · rw [uq sl hl d hd]; exact x
    · rw [uq sl hl d h4]
      by_cases k : c.testBit a = true
      · exact Or.inl k
      · exact Or.inr (Or.inl (Or.inr ⟨rfl, by simpa using k⟩))
    · rintro w e he hw hn
      rcases T.cv w with rfl | rfl | rfl | rfl | rfl
      · exact h1 e (Or.inl he)
      · exact (hw (Or.inl rfl)).elim
      · exact h1 e (Or.inr he)
      · exact (sml_ed sl he).elim
      · refine h2 e he (hn.imp_right ?_)
        rintro ⟨p, k, rfl | ⟨rfl, x⟩⟩
        exacts [Or.inl k, Or.inr ⟨k, x⟩]
  have tvn : ∀ e, C.ed t = some e ∨ C.ed v = some e → o = some e ∧ ∃ w, C.ed w = some e ∧ C.H w u := by
    rintro e (he | he)
    exacts [⟨ot e he, t, he, T.tu⟩, ⟨ov e he, v, he, C.sym T.uv⟩]
  have us : ∀ d, s = some d → C.S u d := fun d hd => (hs d).2 hd
  by_cases B : C.H m l ∧ wx s (C.ed m) = true
  · obtain ⟨hml, hw⟩ := B
    obtain ⟨p, e, hp, he, n3', hpe⟩ : ∃ p e, s = some p ∧ C.ed m = some e ∧ e ≠ 3 ∧ (p = ae e ∨ p = be e) := by
      cases hs' : s with
      | none => rw [hs'] at hw; simp [wx] at hw
      | some p =>
        cases he : C.ed m with
        | none => rw [hs', he] at hw; simp [wx] at hw
        | some e =>
          rw [hs', he] at hw
          simp only [wx, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hw
          exact ⟨p, e, rfl, rfl, hw⟩
    by_cases cond : o = none ∨ o = some 3 → p < 20
    · have wo : wx (some p) o = false := by
        rcases ho : o with _ | f
        · rfl
        · have : C.ed t = some f ∨ C.ed v = some f := by rcases oo with r | r <;> rw [← r, ho] <;> simp
          obtain ⟨-, w, hw', hwu⟩ := tvn f this
          exact wx_false (wv_false hw' (Or.inr ⟨u, hwu, fun d hd => us d (by rw [hp]; exact hd)⟩))
      obtain ⟨c, hc, h'⟩ := get (f9 p e o hpe wo cond)
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h'
      obtain ⟨gm, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h'
      · obtain ⟨f, hf, z1, z2⟩ : ∃ f, o = some f ∧ c.testBit (ae f) = false ∧ c.testBit (be f) = false := by
          rcases ho : o with _ | f
          · rw [ho] at h1; simp [ht] at h1
          · rw [ho] at h1; simp only [ht, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true'] at h1; exact ⟨f, rfl, h1⟩
        have f3 : f ≠ 3 := fun k => by rw [hf, k] at h2; simp at h2
        have hvf : C.ed v = some f := by
          rcases oo with r | r
          · exact (f3 (m_anchor h hl ha (by rw [← r, hf])).1).elim
          · rw [← r, hf]
        refine T.ext hc (fun w => w = v ∨ (w = l ∧ c.testBit a = false)) (Or.inr (Or.inr (Or.inl rfl))) ?_ ?_ (fun d h3 h4 h5 => ?_) (na n2) (na n3) (na n4) (na n5)
          (na n6) (na n7) ?_
        · rintro p q (rfl | ⟨rfl, -⟩) (rfl | ⟨rfl, -⟩) k
          exacts [C.irr k, nlv (C.sym k), nlv k, C.irr k]
        · rintro p d (rfl | ⟨rfl, x⟩) hd
          · exact miss_zero hvf f3 z1 z2 hd
          · rw [uq sl hl d hd]; exact x
        · rw [uq sl hl d h4]
          by_cases k : c.testBit a = true
          · exact Or.inl k
          · exact Or.inr (Or.inl (Or.inr ⟨rfl, by simpa using k⟩))
        · rintro w e' he' hw' -
          rcases T.cv w with rfl | rfl | rfl | rfl | rfl
          · exact (noBoth T.tv he' hvf).elim
          · exact (sml_ed su he').elim
          · exact (hw' (Or.inl rfl)).elim
          · exact (sml_ed sl he').elim
          · exact ht_some gm (he.symm.trans he')
      · exact main c hc (by rw [hp]; exact h1) (fun e' he' => ht_some h2 (tvn e' he').1) fun e' he' _ => ht_some gm (he.symm.trans he')
    · push Not at cond
      obtain ⟨oc, p20⟩ := cond
      have sm := C.ed_some he
      have bX := hX p e p20 hpe
      have aX : a ≠ X := fun k => n7 ⟨a, C.sym hml, hl, by rw [k, ← bX]; exact sm.2⟩
      have hup : C.S u p := us p hp
      have ap : a ≠ p := fun k => T.ntu ⟨a, T.tu, ha, by rw [k]; exact hup⟩
      obtain ⟨c, hc, h'⟩ := get (f7 a p aX ap (Or.inr p20))
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at h'
      refine main c hc (by rw [hp]; exact h'.1.2) (fun e' he' => ?_) fun e' he' hn => ?_
      · have o3 : e' = 3 := by
          have := (tvn e' he').1
          rcases oc with r | r
          · rw [r] at this; cases this
          · rw [r] at this; exact (Option.some.inj this).symm
        subst o3
        rcases he' with he' | he'
        · exact ht_some (h'.2.resolve_left (fun k => k (m_anchor h hl ha he').2)) rfl
        · exact (sp_nobig T.tv bt he').elim
      · rcases hn with r | r | ⟨-, r⟩
        · exact (n3' (Option.some.inj (he.symm.trans (r ▸ he')))).elim
        · exact (T.tm (C.o1 T.ul.symm h (C.sym T.tu) (C.sym hml) (C.sym r))).elim
        · exact (ff r h'.1.1).elim
  · obtain ⟨c, hc, h'⟩ := get (f6 s o (C.ed m))
    simp only [Bool.and_eq_true] at h'
    refine main c hc h'.1.1 (fun e he => ?_) fun e he hn => ?_
    · obtain ⟨h1, w, h2, h3⟩ := tvn e he
      exact hx h'.1.2 h2 h1 (Or.inr ⟨u, h3, us⟩)
    · rcases hn with r | r | ⟨r, -⟩
      · exact hx h'.2 he he (Or.inl r)
      · exact hx h'.2 he he (Or.inr ⟨u, r, us⟩)
      · have : wx s (C.ed m) = false := by by_contra k; exact B ⟨r, by simpa using k⟩
        rw [this, Bool.false_or] at h'
        exact ht_some h'.2 he

/-- A triangle vertex with two old neighbours has at most one such partner. -/
lemma Tr.uv_small (T : Tr C t u v l m) (bt : C.Big t) : C.Sml u ∨ C.Sml v := by
  rcases sml_or_big (C := C) u with h | b
  · exact Or.inl h
  rcases sml_or_big (C := C) v with h | d
  · exact Or.inr h
  exact (ne_of T.uv (nbig T.tu T.tv bt b d)).elim

lemma L1 (T : Tr C t u v l m) (h : C.Att l t) (n2 : ¬C.Att l u) (n3 : ¬C.Att l v) (n4 : ¬C.Att m t) (n5 : ¬C.Att m u) (n6 : ¬C.Att m v) (n7 : ¬C.Att l m) : C.Ex := by
  obtain ⟨a, h, hl, ha⟩ := h
  rcases sml_or_big (C := C) t with st | bt
  · exact L1a T h hl ha st n2 n3 n4 n5 n6 n7
  rcases T.uv_small bt with s | s
  · exact L1b T h hl ha bt s n2 n3 n4 n5 n6 n7
  · exact L1b T.swap h hl ha bt s n3 n2 n4 n6 n5 n7

/-! ### Two such bases, both at the triangle -/

lemma L2a (T : Tr C t u v l m) {a b : Fin 26} (h : C.H l t) (hl : C.S l a) (ha : C.S t a) (h' : C.H m t) (hm : C.S m b) (hb : C.S t b) (su : C.Sml u)
    (n2 : ¬C.Att l u) (n3 : ¬C.Att l v) (n5 : ¬C.Att m u) (n6 : ¬C.Att m v) (n7 : ¬C.Att l m) : C.Ex := by
  have ab : a ≠ b := fun e => by subst e; exact T.lm (C.o5 (C.sym h) (C.sym h') ha hl hm)
  have bt : ¬C.Sml t := fun s => ab (uq s hb a ha)
  have sl := (msmall h hl ha).resolve_right bt
  have sm := (msmall h' hm hb).resolve_right bt
  have nlm := T.lmr h h'
  have nlu : ¬C.H l u := T.l1 h
  have nmu : ¬C.H m u := T.flip.l1 h'
  obtain ⟨s, hs⟩ := id su
  obtain ⟨c, hc, k⟩ := get (f6 s (C.ed v) none)
  simp only [Bool.and_eq_true] at k
  refine T.ext hc (fun w => w = u ∨ (w = l ∧ c.testBit a = false) ∨ (w = m ∧ c.testBit b = false)) (Or.inr (Or.inl (Or.inl rfl))) ?_ ?_ (fun d h3 h4 h5 => ?_)
    (na n2) (na n3) (fun d h3 h4 h5 => ?_) (na n5) (na n6) (na n7) ?_
  · rintro p q (rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩) (rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩) k
    exacts [C.irr k, nlu (C.sym k), nmu (C.sym k), nlu k, C.irr k, nlm k, nmu k, nlm (C.sym k), C.irr k]
  · rintro p d (rfl | ⟨rfl, x⟩ | ⟨rfl, x⟩) hd
    · exact zr_zero hs k.1.1 hd
    · rw [uq sl hl d hd]; exact x
    · rw [uq sm hm d hd]; exact x
  · rw [uq sl hl d h4]
    by_cases k : c.testBit a = true
    · exact Or.inl k
    · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨rfl, by simpa using k⟩)))
  · rw [uq sm hm d h4]
    by_cases k : c.testBit b = true
    · exact Or.inl k
    · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨rfl, by simpa using k⟩)))
  · rintro w e he hw hn
    rcases T.cv w with rfl | rfl | rfl | rfl | rfl
    · exact (ab ((m_anchor h hl ha he).2.trans (m_anchor h' hm hb he).2.symm)).elim
    · exact (hw (Or.inl rfl)).elim
    · exact hx k.1.2 he he (Or.inr ⟨u, C.sym T.uv, fun d hd => (hs d).2 hd⟩)
    · exact (sml_ed sl he).elim
    · exact (sml_ed sm he).elim

lemma L2 (T : Tr C t u v l m) (h : C.Att l t) (h' : C.Att m t) (n2 : ¬C.Att l u) (n3 : ¬C.Att l v) (n5 : ¬C.Att m u) (n6 : ¬C.Att m v) (n7 : ¬C.Att l m) : C.Ex := by
  obtain ⟨a, h, hl, ha⟩ := h
  obtain ⟨b, h', hm, hb⟩ := h'
  have bt : C.Big t := (sml_or_big t).resolve_left fun s => by
    have := uq s hb a ha
    subst this; exact T.lm (C.o5 (C.sym h) (C.sym h') ha hl hm)
  rcases T.uv_small bt with s | s
  · exact L2a T h hl ha h' hm hb s n2 n3 n5 n6 n7
  · exact L2a T.swap h hl ha h' hm hb s n3 n2 n6 n5 n7

lemma L2c (T : Tr C t u v l m) {a b : Fin 26} (h : C.H l t) (hl : C.S l a) (ha : C.S t a) (h' : C.H m u) (hm : C.S m b) (hb : C.S u b) (sl : C.Sml l) (su : C.Sml u)
    (n2 : ¬C.Att l u) (n3 : ¬C.Att l v) (n4 : ¬C.Att m t) (n6 : ¬C.Att m v) (n7 : ¬C.Att l m) : C.Ex := by
  have nlu : ¬C.H l u := T.l1 h
  have hs : ∀ d, C.S u d ↔ some b = some d := fun d => ⟨fun hd => by rw [uq su hb d hd], fun e => by cases e; exact hb⟩
  obtain ⟨o, ot, ov, -⟩ := pick2 T.tv
  obtain ⟨c, hc, k⟩ := get (f6 (some b) o (C.ed m))
  simp only [Bool.and_eq_true] at k
  refine T.ext hc (fun w => w = u ∨ (w = l ∧ c.testBit a = false)) (Or.inr (Or.inl (Or.inl rfl))) ?_ ?_ (fun d h3 h4 h5 => ?_)
    (na n2) (na n3) (na n4) (fun _ _ _ _ => Or.inr (Or.inr (Or.inl rfl))) (na n6) (na n7) ?_
  · rintro p q (rfl | ⟨rfl, -⟩) (rfl | ⟨rfl, -⟩) k
    exacts [C.irr k, nlu (C.sym k), nlu k, C.irr k]
  · rintro p d (rfl | ⟨rfl, x⟩) hd
    · exact zr_zero hs k.1.1 hd
    · rw [uq sl hl d hd]; exact x
  · rw [uq sl hl d h4]
    by_cases k : c.testBit a = true
    · exact Or.inl k
    · exact Or.inr (Or.inl (Or.inr ⟨rfl, by simpa using k⟩))
  · rintro w e he hw hn
    rcases T.cv w with rfl | rfl | rfl | rfl | rfl
    · exact hx k.1.2 he (ot e he) (Or.inr ⟨u, T.tu, fun d hd => (hs d).2 hd⟩)
    · exact (hw (Or.inl rfl)).elim
    · exact hx k.1.2 he (ov e he) (Or.inr ⟨u, C.sym T.uv, fun d hd => (hs d).2 hd⟩)
    · exact (sml_ed sl he).elim
    · exact hx k.2 he he (Or.inl (m_anchor (C.sym h') hb hm he).1)

/-- `t` gets 1 and `b` is 1. -/
lemma L2d (T : Tr C t u v l m) {a b : Fin 26} (h : C.H l t) (hl : C.S l a) (ha : C.S t a) (h' : C.H m u) (hm : C.S m b) (hb : C.S u b) (st : C.Sml t) (su : C.Sml u)
    (n2 : ¬C.Att l u) (n3 : ¬C.Att l v) (n4 : ¬C.Att m t) (n6 : ¬C.Att m v) (n7 : ¬C.Att l m) {c : ℕ} (hc : c ∈ cs) (z : c.testBit a = false) (o : c.testBit b = true)
    (hv' : ht (C.ed v) c = true) (sp : a = 21 ∨ b = 21 → ht (some 3) c = true) : C.Ex := by
  refine T.ext hc (fun w => w = t) (Or.inl rfl) (by rintro _ _ rfl rfl; exact C.irr) (by rintro _ d rfl hd; rw [uq st ha d hd]; exact z)
    (fun _ _ _ _ => Or.inr (Or.inr rfl)) (na n2) (na n3) (na n4) (fun d _ _ h5 => by rw [uq su hb d h5]; exact Or.inl o) (na n6) (na n7) ?_
  rintro w e he hw -
  rcases T.cv w with rfl | rfl | rfl | rfl | rfl
  · exact (hw rfl).elim
  · exact (sml_ed su he).elim
  · exact ht_some hv' he
  · have := m_anchor (C.sym h) ha hl he
    exact ht_some (sp (Or.inl this.2)) (by rw [this.1])
  · have := m_anchor (C.sym h') hb hm he
    exact ht_some (sp (Or.inr this.2)) (by rw [this.1])

lemma L2' (T : Tr C t u v l m) (h : C.Att l t) (h' : C.Att m u) (n2 : ¬C.Att l u) (n3 : ¬C.Att l v) (n4 : ¬C.Att m t) (n6 : ¬C.Att m v) (n7 : ¬C.Att l m) : C.Ex := by
  obtain ⟨a, h, hl, ha⟩ := h
  obtain ⟨b, h', hm, hb⟩ := h'
  rcases sml_or_big (C := C) t with st | bt <;> rcases sml_or_big (C := C) u with su | bu
  · have ab : a ≠ b := fun e => T.ntu ⟨a, T.tu, ha, e ▸ hb⟩
    have w1 : wv (some a) (C.ed v) = false := by
      rcases he : C.ed v with _ | e
      · rfl
      · exact wv_false he (Or.inr ⟨t, C.sym T.tv, fun d hd => by cases hd; exact ha⟩)
    have w2 : wv (some b) (C.ed v) = false := by
      rcases he : C.ed v with _ | e
      · rfl
      · exact wv_false he (Or.inr ⟨u, C.sym T.uv, fun d hd => by cases hd; exact hb⟩)
    have spc : ∀ {c}, (!(a == 21 || b == 21) || ht (some 3) c) = true → a = 21 ∨ b = 21 → ht (some 3) c = true := by
      intro c h k
      have : (a == 21 || b == 21) = true := by simpa using k
      rw [this] at h; simpa using h
    have k := f10 a b (C.ed v) ab (C.o4 T.tu ha hb) w1 w2
    rw [Bool.or_eq_true] at k
    rcases k with k | k
    · obtain ⟨c, hc, k⟩ := get k
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at k
      exact L2d T h hl ha h' hm hb st su n2 n3 n4 n6 n7 hc (by simpa [zr] using k.1.1.1) k.1.1.2 k.1.2 (spc k.2)
    · obtain ⟨c, hc, k⟩ := get k
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at k
      exact L2d T.sw.flip h' hm hb h hl ha su st n4 n6 n2 n3 (fun x => n7 x.symm) hc (by simpa [zr] using k.1.1.1) k.1.1.2 k.1.2 fun x => spc k.2 x.symm
  · exact L2c T.sw.flip h' hm hb h hl ha ((msmall h' hm hb).resolve_right bu.not_sml) st n4 n6 n2 n3 fun x => n7 x.symm
  · exact L2c T h hl ha h' hm hb ((msmall h hl ha).resolve_right bt.not_sml) su n2 n3 n4 n6 n7
  · have sv : C.Sml v := (T.uv_small bt).resolve_left bu.not_sml
    have sl := (msmall h hl ha).resolve_right bt.not_sml
    have sm := (msmall h' hm hb).resolve_right bu.not_sml
    have nlm : ¬C.H l m := T.sq h h'
    have nlv : ¬C.H l v := T.l2 h
    have nmv : ¬C.H m v := T.flip.l3 h'
    obtain ⟨s, hs⟩ := id sv
    obtain ⟨c, hc, k⟩ := get (f6 s none none)
    simp only [Bool.and_eq_true] at k
    refine T.ext hc (fun w => w = v ∨ (w = l ∧ c.testBit a = false) ∨ (w = m ∧ c.testBit b = false)) (Or.inr (Or.inr (Or.inl rfl))) ?_ ?_ (fun d h3 h4 h5 => ?_)
      (na n2) (na n3) (na n4) (fun d h3 h4 h5 => ?_) (na n6) (na n7) ?_
    · rintro p q (rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩) (rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩) k
      exacts [C.irr k, nlv (C.sym k), nmv (C.sym k), nlv k, C.irr k, nlm k, nmv k, nlm (C.sym k), C.irr k]
    · rintro p d (rfl | ⟨rfl, x⟩ | ⟨rfl, x⟩) hd
      · exact zr_zero hs k.1.1 hd
      · rw [uq sl hl d hd]; exact x
      · rw [uq sm hm d hd]; exact x
    · rw [uq sl hl d h4]
      by_cases k : c.testBit a = true
      · exact Or.inl k
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨rfl, by simpa using k⟩)))
    · rw [uq sm hm d h4]
      by_cases k : c.testBit b = true
      · exact Or.inl k
      · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨rfl, by simpa using k⟩)))
    · rintro w e he hw -
      rcases T.cv w with rfl | rfl | rfl | rfl | rfl
      · have := (m_anchor h hl ha he).1; subst this; exact (sp_nobig (C.sym T.tu) bu he).elim
      · have := (m_anchor h' hm hb he).1; subst this; exact (sp_nobig T.tu bt he).elim
      · exact (hw (Or.inl rfl)).elim
      · exact (sml_ed sl he).elim
      · exact (sml_ed sm he).elim

/-! ### A base with an old ray and `l`, `m` -/

lemma L4 (T : Tr C t u v l m) (h : C.Att l t) (h' : C.Att l m) (n2 : ¬C.Att l u) (n3 : ¬C.Att l v) (n4 : ¬C.Att m t) (n5 : ¬C.Att m u) (n6 : ¬C.Att m v) : C.Ex := by
  obtain ⟨a, h, hl, ha⟩ := h
  obtain ⟨b, h', hl', hm⟩ := h'
  have ab : a ≠ b := fun e => by subst e; exact T.tm (C.o5 h h' hl ha hm)
  have bl : ¬C.Sml l := fun s => ab (uq s hl' a hl)
  have st := (msmall h hl ha).resolve_left bl
  have sm := (msmall h' hl' hm).resolve_left bl
  have ntm : ¬C.H t m := fun k => T.lmr h (C.sym k) h'
  have hs : ∀ d, C.S t d ↔ some a = some d := fun d => ⟨fun hd => by rw [uq st ha d hd], fun e => by cases e; exact ha⟩
  obtain ⟨o, ou, ov, -⟩ := pick2 T.uv
  obtain ⟨c, hc, k⟩ := get (f6 (some a) o none)
  simp only [Bool.and_eq_true] at k
  refine T.ext hc (fun w => w = t ∨ (w = m ∧ c.testBit b = false)) (Or.inl (Or.inl rfl)) ?_ ?_ (fun _ _ _ _ => Or.inr (Or.inr (Or.inl rfl)))
    (na n2) (na n3) (na n4) (na n5) (na n6) (fun d h3 h4 h5 => ?_) ?_
  · rintro p q (rfl | ⟨rfl, -⟩) (rfl | ⟨rfl, -⟩) k
    exacts [C.irr k, ntm k, ntm (C.sym k), C.irr k]
  · rintro p d (rfl | ⟨rfl, x⟩) hd
    · exact zr_zero hs k.1.1 hd
    · rw [uq sm hm d hd]; exact x
  · rw [uq sm hm d h5]
    by_cases k : c.testBit b = true
    · exact Or.inl k
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, by simpa using k⟩))
  · rintro w e he hw -
    rcases T.cv w with rfl | rfl | rfl | rfl | rfl
    · exact (hw (Or.inl rfl)).elim
    · exact hx k.1.2 he (ou e he) (Or.inr ⟨t, C.sym T.tu, fun d hd => (hs d).2 hd⟩)
    · exact hx k.1.2 he (ov e he) (Or.inr ⟨t, C.sym T.tv, fun d hd => (hs d).2 hd⟩)
    · exact (ab ((m_anchor (C.sym h) ha hl he).2.trans (m_anchor (C.sym h') hm hl' he).2.symm)).elim
    · exact (sml_ed sm he).elim

lemma L3a (T : Tr C t u v l m) {a : Fin 26} (h : C.H l m) (hl : C.S l a) (hm : C.S m a) (sl : C.Sml l) (st : C.Sml t) (nlt : ¬C.H l t)
    (n1 : ¬C.Att l t) (n2 : ¬C.Att l u) (n3 : ¬C.Att l v) (n4 : ¬C.Att m t) (n5 : ¬C.Att m u) (n6 : ¬C.Att m v) : C.Ex := by
  obtain ⟨s, hs⟩ := id st
  obtain ⟨o, ou, ov, -⟩ := pick2 T.uv
  obtain ⟨c, hc, k⟩ := get (f6 s o (C.ed m))
  simp only [Bool.and_eq_true] at k
  refine T.ext hc (fun w => w = t ∨ (w = l ∧ c.testBit a = false)) (Or.inl (Or.inl rfl)) ?_ ?_ (na n1)
    (na n2) (na n3) (na n4) (na n5) (na n6) (fun d h3 h4 h5 => ?_) ?_
  · rintro p q (rfl | ⟨rfl, -⟩) (rfl | ⟨rfl, -⟩) k
    exacts [C.irr k, nlt (C.sym k), nlt k, C.irr k]
  · rintro p d (rfl | ⟨rfl, x⟩) hd
    · exact zr_zero hs k.1.1 hd
    · rw [uq sl hl d hd]; exact x
  · rw [uq sl hl d h4]
    by_cases k : c.testBit a = true
    · exact Or.inl k
    · exact Or.inr (Or.inl (Or.inr ⟨rfl, by simpa using k⟩))
  · rintro w e he hw -
    rcases T.cv w with rfl | rfl | rfl | rfl | rfl
    · exact (hw (Or.inl rfl)).elim
    · exact hx k.1.2 he (ou e he) (Or.inr ⟨t, C.sym T.tu, fun d hd => (hs d).2 hd⟩)
    · exact hx k.1.2 he (ov e he) (Or.inr ⟨t, C.sym T.tv, fun d hd => (hs d).2 hd⟩)
    · exact (sml_ed sl he).elim
    · exact hx k.2 he he (Or.inl (m_anchor h hl hm he).1)

lemma L3b (T : Tr C t u v l m) {a : Fin 26} (h : C.H l m) (hl : C.S l a) (hm : C.S m a) (sl : C.Sml l) (bt : C.Big t) (bu : C.Big u) (hlv : C.H l v)
    (n1 : ¬C.Att l t) (n2 : ¬C.Att l u) (n3 : ¬C.Att l v) (n4 : ¬C.Att m t) (n5 : ¬C.Att m u) (n6 : ¬C.Att m v) : C.Ex := by
  have sv : C.Sml v := (T.uv_small bt).resolve_left bu.not_sml
  have nlt : ¬C.H l t := fun k => T.l2 k hlv
  have nlu : ¬C.H l u := fun k => T.l3 k hlv
  obtain ⟨c, hc, k3, z⟩ := avoid T.tu bt bu
  have g : ∀ d, C.S l d → c.testBit d = true ∨ c.testBit a = false := fun d hd => by
    rw [uq sl hl d hd]; cases c.testBit a <;> simp
  have gm : ∀ e, C.ed m = some e → c.testBit (ae e) = true ∨ c.testBit (be e) = true := fun e he => ht_some k3 (by rw [(m_anchor h hl hm he).1])
  rcases hit_or_miss (C := C) u c with gu | ⟨f, hf, z1, z2⟩
  · refine T.ext hc (fun w => w = t ∨ (w = l ∧ c.testBit a = false)) (Or.inl (Or.inl rfl)) ?_ ?_ (na n1)
      (na n2) (na n3) (na n4) (na n5) (na n6) (fun d h3 h4 h5 => (g d h4).imp_right fun x => Or.inl (Or.inr ⟨rfl, x⟩)) ?_
    · rintro p q (rfl | ⟨rfl, -⟩) (rfl | ⟨rfl, -⟩) k
      exacts [C.irr k, nlt (C.sym k), nlt k, C.irr k]
    · rintro p d (rfl | ⟨rfl, x⟩) hd
      · exact z d hd
      · rw [uq sl hl d hd]; exact x
    · rintro w e he hw -
      rcases T.cv w with rfl | rfl | rfl | rfl | rfl
      exacts [(hw (Or.inl rfl)).elim, gu e he, (sml_ed sv he).elim, (sml_ed sl he).elim, gm e he]
  · have f3 : f ≠ 3 := fun e => by subst e; exact sp_nobig T.tu bt hf
    refine T.ext hc (fun w => w = u ∨ (w = l ∧ c.testBit a = false)) (Or.inr (Or.inl (Or.inl rfl))) ?_ ?_ (na n1)
      (na n2) (na n3) (na n4) (na n5) (na n6) (fun d h3 h4 h5 => (g d h4).imp_right fun x => Or.inl (Or.inr ⟨rfl, x⟩)) ?_
    · rintro p q (rfl | ⟨rfl, -⟩) (rfl | ⟨rfl, -⟩) k
      exacts [C.irr k, nlu (C.sym k), nlu k, C.irr k]
    · rintro p d (rfl | ⟨rfl, x⟩) hd
      · exact miss_zero hf f3 z1 z2 hd
      · rw [uq sl hl d hd]; exact x
    · rintro w e he hw -
      rcases T.cv w with rfl | rfl | rfl | rfl | rfl
      exacts [(noBoth T.tu he hf).elim, (hw (Or.inl rfl)).elim, (sml_ed sv he).elim, (sml_ed sl he).elim, gm e he]

lemma L3 (T : Tr C t u v l m) {a : Fin 26} (h : C.H l m) (hl : C.S l a) (hm : C.S m a) (sl : C.Sml l)
    (n1 : ¬C.Att l t) (n2 : ¬C.Att l u) (n3 : ¬C.Att l v) (n4 : ¬C.Att m t) (n5 : ¬C.Att m u) (n6 : ¬C.Att m v) : C.Ex := by
  by_cases a1 : C.Sml t ∧ ¬C.H l t
  · exact L3a T h hl hm sl a1.1 a1.2 n1 n2 n3 n4 n5 n6
  by_cases a2 : C.Sml u ∧ ¬C.H l u
  · exact L3a T.rot h hl hm sl a2.1 a2.2 n2 n3 n1 n5 n6 n4
  by_cases a3 : C.Sml v ∧ ¬C.H l v
  · exact L3a T.rot.rot h hl hm sl a3.1 a3.2 n3 n1 n2 n6 n4 n5
  have a1 : ¬C.H l t → C.Big t := fun k => (sml_or_big t).resolve_left fun s => a1 ⟨s, k⟩
  have a2 : ¬C.H l u → C.Big u := fun k => (sml_or_big u).resolve_left fun s => a2 ⟨s, k⟩
  have a3 : ¬C.H l v → C.Big v := fun k => (sml_or_big v).resolve_left fun s => a3 ⟨s, k⟩
  by_cases b1 : C.H l t
  · exact L3b T.rot h hl hm sl (a2 (T.l1 b1)) (a3 (T.l2 b1)) b1 n2 n3 n1 n5 n6 n4
  by_cases b2 : C.H l u
  · exact L3b T.rot.rot h hl hm sl (a3 (T.l3 b2)) (a1 b1) b2 n3 n1 n2 n6 n4 n5
  by_cases b3 : C.H l v
  · exact L3b T h hl hm sl (a1 b1) (a2 b2) b3 n1 n2 n3 n4 n5 n6
  exact (ne_of T.uv (nbig T.tu T.tv (a1 b1) (a2 b2) (a3 b3))).elim

/-- **One triangle of outside rays.** -/
theorem one_triangle (T : Tr C t u v l m) : C.Ex := by
  have once : ∀ {t u v l m}, Tr C t u v l m → C.Att l t → ¬C.Att l u ∧ ¬C.Att l v := fun T ⟨_, h, _⟩ => ⟨fun ⟨_, h', _⟩ => T.l1 h h', fun ⟨_, h', _⟩ => T.l2 h h'⟩
  -- `l` is in a base with `t`
  have A : ∀ {t u v l m}, Tr C t u v l m → C.Att l t → C.Ex := by
    intro t u v l m T h
    obtain ⟨n2, n3⟩ := once T h
    obtain ⟨-, h1, -⟩ := id h
    by_cases q : C.Att l m
    · obtain ⟨-, q1, -⟩ := id q
      exact L4 T h q n2 n3 (fun ⟨_, k, _⟩ => T.lmr h1 k q1) (fun ⟨_, k, _⟩ => T.sq h1 k q1) (fun ⟨_, k, _⟩ => T.swap.sq h1 k q1)
    by_cases b1 : C.Att m t
    · obtain ⟨n5, n6⟩ := once T.flip b1
      exact L2 T h b1 n2 n3 n5 n6 q
    by_cases b2 : C.Att m u
    · exact L2' T h b2 n2 n3 b1 (fun ⟨_, k, _⟩ => by obtain ⟨_, k', _⟩ := b2; exact T.flip.l3 k' k) q
    by_cases b3 : C.Att m v
    · exact L2' T.swap h b3 n3 n2 b1 b2 q
    exact L1 T h n2 n3 b1 b2 b3 q
  by_cases a1 : C.Att l t
  · exact A T a1
  by_cases a2 : C.Att l u
  · exact A T.rot a2
  by_cases a3 : C.Att l v
  · exact A T.rot.rot a3
  by_cases b1 : C.Att m t
  · exact A T.flip b1
  by_cases b2 : C.Att m u
  · exact A T.rot.flip b2
  by_cases b3 : C.Att m v
  · exact A T.rot.rot.flip b3
  by_cases q : C.Att l m
  · obtain ⟨a, h, h1, h2⟩ := q
    rcases msmall h h1 h2 with s | s
    · exact L3 T h h1 h2 s a1 a2 a3 b1 b2 b3
    · exact L3 T.flip (C.sym h) h2 h1 s b1 b2 b3 a1 a2 a3
  · exact L0 T a1 a2 a3 b1 b2 b3 q

/-! ### Two triangles -/

/-- Two triangles with the common ray `z`. -/
structure Bow (C : Conf W) (z x y x' y' : W) : Prop where
  zx : C.H z x
  zy : C.H z y
  xy : C.H x y
  zx' : C.H z x'
  zy' : C.H z y'
  xy' : C.H x' y'
  n1 : x ≠ x'
  n2 : x ≠ y'
  n3 : y ≠ x'
  n4 : y ≠ y'
  cv : ∀ w, w = z ∨ w = x ∨ w = y ∨ w = x' ∨ w = y'

namespace Bow
variable {z x y x' y' : W}

lemma s1 (B : Bow C z x y x' y') : Bow C z y x x' y' := ⟨B.zy, B.zx, C.sym B.xy, B.zx', B.zy', B.xy', B.n3, B.n4, B.n1, B.n2, fun w => by rcases B.cv w with h | h | h | h | h <;> simp [h]⟩
lemma s2 (B : Bow C z x y x' y') : Bow C z x' y' x y := ⟨B.zx', B.zy', B.xy', B.zx, B.zy, B.xy, B.n1.symm, B.n3.symm, B.n2.symm, B.n4.symm, fun w => by rcases B.cv w with h | h | h | h | h <;> simp [h]⟩

lemma c1 (B : Bow C z x y x' y') : ¬C.H x x' := fun h => B.n3 (C.o1 (ne_of B.zx) B.zy B.xy B.zx' h)

/-- Right angles away from `z`. -/
lemma away (B : Bow C z x y x' y') {p q : W} (h : C.H p q) (hp : p ≠ z) (hq : q ≠ z) : (p = x ∧ q = y ∨ p = y ∧ q = x) ∨ (p = x' ∧ q = y' ∨ p = y' ∧ q = x') := by
  have a := B.c1; have b := B.s1.c1; have d := B.s2.s1.c1; have e := B.s1.s2.s1.c1
  rcases B.cv p with r | r | r | r | r <;> rcases B.cv q with r' | r' | r' | r' | r' <;> first | exact (hp r).elim | exact (hq r').elim | skip
  all_goals subst r; subst r'
  · exact (C.irr h).elim
  · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
  · exact (a h).elim
  · exact (d (C.sym h)).elim
  · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
  · exact (C.irr h).elim
  · exact (b h).elim
  · exact (e (C.sym h)).elim
  · exact (a (C.sym h)).elim
  · exact (b (C.sym h)).elim
  · exact (C.irr h).elim
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact (d h).elim
  · exact (e h).elim
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact (C.irr h).elim

lemma noM (B : Bow C z x y x' y') : ∀ p q a, C.H p q → C.S p a → C.S q a → False := by
  have k : ∀ {p q r a}, C.H p q → C.H p r → C.H q r → C.S p a → C.S q a → False := fun h h1 h2 ha hb => C.o2 (ne_of h) h1 h2 ha hb
  intro p q a h h1 h2
  have zq : ∀ {q}, C.H z q → C.S z a → C.S q a → False := by
    intro q h h1 h2
    rcases B.cv q with r | r | r | r | r <;> subst r
    exacts [C.irr h, k h B.zy B.xy h1 h2, k h B.zx (C.sym B.xy) h1 h2, k h B.zy' B.xy' h1 h2, k h B.zx' (C.sym B.xy') h1 h2]
  by_cases hp : p = z
  · subst hp; exact zq h h1 h2
  by_cases hq : q = z
  · subst hq; exact zq (C.sym h) h2 h1
  rcases B.away h hp hq with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  exacts [k h (C.sym B.zx) (C.sym B.zy) h1 h2, k h (C.sym B.zy) (C.sym B.zx) h1 h2, k h (C.sym B.zx') (C.sym B.zy') h1 h2, k h (C.sym B.zy') (C.sym B.zx') h1 h2]

/-- Extension: `I` meets both triangles. -/
lemma ext (B : Bow C z x y x' y') {c : ℕ} (hc : c ∈ cs) (I : W → Prop) (h1 : I z ∨ I x ∨ I y) (h2 : I z ∨ I x' ∨ I y') (ind : ∀ p q, I p → I q → ¬C.H p q)
    (zero : ∀ p a, I p → C.S p a → c.testBit a = false)
    (nd : ∀ w e, C.ed w = some e → ¬I w → (e = 3 ∨ ∃ u, C.H w u ∧ I u) → c.testBit (ae e) = true ∨ c.testBit (be e) = true) : C.Ex := by
  have key : ∀ q r, C.H z q → C.H z r → C.H q r → I z ∨ I q ∨ I r := by
    intro q r a b d
    rcases B.away d (ne_of a).symm (ne_of b).symm with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [h1, h1.imp_right Or.symm, h2, h2.imp_right Or.symm]
  refine Conf.ext hc I ind zero (fun p q r a b d => ?_) (fun p q a h h1 h2 => (B.noM p q a h h1 h2).elim) nd
  by_cases hp : p = z
  · subst hp; exact key q r a b d
  by_cases hq : q = z
  · subst hq; rcases key p r (C.sym a) d b with h | h | h <;> simp [h]
  by_cases hr : r = z
  · subst hr; rcases key p q (C.sym b) (C.sym d) a with h | h | h <;> simp [h]
  exfalso
  rcases B.away a hp hq with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    rcases B.away b hp hr with (⟨e, rfl⟩ | ⟨e, rfl⟩) | (⟨e, rfl⟩ | ⟨e, rfl⟩) <;>
      first | exact C.irr d | exact ne_of B.xy e | exact ne_of B.xy e.symm | exact ne_of B.xy' e | exact ne_of B.xy' e.symm | exact B.n1 e | exact B.n1 e.symm |
        exact B.n2 e | exact B.n2 e.symm | exact B.n3 e | exact B.n3 e.symm | exact B.n4 e | exact B.n4 e.symm

lemma small_z (B : Bow C z x y x' y') (sz : C.Sml z) : C.Ex := by
  obtain ⟨s, hs⟩ := sz
  obtain ⟨o, o1, o2, -⟩ := pick2 B.xy
  obtain ⟨o', o3, o4, -⟩ := pick2 B.xy'
  obtain ⟨c, hc, k⟩ := get (f6 s o o')
  simp only [Bool.and_eq_true] at k
  have n : ∀ {w}, C.H z w → ∀ e : Fin 22, e = 3 ∨ ∃ p, C.H w p ∧ ∀ a, s = some a → C.S p a := fun h _ => Or.inr ⟨z, C.sym h, fun a ha => (hs a).2 ha⟩
  refine B.ext hc (fun w => w = z) (Or.inl rfl) (Or.inl rfl) (by rintro _ _ rfl rfl; exact C.irr) (by rintro _ a rfl ha; exact zr_zero hs k.1.1 ha) ?_
  rintro w e he hw -
  rcases B.cv w with rfl | rfl | rfl | rfl | rfl
  exacts [(hw rfl).elim, hx k.1.2 he (o1 e he) (n B.zx e), hx k.1.2 he (o2 e he) (n B.zy e), hx k.2 he (o3 e he) (n B.zx' e), hx k.2 he (o4 e he) (n B.zy' e)]

lemma big_z (B : Bow C z x y x' y') (bz : C.Big z) (sx : C.Sml x) (sy : C.Sml y) (sy' : C.Sml y') : C.Ex := by
  obtain ⟨s, hs⟩ := id sy
  obtain ⟨s', hs'⟩ := id sy'
  have nyy : ¬C.H y y' := B.s1.s2.s1.s2.c1
  have two : ∀ c ∈ cs, zr s c = true → zr s' c = true → (∀ e, C.ed z = some e → c.testBit (ae e) = true ∨ c.testBit (be e) = true) →
      (∀ e, C.ed x' = some e → c.testBit (ae e) = true ∨ c.testBit (be e) = true) → C.Ex := by
    intro c hc z1 z2 h1 h2
    refine B.ext hc (fun w => w = y ∨ w = y') (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) ?_ ?_ ?_
    · rintro p q (rfl | rfl) (rfl | rfl) k
      exacts [C.irr k, nyy k, nyy (C.sym k), C.irr k]
    · rintro p a (rfl | rfl) ha
      exacts [zr_zero hs z1 ha, zr_zero hs' z2 ha]
    · rintro w e he hw -
      rcases B.cv w with rfl | rfl | rfl | rfl | rfl
      exacts [h1 e he, (sml_ed sx he).elim, (hw (Or.inl rfl)).elim, h2 e he, (hw (Or.inr rfl)).elim]
  by_cases h3 : C.ed z = some 3
  · have r := C.ed_some h3
    have ne : ∀ {w s}, C.H z w → (∀ a, C.S w a ↔ s = some a) → s ≠ some 2 ∧ s ≠ some 8 := fun h hs =>
      ⟨fun e => B.noM _ _ 2 h r.1 ((hs 2).2 e), fun e => B.noM _ _ 8 h r.2 ((hs 8).2 e)⟩
    obtain ⟨c, hc, k⟩ := get (f11s s s' (ne B.zy hs) (ne B.zy' hs'))
    simp only [Bool.and_eq_true] at k
    refine two c hc k.1.1 k.1.2 (fun e he => ht_some k.2 (h3.symm.trans he)) fun e he => (noBoth B.zx' h3 he).elim
  · obtain ⟨c, hc, k⟩ := get (f11 s s')
    simp only [Bool.and_eq_true] at k
    rcases hit_or_miss (C := C) x' c with gx | ⟨f, hf, z1, z2⟩
    · rcases hit_or_miss (C := C) z c with gz | ⟨f, hf, z1, z2⟩
      · exact two c hc k.1 k.2 gz gx
      · refine B.ext hc (fun w => w = z) (Or.inl rfl) (Or.inl rfl) (by rintro _ _ rfl rfl; exact C.irr)
          (by rintro _ a rfl ha; exact miss_zero hf (fun e => h3 (by rw [hf, e])) z1 z2 ha) ?_
        rintro w e he hw -
        rcases B.cv w with rfl | rfl | rfl | rfl | rfl
        exacts [(hw rfl).elim, (sml_ed sx he).elim, (sml_ed sy he).elim, gx e he, (sml_ed sy' he).elim]
    · have f3 : f ≠ 3 := fun e => by subst e; exact sp_nobig B.zx' bz hf
      have nyx : ¬C.H y x' := B.s1.c1
      refine B.ext hc (fun w => w = y ∨ w = x') (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl (Or.inr rfl))) ?_ ?_ ?_
      · rintro p q (rfl | rfl) (rfl | rfl) k
        exacts [C.irr k, nyx k, nyx (C.sym k), C.irr k]
      · rintro p a (rfl | rfl) ha
        exacts [zr_zero hs k.1 ha, miss_zero hf f3 z1 z2 ha]
      · rintro w e he hw -
        rcases B.cv w with rfl | rfl | rfl | rfl | rfl
        exacts [(noBoth B.zx' he hf).elim, (sml_ed sx he).elim, (hw (Or.inl rfl)).elim, (hw (Or.inr rfl)).elim, (sml_ed sy' he).elim]

/-- **Two triangles of outside rays.** -/
theorem two_triangles (B : Bow C z x y x' y') : C.Ex := by
  rcases sml_or_big (C := C) z with s | bz
  · exact B.small_z s
  have o : ∀ {p q}, C.H z p → C.H z q → p ≠ q → C.Big p → C.Sml q := fun h h' n b => (sml_or_big _).resolve_right fun b' => n (nbig h h' bz b b')
  rcases sml_or_big (C := C) x with sx | bx
  · rcases sml_or_big (C := C) y with sy | b
    · rcases sml_or_big (C := C) y' with sy' | b
      · exact B.big_z bz sx sy sy'
      · exact B.s2.s1.s2.big_z bz sx sy (o B.zy' B.zx' (ne_of B.xy').symm b)
    · exact B.s1.s2.big_z bz (o B.zy B.zx' B.n3 b) (o B.zy B.zy' B.n4 b) sx
  · exact B.s2.big_z bz (o B.zx B.zx' B.n1 bx) (o B.zx B.zy' B.n2 bx) (o B.zx B.zy (ne_of B.xy) bx)

end Bow

/-! ### Together -/

theorem five [Fintype W] [DecidableEq W] (h5 : Fintype.card W = 5) : C.Ex := by
  by_cases noT : ∀ u v w, C.H u v → C.H u w → C.H v w → False
  · exact no_triangle h5.le noT
  push Not at noT
  obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := noT
  have cd : ({x, y, z} : Finset W).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [ne_of hxy, ne_of hxz]), Finset.card_pair (ne_of hyz)]
  have cd' : ({x, y, z} : Finset W)ᶜ.card = 2 := by rw [Finset.card_compl, cd, h5]
  obtain ⟨l, m, lm, hlm⟩ := Finset.card_eq_two.1 cd'
  have hl : l ∈ ({x, y, z} : Finset W)ᶜ := by rw [hlm]; simp
  have hm : m ∈ ({x, y, z} : Finset W)ᶜ := by rw [hlm]; simp
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hl hm
  have cv : ∀ w, w = x ∨ w = y ∨ w = z ∨ w = l ∨ w = m := by
    intro w
    by_cases h : w ∈ ({x, y, z} : Finset W)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h; tauto
    · have := Finset.mem_compl.2 h
      rw [hlm] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
  by_cases b1 : C.H x l ∧ C.H x m ∧ C.H l m
  · exact Bow.two_triangles (z := x) (x := y) (y := z) (x' := l) (y' := m) ⟨hxy, hxz, hyz, b1.1, b1.2.1, b1.2.2, Ne.symm hl.2.1, Ne.symm hm.2.1, Ne.symm hl.2.2, Ne.symm hm.2.2, cv⟩
  by_cases b2 : C.H y l ∧ C.H y m ∧ C.H l m
  · exact Bow.two_triangles (z := y) (x := x) (y := z) (x' := l) (y' := m) ⟨C.sym hxy, hyz, hxz, b2.1, b2.2.1, b2.2.2, Ne.symm hl.1, Ne.symm hm.1, Ne.symm hl.2.2, Ne.symm hm.2.2,
      fun w => by rcases cv w with h | h | h | h | h <;> simp [h]⟩
  by_cases b3 : C.H z l ∧ C.H z m ∧ C.H l m
  · exact Bow.two_triangles (z := z) (x := x) (y := y) (x' := l) (y' := m) ⟨C.sym hxz, C.sym hyz, hxy, b3.1, b3.2.1, b3.2.2, Ne.symm hl.1, Ne.symm hm.1, Ne.symm hl.2.1, Ne.symm hm.2.1,
      fun w => by rcases cv w with h | h | h | h | h <;> simp [h]⟩
  -- `l` and `m` lie in no triangle
  have nb : ∀ {n}, n ≠ x → n ≠ y → n ≠ z → ¬(C.H n x ∧ C.H n y) ∧ ¬(C.H n x ∧ C.H n z) ∧ ¬(C.H n y ∧ C.H n z) := fun h1 h2 h3 =>
    ⟨fun h => ne_of hxy (C.o1 h3 h.1 (C.sym hxz) h.2 (C.sym hyz)), fun h => ne_of hxz (C.o1 h2 h.1 (C.sym hxy) h.2 hyz), fun h => ne_of hyz (C.o1 h1 h.1 hxy h.2 hxz)⟩
  have out : ∀ {n n' : W}, (∀ w, w = x ∨ w = y ∨ w = z ∨ w = n ∨ w = n') → n ≠ x → n ≠ y → n ≠ z → ¬(C.H x n ∧ C.H x n' ∧ C.H n n') → ¬(C.H y n ∧ C.H y n' ∧ C.H n n') →
      ¬(C.H z n ∧ C.H z n' ∧ C.H n n') → ∀ q r, C.H n q → C.H n r → C.H q r → False := by
    intro n n' cv h1 h2 h3 b1 b2 b3 q r a b d
    obtain ⟨m1, m2, m3⟩ := nb h1 h2 h3
    have ir := @C.irr
    have sy := @C.sym
    rcases cv q with e | e | e | e | e <;> rcases cv r with e' | e' | e' | e' | e' <;> subst e <;> subst e' <;>
      first | exact ir a | exact ir b | exact ir d | exact m1 ⟨a, b⟩ | exact m1 ⟨b, a⟩ | exact m2 ⟨a, b⟩ | exact m2 ⟨b, a⟩ | exact m3 ⟨a, b⟩ | exact m3 ⟨b, a⟩ |
        exact b1 ⟨sy a, d, b⟩ | exact b2 ⟨sy a, d, b⟩ | exact b3 ⟨sy a, d, b⟩ | exact b1 ⟨sy b, sy d, a⟩ | exact b2 ⟨sy b, sy d, a⟩ | exact b3 ⟨sy b, sy d, a⟩
  have ol := out cv hl.1 hl.2.1 hl.2.2 b1 b2 b3
  have om := out (n := m) (n' := l) (fun w => by rcases cv w with h | h | h | h | h <;> simp [h]) hm.1 hm.2.1 hm.2.2 (fun h => b1 ⟨h.2.1, h.1, C.sym h.2.2⟩)
    (fun h => b2 ⟨h.2.1, h.1, C.sym h.2.2⟩) (fun h => b3 ⟨h.2.1, h.1, C.sym h.2.2⟩)
  refine one_triangle (t := x) (u := y) (v := z) (l := l) (m := m) ⟨hxy, hxz, hyz, Ne.symm hl.1, Ne.symm hl.2.1, Ne.symm hl.2.2, Ne.symm hm.1, Ne.symm hm.2.1, Ne.symm hm.2.2, lm, ?_, cv⟩
  intro p q r a b d
  have in3 : ∀ {p q r}, C.H p q → C.H p r → C.H q r → p = x ∨ p = y ∨ p = z := by
    intro p q r a b d
    rcases cv p with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · subst h; exact (ol q r a b d).elim
    · subst h; exact (om q r a b d).elim
  have ir := @C.irr
  rcases in3 a b d with e | e | e <;> rcases in3 (C.sym a) d b with e' | e' | e' <;> rcases in3 (C.sym b) (C.sym d) a with e'' | e'' | e'' <;> subst e <;> subst e' <;> subst e'' <;>
    first | exact (ir a).elim | exact (ir b).elim | exact (ir d).elim | simp

/-- One more ray without any right angle. -/
def pad (C : Conf W) : Conf (Option W) where
  H u v := match u, v with | some u, some v => C.H u v | _, _ => False
  S u a := match u with | some u => C.S u a | none => False
  ed u := match u with | some u => C.ed u | none => none
  κ := C.κ
  sym {u v} h := by cases u <;> cases v <;> first | exact h.elim | exact C.sym h
  irr {u} := by cases u; exacts [id, C.irr]
  o1 {u v x y} n h1 h2 h3 h4 := by
    cases u <;> cases v <;> cases x <;> cases y <;> first | exact h1.elim | exact h2.elim | exact h3.elim | exact congrArg some (C.o1 (fun e => n (congrArg some e)) h1 h2 h3 h4)
  o2 {u v x a} n h1 h2 h3 h4 := by cases u <;> cases v <;> cases x <;> first | exact h1.elim | exact h2.elim | exact C.o2 (fun e => n (congrArg some e)) h1 h2 h3 h4
  o3 {u v a b} n h1 h2 h3 h4 := by cases u <;> cases v <;> first | exact h1.elim | exact h2.elim | exact C.o3 (fun e => n (congrArg some e)) h1 h2 h3 h4
  o4 {u v a b} h h1 h2 := by cases u <;> cases v <;> first | exact h.elim | exact C.o4 h h1 h2
  o5 {u v w a} h h' h1 h2 h3 := by cases u <;> cases v <;> cases w <;> first | exact h.elim | exact h'.elim | exact congrArg some (C.o5 h h' h1 h2 h3)
  ed_some {u e} h := by
    cases u with
    | none => cases h
    | some u => exact C.ed_some h
  ed_all {u p q} h1 h2 h := by cases u; exacts [h1.elim, C.ed_all h1 h2 h]
  ed_third {u e b} h h' := by cases u; exacts [h'.elim, C.ed_third h h']
  pairs {u v p q r s} h h1 h2 n h3 h4 n' := by cases u <;> cases v <;> first | exact h.elim | exact C.pairs h h1 h2 n h3 h4 n'

lemma pad_ex (h : C.pad.Ex) : C.Ex := by
  obtain ⟨c, hc, J, h1, h2, h3, h4, h5⟩ := h
  exact ⟨c, hc, fun u => J (some u), fun u v => h1 (some u) (some v), fun u => h2 (some u), fun u v w => h3 (some u) (some v) (some w), fun u v => h4 (some u) (some v),
    fun u => h5 (some u)⟩

/-- **At most five outside rays never prevent a colouring.** -/
theorem small (k : ℕ) : ∀ {W : Type} [Fintype W] (C : Conf W), Fintype.card W + k = 5 → C.Ex := by
  classical
  induction k with
  | zero => intro W _ C h; exact five (by simpa using h)
  | succ k ih => intro W _ C h; exact pad_ex (ih C.pad (by rw [Fintype.card_option]; omega))

end NoSmallCompletion.Conf
