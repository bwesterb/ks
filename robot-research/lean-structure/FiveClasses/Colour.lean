import FiveClasses.Form

/-! # The colourings: a metric that is not the ordinary one (081, section 2) and the parity colourings (081, sections 3, 4)

The parity data of a family of whole-number rays are collected in `Par`; they are verified in `Parity.lean`. -/

namespace FiveClasses

variable {V : Type}

/-! ### A metric different from the ordinary one -/

/-- **081, section 2.**  With at most four labels other than 1, an uncolourable family forces the ordinary metric. -/
theorem ordinary_of_card {p q : ℚ} (hp : 0 < p) (hq : 0 < q) (X : V → Q3) (h0 : ∀ v, X v ≠ 0)
    (hn : NoCol fun v w => B p q (X v) (X w) = 0) [DecidableEq G] (L : Finset G) (hL : ∀ v, lab p q (X v) ∈ L)
    (h4 : (L.erase 1).card ≤ 4) : Rep p q 1 := by
  by_contra h1
  have one : ∀ v w, B p q (X v) (X w) = 0 → lab p q (X v) = 1 → ¬Rep p q (lab p q (X w)) → False :=
    fun v w h a b => b ⟨X v, X w, h0 v, h0 w, h, a, rfl⟩
  have same : ∀ v w, B p q (X v) (X w) = 0 → lab p q (X v) = lab p q (X w) → Rep p q (lab p q (X w)) :=
    fun v w h a => (rep_iff hp hq _).2 ⟨X v, X w, h0 v, h0 w, h, a, rfl⟩
  have base : ∀ u v w, B p q (X u) (X v) = 0 → B p q (X u) (X w) = 0 → B p q (X v) (X w) = 0 →
      lab p q (X u) * lab p q (X v) = lab p q (X w) := fun u v w => lab_base hp hq (h0 u) (h0 v) (h0 w)
  -- the rays of label 1 miss a base
  obtain ⟨a, b, c, ab, ac, bc, na, nb, nc⟩ := hn {v | lab p q (X v) = 1} (fun v hv w hw h =>
    one v w h hv (by rw [show lab p q (X w) = 1 from hw]; exact h1))
  have mABC := base a b c ab ac bc
  have hd : ∃ d : V, (d = a ∨ d = b ∨ d = c) ∧ ¬Rep p q (lab p q (X d)) := by
    by_contra hh
    push Not at hh
    exact h1 ((hh a (Or.inl rfl)).one hp hq (hh b (Or.inr (Or.inl rfl)))
      (by rw [mABC]; exact hh c (Or.inr (Or.inr rfl))))
  obtain ⟨d, hdabc, hd⟩ := hd
  have nd : lab p q (X d) ≠ 1 := by rcases hdabc with rfl | rfl | rfl <;> assumption
  obtain ⟨u, v, w, uv, uw, vw, nu, nv, nw⟩ := hn {v | lab p q (X v) = 1 ∨ lab p q (X v) = lab p q (X d)} (by
    rintro v (hv | hv) w (hw | hw) h
    · exact one v w h hv (by rw [hw]; exact h1)
    · exact one v w h hv (by rw [hw]; exact hd)
    · exact one w v (by rw [B_comm]; exact h) hw (by rw [hv]; exact hd)
    · have := same v w h (hv.trans hw.symm)
      rw [hw] at this; exact hd this)
  simp only [Set.mem_ofPred_eq, not_or] at nu nv nw na nb nc
  have m := base u v w uv uw vw
  have mem : ∀ v, lab p q (X v) ≠ 1 → lab p q (X v) ∈ L.erase 1 := fun v h => Finset.mem_erase.2 ⟨h, hL v⟩
  have mu := mem u nu.1
  have mv := mem v nv.1
  have mw := mem w nw.1
  generalize lab p q (X u) = u at *
  generalize lab p q (X v) = v at *
  generalize lab p q (X w) = w at *
  have huv : u ≠ v := by rintro rfl; rw [self_mul] at m; exact nw.1 m.symm
  have huw : u ≠ w := by
    rintro rfl; exact nv.1 (by have := mul_eq_iff.1 m; rwa [self_mul] at this)
  have hvw : v ≠ w := by
    rintro rfl; rw [mul_comm] at m; exact nu.1 (by have := mul_eq_iff.1 m; rwa [self_mul] at this)
  have e : L.erase 1 = {lab p q (X d), u, v, w} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact mem _ nd
      all_goals assumption
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · exact h4
      · simpa using hvw
      · simp [huv, huw]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => nu.2 e.symm, fun e => nv.2 e.symm, fun e => nw.2 e.symm⟩
  -- the other two labels of `a, b, c` are two of `u, v, w`, and their product is the third
  have fin : ∀ g h : G, g ≠ 1 → h ≠ 1 → g ∈ L.erase 1 → h ∈ L.erase 1 → g * h = lab p q (X d) → False := by
    intro g h g1 h1 hg hh e'
    rw [e] at hg hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg hh
    have m1 := mul_eq_iff.1 m
    have m2 : v * w = u := by rw [mul_eq_iff, mul_comm]; exact m.symm
    rcases hg with rfl | hg
    · exact h1 (by rw [mul_eq_iff, self_mul] at e'; exact e')
    rcases hh with rfl | hh
    · exact g1 (by rw [mul_comm, mul_eq_iff, self_mul] at e'; exact e')
    have s : g ≠ h := by rintro rfl; rw [self_mul] at e'; exact nd e'.symm
    rcases hg with rfl | rfl | rfl <;> rcases hh with rfl | rfl | rfl
    · exact s rfl
    · exact nw.2 (m.symm.trans e')
    · exact nv.2 (m1.trans e')
    · exact nw.2 (m.symm.trans ((mul_comm _ _).trans e'))
    · exact s rfl
    · exact nu.2 (m2.symm.trans e')
    · exact nv.2 (m1.trans ((mul_comm _ _).trans e'))
    · exact nu.2 (m2.symm.trans ((mul_comm _ _).trans e'))
    · exact s rfl
  have m1 := mul_eq_iff.1 mABC
  rcases hdabc with rfl | rfl | rfl
  · exact fin _ _ nb nc (mem _ nb) (mem _ nc) (by rw [mul_eq_iff, mul_comm]; exact mABC.symm)
  · exact fin _ _ na nc (mem _ na) (mem _ nc) m1.symm
  · exact fin _ _ na nb (mem _ na) (mem _ nb) mABC

/-! ### The parity colourings -/

/-- Parity data of a family of whole-number rays: `t v` is the number of odd coordinates, `i v` the index, `s v` the sign,
`l v` the label, `S g` says that the class `g` is a sum of two squares; `c2`, `c3` are the classes of 2 and 3. -/
structure Par (R : V → V → Prop) (l : V → G) (c2 c3 : G) where
  t : V → ℕ
  i : V → Fin 3
  s : V → Bool
  S : G → Prop
  symm : ∀ v w, R v w → R w v
  range : ∀ v, t v = 1 ∨ t v = 2 ∨ t v = 3
  uu : ∀ v w, R v w → t v = 1 → t w = 1 → i v ≠ i w
  uv : ∀ v w, R v w → t v = 1 → t w = 2 → i v = i w
  vv : ∀ v w, R v w → t v = 2 → t w = 2 → i v = i w ∧ s v = !s w
  w : ∀ v w, R v w → t v = 3 → t w = 2
  same : ∀ v w, l v = l w → t v = t w
  one : ∀ v, l v = 1 → t v = 1
  two : ∀ v, l v = c2 → t v = 2
  three : ∀ v, l v = c3 → t v = 3
  dbl : ∀ v w, l w = c2 * l v → (t v = 2 → t w ≠ 2) ∧ (t v ≠ 2 → t w = 2)
  c21 : c2 ≠ 1
  c31 : c3 ≠ 1
  base : ∀ u v w, R u v → R u w → R v w → l u * l v = l w
  sos : ∀ v g h, t v = 3 → g * h = l v → ¬(S g ∧ S h)
  rep : ∀ v w, R v w → l v = l w → S (l w)
  rep1 : ∀ v w, R v w → l v = 1 → S (l w)

namespace Par
variable {R : V → V → Prop} {l : V → G} {c2 c3 : G} (P : Par R l c2 c3)
include P

/-- The three types of bases. -/
theorem types {a b c : V} (ab : R a b) (ac : R a c) (bc : R b c) :
    (P.t a = 1 ∧ P.t b = 1 ∧ P.t c = 1) ∨
    (∃ u v w, ({u, v, w} : Set V) ⊆ {a, b, c} ∧ R u v ∧ R u w ∧ R v w ∧ P.t v = 2 ∧ P.t w = 2 ∧ (P.t u = 1 ∨ P.t u = 3)) := by
  have ba := P.symm _ _ ab
  have ca := P.symm _ _ ac
  have cb := P.symm _ _ bc
  have notUUV : ∀ a b c, R a b → R a c → R b c → P.t a = 1 → P.t b = 1 → P.t c = 2 → False := fun a b c ab ac bc h1 h2 h3 =>
    P.uu a b ab h1 h2 ((P.uv a c ac h1 h3).trans (P.uv b c bc h2 h3).symm)
  have s1 : ({b, a, c} : Set V) ⊆ {a, b, c} := by intro x; simp; tauto
  have s2 : ({c, a, b} : Set V) ⊆ {a, b, c} := by intro x; simp; tauto
  rcases P.range a with ha | ha | ha
  · rcases P.range b with hb | hb | hb
    · rcases P.range c with hc | hc | hc
      · exact Or.inl ⟨ha, hb, hc⟩
      · exact (notUUV a b c ab ac bc ha hb hc).elim
      · have := P.w c a ca hc; omega
    · rcases P.range c with hc | hc | hc
      · exact (notUUV a c b ac ab cb ha hc hb).elim
      · exact Or.inr ⟨a, b, c, subset_rfl, ab, ac, bc, hb, hc, Or.inl ha⟩
      · have := P.w c a ca hc; omega
    · have := P.w b a ba hb; omega
  · rcases P.range b with hb | hb | hb
    · rcases P.range c with hc | hc | hc
      · exact (notUUV b c a bc ba ca hb hc ha).elim
      · exact Or.inr ⟨b, a, c, s1, ba, bc, ac, ha, hc, Or.inl hb⟩
      · have := P.w c b cb hc; omega
    · rcases P.range c with hc | hc | hc
      · exact Or.inr ⟨c, a, b, s2, ca, cb, ab, ha, hb, Or.inl hc⟩
      · have h1 := (P.vv a b ab ha hb).2
        have h2 := (P.vv a c ac ha hc).2
        have h3 := (P.vv b c bc hb hc).2
        revert h1 h2 h3; cases P.s a <;> cases P.s b <;> cases P.s c <;> simp
      · exact Or.inr ⟨c, a, b, s2, ca, cb, ab, ha, hb, Or.inr hc⟩
    · exact Or.inr ⟨b, a, c, s1, ba, bc, ac, ha, P.w b c bc hb, Or.inr hb⟩
  · exact Or.inr ⟨a, b, c, subset_rfl, ab, ac, bc, P.w a b ab ha, P.w a c ac ha, Or.inr ha⟩

/-- To show that a set `c` without two orthogonal members cannot exist, it is enough to meet the three types. -/
theorem meet (hn : NoCol R) (c : Set V) (hc : ∀ v ∈ c, ∀ w ∈ c, ¬R v w)
    (h1 : ∀ u v w, R u v → R u w → R v w → P.t u = 1 → P.t v = 1 → P.t w = 1 → u ∈ c ∨ v ∈ c ∨ w ∈ c)
    (h2 : ∀ u v w, R u v → R u w → R v w → P.t u = 1 → P.t v = 2 → P.t w = 2 → u ∈ c ∨ v ∈ c ∨ w ∈ c)
    (h3 : ∀ u v w, R u v → R u w → R v w → P.t u = 3 → P.t v = 2 → P.t w = 2 → u ∈ c ∨ v ∈ c ∨ w ∈ c) : False := by
  obtain ⟨a, b, d, ab, ad, bd, ha, hb, hd⟩ := hn c hc
  rcases P.types ab ad bd with ⟨t1, t2, t3⟩ | ⟨u, v, w, hs, uv, uw, vw, tv, tw, tu⟩
  · rcases h1 a b d ab ad bd t1 t2 t3 with h | h | h
    exacts [ha h, hb h, hd h]
  · have no : ∀ x ∈ ({u, v, w} : Set V), x ∉ c := by
      intro x hx
      rcases hs hx with rfl | rfl | rfl <;> assumption
    have := no u (by simp); have := no v (by simp); have := no w (by simp)
    rcases tu with tu | tu
    · have := h2 u v w uv uw vw tu tv tw; tauto
    · have := h3 u v w uv uw vw tu tv tw; tauto

omit P in
theorem third_index : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → a = 0 ∨ b = 0 ∨ c = 0 := by decide

/-- One of the three rays with one odd coordinate has index 0. -/
theorem index {u v w : V} (uv : R u v) (uw : R u w) (vw : R v w) (h1 : P.t u = 1) (h2 : P.t v = 1) (h3 : P.t w = 1) :
    P.i u = 0 ∨ P.i v = 0 ∨ P.i w = 0 :=
  third_index _ _ _ (P.uu _ _ uv h1 h2) (P.uu _ _ uw h1 h3) (P.uu _ _ vw h2 h3)

/-- Two orthogonal rays with two odd coordinates: one of them has positive sign. -/
theorem sign {v w : V} (vw : R v w) (h2 : P.t v = 2) (h3 : P.t w = 2) : P.s v = true ∨ P.s w = true := by
  have := (P.vv _ _ vw h2 h3).2
  revert this; cases P.s v <;> cases P.s w <;> decide

theorem no_both {v w : V} (vw : R v w) (h2 : P.t v = 2) (h3 : P.t w = 2) (hv : P.s v = true) (hw : P.s w = true) : False := by
  have := (P.vv _ _ vw h2 h3).2
  rw [hv, hw] at this; exact absurd this (by decide)

/-- Bases of three rays with one odd coordinate occur. -/
theorem exUUU (hn : NoCol R) : ∃ u v w, R u v ∧ R u w ∧ R v w ∧ P.t u = 1 ∧ P.t v = 1 ∧ P.t w = 1 := by
  by_contra h
  push Not at h
  refine P.meet hn {v | P.t v = 2 ∧ P.s v = true} (fun v hv w hw vw => P.no_both vw hv.1 hw.1 hv.2 hw.2)
    (fun u v w a b c d e f => (h u v w a b c d e f).elim) ?_ ?_
  all_goals
    intro u v w _ _ vw _ h2 h3
    rcases P.sign vw h2 h3 with e | e
    · exact Or.inr (Or.inl ⟨h2, e⟩)
    · exact Or.inr (Or.inr ⟨h3, e⟩)

/-- Bases with a ray with one odd coordinate and two with two occur. -/
theorem exUVV (hn : NoCol R) : ∃ u v w, R u v ∧ R u w ∧ R v w ∧ P.t u = 1 ∧ P.t v = 2 ∧ P.t w = 2 := by
  by_contra h
  push Not at h
  refine P.meet hn {v | P.t v = 3 ∨ (P.t v = 1 ∧ P.i v = 0)} ?_ ?_
    (fun u v w a b c d e f => (h u v w a b c d e f).elim) (fun u v w _ _ _ hu _ _ => Or.inl (Or.inl hu))
  · rintro v (hv | hv) w (hw | hw) vw
    · have := P.w _ _ vw hv; omega
    · have := P.w _ _ vw hv; omega
    · have := P.w _ _ (P.symm _ _ vw) hw; omega
    · exact P.uu _ _ vw hv.1 hw.1 (hv.2.trans hw.2.symm)
  · intro u v w uv uw vw h1 h2 h3
    rcases P.index uv uw vw h1 h2 h3 with e | e | e
    exacts [Or.inl (Or.inr ⟨h1, e⟩), Or.inr (Or.inl (Or.inr ⟨h2, e⟩)), Or.inr (Or.inr (Or.inr ⟨h3, e⟩))]

/-- Bases with a ray with three odd coordinates occur. -/
theorem exWVV (hn : NoCol R) : ∃ u v w, R u v ∧ R u w ∧ R v w ∧ P.t u = 3 ∧ P.t v = 2 ∧ P.t w = 2 := by
  by_contra h
  push Not at h
  refine P.meet hn {v | (P.t v = 1 ∧ P.i v = 0) ∨ (P.t v = 2 ∧ P.i v ≠ 0 ∧ P.s v = true)} ?_ ?_ ?_
    (fun u v w a b c d e f => (h u v w a b c d e f).elim)
  · rintro v (hv | hv) w (hw | hw) vw
    · exact P.uu _ _ vw hv.1 hw.1 (hv.2.trans hw.2.symm)
    · exact hw.2.1 ((P.uv _ _ vw hv.1 hw.1).symm.trans hv.2)
    · exact hv.2.1 ((P.uv _ _ (P.symm _ _ vw) hw.1 hv.1).symm.trans hw.2)
    · exact P.no_both vw hv.1 hw.1 hv.2.2 hw.2.2
  · intro u v w uv uw vw h1 h2 h3
    rcases P.index uv uw vw h1 h2 h3 with e | e | e
    exacts [Or.inl (Or.inl ⟨h1, e⟩), Or.inr (Or.inl (Or.inl ⟨h2, e⟩)), Or.inr (Or.inr (Or.inl ⟨h3, e⟩))]
  · intro u v w uv uw vw h1 h2 h3
    by_cases e : P.i u = 0
    · exact Or.inl (Or.inl ⟨h1, e⟩)
    · have e1 := P.uv _ _ uv h1 h2
      have e2 := P.uv _ _ uw h1 h3
      rcases P.sign vw h2 h3 with k | k
      · exact Or.inr (Or.inl (Or.inr ⟨h2, by rwa [← e1], k⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h3, by rwa [← e2], k⟩))

/-- **The last rule of 081, section 4**: if all rays with one odd coordinate have label 1, those with two odd coordinates
have at least three labels.  No bound on the number of labels of the others. -/
theorem last_rule (hn : NoCol R) (h1 : ∀ v, P.t v = 1 → l v = 1) (c d : G) (h2 : ∀ v, P.t v = 2 → l v = c ∨ l v = d) :
    False := by
  have key : ∀ d c : G, (∀ v, P.t v = 2 → l v = c ∨ l v = d) → ¬P.S d → False := by
    intro d c h2 hd
    refine P.meet hn {v | (P.t v = 1 ∧ P.i v = 0) ∨ (P.t v = 2 ∧ P.i v ≠ 0 ∧ P.s v = true) ∨
      (P.t v = 2 ∧ P.i v = 0 ∧ l v = d)} ?_ ?_ ?_ ?_
    · rintro v (hv | hv | hv) w (hw | hw | hw) vw
      · exact P.uu _ _ vw hv.1 hw.1 (hv.2.trans hw.2.symm)
      · exact hw.2.1 ((P.uv _ _ vw hv.1 hw.1).symm.trans hv.2)
      · exact hd (by rw [← hw.2.2]; exact P.rep1 _ _ vw (h1 _ hv.1))
      · exact hv.2.1 ((P.uv _ _ (P.symm _ _ vw) hw.1 hv.1).symm.trans hw.2)
      · exact P.no_both vw hv.1 hw.1 hv.2.2 hw.2.2
      · exact hv.2.1 ((P.vv _ _ vw hv.1 hw.1).1.trans hw.2.1)
      · exact hd (by rw [← hv.2.2]; exact P.rep1 _ _ (P.symm _ _ vw) (h1 _ hw.1))
      · exact hw.2.1 ((P.vv _ _ vw hv.1 hw.1).1.symm.trans hv.2.1)
      · exact hd (by rw [← hw.2.2]; exact P.rep _ _ vw (hv.2.2.trans hw.2.2.symm))
    · intro u v w uv uw vw h1 h2 h3
      rcases P.index uv uw vw h1 h2 h3 with e | e | e
      exacts [Or.inl (Or.inl ⟨h1, e⟩), Or.inr (Or.inl (Or.inl ⟨h2, e⟩)), Or.inr (Or.inr (Or.inl ⟨h3, e⟩))]
    · intro u v w uv uw vw h1 h2 h3
      by_cases e : P.i u = 0
      · exact Or.inl (Or.inl ⟨h1, e⟩)
      · have e1 := P.uv _ _ uv h1 h2
        have e2 := P.uv _ _ uw h1 h3
        rcases P.sign vw h2 h3 with k | k
        · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨h2, by rwa [← e1], k⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, by rwa [← e2], k⟩)))
    · intro u v w uv uw vw t3 t2 t2'
      have e1 := (P.vv _ _ vw t2 t2').1
      by_cases e : P.i v = 0
      · by_cases k : l v = d
        · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨t2, e, k⟩)))
        by_cases k' : l w = d
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t2', by rwa [← e1], k'⟩)))
        have a := (h2 v t2).resolve_right k
        have b := (h2 w t2').resolve_right k'
        have m := P.base v w u vw (P.symm _ _ uv) (P.symm _ _ uw)
        rw [a, b, self_mul] at m
        have := P.one u m.symm; omega
      · rcases P.sign vw t2 t2' with k | k
        · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨t2, e, k⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t2', by rwa [← e1], k⟩)))
  obtain ⟨u, v, w, uv, uw, vw, tu, tv, tw⟩ := P.exWVV hn
  have m := P.base v w u vw (P.symm _ _ uv) (P.symm _ _ uw)
  have ne : l v ≠ l w := by
    intro e; rw [e, self_mul] at m
    have := P.one u m.symm; omega
  have hs := P.sos u _ _ tu m
  have : ¬(P.S c ∧ P.S d) := by
    rintro ⟨sc, sd⟩
    exact hs ⟨by rcases h2 v tv with e | e <;> rw [e] <;> assumption, by rcases h2 w tw with e | e <;> rw [e] <;> assumption⟩
  by_cases sd : P.S d
  · exact key c d (fun v hv => (h2 v hv).symm) (fun sc => this ⟨sc, sd⟩)
  · exact key d c h2 sd

/-- **081, sections 3 and 4**: at least five labels. -/
theorem five (hn : NoCol R) [DecidableEq G] (L : Finset G) (hL : ∀ v, l v ∈ L) : 5 ≤ L.card := by
  by_contra hlt
  obtain ⟨u, v, w, uv, uw, vw, tu, tv, tw⟩ := P.exWVV hn
  obtain ⟨a, b, d, ab, ad, bd, ta, tb, td⟩ := P.exUUU hn
  have m := P.base v w u vw (P.symm _ _ uv) (P.symm _ _ uw)
  have ne : l v ≠ l w := by
    intro e; rw [e, self_mul] at m
    have := P.one u m.symm; omega
  have nt : ∀ a b, P.t a ≠ P.t b → l a ≠ l b := fun a b h e => h (P.same _ _ e)
  have gen : ∀ a, P.t a = 1 → ({l a, l u, l v, l w} : Finset G) = L := by
    intro a ta
    apply Finset.eq_of_subset_of_card_le
    · intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> exact hL _
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · omega
      · simpa using ne
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨nt _ _ (by omega), nt _ _ (by omega)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨nt _ _ (by omega), nt _ _ (by omega), nt _ _ (by omega)⟩
  have mem : ∀ a, P.t a = 1 → ∀ x, l x = l a ∨ l x = l u ∨ l x = l v ∨ l x = l w := by
    intro a ta x
    have := hL x
    rw [← gen a ta] at this
    simpa using this
  have U : ∀ x, P.t x = 1 → l x = l a := by
    intro x hx
    rcases mem a ta x with e | e | e | e
    · exact e
    all_goals have := P.same _ _ e; omega
  have one : l a = 1 := by
    have := P.base a b d ab ad bd
    rw [U b tb, U d td, self_mul] at this; exact this.symm
  refine P.last_rule hn (fun x hx => (U x hx).trans one) (l v) (l w) fun x hx => ?_
  rcases mem a ta x with e | e | e | e
  · have := P.same _ _ e; omega
  · have := P.same _ _ e; omega
  · exact Or.inl e
  · exact Or.inr e

end Par

end FiveClasses
