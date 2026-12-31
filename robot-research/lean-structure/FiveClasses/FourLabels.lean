import FiveClasses.Colour

/-! # The combinatorial part of 081b, sections 1 to 3

`Par.no_five`: exactly five labels, two of them 1 and the class of 3, whose pivots only have turns of 30, 45 or 60 degrees
(this enters through the classes of `cos² θ`), are impossible. -/

namespace FiveClasses.Par

variable {V : Type} {R : V → V → Prop} {l : V → G} {c2 c3 : G} (P : Par R l c2 c3)
include P

/-- A ray of a tight system in the base `u, y, z` has a neighbour outside it. -/
theorem outside (T : Tight R) (uniq : ∀ v p q n, R v p → R v q → R p q → R v n → R p n → n = q)
    {u y z : V} (uy : R u y) (uz : R u z) (yz : R y z) :
    ∃ n, R u n ∧ n ≠ y ∧ n ≠ z ∧ ¬R y n := by
  obtain ⟨a, b, ua, ub, ab, nab⟩ := T.turn u
  have key : ∀ n, R u n → n ≠ y → n ≠ z → ∃ n, R u n ∧ n ≠ y ∧ n ≠ z ∧ ¬R y n := fun n h1 h2 h3 =>
    ⟨n, h1, h2, h3, fun h => h3 (uniq u y z n uy uz yz h1 h)⟩
  by_cases h1 : a = y
  · by_cases h2 : b = z
    · exact (nab (by rw [h1, h2]; exact yz)).elim
    · exact key b ub (fun e => ab (h1.trans e.symm)) h2
  · by_cases h2 : a = z
    · by_cases h3 : b = y
      · exact (nab (by rw [h2, h3]; exact P.symm _ _ yz)).elim
      · exact key b ub h3 (fun e => ab (h2.trans e.symm))
    · exact key a ua h1 h2

theorem no_five [DecidableEq G] (T : Tight R) (uniq : ∀ v p q n, R v p → R v q → R p q → R v n → R p n → n = q)
    (L : Finset G) (hL : ∀ v, l v ∈ L) (used : ∀ g ∈ L, ∃ v, l v = g) (h5 : L.card ≤ 5) (h1 : (1 : G) ∈ L) (h3 : c3 ∈ L)
    (turn1 : ∀ v y z, R v y → R v z → y ≠ z → ¬R y z → l v = 1 → l y * l z = c2)
    (turn3 : ∀ v y z, R v y → R v z → y ≠ z → ¬R y z → l v = c3 → l y * l z = 1 ∨ l y * l z = c3) : False := by
  have hn := T.nocol
  have card5 : L.card = 5 := le_antisymm h5 (P.five hn L hL)
  obtain ⟨v3, hv3⟩ := used c3 h3
  have tv3 := P.three v3 hv3
  obtain ⟨y0, z0, vy, vz, yz⟩ := T.base v3
  have ty := P.w _ _ vy tv3
  have tz := P.w _ _ vz tv3
  have m0 : l y0 * l z0 = c3 := by rw [← hv3]; exact P.base _ _ _ yz (P.symm _ _ vy) (P.symm _ _ vz)
  obtain ⟨c, hc⟩ : ∃ c, c = l y0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = l z0 := ⟨_, rfl⟩
  rw [← hc, ← hd] at m0
  have m0' : d * c = c3 := by rw [mul_comm]; exact m0
  have cd : c ≠ d := by rintro rfl; rw [self_mul] at m0; exact P.c31 m0.symm
  have dc : d = c3 * c := by rw [mul_comm]; exact mul_eq_iff.1 m0
  have cd' : c = c3 * d := by rw [mul_comm]; exact mul_eq_iff.1 m0'
  have c1 : c ≠ 1 := fun e => by have := P.one y0 (hc.symm.trans e); omega
  have d1 : d ≠ 1 := fun e => by have := P.one z0 (hd.symm.trans e); omega
  have cc3 : c ≠ c3 := fun e => by have := P.three y0 (hc.symm.trans e); omega
  have dc3 : d ≠ c3 := fun e => by have := P.three z0 (hd.symm.trans e); omega
  -- the fifth label `e`
  have four : ({1, c3, c, d} : Finset G).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using cd
    · simp [cc3.symm, dc3.symm]
    · simp [P.c31.symm, c1.symm, d1.symm]
  obtain ⟨e, he⟩ : ∃ e, L \ {1, c3, c, d} = {e} := by
    rw [← Finset.card_eq_one, Finset.card_sdiff_of_subset, card5, four]
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl
    exacts [h1, h3, hc ▸ hL y0, hd ▸ hL z0]
  have heL : e ∈ L \ {1, c3, c, d} := by rw [he]; simp
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at heL
  obtain ⟨eL, e1, e3, ec, ed⟩ := heL
  have mem : ∀ v, l v = 1 ∨ l v = c3 ∨ l v = c ∨ l v = d ∨ l v = e := by
    intro v
    by_cases h : l v ∈ ({1, c3, c, d} : Finset G)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h; tauto
    · have : l v ∈ L \ {1, c3, c, d} := Finset.mem_sdiff.2 ⟨hL v, h⟩
      rw [he, Finset.mem_singleton] at this; tauto
  obtain ⟨a, ha⟩ := used e eL
  have tc : ∀ v, l v = c → P.t v = 2 := fun v h => (P.same v y0 (h.trans hc)).trans ty
  have td : ∀ v, l v = d → P.t v = 2 := fun v h => (P.same v z0 (h.trans hd)).trans tz
  have te : ∀ v, l v = e → P.t v = P.t a := fun v h => P.same v a (h.trans ha.symm)
  have b' : ∀ u v w, R u v → R u w → R v w → l v * l w = l u := fun u v w uv uw vw =>
    P.base v w u vw (P.symm _ _ uv) (P.symm _ _ uw)
  -- a product of two of the labels `c`, `d`
  have prod : ∀ v w, (l v = c ∨ l v = d) → (l w = c ∨ l w = d) → l v * l w = 1 ∨ l v * l w = c3 := by
    rintro v w (h | h) (h' | h') <;> rw [h, h']
    exacts [Or.inl (self_mul _), Or.inr m0, Or.inr m0', Or.inl (self_mul _)]
  -- neighbours outside a base at a pivot of label 1
  have out1 : ∀ u y z n, R u y → R u z → R y z → R u n → n ≠ y → n ≠ z → l u = 1 → l n = c2 * l y := by
    intro u y z n uy uz yz un ny nz h
    rw [mul_comm, ← mul_eq_iff]
    exact turn1 u y n uy un (Ne.symm ny) (fun k => nz (uniq u y z n uy uz yz un k)) h
  have mates : ∀ u y z, R u y → R u z → R y z → l u = 1 → l y = l z := fun u y z uy uz yz h => by
    apply eq_of_mul; rw [b' u y z uy uz yz, h]
  obtain ⟨y, z, ay, az, yz⟩ := T.base a
  have ya := P.symm _ _ ay; have za := P.symm _ _ az; have zy := P.symm _ _ yz
  have pa := b' a y z ay az yz
  rw [ha] at pa
  rcases P.range a with ta | ta | ta
  · ---------------- a second label with one odd coordinate
    have V2 : ∀ v, P.t v = 2 → l v = c ∨ l v = d := by
      intro v hv
      rcases mem v with h | h | h | h | h
      · have := P.one v h; omega
      · have := P.three v h; omega
      · exact Or.inl h
      · exact Or.inr h
      · have := te v h; omega
    have V1 : ∀ v, P.t v = 1 → l v = 1 ∨ l v = e := by
      intro v hv
      rcases mem v with h | h | h | h | h
      · exact Or.inl h
      · have := P.three v h; omega
      · have := tc v h; omega
      · have := td v h; omega
      · exact Or.inr h
    -- a base with labels `1, e, e`
    have ex : ∃ u y z, R u y ∧ R u z ∧ R y z ∧ l u = 1 ∧ l y = e := by
      rcases P.range y with h | h | h
      · have tz : P.t z = 1 := by
          rcases P.range z with k | k | k
          · exact k
          · exact (P.uu _ _ ay ta h ((P.uv _ _ az ta k).trans (P.uv _ _ yz h k).symm)).elim
          · have := P.w _ _ za k; omega
        rcases V1 y h with k | k
        · exact ⟨y, a, z, ya, yz, az, k, ha⟩
        · rw [k, mul_eq_iff, self_mul] at pa
          exact ⟨z, a, y, za, zy, ay, pa, ha⟩
      · have tz : P.t z = 2 := by
          rcases P.range z with k | k | k
          · exact (P.uu _ _ az ta k ((P.uv _ _ ay ta h).trans (P.uv _ _ zy k h).symm)).elim
          · exact k
          · have := P.w _ _ za k; omega
        rcases prod y z (V2 y h) (V2 z tz) with k | k
        · exact (e1 (pa.symm.trans k)).elim
        · exact (e3 (pa.symm.trans k)).elim
      · have := P.w _ _ ya h; omega
    have no2 : ∀ v, l v ≠ c2 := by
      intro v hv
      obtain ⟨u, y, z, uy, uz, yz, lu, ly⟩ := ex
      obtain ⟨n, un, ny, nz, -⟩ := P.outside T uniq uy uz yz
      have ln := out1 u y z n uy uz yz un ny nz lu
      have tn := (P.dbl y n ln).2 (by have := te y ly; omega)
      rw [ly, ← hv] at ln
      have tv := P.two v hv
      rcases V2 n tn with h | h <;> rcases V2 v tv with k | k <;> rw [h, k] at ln
      · exact e1 (by have := mul_eq_iff.1 ln.symm; rwa [self_mul] at this)
      · exact e3 (by have := mul_eq_iff.1 ln.symm; rwa [m0'] at this)
      · exact e3 (by have := mul_eq_iff.1 ln.symm; rwa [m0] at this)
      · exact e1 (by have := mul_eq_iff.1 ln.symm; rwa [self_mul] at this)
    -- no two orthogonal rays of label 1
    have no11 : ∀ u q, R u q → l u = 1 → l q = 1 → False := by
      intro u q uq lu lq
      obtain ⟨y, z, uy, uz, yz⟩ := T.base u
      have myz := mates u y z uy uz yz lu
      by_cases h : q = y ∨ q = z
      · have ly : l y = 1 := h.elim (fun k => k ▸ lq) (fun k => myz.trans (k ▸ lq))
        obtain ⟨n, un, ny, nz, -⟩ := P.outside T uniq uy uz yz
        exact no2 n (by rw [out1 u y z n uy uz yz un ny nz lu, ly, mul_one])
      · push Not at h
        have := out1 u y z q uy uz yz uq h.1 h.2 lu
        rw [lq] at this
        exact no2 y (eq_of_mul this.symm).symm
    have fin : ∀ g, (g = c ∨ g = d) → ¬P.S g → False := by
      intro g hg hs
      refine P.meet hn {v | l v = g ∨ l v = 1} ?_ ?_ ?_ ?_
      · rintro v (hv | hv) w (hw | hw) vw
        · exact hs (hw ▸ P.rep v w vw (hv.trans hw.symm))
        · exact hs (hv ▸ P.rep1 w v (P.symm _ _ vw) hw)
        · exact hs (hw ▸ P.rep1 v w vw hv)
        · exact no11 v w vw hv hw
      · intro u v w uv uw vw tu tv tw
        rcases V1 u tu with h | h
        · exact Or.inl (Or.inr h)
        rcases V1 v tv with k | k
        · exact Or.inr (Or.inl (Or.inr k))
        · have := P.base u v w uv uw vw
          rw [h, k, self_mul] at this
          exact Or.inr (Or.inr (Or.inr this.symm))
      · intro u v w uv uw vw tu tv tw
        have := b' u v w uv uw vw
        rcases prod v w (V2 v tv) (V2 w tw) with k | k
        · exact Or.inl (Or.inr (this.symm.trans k))
        · have := P.three u (this.symm.trans k); omega
      · intro u v w uv uw vw tu tv tw
        have := b' u v w uv uw vw
        have ne : l v ≠ l w := by
          intro k; rw [k, self_mul] at this
          have := P.one u this.symm; omega
        rcases V2 v tv with h | h <;> rcases V2 w tw with k | k
        · exact (ne (h.trans k.symm)).elim
        · rcases hg with rfl | rfl
          exacts [Or.inr (Or.inl (Or.inl h)), Or.inr (Or.inr (Or.inl k))]
        · rcases hg with rfl | rfl
          exacts [Or.inr (Or.inr (Or.inl k)), Or.inr (Or.inl (Or.inl h))]
        · exact (ne (h.trans k.symm)).elim
    by_cases sc : P.S c
    · exact fin d (Or.inr rfl) fun sd => P.sos v3 c d tv3 (m0.trans hv3.symm) ⟨sc, sd⟩
    · exact fin c (Or.inl rfl) sc
  · ---------------- a third label with two odd coordinates
    have U1 : ∀ v, P.t v = 1 → l v = 1 := by
      intro v hv
      rcases mem v with h | h | h | h | h
      · exact h
      · have := P.three v h; omega
      · have := tc v h; omega
      · have := td v h; omega
      · have := te v h; omega
    have W3 : ∀ v, P.t v = 3 → l v = c3 := by
      intro v hv
      rcases mem v with h | h | h | h | h
      · have := P.one v h; omega
      · exact h
      · have := tc v h; omega
      · have := td v h; omega
      · have := te v h; omega
    have V2 : ∀ v, P.t v = 2 → l v = c ∨ l v = d ∨ l v = e := by
      intro v hv
      rcases mem v with h | h | h | h | h
      · have := P.one v h; omega
      · have := P.three v h; omega
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    -- in a base with label `c3` the mates have labels `c`, `d`
    have mate : ∀ u v w, R u v → R u w → R v w → P.t u = 3 → l v = c ∨ l v = d := by
      intro u v w uv uw vw tu
      have m := b' u v w uv uw vw
      rcases V2 v (P.w _ _ uv tu) with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      exfalso
      rw [W3 u tu, h] at m
      rcases V2 w (P.w _ _ uw tu) with k | k | k <;> rw [k] at m
      · exact ed (by rw [dc, ← m, mul_assoc, self_mul, mul_one])
      · exact ec (by rw [cd', ← m, mul_assoc, self_mul, mul_one])
      · rw [self_mul] at m; exact P.c31 m.symm
    -- every base with a ray with one odd coordinate and two with two has labels `1, 2, 2`
    have key : ∀ u v w, R u v → R u w → R v w → P.t u = 1 → P.t v = 2 → l v = c2 := by
      intro u v w uv uw vw tu tv
      obtain ⟨n, un, ny, nz, -⟩ := P.outside T uniq uv uw vw
      have ln := out1 u v w n uv uw vw un ny nz (U1 u tu)
      have t2 := (P.dbl v n ln).1 tv
      rcases P.range n with k | k | k
      · rw [U1 n k] at ln; exact (eq_of_mul ln.symm).symm
      · exact (t2 k).elim
      · have := P.w _ _ (P.symm _ _ un) k; omega
    have e2 : e = c2 := by
      rcases P.range y with h | h | h
      · rw [← ha]; exact key y a z ya yz az h ta
      · rcases P.range z with k | k | k
        · rw [← ha]; exact key z a y za zy ay k ta
        · have h1 := (P.vv _ _ ay ta h).2
          have h2 := (P.vv _ _ az ta k).2
          have h3 := (P.vv _ _ yz h k).2
          exfalso; revert h1 h2 h3; cases P.s a <;> cases P.s y <;> cases P.s z <;> simp
        · have := mate z a y za zy ay k; rw [ha] at this; tauto
      · have := mate y a z ya yz az h; rw [ha] at this; tauto
    -- all neighbours of a ray of label `c3` have labels `c`, `d`
    have nb : ∀ u n, R u n → P.t u = 3 → l n ≠ e := by
      intro u n un tu hh
      obtain ⟨y, z, uy, uz, yz⟩ := T.base u
      have ly := mate u y z uy uz yz tu
      by_cases k1 : n = y
      · rw [← k1, hh] at ly; tauto
      by_cases k2 : n = z
      · have := mate u z y uz uy (P.symm _ _ yz) tu; rw [← k2, hh] at this; tauto
      rcases turn3 u y n uy un (Ne.symm k1) (fun k => k2 (uniq u y z n uy uz yz un k)) (W3 u tu) with m | m
      · have := eq_of_mul m; rw [hh] at this; rw [this] at ly; tauto
      · rw [mul_comm] at m
        have m := mul_eq_iff.1 m
        rw [hh] at m
        rw [m] at ly
        rcases ly with ly | ly
        · exact ed (by rw [dc, ← ly, mul_comm e, mul_cancel])
        · exact ec (by rw [cd', ← ly, mul_comm e, mul_cancel])
    refine P.meet hn {v | P.t v = 3 ∨ (P.t v = 1 ∧ P.i v = 0) ∨ (l v = e ∧ P.i v ≠ 0 ∧ P.s v = true)} ?_ ?_ ?_
      (fun u v w _ _ _ hu _ _ => Or.inl (Or.inl hu))
    · rintro v (hv | hv | hv) w (hw | hw | hw) vw
      · have := P.w _ _ vw hv; omega
      · have := P.w _ _ vw hv; omega
      · exact nb v w vw hv hw.1
      · have := P.w _ _ (P.symm _ _ vw) hw; omega
      · exact P.uu _ _ vw hv.1 hw.1 (hv.2.trans hw.2.symm)
      · exact hw.2.1 ((P.uv _ _ vw hv.1 ((te w hw.1).trans ta)).symm.trans hv.2)
      · exact nb w v (P.symm _ _ vw) hw hv.1
      · exact hv.2.1 ((P.uv _ _ (P.symm _ _ vw) hw.1 ((te v hv.1).trans ta)).symm.trans hw.2)
      · exact P.no_both vw ((te v hv.1).trans ta) ((te w hw.1).trans ta) hv.2.2 hw.2.2
    · intro u v w uv uw vw h1 h2 h3
      rcases P.index uv uw vw h1 h2 h3 with k | k | k
      exacts [Or.inl (Or.inr (Or.inl ⟨h1, k⟩)), Or.inr (Or.inl (Or.inr (Or.inl ⟨h2, k⟩))),
        Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, k⟩)))]
    · intro u v w uv uw vw h1 h2 h3
      by_cases k : P.i u = 0
      · exact Or.inl (Or.inr (Or.inl ⟨h1, k⟩))
      · have a1 := P.uv _ _ uv h1 h2
        have a2 := P.uv _ _ uw h1 h3
        rcases P.sign vw h2 h3 with s | s
        · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨(key u v w uv uw vw h1 h2).trans e2.symm, by rwa [← a1], s⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(key u w v uw uv (P.symm _ _ vw) h1 h3).trans e2.symm, by rwa [← a2], s⟩)))
  · ---------------- a second label with three odd coordinates
    have V2 : ∀ v, P.t v = 2 → l v = c ∨ l v = d := by
      intro v hv
      rcases mem v with h | h | h | h | h
      · have := P.one v h; omega
      · have := P.three v h; omega
      · exact Or.inl h
      · exact Or.inr h
      · have := te v h; omega
    rcases prod y z (V2 y (P.w _ _ ay ta)) (V2 z (P.w _ _ az ta)) with k | k
    · exact e1 (pa.symm.trans k)
    · exact e3 (pa.symm.trans k)

end FiveClasses.Par
