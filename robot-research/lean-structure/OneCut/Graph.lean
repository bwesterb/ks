import OneCut.Statement

/-! # Section 3 of 051 by hand: with at most nine points nothing forces "10 is forbidden"

`choose_one_zero`: in a graph without a four-cycle on at most nine points, for two different points `u`, `w` there is
a set of points without an edge that meets every triangle, contains `u` and not `w`.  No enumeration of graphs.

At most three triangles miss `u` (`k ≤ 4` triangles cover at least `2k+1` points), and if there are three, two of them
share a point.  Between two triangles that share a point there is no further edge; a point has at most one neighbour in
a triangle that does not contain it.  Then a choice of one free point in each triangle is made in a suitable order. -/

open Classical

namespace OneCut

variable {W : Type*} {G : SimpleGraph W}

/-- `t` is a triangle of `G`. -/
abbrev Tri (G : SimpleGraph W) (t : Finset W) : Prop := G.IsNClique 3 t

theorem Tri.adj {t : Finset W} (h : Tri G t) {a b : W} (ha : a ∈ t) (hb : b ∈ t) (n : a ≠ b) : G.Adj a b :=
  h.1 ha hb n

theorem Tri.third {t : Finset W} (h : Tri G t) {a b : W} (_ha : a ∈ t) (_hb : b ∈ t) : ∃ d ∈ t, d ≠ a ∧ d ≠ b := by
  by_contra hn
  push Not at hn
  have : t ⊆ {a, b} := fun d hd => by
    by_cases e : d = a
    · simp [e]
    · simp [hn d hd e]
  have h1 := Finset.card_le_card this
  have h2 : ({a, b} : Finset W).card ≤ 2 := Finset.card_le_two
  have := h.2
  omega

/-- Two triangles with two common points are equal. -/
theorem NoSquare.eq (hG : NoSquare G) {s t : Finset W} (hs : Tri G s) (ht : Tri G t) {a b : W} (n : a ≠ b)
    (a1 : a ∈ s) (b1 : b ∈ s) (a2 : a ∈ t) (b2 : b ∈ t) : s = t := by
  obtain ⟨d, hd, da, db⟩ := hs.third a1 b1
  obtain ⟨e, he, ea, eb⟩ := ht.third a2 b2
  have hde : d = e := by
    by_contra hde
    exact hG d a e b hde n (hs.adj hd a1 da) (ht.adj a2 he (Ne.symm ea)) (ht.adj he b2 eb) (hs.adj b1 hd (Ne.symm db))
  subst hde
  have h3 : ({a, b, d} : Finset W).card = 3 :=
    Finset.card_eq_three.2 ⟨a, b, d, n, Ne.symm da, Ne.symm db, rfl⟩
  have e1 : ({a, b, d} : Finset W) = s := Finset.eq_of_subset_of_card_le (by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption) (by rw [h3, hs.2])
  have e2 : ({a, b, d} : Finset W) = t := Finset.eq_of_subset_of_card_le (by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption) (by rw [h3, ht.2])
  exact e1.symm.trans e2

/-- A point outside a triangle has at most one neighbour in it. -/
theorem NoSquare.one_neighbour (hG : NoSquare G) {t : Finset W} (ht : Tri G t) {z a b : W} (hz : z ∉ t)
    (ha : a ∈ t) (hb : b ∈ t) (za : G.Adj z a) (zb : G.Adj z b) : a = b := by
  by_contra n
  obtain ⟨d, hd, da, db⟩ := ht.third ha hb
  exact hG z a d b (fun e => hz (e ▸ hd)) n za (ht.adj ha hd (Ne.symm da)) (ht.adj hd hb db) zb.symm

/-- Between two triangles that share a point there is no further edge. -/
theorem NoSquare.no_cross (hG : NoSquare G) {s t : Finset W} (hs : Tri G s) (ht : Tri G t) (hst : s ≠ t) {z a b : W}
    (zs : z ∈ s) (zt : z ∈ t) (ha : a ∈ s) (hb : b ∈ t) (az : a ≠ z) (bz : b ≠ z) : ¬G.Adj a b := by
  intro ab
  have hat : a ∉ t := fun h => hst (hG.eq hs ht az ha zs h zt)
  exact bz (hG.one_neighbour ht hat hb zt ab (hs.adj ha zs az))

/-- No ring of three triangles. -/
theorem NoSquare.no_ring3 (hG : NoSquare G) {s t r : Finset W} (hs : Tri G s) (ht : Tri G t) (hr : Tri G r)
    (hst : s ≠ t) {a b d : W} (a1 : a ∈ s) (a2 : a ∈ t) (b1 : b ∈ t) (b2 : b ∈ r)
    (d1 : d ∈ r) (d2 : d ∈ s) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) : False := by
  have hbs : b ∉ s := fun h => hst (hG.eq hs ht ab a1 h a2 b1)
  exact ad (hG.one_neighbour hs hbs a1 d2 (ht.adj b1 a2 ab.symm) (hr.adj b2 d1 bd))

/-- Among one to four triangles one has at most one point in common with the others together. -/
theorem NoSquare.leaf (hG : NoSquare G) {F : Finset (Finset W)} (hF : ∀ t ∈ F, Tri G t) (h0 : F.Nonempty)
    (h4 : F.card ≤ 4) : ∃ t ∈ F, (t ∩ (F.erase t).biUnion id).card ≤ 1 := by
  by_contra hn
  push Not at hn
  -- each triangle meets two others, in different points
  have two : ∀ t ∈ F, ∀ a, ∃ s ∈ F, s ≠ t ∧ ∃ b, b ≠ a ∧ b ∈ t ∧ b ∈ s := by
    intro t ht a
    obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (hn t ht) a
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_erase, id] at hb
    obtain ⟨hbt, s, ⟨hs1, hs2⟩, hbs⟩ := hb
    exact ⟨s, hs2, hs1, b, hba, hbt, hbs⟩
  obtain ⟨t1, h1⟩ := h0
  obtain ⟨w0, -⟩ := Finset.card_pos.1 (by rw [(hF t1 h1).2]; norm_num : 0 < t1.card)
  obtain ⟨t2, h2, n21, p, -, p1, p2⟩ := two t1 h1 w0
  obtain ⟨t3, h3, n31, q, qp, q1, q3⟩ := two t1 h1 p
  have n23 : t2 ≠ t3 := by
    rintro rfl; exact n21 (hG.eq (hF _ h2) (hF _ h1) qp q3 p2 q1 p1)
  have hq2 : q ∉ t2 := fun h => n21 (hG.eq (hF _ h2) (hF _ h1) qp h p2 q1 p1)
  have hp3 : p ∉ t3 := fun h => n31 (hG.eq (hF _ h3) (hF _ h1) qp q3 h q1 p1)
  -- `t2` and `t3` are disjoint
  have h23 : ∀ r, r ∈ t2 → r ∉ t3 := fun r r2 r3 =>
    hG.no_ring3 (hF _ h1) (hF _ h2) (hF _ h3) n21.symm p1 p2 r2 r3 q3 q1 (fun e => hp3 (e ▸ r3)) qp.symm
      (fun e => hq2 (e ▸ r2))
  obtain ⟨s, hs, ns2, r, rp, r2, rs⟩ := two t2 h2 p
  obtain ⟨s', hs', ns3, r', rq, r3', rs'⟩ := two t3 h3 q
  have ns1 : s ≠ t1 := by
    rintro rfl; exact n21 (hG.eq (hF _ h2) (hF _ h1) rp r2 p2 rs p1)
  have ns1' : s' ≠ t1 := by
    rintro rfl; exact n31 (hG.eq (hF _ h3) (hF _ h1) rq r3' q3 rs' q1)
  have ns33 : s ≠ t3 := fun e => h23 r r2 (e ▸ rs)
  have ns22 : s' ≠ t2 := fun e => h23 r' (e ▸ rs') r3'
  have hss : s = s' := by
    by_contra hss
    have : ({t1, t2, t3, s, s'} : Finset (Finset W)) ⊆ F := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
    have h5 := Finset.card_le_card this
    rw [Finset.card_insert_of_notMem (by simp [n21.symm, n31.symm, ns1.symm, ns1'.symm]),
      Finset.card_insert_of_notMem (by simp [n23, ns2.symm, ns22.symm]),
      Finset.card_insert_of_notMem (by simp [ns33.symm, ns3.symm]),
      Finset.card_insert_of_notMem (by simp [hss]), Finset.card_singleton] at h5
    omega
  subst hss
  have rr : r ≠ r' := fun e => h23 r r2 (e ▸ r3')
  exact hG p r r' q (fun e => hp3 (e ▸ r3')) (fun e => hq2 (e ▸ r2)) ((hF _ h2).adj p2 r2 rp.symm)
    ((hF _ hs).adj rs rs' rr) ((hF _ h3).adj r3' q3 rq) ((hF _ h1).adj q1 p1 qp)

/-- **One to four triangles cover at least `2k + 1` points.** -/
theorem NoSquare.cover (hG : NoSquare G) (k : ℕ) (hk : k ≤ 3) : ∀ F : Finset (Finset W), (∀ t ∈ F, Tri G t) →
    F.card = k + 1 → 2 * F.card + 1 ≤ (F.biUnion id).card := by
  induction k with
  | zero =>
    intro F hF h
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 h
    have := (hF t (by simp)).2
    simp [this]
  | succ k ih =>
    intro F hF h
    obtain ⟨t, ht, hl⟩ := hG.leaf hF (Finset.card_pos.1 (by omega)) (by omega)
    have h1 := ih (by omega) (F.erase t) (fun s hs => hF s (Finset.mem_of_mem_erase hs))
      (by rw [Finset.card_erase_of_mem ht]; omega)
    have h2 : F.biUnion id = t ∪ (F.erase t).biUnion id := by
      conv_lhs => rw [← Finset.insert_erase ht]
      rw [Finset.biUnion_insert]; rfl
    have h3 := Finset.card_union_add_card_inter t ((F.erase t).biUnion id)
    rw [← h2, (hF t ht).2] at h3
    rw [Finset.card_erase_of_mem ht] at h1
    omega

section choice
variable {u w : W} {t : Finset W}

/-- A point that may be 1 when `u` is 1 and `w` is 0. -/
def Free (G : SimpleGraph W) (u w y : W) : Prop := ¬G.Adj u y ∧ y ≠ w

/-- A triangle that misses `u` has two free points, or it consists of `w`, a neighbour of `u` and a free point. -/
theorem NoSquare.free (hG : NoSquare G) (ht : Tri G t) (hu : u ∉ t) :
    (∃ p ∈ t, ∃ q ∈ t, p ≠ q ∧ Free G u w p ∧ Free G u w q) ∨
      w ∈ t ∧ (∃ n ∈ t, n ≠ w ∧ G.Adj u n) ∧ ∃ p ∈ t, Free G u w p := by
  by_cases hw : w ∈ t
  · obtain ⟨a, ha, haw, -⟩ := ht.third hw hw
    obtain ⟨b, hb, hba, hbw⟩ := ht.third ha hw
    by_cases h1 : G.Adj u a
    · exact Or.inr ⟨hw, ⟨a, ha, haw, h1⟩, b, hb, fun h => hba (hG.one_neighbour ht hu hb ha h h1), hbw⟩
    · by_cases h2 : G.Adj u b
      · exact Or.inr ⟨hw, ⟨b, hb, hbw, h2⟩, a, ha, h1, haw⟩
      · exact Or.inl ⟨a, ha, b, hb, hba.symm, ⟨h1, haw⟩, h2, hbw⟩
  · left
    have hne : ∀ y ∈ t, y ≠ w := fun y hy e => hw (e ▸ hy)
    by_cases h : ∃ n ∈ t, G.Adj u n
    · obtain ⟨n, hn, un⟩ := h
      obtain ⟨a, ha, han, -⟩ := ht.third hn hn
      obtain ⟨b, hb, hba, hbn⟩ := ht.third ha hn
      exact ⟨a, ha, b, hb, hba.symm, ⟨fun h => han (hG.one_neighbour ht hu ha hn h un), hne a ha⟩,
        fun h => hbn (hG.one_neighbour ht hu hb hn h un), hne b hb⟩
    · push Not at h
      obtain ⟨a, ha⟩ := Finset.card_pos.1 (by rw [ht.2]; norm_num : 0 < t.card)
      obtain ⟨b, hb, hba, -⟩ := ht.third ha ha
      exact ⟨a, ha, b, hb, hba.symm, ⟨h a ha, hne a ha⟩, h b hb, hne b hb⟩

/-- With two free points in `t`, a free `y` can be joined by a free point of `t`. -/
theorem NoSquare.pick (hG : NoSquare G) (ht : Tri G t)
    (h2 : ∃ p ∈ t, ∃ q ∈ t, p ≠ q ∧ Free G u w p ∧ Free G u w q) {y : W} (hy : Free G u w y) :
    ∃ z ∈ t, Free G u w z ∧ (z = y ∨ ¬G.Adj y z) := by
  by_cases h : y ∈ t
  · exact ⟨y, h, hy, Or.inl rfl⟩
  · obtain ⟨p, hp, q, hq, hpq, fp, fq⟩ := h2
    by_cases h1 : G.Adj y p
    · exact ⟨q, hq, fq, Or.inr fun h2 => hpq (hG.one_neighbour ht h hp hq h1 h2)⟩
    · exact ⟨p, hp, fp, Or.inr h1⟩

/-- Any two different triangles that miss `u`: at most one of them has a single free point. -/
theorem NoSquare.single (hG : NoSquare G) {s t : Finset W} (hs : Tri G s) (ht : Tri G t) (us : u ∉ s) (ut : u ∉ t)
    (hst : s ≠ t) : (∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ Free G u w p ∧ Free G u w q) ∨
      ∃ p ∈ t, ∃ q ∈ t, p ≠ q ∧ Free G u w p ∧ Free G u w q := by
  rcases hG.free (w := w) hs us with h | ⟨h1, ⟨n, hn, nw, un⟩, -⟩
  · exact Or.inl h
  rcases hG.free (w := w) ht ut with h | ⟨h2, ⟨m, hm, mw, um⟩, -⟩
  · exact Or.inr h
  exfalso
  by_cases e : n = m
  · subst e; exact hst (hG.eq hs ht nw hn h1 hm h2)
  · exact hG u n w m (fun e => us (e ▸ h1)) e un (hs.adj hn h1 nw) (ht.adj h2 hm mw.symm) um.symm

theorem NoSquare.free_one (hG : NoSquare G) (ht : Tri G t) (hu : u ∉ t) : ∃ p ∈ t, Free G u w p := by
  rcases hG.free (w := w) ht hu with ⟨p, hp, -, -, -, h, -⟩ | ⟨-, -, h⟩
  exacts [⟨p, hp, h⟩, h]

/-- Free points `a`, `b`, `d`, one in each triangle, no two joined. -/
def Good (G : SimpleGraph W) (u w : W) (r s t : Finset W) : Prop :=
  ∃ a ∈ r, ∃ b ∈ s, ∃ d ∈ t, Free G u w a ∧ Free G u w b ∧ Free G u w d ∧
    (b = a ∨ ¬G.Adj a b) ∧ (d = a ∨ ¬G.Adj a d) ∧ (d = b ∨ ¬G.Adj b d)

/-- Two different triangles. -/
theorem NoSquare.good_two (hG : NoSquare G) {r s : Finset W} (hr : Tri G r) (hs : Tri G s)
    (ur : u ∉ r) (us : u ∉ s) (n : r ≠ s) : Good G u w r s s := by
  rcases hG.single (w := w) hr hs ur us n with h | h
  · obtain ⟨b, hb, fb⟩ := hG.free_one (w := w) hs us
    obtain ⟨a, ha, fa, hab⟩ := hG.pick hr h fb
    have : b = a ∨ ¬G.Adj a b := hab.imp Eq.symm fun h e => h e.symm
    exact ⟨a, ha, b, hb, b, hb, fa, fb, fb, this, this, Or.inl rfl⟩
  · obtain ⟨a, ha, fa⟩ := hG.free_one (w := w) hr ur
    obtain ⟨b, hb, fb, hab⟩ := hG.pick hs h fa
    exact ⟨a, ha, b, hb, b, hb, fa, fb, fb, hab, hab, Or.inl rfl⟩

/-- Three different triangles, the first two with a common point. -/
theorem NoSquare.good_three (hG : NoSquare G) {r s t : Finset W} (hr : Tri G r) (hs : Tri G s) (ht : Tri G t)
    (ur : u ∉ r) (us : u ∉ s) (ut : u ∉ t) (rs : r ≠ s) (rt : r ≠ t) (st : s ≠ t) {z : W} (zr : z ∈ r) (zs : z ∈ s) :
    Good G u w r s t := by
  -- two free points different from `z`, one in `r` and one in `s`, are not joined
  have cr : ∀ a ∈ r, ∀ b ∈ s, a ≠ z → b ≠ z → b = a ∨ ¬G.Adj a b := fun a ha b hb az bz =>
    Or.inr (hG.no_cross hr hs rs zr zs ha hb az bz)
  have sw : ∀ {a b : W}, (a = b ∨ ¬G.Adj b a) → (b = a ∨ ¬G.Adj a b) := fun h => h.imp Eq.symm fun h e => h e.symm
  -- if a free `d` in `t` is no neighbour of a free `z`
  have hz : Free G u w z → (∃ d ∈ t, Free G u w d ∧ (d = z ∨ ¬G.Adj z d)) → Good G u w r s t :=
    fun fz ⟨d, hd, fd, h⟩ => ⟨z, zr, z, zs, d, hd, fz, fz, fd, Or.inl rfl, h, h⟩
  rcases hG.free (w := w) ht ut with h2 | ⟨h1, h2, h3⟩
  · by_cases fz : Free G u w z
    · exact hz fz (hG.pick ht h2 fz)
    · have ne : ∀ {a}, Free G u w a → a ≠ z := fun h e => fz (e ▸ h)
      rcases hG.single (w := w) hr hs ur us rs with h | h
      · obtain ⟨b, hb, fb⟩ := hG.free_one (w := w) hs us
        obtain ⟨d, hd, fd, bd⟩ := hG.pick ht h2 fb
        obtain ⟨a, ha, fa, da⟩ := hG.pick hr h fd
        exact ⟨a, ha, b, hb, d, hd, fa, fb, fd, cr a ha b hb (ne fa) (ne fb), sw da, bd⟩
      · obtain ⟨a, ha, fa⟩ := hG.free_one (w := w) hr ur
        obtain ⟨d, hd, fd, ad⟩ := hG.pick ht h2 fa
        obtain ⟨b, hb, fb, db⟩ := hG.pick hs h fd
        exact ⟨a, ha, b, hb, d, hd, fa, fb, fd, cr a ha b hb (ne fa) (ne fb), ad, sw db⟩
  · obtain ⟨d, hd, fd⟩ := h3
    by_cases hzd : Free G u w z ∧ (d = z ∨ ¬G.Adj z d)
    · exact hz hzd.1 ⟨d, hd, fd, hzd.2⟩
    · -- `t` has the single free point `d`; `r` and `s` have two
      have key : ∀ {q : Finset W}, Tri G q → u ∉ q → q ≠ t →
          ∃ a ∈ q, Free G u w a ∧ a ≠ z ∧ (d = a ∨ ¬G.Adj a d) := by
        intro q hq uq qt
        have h4 : ∃ p ∈ q, ∃ p' ∈ q, p ≠ p' ∧ Free G u w p ∧ Free G u w p' := by
          rcases hG.free (w := w) hq uq with h | ⟨h5, ⟨n, hn, nw, un⟩, -⟩
          · exact h
          exfalso
          obtain ⟨m, hm, mw, um⟩ := h2
          by_cases e : n = m
          · subst e; exact qt (hG.eq hq ht nw hn h5 hm h1)
          · exact hG u n w m (fun e => uq (e ▸ h5)) e un (hq.adj hn h5 nw) (ht.adj h1 hm mw.symm) um.symm
        obtain ⟨a, ha, fa, h⟩ := hG.pick hq h4 fd
        exact ⟨a, ha, fa, fun e => hzd (e ▸ ⟨fa, sw h⟩), sw h⟩
      obtain ⟨a, ha, fa, az, h5⟩ := key hr ur rt
      obtain ⟨b, hb, fb, bz, h6⟩ := key hs us st
      exact ⟨a, ha, b, hb, d, hd, fa, fb, fd, cr a ha b hb az bz, h5, h6⟩

/-- `u` with a good choice. -/
theorem Good.set {r s t : Finset W} (h : Good G u w r s t) (uw : u ≠ w)
    (hall : ∀ q, Tri G q → u ∉ q → q = r ∨ q = s ∨ q = t) :
    ∃ S : Set W, (∀ a ∈ S, ∀ b ∈ S, ¬G.Adj a b) ∧ (∀ q, Tri G q → ∃ a ∈ q, a ∈ S) ∧ u ∈ S ∧ w ∉ S := by
  obtain ⟨a, ha, b, hb, d, hd, fa, fb, fd, ab, ad, bd⟩ := h
  have sw : ∀ {a b : W}, (b = a ∨ ¬G.Adj a b) → ¬G.Adj a b := by
    rintro a b (rfl | h)
    exacts [G.loopless.irrefl _, h]
  replace ab := sw ab; replace ad := sw ad; replace bd := sw bd
  have ir := fun v => G.loopless.irrefl v
  refine ⟨{u, a, b, d}, ?_, ?_, by simp, ?_⟩
  · intro p hp q hq e
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
    exacts [ir _ e, fa.1 e, fb.1 e, fd.1 e, fa.1 e.symm, ir _ e, ab e, ad e, fb.1 e.symm, ab e.symm, ir _ e, bd e,
      fd.1 e.symm, ad e.symm, bd e.symm, ir _ e]
  · intro q hq
    by_cases hu : u ∈ q
    · exact ⟨u, hu, by simp⟩
    · rcases hall q hq hu with rfl | rfl | rfl
      exacts [⟨a, ha, by simp⟩, ⟨b, hb, by simp⟩, ⟨d, hd, by simp⟩]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨uw.symm, fa.2.symm, fb.2.symm, fd.2.symm⟩

end choice

/-- **At most nine points: any `u` can be 1 with any `w` at 0.** -/
theorem choose_one_zero [Fintype W] (hG : NoSquare G) (hc : Fintype.card W ≤ 9) {u w : W} (uw : u ≠ w) :
    ∃ S : Set W, (∀ a ∈ S, ∀ b ∈ S, ¬G.Adj a b) ∧ (∀ q, Tri G q → ∃ a ∈ q, a ∈ S) ∧ u ∈ S ∧ w ∉ S := by
  -- the triangles that miss `u`
  set F : Finset (Finset W) := Finset.univ.filter fun q => Tri G q ∧ u ∉ q with hF
  have mF : ∀ q, q ∈ F ↔ Tri G q ∧ u ∉ q := fun q => by simp [hF]
  have small : ∀ F' ⊆ F, (F'.biUnion id).card ≤ 8 := by
    intro F' h
    have : F'.biUnion id ⊆ Finset.univ.erase u := by
      intro a ha
      obtain ⟨q, hq, haq⟩ := Finset.mem_biUnion.1 ha
      exact Finset.mem_erase.2 ⟨fun e => ((mF q).1 (h hq)).2 (e ▸ haq), Finset.mem_univ _⟩
    have h1 := Finset.card_le_card this
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h1
    omega
  have h3 : F.card ≤ 3 := by
    by_contra h
    obtain ⟨F', h1, h2⟩ := Finset.exists_subset_card_eq (show 4 ≤ F.card by omega)
    have := hG.cover 3 le_rfl F' (fun q hq => ((mF q).1 (h1 hq)).1) h2
    have := small F' h1
    omega
  have all : ∀ q, Tri G q → u ∉ q → q ∈ F := fun q h1 h2 => (mF q).2 ⟨h1, h2⟩
  have c0 : F.card = 0 ∨ F.card = 1 ∨ F.card = 2 ∨ F.card = 3 := by omega
  rcases c0 with h | h | h | h
  · have h := Finset.card_eq_zero.1 h
    refine ⟨{u}, ?_, fun q hq => ⟨u, ?_, rfl⟩, rfl, uw.symm⟩
    · rintro a rfl b rfl; exact G.loopless.irrefl _
    · by_contra hu
      have := all q hq hu
      simp [h] at this
  · obtain ⟨r, h⟩ := Finset.card_eq_one.1 h
    obtain ⟨h1, h2⟩ := (mF r).1 (by simp [h])
    obtain ⟨a, ha, fa⟩ := hG.free_one (w := w) h1 h2
    refine Good.set (r := r) (s := r) (t := r) ⟨a, ha, a, ha, a, ha, fa, fa, fa, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩ uw
      fun q hq hu => ?_
    have := all q hq hu
    simp only [h, Finset.mem_singleton] at this
    exact Or.inl this
  · obtain ⟨r, s, rs, h⟩ := Finset.card_eq_two.1 h
    obtain ⟨h1, h2⟩ := (mF r).1 (by simp [h])
    obtain ⟨h3, h4⟩ := (mF s).1 (by simp [h])
    refine (hG.good_two h1 h3 h2 h4 rs).set uw fun q hq hu => ?_
    have := all q hq hu
    simp only [h, Finset.mem_insert, Finset.mem_singleton] at this
    tauto
  · obtain ⟨r, s, t, rs, rt, st, h⟩ := Finset.card_eq_three.1 h
    obtain ⟨r1, r2⟩ := (mF r).1 (by simp [h])
    obtain ⟨s1, s2⟩ := (mF s).1 (by simp [h])
    obtain ⟨t1, t2⟩ := (mF t).1 (by simp [h])
    have hall : ∀ q, Tri G q → u ∉ q → q = r ∨ q = s ∨ q = t := fun q hq hu => by
      have := all q hq hu
      simpa only [h, Finset.mem_insert, Finset.mem_singleton] using this
    by_cases d1 : Disjoint r s
    · by_cases d2 : Disjoint r t
      · by_cases d3 : Disjoint s t
        · exfalso
          have h9 := small F subset_rfl
          have : F.biUnion id = r ∪ (s ∪ t) := by rw [h]; simp
          rw [this, Finset.card_union_of_disjoint (Finset.disjoint_union_right.2 ⟨d1, d2⟩),
            Finset.card_union_of_disjoint d3, r1.2, s1.2, t1.2] at h9
          omega
        · obtain ⟨z, zs, zt⟩ := Finset.not_disjoint_iff.1 d3
          exact (hG.good_three s1 t1 r1 s2 t2 r2 st rs.symm rt.symm zs zt).set uw fun q hq hu => by
            rcases hall q hq hu with h | h | h <;> tauto
      · obtain ⟨z, zr, zt⟩ := Finset.not_disjoint_iff.1 d2
        exact (hG.good_three r1 t1 s1 r2 t2 s2 rt rs st.symm zr zt).set uw fun q hq hu => by
          rcases hall q hq hu with h | h | h <;> tauto
    · obtain ⟨z, zr, zs⟩ := Finset.not_disjoint_iff.1 d1
      exact (hG.good_three r1 s1 t1 r2 s2 t2 rs rt st zr zs).set uw hall

end OneCut
