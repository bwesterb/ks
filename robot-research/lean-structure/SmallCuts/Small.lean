import OneCut.Small

/-! # At most eight points: when can a set `Z` of points be left out?  (By hand, for all graphs without a four-cycle.)

`leave_out`: `D` at most eight points of a graph without a four-cycle, `Z` any set.  Then some set of points of `D` outside `Z` has no edge
and meets every triangle of `D`, or `Z` contains one of three explicit obstructions: a whole triangle; two joined triangles, all but the two
joined points in `Z`; or the "fork" on eight points.  This replaces the last test of 054c, section 1 (`zero_test` through eight rays). -/

open Classical

namespace SmallCuts
open OneCut

variable {W : Type} {G : SimpleGraph W}

/-- `a`, `b`, `c` is a triangle. -/
def T3 (G : SimpleGraph W) (a b c : W) : Prop := G.Adj a b ∧ G.Adj a c ∧ G.Adj b c

/-- A triangle inside `D` and `Z`. -/
def TriOb (G : SimpleGraph W) (D Z : Set W) : Prop :=
  ∃ a b c, T3 G a b c ∧ (a ∈ D ∧ b ∈ D ∧ c ∈ D) ∧ a ∈ Z ∧ b ∈ Z ∧ c ∈ Z

/-- No common point. -/
def Apart (l m : List W) : Prop := ∀ p ∈ l, ∀ q ∈ m, p ≠ q

/-- Two disjoint triangles `a₁ a₂ a` and `b₁ b₂ b` with the edge `a b`; `a₁, a₂, b₁, b₂` in `Z`. -/
def JoinedOb (G : SimpleGraph W) (D Z : Set W) : Prop :=
  ∃ a₁ a₂ a b₁ b₂ b, T3 G a₁ a₂ a ∧ T3 G b₁ b₂ b ∧ G.Adj a b ∧ Apart [a₁, a₂, a] [b₁, b₂, b] ∧ (a₁ ∈ D ∧ a₂ ∈ D ∧ a ∈ D ∧ b₁ ∈ D ∧ b₂ ∈ D ∧ b ∈ D) ∧
    a₁ ∈ Z ∧ a₂ ∈ Z ∧ b₁ ∈ Z ∧ b₂ ∈ Z

/-- Two triangles `z a' a`, `z b' b` with a common point and a third one `d' d₁ d₂`, joined by `a d₁` and `b d₂`; `z, a', b', d'` in `Z`. -/
def ForkOb (G : SimpleGraph W) (D Z : Set W) : Prop :=
  ∃ z a' a b' b d' d₁ d₂, T3 G z a' a ∧ T3 G z b' b ∧ T3 G d' d₁ d₂ ∧ G.Adj a d₁ ∧ G.Adj b d₂ ∧ Apart [a', a] [b', b] ∧
    Apart [z, a', a, b', b] [d', d₁, d₂] ∧
    (z ∈ D ∧ a' ∈ D ∧ a ∈ D ∧ b' ∈ D ∧ b ∈ D ∧ d' ∈ D ∧ d₁ ∈ D ∧ d₂ ∈ D) ∧ z ∈ Z ∧ a' ∈ Z ∧ b' ∈ Z ∧ d' ∈ Z

/-- A set without an edge in `D`, outside `Z`, that meets every triangle of `D`. -/
def Avoids (G : SimpleGraph W) (D Z : Set W) : Prop :=
  ∃ S : Set W, S ⊆ D ∧ (∀ a ∈ S, ∀ b ∈ S, ¬G.Adj a b) ∧
    (∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, T3 G a b c → a ∈ S ∨ b ∈ S ∨ c ∈ S) ∧ ∀ a ∈ S, a ∉ Z

variable {D : Finset W} {Z : Set W}

/-- The two other points of a triangle. -/
theorem others {t : Finset W} (ht : Tri G t) {a : W} (ha : a ∈ t) :
    ∃ b c, b ∈ t ∧ c ∈ t ∧ T3 G b c a ∧ b ≠ a ∧ c ≠ a ∧ ∀ d ∈ t, d = a ∨ d = b ∨ d = c := by
  obtain ⟨b, c, h1, h2, h3, rfl⟩ := TriangleRules.tri_mem ht ha
  exact ⟨b, c, by simp, by simp, ⟨h3, h1.symm, h2.symm⟩, h1.ne', h2.ne', by simp⟩

/-- `a` may be chosen in `t`. -/
def Fr (Z : Set W) (t : Finset W) (a : W) : Prop := a ∈ t ∧ a ∉ Z

/-- `a` and `b` can be chosen together. -/
def Ok (G : SimpleGraph W) (a b : W) : Prop := ¬G.Adj a b

theorem Ok.symm {a b : W} (h : Ok G a b) : Ok G b a := fun e => h e.symm
theorem Ok.rfl' {a : W} : Ok G a a := G.loopless.irrefl a

theorem exists_free (h : ¬TriOb G D Z) {t : Finset W} (ht : Tri G t) (hD : t ⊆ D) : ∃ a, Fr Z t a := by
  by_contra hn
  obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
  have : ∀ y ∈ ({a, b, c} : Finset W), y ∈ Z := fun y hy => by_contra fun k => hn ⟨y, hy, k⟩
  exact h ⟨a, b, c, ⟨h1, h2, h3⟩, ⟨hD (by simp), hD (by simp), hD (by simp)⟩, this _ (by simp), this _ (by simp), this _ (by simp)⟩

/-- If `a` is the only free point of `t` and `b` that of `s`, and they are joined, then this is the second obstruction. -/
theorem joined_of (hG : NoSquare G) (h0 : ∀ {t : Finset W}, Tri G t → t ⊆ D → ∃ a, Fr Z t a) (h : ¬JoinedOb G D Z) {t s : Finset W} (ht : Tri G t) (hs : Tri G s) (tD : t ⊆ D) (sD : s ⊆ D) {a b : W}
    (ha : a ∈ t) (hb : b ∈ s) (ab : G.Adj a b) (ua : ∀ c, Fr Z t c → c = a) (ub : ∀ c, Fr Z s c → c = b) : False := by
  obtain ⟨a₁, a₂, h1, h2, h3, n1, n2, -⟩ := others ht ha
  obtain ⟨b₁, b₂, k1, k2, k3, m1, m2, -⟩ := others hs hb
  have as : a ∉ s ∨ a ∈ Z := or_iff_not_imp_right.2 fun k e => ab.ne (ub _ ⟨e, k⟩)
  have ap : ∀ c ∈ t, c ∉ s := fun c ct cs => by
    by_cases cZ : c ∈ Z
    · by_cases aZ : a ∈ Z
      · obtain ⟨e, he⟩ := h0 ht tD; exact he.2 (ua e he ▸ aZ)
      · have hb' : b ∉ Z := fun bZ => by obtain ⟨e, he⟩ := h0 hs sD; exact he.2 (ub e he ▸ bZ)
        exact hb' (hG.one_neighbour hs (as.resolve_right aZ) cs hb (ht.adj ha ct fun e => aZ (e ▸ cZ)) ab ▸ cZ)
    · exact ab.ne ((ua c ⟨ct, cZ⟩).symm.trans (ub c ⟨cs, cZ⟩))
  refine h ⟨a₁, a₂, a, b₁, b₂, b, h3, k3, ab, ?_, ⟨tD h1, tD h2, tD ha, sD k1, sD k2, sD hb⟩, by_contra fun k => n1 (ua _ ⟨h1, k⟩),
    by_contra fun k => n2 (ua _ ⟨h2, k⟩), by_contra fun k => m1 (ub _ ⟨k1, k⟩), by_contra fun k => m2 (ub _ ⟨k2, k⟩)⟩
  intro p hp q hq e
  subst e
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  refine ap p ?_ ?_
  · rcases hp with rfl | rfl | rfl <;> assumption
  · rcases hq with rfl | rfl | rfl <;> assumption

/-- **Two triangles** (equal or not): free points that go together. -/
theorem pick_two (hG : NoSquare G) (h1 : ¬TriOb G D Z) (h2 : ¬JoinedOb G D Z) {t s : Finset W} (ht : Tri G t) (hs : Tri G s)
    (tD : t ⊆ D) (sD : s ⊆ D) : ∃ a b, Fr Z t a ∧ Fr Z s b ∧ Ok G a b := by
  obtain ⟨a, ha⟩ := exists_free h1 ht tD
  obtain ⟨b, hb⟩ := exists_free h1 hs sD
  by_cases ab : G.Adj a b
  swap; · exact ⟨a, b, ha, hb, ab⟩
  by_cases as : a ∈ s
  · exact ⟨a, a, ha, ⟨as, ha.2⟩, Ok.rfl'⟩
  by_cases bt : b ∈ t
  · exact ⟨b, b, ⟨bt, hb.2⟩, hb, Ok.rfl'⟩
  by_cases ua : ∀ c, Fr Z t c → c = a
  · by_cases ub : ∀ c, Fr Z s c → c = b
    · exact (joined_of hG (exists_free h1) h2 ht hs tD sD ha.1 hb.1 ab ua ub).elim
    · push Not at ub
      obtain ⟨c, hc, n⟩ := ub
      exact ⟨a, c, ha, hc, fun e => n (hG.one_neighbour hs as hc.1 hb.1 e ab)⟩
  · push Not at ua
    obtain ⟨c, hc, n⟩ := ua
    exact ⟨c, b, hc, hb, fun e => n (hG.one_neighbour ht bt hc.1 ha.1 e.symm ab.symm)⟩

/-- **Three triangles, the first two with a common point.** -/
theorem pick_three (hG : NoSquare G) (h1 : ¬TriOb G D Z) (h2 : ¬JoinedOb G D Z) (h3 : ¬ForkOb G D Z) {r s t : Finset W}
    (hr : Tri G r) (hs : Tri G s) (ht : Tri G t) (rD : r ⊆ D) (sD : s ⊆ D) (tD : t ⊆ D) (rs : r ≠ s)
    {z : W} (zr : z ∈ r) (zs : z ∈ s) : ∃ a b d, Fr Z r a ∧ Fr Z s b ∧ Fr Z t d ∧ Ok G a b ∧ Ok G a d ∧ Ok G b d := by
  -- points of `r` and `s` different from `z` go together
  have cr : ∀ a ∈ r, ∀ b ∈ s, a ≠ z → b ≠ z → Ok G a b := fun a ha b hb az bz => hG.no_cross hr hs rs zr zs ha hb az bz
  by_cases zZ : z ∈ Z
  · have nz : ∀ {q : Finset W} {a}, Fr Z q a → a ≠ z := fun h e => h.2 (e ▸ zZ)
    have cr' : ∀ {a b}, Fr Z r a → Fr Z s b → Ok G a b := fun ha hb => cr _ ha.1 _ hb.1 (nz ha) (nz hb)
    obtain ⟨a, ha⟩ := exists_free h1 hr rD
    obtain ⟨b, hb⟩ := exists_free h1 hs sD
    by_cases at' : a ∈ t
    · exact ⟨a, b, a, ha, hb, ⟨at', ha.2⟩, cr' ha hb, Ok.rfl', (cr' ha hb).symm⟩
    by_cases bt : b ∈ t
    · exact ⟨a, b, b, ha, hb, ⟨bt, hb.2⟩, cr' ha hb, cr' ha hb, Ok.rfl'⟩
    by_cases hd : ∃ d, Fr Z t d ∧ Ok G a d ∧ Ok G b d
    · obtain ⟨d, h4, h5, h6⟩ := hd
      exact ⟨a, b, d, ha, hb, h4, cr' ha hb, h5, h6⟩
    have hd' : ∀ d, Fr Z t d → G.Adj a d ∨ G.Adj b d := fun d h4 => by
      by_contra h5
      push Not at h5
      exact hd ⟨d, h4, h5.1, h5.2⟩
    obtain ⟨d, hdt⟩ := exists_free h1 ht tD
    by_cases ud : ∀ c, Fr Z t c → c = d
    · obtain ⟨a', d', h4, h5, h6⟩ := pick_two hG h1 h2 hr ht rD tD
      obtain ⟨b', d'', h7, h8, h9⟩ := pick_two hG h1 h2 hs ht sD tD
      rw [ud _ h5] at h6
      rw [ud _ h8] at h9
      exact ⟨a', b', d, h4, h7, hdt, cr' h4 h7, h6, h9⟩
    · -- two free points in `t`, one joined to `a`, the other to `b`
      obtain ⟨d₁, d₂, f1, f2, n12, ad, bd⟩ : ∃ d₁ d₂, Fr Z t d₁ ∧ Fr Z t d₂ ∧ d₁ ≠ d₂ ∧ G.Adj a d₁ ∧ G.Adj b d₂ := by
        push Not at ud
        obtain ⟨c, hc, n⟩ := ud
        rcases hd' d hdt with h4 | h4 <;> rcases hd' c hc with h5 | h5
        · exact (n (hG.one_neighbour ht at' hc.1 hdt.1 h5 h4)).elim
        · exact ⟨d, c, hdt, hc, n.symm, h4, h5⟩
        · exact ⟨c, d, hc, hdt, n, h5, h4⟩
        · exact (n (hG.one_neighbour ht bt hc.1 hdt.1 h5 h4)).elim
      have na : Ok G b d₁ := fun e => n12 (hG.one_neighbour ht bt f1.1 f2.1 e bd)
      have nb : Ok G a d₂ := fun e => n12 (hG.one_neighbour ht at' f1.1 f2.1 ad e)
      by_cases d1r : d₁ ∈ r
      · exact ⟨d₁, b, d₁, ⟨d1r, f1.2⟩, hb, f1, na.symm, Ok.rfl', na⟩
      by_cases d2s : d₂ ∈ s
      · exact ⟨a, d₂, d₂, ha, ⟨d2s, f2.2⟩, f2, nb, nb, Ok.rfl'⟩
      by_cases ua : ∀ c, Fr Z r c → c = a
      swap
      · push Not at ua
        obtain ⟨c, hc, n⟩ := ua
        exact ⟨c, b, d₁, hc, hb, f1, cr' hc hb, fun e => n (hG.one_neighbour hr d1r hc.1 ha.1 e.symm ad.symm), na⟩
      by_cases ub : ∀ c, Fr Z s c → c = b
      swap
      · push Not at ub
        obtain ⟨c, hc, n⟩ := ub
        exact ⟨a, c, d₂, ha, hc, f2, cr' ha hc, nb, fun e => n (hG.one_neighbour hs d2s hc.1 hb.1 e.symm bd.symm)⟩
      -- the fork
      exfalso
      obtain ⟨a', h5, h6, h7⟩ := hr.third zr ha.1
      obtain ⟨b', k5, k6, k7⟩ := hs.third zs hb.1
      obtain ⟨d', m5, m6, m7⟩ := ht.third f1.1 f2.1
      have d'Z : d' ∈ Z := by
        by_contra k
        rcases hd' d' ⟨m5, k⟩ with e | e
        · exact m6 (hG.one_neighbour ht at' m5 f1.1 e ad)
        · exact m7 (hG.one_neighbour ht bt m5 f2.1 e bd)
      have rt : ∀ c ∈ r, c ∉ t := fun c c1 c2 =>
        (fun e : c = a => at' (e ▸ c2)) (hG.one_neighbour hr d1r c1 ha.1 (ht.adj f1.1 c2 fun e => d1r (e ▸ c1)) ad.symm)
      have st : ∀ c ∈ s, c ∉ t := fun c c1 c2 =>
        (fun e : c = b => bt (e ▸ c2)) (hG.one_neighbour hs d2s c1 hb.1 (ht.adj f2.1 c2 fun e => d2s (e ▸ c1)) bd.symm)
      have rs' : ∀ c ∈ r, c ≠ z → c ∉ s := fun c c1 c3 c2 => rs (hG.eq hr hs c3 c1 zr c2 zs)
      refine h3 ⟨z, a', a, b', b, d', d₁, d₂, ⟨hr.adj zr h5 h6.symm, hr.adj zr ha.1 (nz ha).symm, hr.adj h5 ha.1 h7⟩,
        ⟨hs.adj zs k5 k6.symm, hs.adj zs hb.1 (nz hb).symm, hs.adj k5 hb.1 k7⟩, ⟨ht.adj m5 f1.1 m6, ht.adj m5 f2.1 m7, ht.adj f1.1 f2.1 n12⟩, ad, bd,
        ?_, ?_, ⟨rD zr, rD h5, rD ha.1, sD k5, sD hb.1, tD m5, tD f1.1, tD f2.1⟩, zZ, by_contra fun k => h7 (ua _ ⟨h5, k⟩),
        by_contra fun k => k7 (ub _ ⟨k5, k⟩), d'Z⟩
      · intro p hp q hq e
        subst e
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
        rcases hp with rfl | rfl
        · exact rs' p h5 h6 (by rcases hq with rfl | rfl; exacts [k5, hb.1])
        · exact rs' p ha.1 (nz ha) (by rcases hq with rfl | rfl; exacts [k5, hb.1])
      · intro p hp q hq e
        subst e
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
        have pt : p ∈ t := by rcases hq with rfl | rfl | rfl; exacts [m5, f1.1, f2.1]
        rcases hp with rfl | rfl | rfl | rfl | rfl
        exacts [rt _ zr pt, rt _ h5 pt, rt _ ha.1 pt, st _ k5 pt, st _ hb.1 pt]
  · -- `z` itself is free
    have fz : Fr Z r z := ⟨zr, zZ⟩
    have fz' : Fr Z s z := ⟨zs, zZ⟩
    by_cases hd : ∃ d, Fr Z t d ∧ Ok G z d
    · obtain ⟨d, h4, h5⟩ := hd
      exact ⟨z, z, d, fz, fz', h4, Ok.rfl', h5, h5⟩
    have hd' : ∀ d, Fr Z t d → G.Adj z d := fun d h4 => by_contra fun h5 => hd ⟨d, h4, h5⟩
    have zt : z ∉ t := fun h => hd ⟨z, ⟨h, zZ⟩, Ok.rfl'⟩
    obtain ⟨d, hdt⟩ := exists_free h1 ht tD
    have ud : ∀ c, Fr Z t c → c = d := fun c hc => hG.one_neighbour ht zt hc.1 hdt.1 (hd' c hc) (hd' d hdt)
    have zd := hd' d hdt
    have key : ∀ {q : Finset W}, Tri G q → q ⊆ D → z ∈ q → ∃ a, Fr Z q a ∧ a ≠ z ∧ Ok G a d := by
      intro q hq qD zq
      by_cases dq : d ∈ q
      · exact ⟨d, ⟨dq, hdt.2⟩, zd.ne', Ok.rfl'⟩
      by_cases ua : ∀ c, Fr Z q c → c = z
      · exact (joined_of hG (exists_free h1) h2 hq ht qD tD zq hdt.1 zd ua ud).elim
      · push Not at ua
        obtain ⟨c, hc, n⟩ := ua
        exact ⟨c, hc, n, fun e => n (hG.one_neighbour hq dq hc.1 zq e.symm zd.symm)⟩
    obtain ⟨a, ha, az, ad⟩ := key hr rD zr
    obtain ⟨b, hb, bz, bd⟩ := key hs sD zs
    exact ⟨a, b, d, ha, hb, hdt, cr a ha.1 b hb.1 az bz, ad, bd⟩

/-- Three free points that go together and meet all triangles. -/
theorem avoids_of {a b d : W} (ha : a ∈ D ∧ a ∉ Z) (hb : b ∈ D ∧ b ∉ Z) (hd : d ∈ D ∧ d ∉ Z) (ab : Ok G a b) (ad : Ok G a d)
    (bd : Ok G b d) (hall : ∀ q, Tri G q → q ⊆ D → a ∈ q ∨ b ∈ q ∨ d ∈ q) : Avoids G D Z := by
  refine ⟨{a, b, d}, ?_, ?_, ?_, ?_⟩
  · rintro y (rfl | rfl | rfl)
    exacts [ha.1, hb.1, hd.1]
  · rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl)
    exacts [Ok.rfl', ab, ad, ab.symm, Ok.rfl', bd, ad.symm, bd.symm, Ok.rfl']
  · intro p hp q hq r hr h
    have := hall {p, q, r} (SimpleGraph.is3Clique_iff.2 ⟨p, q, r, h.1, h.2.1, h.2.2, rfl⟩) (by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption)
    simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢
    tauto
  · rintro y (rfl | rfl | rfl)
    exacts [ha.2, hb.2, hd.2]

/-- The triangles inside `D`. -/
noncomputable def tris (G : SimpleGraph W) (D : Finset W) : Finset (Finset W) := D.powerset.filter fun q => Tri G q

theorem mem_tris {q : Finset W} : q ∈ tris G D ↔ q ⊆ D ∧ Tri G q := by simp [tris]

/-- **At most three triangles**, any number of points: `Z` can be left out, or it contains one of the three obstructions, or there are
three triangles and they are disjoint. -/
theorem leave_out_three (hG : NoSquare G) (c3 : (tris G D).card ≤ 3) (Z : Set W) :
    Avoids G D Z ∨ TriOb G D Z ∨ JoinedOb G D Z ∨ ForkOb G D Z ∨
      ∃ r s t, Disjoint r s ∧ Disjoint r t ∧ Disjoint s t ∧ tris G D = {r, s, t} := by
  by_contra hn
  push Not at hn
  obtain ⟨h0, h1, h2, h3, h10⟩ := hn
  set F := tris G D with hF
  have mF : ∀ q, q ∈ F ↔ q ⊆ D ∧ Tri G q := fun q => mem_tris
  have all : ∀ q, Tri G q → q ⊆ D → q ∈ F := fun q h1 h2 => (mF q).2 ⟨h2, h1⟩
  have c0 : F.card = 0 ∨ F.card = 1 ∨ F.card = 2 ∨ F.card = 3 := by omega
  rcases c0 with h | h | h | h
  · have h := Finset.card_eq_zero.1 h
    refine h0 ⟨∅, by simp, by simp, fun a ha b hb c hc k => ?_, by simp⟩
    have := all {a, b, c} (SimpleGraph.is3Clique_iff.2 ⟨a, b, c, k.1, k.2.1, k.2.2, rfl⟩) (by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption)
    simp [h] at this
  · obtain ⟨r, h⟩ := Finset.card_eq_one.1 h
    obtain ⟨rD, hr⟩ := (mF r).1 (by simp [h])
    obtain ⟨a, ha⟩ := exists_free h1 hr rD
    have k : a ∈ D ∧ a ∉ Z := ⟨rD ha.1, ha.2⟩
    refine h0 (avoids_of k k k Ok.rfl' Ok.rfl' Ok.rfl' fun q h4 h5 => ?_)
    have := all q h4 h5
    rw [h, Finset.mem_singleton] at this
    exact Or.inl (this ▸ ha.1)
  · obtain ⟨r, s, -, h⟩ := Finset.card_eq_two.1 h
    obtain ⟨rD, hr⟩ := (mF r).1 (by simp [h])
    obtain ⟨sD, hs⟩ := (mF s).1 (by simp [h])
    obtain ⟨a, b, ha, hb, ab⟩ := pick_two hG h1 h2 hr hs rD sD
    refine h0 (avoids_of (d := b) ⟨rD ha.1, ha.2⟩ ⟨sD hb.1, hb.2⟩ ⟨sD hb.1, hb.2⟩ ab ab Ok.rfl' fun q h4 h5 => ?_)
    have := all q h4 h5
    rw [h, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    exacts [Or.inl ha.1, Or.inr (Or.inl hb.1)]
  · obtain ⟨r, s, t, rs, rt, st, h⟩ := Finset.card_eq_three.1 h
    obtain ⟨rD, hr⟩ := (mF r).1 (by simp [h])
    obtain ⟨sD, hs⟩ := (mF s).1 (by simp [h])
    obtain ⟨tD, ht⟩ := (mF t).1 (by simp [h])
    have fin : ∀ {r s t : Finset W}, r ⊆ D → s ⊆ D → t ⊆ D → (∀ q, q ∈ F → q = r ∨ q = s ∨ q = t) →
        (∃ a b d, Fr Z r a ∧ Fr Z s b ∧ Fr Z t d ∧ Ok G a b ∧ Ok G a d ∧ Ok G b d) → False := by
      rintro r s t rD sD tD hall ⟨a, b, d, ha, hb, hd, h4, h5, h6⟩
      refine h0 (avoids_of ⟨rD ha.1, ha.2⟩ ⟨sD hb.1, hb.2⟩ ⟨tD hd.1, hd.2⟩ h4 h5 h6 fun q h7 h8 => ?_)
      rcases hall q (all q h7 h8) with rfl | rfl | rfl
      exacts [Or.inl ha.1, Or.inr (Or.inl hb.1), Or.inr (Or.inr hd.1)]
    have hall : ∀ q, q ∈ F → q = r ∨ q = s ∨ q = t := fun q hq => by simpa [h] using hq
    by_cases d1 : Disjoint r s
    · by_cases d2 : Disjoint r t
      · by_cases d3 : Disjoint s t
        · exact h10 r s t d1 d2 d3 h
        · obtain ⟨z, zs, zt⟩ := Finset.not_disjoint_iff.1 d3
          exact fin sD tD rD (fun q hq => by have := hall q hq; tauto) (pick_three hG h1 h2 h3 hs ht hr sD tD rD st zs zt)
      · obtain ⟨z, zr, zt⟩ := Finset.not_disjoint_iff.1 d2
        exact fin rD tD sD (fun q hq => by have := hall q hq; tauto) (pick_three hG h1 h2 h3 hr ht hs rD tD sD rt zr zt)
    · obtain ⟨z, zr, zs⟩ := Finset.not_disjoint_iff.1 d1
      exact fin rD sD tD hall (pick_three hG h1 h2 h3 hr hs ht rD sD tD rs zr zs)

/-- **At most eight points.**  `Z` can be left out, or it contains one of the three obstructions. -/
theorem leave_out (hG : NoSquare G) (hD : D.card ≤ 8) (Z : Set W) :
    Avoids G D Z ∨ TriOb G D Z ∨ JoinedOb G D Z ∨ ForkOb G D Z := by
  have small : ∀ F' ⊆ tris G D, (F'.biUnion id).card ≤ 8 := by
    intro F' h
    refine (Finset.card_le_card fun a ha => ?_).trans hD
    obtain ⟨q, hq, haq⟩ := Finset.mem_biUnion.1 ha
    exact (mem_tris.1 (h hq)).1 haq
  have c3 : (tris G D).card ≤ 3 := by
    by_contra h
    obtain ⟨F', h1, h2⟩ := Finset.exists_subset_card_eq (show 4 ≤ (tris G D).card by omega)
    have := hG.cover 3 le_rfl F' (fun q hq => (mem_tris.1 (h1 hq)).2) h2
    have := small F' h1
    omega
  rcases leave_out_three hG c3 Z with h | h | h | h | ⟨r, s, t, d1, d2, d3, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · have h9 := small _ subset_rfl
    have : (tris G D).biUnion id = r ∪ (s ∪ t) := by rw [h]; simp
    have m : ∀ q ∈ ({r, s, t} : Finset (Finset W)), q.card = 3 := fun q hq => (mem_tris.1 (h ▸ hq)).2.2
    rw [this, Finset.card_union_of_disjoint (Finset.disjoint_union_right.2 ⟨d1, d2⟩), Finset.card_union_of_disjoint d3,
      m r (by simp), m s (by simp), m t (by simp)] at h9
    omega

end SmallCuts
