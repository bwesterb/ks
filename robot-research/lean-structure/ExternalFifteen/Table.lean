import ExternalFifteen.Order

/-!
# The groups at a horizontal ray (101zj §1), and the incidences of §2
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches SixUntouched ExternalSeven
open Classical Finset
namespace ExternalFifteen

variable {V : Type} [Fintype V] {x : V → E} {p a b : E}

/-! ### The exact ledger -/

theorem alone_lone {u : V} (h1 : M x p u = 1) (c : ¬∃ h, Horizontal x p h ∧ Orth x h u) : u ∈ lone x p a b := by
  refine mem_filter.2 ⟨mem_univ _, h1, ?_⟩
  rintro ⟨w, n, ⟨-, -, e | ⟨k, k', m, o1, -⟩⟩, -⟩
  · exact n e.symm
  · exact c ⟨k, m.1, o1⟩

theorem two_not_lone {u : V} (h : M x p u = 2) : gg x p a b u = 2 := by
  unfold gg; rw [ite_eq_right fun c => ?_]; · omega
  have := (mem_filter.1 c).2.1; omega

/-- All rays: horizontal, options, other anchors. -/
theorem rays_eq (S : Six x p) (hc : OneCut.RayCritical x) :
    (hors x p).card + 2 * (sds x p).card + (ancs x p \ opts x p).card = Fintype.card V := by
  rw [← S.card_opts, ← card_union_of_disjoint, ← card_union_of_disjoint, ← card_univ]
  · congr 1; ext u; simp only [mem_univ, iff_true, mem_union]
    rcases S.act_or u with h | h
    · exact Or.inl (Or.inl (mem_hors.2 h))
    by_cases c : u ∈ opts x p
    · exact Or.inl (Or.inr c)
    obtain ⟨t, ht, ut⟩ := not_bare hc S.pole u
    refine Or.inr (mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, c⟩)
    refine card_ne_zero.2 ⟨t, mem_filter.2 ⟨mem_untouched.2 ⟨ht, fun k hk h0 => c ?_⟩, ut⟩⟩
    exact mem_filter.2 ⟨mem_univ _, h, t, mem_filter.2 ⟨ht, k, hk, h0⟩, ut⟩
  · rw [disjoint_left]; intro u h1 h2
    rcases mem_union.1 h1 with h | h
    · exact (anc_act S (mem_filter.1 (mem_sdiff.1 h2).1).2).1 (mem_hors.1 h)
    · exact (mem_sdiff.1 h2).2 h
  · rw [disjoint_left]; intro u h1 h2
    exact (mem_filter.1 h2).2.1.1 (mem_hors.1 h1)

/-- An anchor with a common base with a horizontal neighbour is an option, and conversely. -/
theorem opt_iff (S : Six x p) {h u : V} (hh : Horizontal x p h) (o : Orth x h u) (ha : Anchor x p u) :
    u ∈ opts x p ↔ u ∉ extras x p := by
  have ua := anc_act S ha
  constructor
  · intro ho he
    obtain ⟨-, -, t, ht, ut⟩ := mem_filter.1 ho
    obtain ⟨-, -, h', hh', o', no⟩ := mem_filter.1 he
    obtain ⟨t1, k, kt, k1⟩ := mem_filter.1 ht
    have nk : k ≠ u := by rintro rfl; exact ua.1 k1
    obtain rfl := foot_unique S.ks.isRays S.pole ua hh' k1 o' (base_orth (bas x t t1) kt ut nk)
    exact no ⟨t, t1, kt, ut⟩
  · intro he
    by_contra ho
    refine he (mem_filter.2 ⟨mem_univ _, ha, h, hh, o, ?_⟩)
    rintro ⟨t, ht, a, b⟩
    exact ho (mem_filter.2 ⟨mem_univ _, ua, t, mem_filter.2 ⟨ht, h, a, hh⟩, b⟩)

theorem ledger_eq (S : Six x p) (hc : OneCut.RayCritical x) (a b : E) :
    2 * Fintype.card V + ∑ h ∈ hors x p, ∑ u with Orth x h u, gg x p a b u =
      2 * (hors x p).card + 4 * (sds x p).card + 2 * (extras x p).card + 18 + (lone x p a b).card := by
  let R := univ.filter fun u => Anchor x p u ∧ ¬∃ h, Horizontal x p h ∧ Orth x h u
  have e1 : (ancs x p \ opts x p).card = (extras x p).card + R.card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext u
      rw [mem_sdiff, mem_union]
      by_cases c : ∃ h, Horizontal x p h ∧ Orth x h u
      · obtain ⟨h, hh, o⟩ := c
        constructor
        · rintro ⟨h1, h2⟩
          by_contra c; push Not at c
          exact h2 ((opt_iff S hh o (mem_filter.1 h1).2).2 c.1)
        · rintro (h1 | h1)
          · have ha := (mem_filter.1 h1).2.1
            exact ⟨mem_filter.2 ⟨mem_univ _, ha⟩, fun h2 => (opt_iff S hh o ha).1 h2 h1⟩
          · exact absurd ⟨h, hh, o⟩ (mem_filter.1 h1).2.2
      · constructor
        · rintro ⟨h1, -⟩; exact Or.inr (mem_filter.2 ⟨mem_univ _, (mem_filter.1 h1).2, c⟩)
        · rintro (h1 | h1)
          · obtain ⟨-, -, h, hh, o, -⟩ := mem_filter.1 h1; exact absurd ⟨h, hh, o⟩ c
          · refine ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 h1).2.1⟩, fun h2 => c ?_⟩
            obtain ⟨-, ua, t, ht, ut⟩ := mem_filter.1 h2
            obtain ⟨t1, k, kt, k1⟩ := mem_filter.1 ht
            exact ⟨k, k1, base_orth (bas x t t1) kt ut (by rintro rfl; exact ua.1 k1)⟩
    · rw [disjoint_left]; intro u h1 h2
      obtain ⟨-, -, h, hh, o, -⟩ := mem_filter.1 h1
      exact (mem_filter.1 h2).2.2 ⟨h, hh, o⟩
  have e2 : ∑ u with ¬∃ h, Horizontal x p h ∧ Orth x h u, gg x p a b u = 2 * R.card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    symm
    have : ∑ u ∈ R, gg x p a b u = ∑ u with ¬∃ h, Horizontal x p h ∧ Orth x h u, gg x p a b u := by
      refine sum_subset (fun u hu => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2.2⟩) fun u hu hn => ?_
      by_contra h0
      have : M x p u ≠ 0 := fun h => h0 (by have := gg_le (x := x) (p := p) a b u; omega)
      exact hn (mem_filter.2 ⟨mem_univ _, this, (mem_filter.1 hu).2⟩)
    rw [← this]
    refine sum_congr rfl fun u hu => ?_
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hu
    have h1 : M x p u ≠ 0 := h1
    have h3 := S.le_two u
    rcases (by omega : M x p u = 1 ∨ M x p u = 2) with h | h
    · unfold gg; rw [ite_eq_left (alone_lone h h2), h]
    · exact (two_not_lone h).symm
  have e3 : ∑ u, gg x p a b u = 18 + (lone x p a b).card := by
    unfold gg; rw [sum_add_distrib, S.total, ← card_filter]; congr 2; ext; simp
  rw [← sum_filter_add_sum_filter_not univ fun u => ∃ h, Horizontal x p h ∧ Orth x h u, e2, ← S.fibres _ (gg_act S a b)] at e3
  have := rays_eq S hc
  omega

/-! ### One horizontal ray -/

theorem near_gg (h : V) : ∑ u with Orth x h u, gg x p a b u = ∑ u ∈ near x p h, gg x p a b u := by
  symm
  refine sum_subset (fun u hu => mem_filter.2 ⟨mem_univ _, (mem_near.1 hu).2⟩) fun u hu hn => ?_
  by_contra h0
  refine hn (mem_near.2 ⟨fun h => h0 ?_, (mem_filter.1 hu).2⟩)
  have := gg_le (x := x) (p := p) a b u
  have h : M x p u = 0 := h
  omega

theorem one_le_near {h u : V} (hu : u ∈ near x p h) : 1 ≤ M x p u := Nat.one_le_iff_ne_zero.2 (mem_near.1 hu).1

theorem near_shape (S : Six x p) {h : V} (hh : Horizontal x p h) : near x p h = ∅ ∨ (∃ u, near x p h = {u}) ∨
    ∃ u v, u ≠ v ∧ near x p h = {u, v} ∧ M x p u = 1 ∧ M x p v = 1 := by
  have h2 := S.le_around hh
  rw [near_sum] at h2
  have h3 := near_card_le (x := x) (p := p) h
  rcases (by omega : (near x p h).card = 0 ∨ (near x p h).card = 1 ∨ (near x p h).card = 2) with c | c | c
  · exact Or.inl (card_eq_zero.1 c)
  · exact Or.inr (Or.inl (card_eq_one.1 c))
  · obtain ⟨u, v, n, e⟩ := card_eq_two.1 c
    have mu := one_le_near (e ▸ mem_insert_self u {v} : u ∈ near x p h)
    have mv := one_le_near (e ▸ mem_insert_of_mem (mem_singleton_self v) : v ∈ near x p h)
    rw [e, sum_pair n] at h2
    exact Or.inr (Or.inr ⟨u, v, n, e, by omega, by omega⟩)

/-- What one horizontal ray gets is at most two. -/
theorem got_le (S : Six x p) (X : Axes p a b) {h : V} (hh : Horizontal x p h) : ∑ u with Orth x h u, gg x p a b u ≤ 2 := by
  rw [near_gg]
  rcases near_shape S hh with e | ⟨u, e⟩ | ⟨u, v, n, e, m, m'⟩
  · rw [e]; simp
  · rw [e, sum_singleton]
    have := gg_le (x := x) (p := p) a b u
    have h3 := S.le_two u
    rcases (by omega : M x p u ≤ 1 ∨ M x p u = 2) with c | c
    · omega
    · exact (two_not_lone c).le
  · have mu := mem_near.1 (e ▸ mem_insert_self u {v} : u ∈ near x p h)
    have mv := mem_near.1 (e ▸ mem_insert_of_mem (mem_singleton_self v) : v ∈ near x p h)
    rw [e, sum_pair n]
    unfold gg
    rw [ite_eq_right (S.not_lone X hh mu.2 mv.2 n (anc_act S mu.1) (anc_act S mv.1) m'),
      ite_eq_right (S.not_lone X hh mv.2 mu.2 n.symm (anc_act S mv.1) (anc_act S mu.1) m), m, m']

/-- An unpaired horizontal ray without extra anchors has type U. -/
theorem lonely_normal (S : Six x p) (hc : OneCut.RayCritical x) {h : V} (hl : h ∈ lonely x p) (ne : ∀ u ∈ near x p h, u ∉ extras x p) :
    TypeU x p h := by
  have hx := S.ks.isRays
  obtain ⟨hh, hno⟩ := mem_lonely.1 hl
  have act : ∀ w, Orth x h w → Active x p w := fun w o => (S.act_or w).resolve_left fun hw => hno ⟨w, hw, o⟩
  have tog : ∀ w, Orth x h w → ∃ t ∈ allBases x, h ∈ t ∧ w ∈ t := by
    intro w o
    obtain ⟨r, hr, wr⟩ := not_bare hc S.pole w
    rcases S.side_or hh o (act w o) hr wr with c | c
    · exact ⟨r, hr, c, wr⟩
    · by_contra c'
      exact ne w (mem_near.2 ⟨c, o⟩) (mem_filter.2 ⟨mem_univ _, c, h, hh, o, c'⟩)
  have ed : CommonMate.extraDeg (orthGraph x) h = 0 := by
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun w _ hw => hw.2 ?_)
    obtain ⟨t, ht, a, b⟩ := tog w hw.1.2
    exact ⟨t, allBases_eq x ▸ ht, a, b⟩
  have sm : 2 ≤ TwoHighStars.sharedMates (orthGraph x) h := by
    by_contra hlt
    have := TwoHighStars.ordinary_extra hc.ks hc.needed (v := h) ?_ (by omega)
    · omega
    · obtain ⟨t, ht, a⟩ := not_bare hc S.pole h
      exact card_pos.2 ⟨t, mem_filter.2 ⟨allBases_eq x ▸ ht, a⟩⟩
  have sub : TwoHighStars.sharedMates (orthGraph x) h ≤ (near x p h).card := by
    refine card_le_card fun w hw => ?_
    obtain ⟨-, w1, ⟨t, ht, a, b⟩, w2⟩ := mem_filter.1 hw
    refine mem_near.2 ⟨?_, w1.2⟩
    obtain ⟨s, hs, n⟩ := exists_mem_ne (show 1 < ((TwoThreefold.bases (orthGraph x)).filter fun t => w ∈ t).card from w2) t
    obtain ⟨hs, ws⟩ := mem_filter.1 hs
    rw [← allBases_eq] at hs ht
    refine (S.side_or hh w1.2 (act w w1.2) hs ws).resolve_left fun c => n ?_
    exact base_ext hx (bas x s hs) (bas x t ht) (orth_ne hx w1.2) c ws a b
  rcases near_shape S hh with e | ⟨u, e⟩ | ⟨u, v, n, e, m, m'⟩
  · rw [e, card_empty] at sub; omega
  · rw [e, card_singleton] at sub; omega
  · exact ⟨u, v, n, e, ⟨m, ne u (e ▸ mem_insert_self u {v})⟩, m', ne v (e ▸ mem_insert_of_mem (mem_singleton_self v))⟩

/-- Two horizontal rays at a right angle, both with anchors: one single anchor each. -/
theorem pair_ones (S : Six x p) {h k : V} (P : Pair x p h k) (h1 : near x p h ≠ ∅) (k1 : near x p k ≠ ∅) :
    ∃ u v, near x p h = {u} ∧ near x p k = {v} ∧ M x p u = 1 ∧ M x p v = 1 := by
  obtain ⟨hh, hk, o⟩ := P
  have hm := mate_of_orth S hh hk o
  have n : mate x p h ≠ h := by rw [hm]; exact (orth_ne S.ks.isRays o).symm
  have e := S.two hh n (M x p) fun u hu => anc_act S hu
  have le := S.around_le hh
  rw [hm, near_sum, near_sum] at e
  have c1 := near_card_le (x := x) (p := p) h
  have c2 := near_card_le (x := x) (p := p) k
  have p1 := card_pos.2 (nonempty_iff_ne_empty.2 h1)
  have p2 := card_pos.2 (nonempty_iff_ne_empty.2 k1)
  obtain ⟨u, eu⟩ := card_eq_one.1 (by omega : (near x p h).card = 1)
  obtain ⟨v, ev⟩ := card_eq_one.1 (by omega : (near x p k).card = 1)
  rw [eu, card_singleton, sum_singleton] at c1
  rw [ev, card_singleton, sum_singleton] at c2
  rw [eu, ev, sum_singleton, sum_singleton] at e
  exact ⟨u, v, eu, ev, by omega, by omega⟩

theorem Pair.symm {h k : V} (P : Pair x p h k) : Pair x p k h := ⟨P.2.1, P.1, osymm P.2.2⟩

/-- **The table of §1.** -/
theorem table (S : Six x p) (hc : OneCut.RayCritical x) (h15 : (allBases x).card = 15) (h30 : Fintype.card V ≤ 30)
    (X : Axes p a b) (h4 : 4 ≤ (lone x p a b).card) : Table x p ∧ (lone x p a b).card ≤ 6 := by
  have hx := S.ks.isRays
  let f : V → ℕ := fun h => ∑ u with Orth x h u, gg x p a b u
  have f2 : ∀ h ∈ hors x p, f h ≤ 2 := fun h hh => got_le S X (mem_hors.1 hh)
  have led : 2 * Fintype.card V + ∑ h ∈ hors x p, f h = _ := ledger_eq S hc a b
  have c6 := S.card_sds
  have slack : ∑ h ∈ hors x p, (2 - f h) + ∑ h ∈ hors x p, f h = 2 * (hors x p).card := by
    rw [← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun h hh => by have := f2 h hh; omega
  have bud : ∑ h ∈ hors x p, (2 - f h) + 2 * (extras x p).card + (lone x p a b).card + 54 = 2 * Fintype.card V := by omega
  have f0 : ∀ h, near x p h = ∅ → f h = 0 := fun h e => by simp only [f]; rw [near_gg, e, sum_empty]
  refine ⟨?_, by omega⟩
  have mem : ∀ {h : V} {A : Finset V} {u : V}, near x p h = insert u A → u ∈ near x p h := fun e => e ▸ mem_insert_self _ _
  have mem1 : ∀ {h : V} {u : V}, near x p h = {u} → u ∈ near x p h := fun e => e ▸ mem_singleton_self _
  by_cases he : extras x p = ∅
  · have ne : ∀ h, ∀ u ∈ near x p h, u ∉ extras x p := fun h u _ => by rw [he]; exact notMem_empty _
    have nor : ∀ h, Horizontal x p h → (∀ k, Pair x p h k → near x p h ≠ ∅ ∧ near x p k ≠ ∅) → Normal x p h := by
      intro h hh hn
      by_cases c : ∃ k, Horizontal x p k ∧ Orth x h k
      · obtain ⟨k, hk, o⟩ := c
        have P : Pair x p h k := ⟨hh, hk, o⟩
        obtain ⟨u, v, eu, ev, m, m'⟩ := pair_ones S P (hn k P).1 (hn k P).2
        exact Or.inr ⟨k, P, u, v, eu, ev, ⟨m, ne h u (mem1 eu)⟩, m', ne k v (mem1 ev)⟩
      · have hl := mem_lonely.2 ⟨hh, c⟩
        exact Or.inl ⟨hl, lonely_normal S hc hl (ne h)⟩
    by_cases c : ∃ h k, Pair x p h k ∧ near x p k = ∅
    · obtain ⟨h, k, P, ek⟩ := c
      have hk := mem_hors.2 P.2.1
      have hh := mem_hors.2 P.1
      have nhk := orth_ne hx P.2.2
      have big : ∀ k', k' ≠ k → Horizontal x p k' → near x p k' ≠ ∅ := by
        intro k' n hk' e
        have h1 : ∑ z ∈ ({k, k'} : Finset V), (2 - f z) ≤ ∑ h ∈ hors x p, (2 - f h) :=
          sum_le_sum_of_subset fun z hz => by
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl; exacts [hk, mem_hors.2 hk']
        rw [sum_pair n.symm, f0 k ek, f0 k' e] at h1
        omega
      have h1 : 2 - f k ≤ ∑ h ∈ hors x p, (2 - f h) := single_le_sum (f := fun h => 2 - f h) (fun _ _ => Nat.zero_le _) hk
      rw [f0 k ek] at h1
      refine ⟨{h, k}, fun h' hh' nX => nor h' hh' fun k' P' => ?_, Or.inr ⟨by omega, Or.inr ⟨h, k, P, rfl, ?_⟩⟩⟩
      · simp only [mem_insert, mem_singleton, not_or] at nX
        refine ⟨big h' nX.2 hh', big k' ?_ P'.2.1⟩
        rintro rfl
        exact nX.1 (mate_unique hx S.pole P'.2.1 hh' P.1 (osymm P'.2.2) (osymm P.2.2))
      · rcases near_shape S P.1 with e | ⟨u, e⟩ | ⟨u, v, n, e, m, m'⟩
        · exact absurd e (big h nhk P.1)
        · have h3 := S.le_two u
          have h4 := one_le_near (mem1 e)
          rcases (by omega : M x p u = 1 ∨ M x p u = 2) with m | m
          · exact Or.inl ⟨u, e, ek, m, ne h u (mem1 e)⟩
          · exact Or.inr (Or.inl ⟨u, e, ek, m, ne h u (mem1 e)⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨u, v, n, e, ek, ⟨m, ne h u (mem e)⟩, m',
            ne h v (e ▸ mem_insert_of_mem (mem_singleton_self v))⟩))
    · push Not at c
      exact ⟨∅, fun h hh _ => nor h hh fun k P => ⟨(c k h P.symm).ne_empty, (c h k P).ne_empty⟩, Or.inl rfl⟩
  · have e1 : 1 ≤ (extras x p).card := card_pos.2 (nonempty_iff_ne_empty.2 he)
    obtain ⟨u, hu⟩ := card_eq_one.1 (by omega : (extras x p).card = 1)
    have s0 : ∑ h ∈ hors x p, (2 - f h) = 0 := by omega
    have full : ∀ h, Horizontal x p h → near x p h ≠ ∅ := fun h hh e => by
      have := (sum_eq_zero_iff.1 s0) h (mem_hors.2 hh)
      rw [f0 h e] at this; omega
    have ux : u ∈ extras x p := hu ▸ mem_singleton_self u
    obtain ⟨-, ua, h, hh, o, -⟩ := mem_filter.1 ux
    have uh : u ∈ near x p h := mem_near.2 ⟨ua, o⟩
    have other : ∀ h', Horizontal x p h' → h' ≠ h → ∀ v ∈ near x p h', v ∉ extras x p := by
      intro h' hh' n v hv hvx
      rw [hu, mem_singleton] at hvx; subst hvx
      exact n (foot_unique hx S.pole (anc_act S ua) hh' hh (mem_near.1 hv).2 o)
    have single : ∀ v, v ≠ u → v ∉ extras x p := fun v n hv => n (by rw [hu, mem_singleton] at hv; exact hv)
    have nor : ∀ h', Horizontal x p h' → h' ≠ h → (∀ k, Pair x p h' k → k ≠ h) → Normal x p h' := by
      intro h' hh' n hn
      by_cases c : ∃ k, Horizontal x p k ∧ Orth x h' k
      · obtain ⟨k, hk, o⟩ := c
        have P : Pair x p h' k := ⟨hh', hk, o⟩
        obtain ⟨u, v, eu, ev, m, m'⟩ := pair_ones S P (full h' hh') (full k hk)
        exact Or.inr ⟨k, P, u, v, eu, ev, ⟨m, other h' hh' n u (mem1 eu)⟩, m', other k hk (hn k P) v (mem1 ev)⟩
      · have hl := mem_lonely.2 ⟨hh', c⟩
        exact Or.inl ⟨hl, lonely_normal S hc hl (other h' hh' n)⟩
    by_cases c : ∃ k, Horizontal x p k ∧ Orth x h k
    · obtain ⟨k, hk, o'⟩ := c
      have P : Pair x p h k := ⟨hh, hk, o'⟩
      refine ⟨{h, k}, fun h' hh' nX => ?_, Or.inr ⟨by omega, Or.inr ⟨h, k, P, rfl, ?_⟩⟩⟩
      · simp only [mem_insert, mem_singleton, not_or] at nX
        refine nor h' hh' nX.1 fun k' P' e => nX.2 ?_
        subst e
        exact mate_unique hx S.pole hh hh' hk (osymm P'.2.2) o'
      · obtain ⟨u', v, eu, ev, m, m'⟩ := pair_ones S P (full h hh) (full k hk)
        have : u = u' := by rw [eu, mem_singleton] at uh; exact uh
        subst this
        exact Or.inr (Or.inr (Or.inr ⟨u, v, eu, ev, ⟨m, ux⟩, m', other k hk (orth_ne hx o').symm v (mem1 ev)⟩))
    · refine ⟨{h}, fun h' hh' nX => ?_, Or.inr ⟨by omega, Or.inl ⟨h, mem_lonely.2 ⟨hh, c⟩, rfl, ?_⟩⟩⟩
      · rw [mem_singleton] at nX
        exact nor h' hh' nX fun k' P' e => c ⟨h', hh', by rw [← e]; exact osymm P'.2.2⟩
      · rcases near_shape S hh with e | ⟨u', e⟩ | ⟨u', v, n, e, m, m'⟩
        · exact absurd e (full h hh)
        · have : u = u' := by rw [e, mem_singleton] at uh; exact uh
          subst this
          have h3 := S.le_two u
          have h4 := one_le_near uh
          rcases (by omega : M x p u = 1 ∨ M x p u = 2) with m | m
          · exact Or.inl ⟨u, e, m, ux⟩
          · exact Or.inr (Or.inl ⟨u, e, m, ux⟩)
        · rw [e, mem_insert, mem_singleton] at uh
          rcases uh with rfl | rfl
          · exact Or.inr (Or.inr ⟨u, v, n, e, ⟨m, ux⟩, m', single v n.symm⟩)
          · exact Or.inr (Or.inr ⟨u, u', n.symm, by rw [e, pair_comm], ⟨m', ux⟩, m, single u' n⟩)

/-- Each label of a group of type P has an anchor in an adjacent pair: at most six such labels. -/
theorem labels_P (S : Six x p) (X : Axes p a b) :
    (univ.filter fun h => ∃ k, Pair x p h k ∧ TypeP x p h k).card ≤ (lone x p a b).card := by
  have hx := S.ks.isRays
  have ex : ∀ h ∈ univ.filter fun h => ∃ k, Pair x p h k ∧ TypeP x p h k, ∃ u ∈ lone x p a b, u ∈ near x p h := by
    intro h hh
    obtain ⟨-, k, P, u, v, eu, ev, ⟨m, -⟩, m', -⟩ := mem_filter.1 hh
    have uh : u ∈ near x p h := eu ▸ mem_singleton_self u
    have vk : v ∈ near x p k := ev ▸ mem_singleton_self v
    refine ⟨u, mem_filter.2 ⟨mem_univ _, m, ?_⟩, uh⟩
    rintro ⟨w, n, g, mw, qw⟩
    have wa : Anchor x p w := by change M x p w ≠ 0; omega
    have ua := anc_act S (mem_near.1 uh).1
    have wv : w = v := by
      obtain ⟨-, -, rfl | ⟨h1, h2, mm, o1, o2⟩⟩ := g
      · exact absurd rfl n
      obtain rfl := foot_unique hx S.pole ua P.1 mm.1 (mem_near.1 uh).2 o1
      rcases mm.2.2 with rfl | o3
      · have : w ∈ near x p h := mem_near.2 ⟨wa, o2⟩
        rw [eu, mem_singleton] at this; exact absurd this n
      · obtain rfl := mate_unique hx S.pole P.1 P.2.1 mm.2.1 P.2.2 o3
        have : w ∈ near x p k := mem_near.2 ⟨wa, o2⟩
        rw [ev, mem_singleton] at this; exact this
    subst wv
    have q1 := (geo_right hx S.pole X P.1 (Or.inr ua) (mem_near.1 uh).2).1
    have q2 := (geo_right hx S.pole X P.2.1 (Or.inr (anc_act S wa)) (mem_near.1 vk).2).1
    have q3 := (geo_right hx S.pole X P.1 (Or.inl P.2.1) P.2.2).1
    revert q1 q2 q3 qw
    generalize quadrant p a b (x u) = z1
    generalize quadrant p a b (x w) = z2
    generalize quadrant p a b (x h) = z3
    generalize quadrant p a b (x k) = z4
    revert z1 z2 z3 z4; decide
  choose! τ t1 t2 using ex
  refine card_le_card_of_injOn τ t1 fun h hh k hk e => ?_
  obtain ⟨-, _, P, -⟩ := mem_filter.1 hh
  obtain ⟨-, _, P', -⟩ := mem_filter.1 hk
  have u1 := mem_near.1 (t2 h hh)
  have u2 := mem_near.1 (t2 k hk)
  rw [← e] at u2
  exact foot_unique hx S.pole (anc_act S u1.1) P.1 P'.1 u1.2 u2.2

/-- `N = 18 + h + (18 - p) - u`. -/
theorem count (S : Six x p) (hc : OneCut.RayCritical x) (h15 : (allBases x).card = 15) :
    Fintype.card V + (univ.filter fun u => Anchor x p u ∧ ∃ t ∈ allBases x, u ∈ t ∧ ∃ h ∈ t, Horizontal x p h).card +
      (doubles x p).card = 36 + (univ.filter fun h => Horizontal x p h).card := by
  have e1 : (univ.filter fun u => Anchor x p u ∧ ∃ t ∈ allBases x, u ∈ t ∧ ∃ h ∈ t, Horizontal x p h) = ancs x p ∩ opts x p := by
    ext u; simp only [mem_filter, mem_univ, true_and, mem_inter, ancs, opts, sds]
    constructor
    · rintro ⟨h, t, ht, ut, hh⟩; exact ⟨h, anc_act S h, t, ⟨ht, hh⟩, ut⟩
    · rintro ⟨h, -, t, ⟨ht, hh⟩, ut⟩; exact ⟨h, t, ht, ut, hh⟩
  have e2 : (ancs x p).card + (doubles x p).card = 18 := by
    rw [← S.total, ancs, doubles, card_filter, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    have h := S.le_two u
    rcases (by omega : M x p u = 0 ∨ M x p u = 1 ∨ M x p u = 2) with m | m | m
    · have h1 : ¬Anchor x p u := fun h => h m
      have h2 : ¬mult x (allBases x) p u = 2 := fun h => by have h : M x p u = 2 := h; omega
      rw [ite_eq_right h1, ite_eq_right h2, m]
    · have h1 : Anchor x p u := by change M x p u ≠ 0; omega
      have h2 : ¬mult x (allBases x) p u = 2 := fun h => by have h : M x p u = 2 := h; omega
      rw [ite_eq_left h1, ite_eq_right h2, m]
    · have h1 : Anchor x p u := by change M x p u ≠ 0; omega
      have h2 : mult x (allBases x) p u = 2 := m
      rw [ite_eq_left h1, ite_eq_left h2, m]
  have e3 : (ancs x p \ opts x p).card + (ancs x p ∩ opts x p).card = (ancs x p).card := card_sdiff_add_card_inter _ _
  have e4 := rays_eq S hc
  have e5 := S.card_sds
  rw [e1]
  change _ = 36 + (hors x p).card
  omega

/-! ### Section 2 -/

theorem not_hor {t : Finset V} (ht : t ∈ untouched x (allBases x) p) {h : V} (h1 : h ∈ t) : ¬Horizontal x p h :=
  (mem_untouched.1 ht).2 h h1

theorem apart_one (S : Six x p) {h u v : V} (hh : Horizontal x p h) (hu : u ∈ near x p h) (hv : v ∈ near x p h) (n : u ≠ v)
    {A B : Finset V} (hA : A ∈ untouched x (allBases x) p) (hB : B ∈ untouched x (allBases x) p) (uA : u ∈ A) (vB : v ∈ B) :
    A ≠ B ∧ Disjoint A B := by
  have hx := S.ks.isRays
  have bA := bas x A (mem_untouched.1 hA).1
  have bB := bas x B (mem_untouched.1 hB).1
  have o := (mem_near.1 hu).2
  have o' := (mem_near.1 hv).2
  have no : ∀ {C}, C ∈ untouched x (allBases x) p → u ∈ C → v ∈ C → False := fun {C} hC a b =>
    not_hor hC (third_mem hx (bas x C (mem_untouched.1 hC).1) a b n o o') hh
  refine ⟨by rintro rfl; exact no hA uA vB, ?_⟩
  rw [disjoint_left]; intro w wA wB
  have n1 : w ≠ u := by rintro rfl; exact no hB wB vB
  have n2 : w ≠ v := by rintro rfl; exact no hA uA wA
  have := common_unique hx n (osymm o) (osymm o') (base_orth bA uA wA n1.symm) (base_orth bB vB wB n2.symm)
  rw [this] at hh; exact not_hor hA wA hh

theorem apart_two (S : Six x p) {s : Finset V} (hs : s ∈ allBases x) (hs' : s ∉ untouched x (allBases x) p) {u v : V} (us : u ∈ s) (vs : v ∈ s)
    (n : u ≠ v) {A B C : Finset V} (hA : A ∈ untouched x (allBases x) p) (hB : B ∈ untouched x (allBases x) p) (uA : u ∈ A) (vB : v ∈ B)
    (AB : A ≠ B) (hC : C ∈ untouched x (allBases x) p) (CA : C ≠ A) (CB : C ≠ B) : ¬(¬Disjoint C A ∧ ¬Disjoint C B) := by
  rintro ⟨d1, d2⟩
  rw [not_disjoint_iff] at d1 d2
  obtain ⟨c, cC, cA⟩ := d1
  obtain ⟨d, dC, dB⟩ := d2
  have hx := S.ks.isRays
  have bA := bas x A (mem_untouched.1 hA).1
  have bB := bas x B (mem_untouched.1 hB).1
  have bC := bas x C (mem_untouched.1 hC).1
  have uv := base_orth (bas x s hs) us vs n
  have three : ∀ {z}, z ∈ A → z ∈ B → z ∈ C → False := fun a b c => S.two_of hA hB hC a b c AB CA.symm CB.symm
  by_cases e1 : c = u
  · subst e1
    by_cases e2 : d = v
    · subst e2; exact hs' (base_ext hx (bas x s hs) bC n us vs cC dC ▸ hC)
    · have : c ∈ B := third_mem hx bB dB vB e2 (base_orth bC cC dC (by rintro rfl; exact three cA dB cC)) uv
      exact three cA this cC
  · by_cases e2 : d = v
    · subst e2
      have : d ∈ A := third_mem hx bA cA uA e1 (base_orth bC dC cC (by rintro rfl; exact three cA dB cC)) (osymm uv)
      exact three this dB dC
    · by_cases e3 : c = d
      · subst e3; exact three cA dB cC
      · have ud : u ≠ d := by rintro rfl; exact three uA dB dC
        have := common_unique hx ud (base_orth bA uA cA (Ne.symm e1)) (base_orth bC dC cC (Ne.symm e3)) uv (base_orth bB dB vB e2)
        subst this; exact three cA vB cC

theorem apart_three (S : Six x p) {h k u v : V} (P : Pair x p h k) (hu : u ∈ near x p h) (hv : v ∈ near x p k) {A : Finset V}
    (hA : A ∈ untouched x (allBases x) p) : ¬(u ∈ A ∧ v ∈ A) := by
  rintro ⟨uA, vA⟩
  have hx := S.ks.isRays
  have ua := anc_act S (mem_near.1 hu).1
  have := one_per_base hx (bas x) S.pole hA uA vA
    ⟨ua, anc_act S (mem_near.1 hv).1, Or.inr ⟨h, k, ⟨P.1, P.2.1, Or.inr P.2.2⟩, (mem_near.1 hu).2, (mem_near.1 hv).2⟩⟩
  subst this
  exact orth_ne hx P.2.2 (foot_unique hx S.pole ua P.1 P.2.1 (mem_near.1 hu).2 (mem_near.1 hv).2)

end ExternalFifteen
