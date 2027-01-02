import FourPathTypes.Three

/-! # Types `AB, BC, AC` and an untyped side; two untyped sides (math-model 107s, sections 4 and 2) -/

open OneFailure FieldRecovered
open scoped Classical

namespace MissingSignPaths

variable {V : Type} [Fintype V] {G : SimpleGraph V} {F : Fin 3 → V} {S : Set V} {a b : V → Fin 3 → ℝ}

section
variable (P : Pl G F S a b)
include P

omit [Fintype V] in
/-- At most one plane ray has contacts at given single paths of two types. -/
theorem Pl.common_normal {l m n : Fin 3} (lm : l ≠ m) (ln : l ≠ n) (mn : m ≠ n) {v v' : V} {u u' w w' : Ints a} (ax : ∀ j, v ≠ F j) (ax' : ∀ j, v' ≠ F j) (v0 : a v l = 0) (v0' : a v' l = 0)
    (tu : Ty a b m u.1) (tw : Ty a b n w.1) (ru : (H G S a).Reachable u u') (rw' : (H G S a).Reachable w w') (hu : G.Adj v u.1) (hw : G.Adj v w.1) (hu' : G.Adj v' u'.1) (hw' : G.Adj v' w'.1) : v = v' := by
  have e := P.recip ln lm mn.symm ax v0 u.2 w.2 hu hw; have e' := P.recip ln lm mn.symm ax' v0' u'.2 w'.2 hu' hw'
  by_cases le : |ra a m n u.1 * ra a m n u'.1| ≤ 1
  · exact P.normal_eq ln lm mn.symm ax ax' v0 v0' u.2 u'.2 hu hu' (P.slot_eq ln.symm mn.symm lm ru tu le)
  · push Not at le
    have pr : |ra a m n u.1 * ra a m n u'.1| * |ra a n m w.1 * ra a n m w'.1| = 1 := by
      rw [← abs_mul, show ra a m n u.1 * ra a m n u'.1 * (ra a n m w.1 * ra a n m w'.1) = (ra a m n u.1 * ra a n m w.1) * (ra a m n u'.1 * ra a n m w'.1) by ring, e, e']; norm_num
    have le' : |ra a n m w.1 * ra a n m w'.1| ≤ 1 := by by_contra q; push Not at q; nlinarith
    exact P.normal_eq lm ln mn ax ax' v0 v0' w.2 w'.2 hw hw' (P.slot_eq lm.symm mn ln rw' tw le')

/-- **Section 4**: one path of each type and one untyped side are impossible. -/
theorem Pl.no_111 (D : Deg G) {m : Fin 3} {s0 : V} {y0 z0 : Ints a} (uy : Un a b y0.1) (hs0 : s0 ∈ S) (s00 : a s0 m = 0) (hb0 : Base G s0 y0.1 z0.1)
    (typed : ∀ y : Ints a, (y = y0 ∨ y = z0) ∨ ∃ t, Ty a b t y.1) (uni : ∀ t (y z : Ints a), Ty a b t y.1 → Ty a b t z.1 → (H G S a).Reachable y z) (rep : ∀ t, ∃ y : Ints a, Ty a b t y.1) : False := by
  have L0 : Lab G S a m y0.1 z0.1 := ⟨s0, hs0, s00, hb0⟩
  have uz := P.un_other uy L0
  have hb0' : Base G s0 z0.1 y0.1 := ⟨hb0.2.1, hb0.1, hb0.2.2.symm⟩
  have ax0 : ∀ j, s0 ≠ F j := fun j => (P.T.out hs0 j).symm
  have leaf : ∀ {e : Ints a}, (e = y0 ∨ e = z0) → Un a b e.1 ∧ (∀ {v i}, (∀ j, v ≠ F j) → a v i = 0 → G.Adj v e.1 → v = s0) ∧ ∀ {w : Ints a} {t}, Ty a b t w.1 → G.Adj e.1 w.1 → t = m := fun {e} he => by
    rcases he with rfl | rfl
    · exact ⟨uy, fun bx v0 h => P.un_blocker uy hs0 s00 hb0 bx v0 h, fun {w t} ht h => P.un_typed uy L0 w.2 ht h⟩
    · exact ⟨uz, fun bx v0 h => P.un_blocker uz hs0 s00 hb0' bx v0 h, fun {w t} ht h => P.un_typed uz L0.symm w.2 ht h⟩
  have blk : ∀ {i s z}, Old G F S a i s z → (∃ (u : Ints a) (t : Fin 3), Ty a b t u.1 ∧ t ≠ i ∧ G.Adj s u.1) ∨ (s = s0 ∧ i = m) := fun {i s z} h => by
    rcases P.old_choice D h with h' | ⟨u, w, uu, hb⟩
    · exact Or.inl h'
    · have hu : u = y0 ∨ u = z0 := (typed u).resolve_right fun ⟨t, h⟩ => uu t h
      have e := (P.un_unique uy hs0 s00 hb0 hu h.1 h.2.2.1 hb).1
      refine Or.inr ⟨e, ?_⟩
      by_contra n
      exact P.side ax0 n (e ▸ h.2.2.1) s00
  have third : ∀ i c t t' : Fin 3, i ≠ c → t ≠ i → t' ≠ i → t ≠ c → t' ≠ c → t = t' := by decide
  -- old pairs with two typed contacts
  have oldc : ∀ (c : Fin 3) {i s z}, Old G F S a i s z → i ≠ c → (∃ (u : Ints a) (t : Fin 3), Ty a b t u.1 ∧ t ≠ i ∧ G.Adj s u.1) → (∃ u : Ints a, Ty a b c u.1 ∧ G.Adj s u.1) ∨ ∃ u : Ints a, Ty a b c u.1 ∧ G.Adj z u.1 := fun c {i s z} h ic ⟨u, t, tu, ti, hu⟩ => by
    obtain ⟨w, t', tw, ti', hw⟩ := P.old_mate D h
    by_cases e : t = c
    · exact Or.inl ⟨u, e ▸ tu, hu⟩
    by_cases e' : t' = c
    · exact Or.inr ⟨w, e' ▸ tw, hw⟩
    obtain rfl := third i c t t' ic ti ti' e e'
    obtain ⟨ax, ax', sz⟩ := Old.ax P h
    exact (P.touch_once ax ax' h.2.2.1 h.2.2.2.1 sz (uni _ _ _ tu tw) tu hu hw).elim
  by_cases no : ∀ n, n ≠ m → ¬Arrow G F S a b m n
  · -- all plane rays at the type `m`
    let N : V → Prop := fun v => (∀ j, v ≠ F j) ∧ (∃ i, a v i = 0) ∧ ∃ u : Ints a, Ty a b m u.1 ∧ G.Adj v u.1
    have im : ∀ {v i}, N v → a v i = 0 → i ≠ m := fun {v i} ⟨ax, _, u, tu, hu⟩ v0 => (P.contact_ty ax v0 u.2 tu hu).symm
    have arms : ∀ n, n ≠ m → ∃ T : Ints a → Prop, Good G S a b N T n := fun n nm => by
      obtain ⟨l, ml, nl⟩ := third3 m n nm.symm
      obtain ⟨y0, t0⟩ := rep n
      have pl : ∀ v (w : Ints a), N v → Ty a b n w.1 → G.Adj v w.1 → a v l = 0 := fun v w hv t h => by
        obtain ⟨ax, ⟨i, v0⟩, u, tu, hu⟩ := hv
        have h1 := P.contact_ty ax v0 w.2 t h; have h2 := P.contact_ty ax v0 u.2 tu hu
        have : ∀ m n l i : Fin 3, n ≠ m → m ≠ l → n ≠ l → n ≠ i → m ≠ i → i = l := by decide
        exact this m n l i nm ml nl h1 h2 ▸ v0
      obtain ⟨T, h1, h2, h3, h4⟩ := P.arm (l := l) t0 (fun v => N v ∧ a v l = 0) (fun v h => ⟨h.1.1, h.2⟩) (fun v v' w w' hv hv' r r' h h' => by
          obtain ⟨⟨ax, -, u, tu, hu⟩, v0⟩ := hv; obtain ⟨⟨ax', -, u', tu', hu'⟩, v0'⟩ := hv'
          exact P.common_normal ml.symm nl.symm nm.symm ax ax' v0 v0' tu (P.reach_ty r t0) (uni m _ _ tu tu') (r.symm.trans r') hu h hu' h')
        fun v w w' hv r r' h h' => by
          by_contra q
          exact no n nm ⟨l, v, ml.symm, nl.symm, hv.1.1, hv.2, hv.1.2.2, w, w', P.reach_ty r t0, P.reach_ty r' t0, h, h', q⟩
      refine ⟨T, fun w h => P.reach_ty (h1 w h) t0, h2, fun v w hv hw k => h3 v w ⟨hv, pl v w hv (P.reach_ty (h1 w hw) t0) k⟩ hw k, fun i s w w' t hs s0 hb => ?_⟩
      exact (h4 i s w w' (uni n _ _ t0 t) hs s0 hb).imp_left And.left
    choose T hT using arms
    refine P.assemble m N (fun y => (∃ n, ∃ nm : n ≠ m, T n nm y) ∨ y = y0) (fun v hv => ?_) (fun v w i hv hw v0 w0 h => ?_) (fun v y hv hy h => ?_) (fun y w hy hw h => ?_) (fun i s z h ik => ?_) fun i s y w hs si hb => ?_
    · obtain ⟨i, v0⟩ := hv.2.1; exact ⟨hv.1, i, im hv v0, v0⟩
    · obtain ⟨ax, -, u, tu, hu⟩ := hv; obtain ⟨ax', -, u', tu', hu'⟩ := hw
      exact P.touch_once ax ax' v0 w0 h (uni m _ _ tu tu') tu hu hu'
    · rcases hy with ⟨n, nm, hy⟩ | rfl
      · exact (hT n nm).nt v y hv hy h
      · obtain ⟨i, v0⟩ := hv.2.1
        have := (leaf (Or.inl rfl)).2.1 hv.1 v0 h
        subst this; exact im hv s00 rfl
    · rcases hy with ⟨n, nm, hy⟩ | rfl <;> rcases hw with ⟨n', nm', hw⟩ | rfl
      · by_cases e : n = n'
        · subst e; exact (hT n nm).ind y w hy hw h
        · exact P.no_mixed y.2 w.2 ((hT n nm).ty y hy) ((hT n' nm').ty w hw) e h
      · exact nm ((leaf (Or.inl rfl)).2.2 ((hT n nm).ty y hy) h.symm)
      · exact nm' ((leaf (Or.inl rfl)).2.2 ((hT n' nm').ty w hw) h)
      · exact h.ne rfl
    · obtain ⟨ax, ax', sz⟩ := Old.ax P h
      have := oldc m h ik ((blk h).resolve_right fun e => ik e.2)
      exact this.imp (fun h' => ⟨ax, ⟨i, h.2.2.1⟩, h'⟩) fun h' => ⟨ax', ⟨i, h.2.2.2.1⟩, h'⟩
    · rcases typed y with hy | ⟨t, ht⟩
      · rcases (P.un_unique uy hs0 s00 hb0 hy hs si hb).2 with ⟨rfl, -⟩ | ⟨-, rfl⟩
        exacts [Or.inr (Or.inl (Or.inr rfl)), Or.inr (Or.inr (Or.inr rfl))]
      · by_cases e : t = m
        · subst e; exact Or.inl ⟨fun j => (P.T.out hs j).symm, ⟨i, si⟩, y, ht, hb.1⟩
        · rcases (hT t e).side i s y w ht hs si hb with h | h | h
          exacts [Or.inl h, Or.inr (Or.inl (Or.inl ⟨t, e, h⟩)), Or.inr (Or.inr (Or.inl ⟨t, e, h⟩))]
  · -- an arrow from `m` to `k`
    push Not at no
    obtain ⟨k, km, l, v0, lm, lk, vx, v00, ⟨q, tq, hq⟩, w1, w2, tw1, tw2, hw1, hw2, rp⟩ := no
    have mk := km.symm
    have big := fun (u : Ints a) (tu : Ty a b k u.1) => P.rep lm lk mk vx v00 tw1 (uni k _ _ tw1 tw2) hw1 hw2 rp (uni k w1 u tw1 tu)
    have small : |ra a m k q.1| ≤ 1 := by
      have e := P.recip lm lk mk vx v00 w1.2 q.2 hw1 hq
      have g : 1 < |ra a k m w1.1| := by
        by_contra c; push Not at c
        exact rp (P.single lm lk mk vx v00 tw1 hw1 c (uni k _ _ tw1 tw2) hw2)
      have f : |ra a k m w1.1| * |ra a m k q.1| = 1 := by rw [← abs_mul, e, abs_one]
      by_contra c; push Not at c; nlinarith
    let N : V → Prop := fun v => (∀ j, v ≠ F j) ∧ (∃ i, a v i = 0) ∧ ∃ u : Ints a, Ty a b k u.1 ∧ G.Adj v u.1
    have ik' : ∀ {v i}, N v → a v i = 0 → i ≠ k := fun {v i} ⟨ax, _, u, tu, hu⟩ v0 => (P.contact_ty ax v0 u.2 tu hu).symm
    have N0 : N v0 := ⟨vx, ⟨l, v00⟩, w1, tw1, hw1⟩
    let B1 : Prop := ∃ z, Old G F S a m s0 z ∧ ¬N s0 ∧ ¬N z
    let B2 : Prop := ∃ t u : Ints a, Out G S a q l t ∧ Out G S a q l u ∧ G.Adj y0.1 t.1 ∧ G.Adj z0.1 u.1
    let M : V → Prop := fun v => N v ∨ (v = s0 ∧ (B1 ∨ B2))
    have b2 : B2 → a s0 l ^ 2 < a s0 k ^ 2 := fun ⟨t, u, ht, hu, yt, zu⟩ => P.leaves_small lk lm km hs0 s00 hb0 tq small ht hu yt zu
    have sl := P.side ax0 lm.symm s00; have sk := P.side ax0 km.symm s00
    have sk2 := sq_pos_of_ne_zero sk
    have b1 : B1 → ∀ w : Ints a, ¬(Ty a b l w.1 ∧ G.Adj s0 w.1) := fun ⟨z, h, h1, h2⟩ w ⟨tw, hw⟩ => by
      obtain ⟨-, ax', sz⟩ := Old.ax P h
      rcases oldc k h mk ⟨w, l, tw, lm, hw⟩ with h' | h'
      · exact h1 ⟨ax0, ⟨m, s00⟩, h'⟩
      · exact h2 ⟨ax', ⟨m, h.2.2.2.1⟩, h'⟩
    have bz : ∀ {z}, Old G F S a m s0 z → ¬N s0 → ¬N z → B1 := fun h h1 h2 => ⟨_, h, h1, h2⟩
    have mplane : ∀ {v i}, M v → a v i = 0 → (∀ j, v ≠ F j) ∧ i ≠ k := fun {v i} hv v0 => by
      rcases hv with hv | ⟨rfl, -⟩
      · exact ⟨hv.1, ik' hv v0⟩
      · refine ⟨ax0, fun e => ?_⟩; subst e; exact sk v0
    -- contacts in the plane `m` with the type `l`
    have le : ∀ v (w : Ints a), M v → a v m = 0 → Ty a b l w.1 → G.Adj v w.1 → |ra a l k w.1| ≤ 1 := fun v w hv v0 tw hw => by
      rcases hv with ⟨ax, -, u, tu, hu⟩ | ⟨rfl, hB⟩
      · have e := P.recip lm.symm mk lk ax v0 u.2 w.2 hu hw
        have g := big u tu
        have f : |ra a k l u.1| * |ra a l k w.1| = 1 := by rw [← abs_mul, e, abs_one]
        by_contra c; push Not at c; nlinarith
      · rcases hB with hB | hB
        · exact absurd ⟨tw, hw⟩ (b1 hB w)
        · have e := P.contact mk lm.symm lk.symm ax0 s00 w.2 hw
          have e2 : ra a l k w.1 * a v k = -a v l := by
            have : ra a l k w.1 * (a v k / a v l) * a v l = -1 * a v l := by rw [e]
            rw [mul_assoc, div_mul_cancel₀ _ sl] at this; linarith
          have e3 : ra a l k w.1 ^ 2 * a v k ^ 2 = a v l ^ 2 := by rw [← mul_pow, e2, neg_sq]
          have := b2 hB
          rw [← sq_le_one_iff_abs_le_one]
          by_contra c; push Not at c; nlinarith
    obtain ⟨w0, tw0⟩ := rep l
    obtain ⟨T, h1, h2, h3, h4⟩ := P.arm (l := m) tw0 (fun v => M v ∧ a v m = 0) (fun v h => ⟨(mplane h.1 h.2).1, h.2⟩)
      (fun v v' w w' hv hv' r r' h h' => by
        have g := le v w hv.1 hv.2 (P.reach_ty r tw0) h; have g' := le v' w' hv'.1 hv'.2 (P.reach_ty r' tw0) h'
        exact P.normal_eq mk lm.symm lk.symm (mplane hv.1 hv.2).1 (mplane hv'.1 hv'.2).1 hv.2 hv'.2 w.2 w'.2 h h'
          (P.slot_eq km lk.symm lm.symm (r.symm.trans r') (P.reach_ty r tw0) (by rw [abs_mul]; exact mul_le_one₀ g (abs_nonneg _) g')))
      fun v w w' hv r r' h h' => P.single mk lm.symm lk.symm (mplane hv.1 hv.2).1 hv.2 (P.reach_ty r tw0) h (le v w hv.1 hv.2 (P.reach_ty r tw0) h) (r.symm.trans r') h'
    have tT := fun w hw => P.reach_ty (h1 w hw) tw0
    have tO : ∀ w, Out G S a q l w → Ty a b m w.1 := fun w hw => P.reach_ty hw.reach tq
    obtain ⟨e, he, fr⟩ : ∃ e : Ints a, (e = y0 ∨ e = z0) ∧ (M s0 ∨ ∀ t : Ints a, Out G S a q l t → ¬G.Adj e.1 t.1) := by
      by_cases hB : B2
      · exact ⟨y0, Or.inl rfl, Or.inl (Or.inr ⟨rfl, Or.inr hB⟩)⟩
      · by_contra no
        push Not at no
        obtain ⟨-, t, ht, yt⟩ := no y0 (Or.inl rfl); obtain ⟨-, u, hu, zu⟩ := no z0 (Or.inr rfl)
        exact hB ⟨t, u, ht, hu, yt, zu⟩
    have planes : ∀ {i}, i ≠ k → i = l ∨ i = m := fun {i} h => by rcases all3 lk lm km i with rfl | rfl | rfl; exacts [Or.inl rfl, absurd rfl h, Or.inr rfl]
    have Ns0 : ∀ v, N v → (B1 ∨ B2) → ¬G.Adj v s0 := fun v hv hB h => by
      obtain ⟨ax, ⟨i, v0⟩, u, tu, hu⟩ := hv
      rcases planes (ik' ⟨ax, ⟨i, v0⟩, u, tu, hu⟩ v0) with rfl | rfl
      · exact P.plane_diff ax ax0 v0 s00 lm h
      · rcases hB with ⟨z, hz, g1, g2⟩ | hB
        · obtain ⟨-, ax', sz⟩ := Old.ax P hz
          have := P.mate_unique ax0 s00 (ax i) (ax' i) v0 hz.2.2.2.1 h.symm sz
          exact g2 (this ▸ ⟨ax, ⟨i, v0⟩, u, tu, hu⟩)
        · have c1 := P.contact lm.symm mk lk ax v0 u.2 hu
          have c2 := P.plane_perp lm.symm mk lk ax ax0 v0 s00 h
          have c3 : ra a k l u.1 = a s0 l / a s0 k := by linear_combination ra a k l u.1 * c2 - (a s0 l / a s0 k) * c1
          have g := big u tu
          rw [c3, ← one_lt_sq_iff_one_lt_abs, div_pow, one_lt_div sk2] at g
          exact absurd g (not_lt.2 (b2 hB).le)
    refine P.assemble k M (fun y => Out G S a q l y ∨ T y ∨ (y = e ∧ ¬M s0)) (fun v hv => ?_) (fun v w i hv hw v0 w0 h => ?_) (fun v y hv hy h => ?_) (fun y w hy hw h => ?_) (fun i s z h ik => ?_) fun i s y w hs si hb => ?_
    · rcases hv with hv | ⟨rfl, hB⟩
      · obtain ⟨i, v0⟩ := hv.2.1; exact ⟨hv.1, i, ik' hv v0, v0⟩
      · exact ⟨ax0, m, mk, s00⟩
    · rcases hv with hv | ⟨rfl, hB⟩ <;> rcases hw with hw | ⟨rfl, hB'⟩
      · obtain ⟨ax, -, u, tu, hu⟩ := hv; obtain ⟨ax', -, u', tu', hu'⟩ := hw
        exact P.touch_once ax ax' v0 w0 h (uni k _ _ tu tu') tu hu hu'
      · exact Ns0 v hv hB' h
      · exact Ns0 w hw hB h.symm
      · exact h.ne rfl
    · have hv' := hv
      obtain ⟨ax, i, v0, ik⟩ : (∀ j, v ≠ F j) ∧ ∃ i, a v i = 0 ∧ i ≠ k := by
        rcases hv with hv | ⟨rfl, -⟩
        · obtain ⟨i, v0⟩ := hv.2.1; exact ⟨hv.1, i, v0, ik' hv v0⟩
        · exact ⟨ax0, m, s00, mk⟩
      rcases hy with hy | hy | ⟨rfl, hy⟩
      · have ni := P.contact_ty ax v0 y.2 (tO y hy) h
        obtain rfl := (planes ik).resolve_right (Ne.symm ni)
        rcases hv with ⟨-, -, u, tu, hu⟩ | ⟨rfl, -⟩
        · obtain rfl := P.common_normal lm lk mk vx ax v00 v0 tq tw1 hy.reach (uni k _ _ tw1 tu) hq hw1 h hu
          exact P.out_slot hy (P.single lk lm km vx v00 tq hq small hy.reach h)
        · exact sl v0
      · have ni := P.contact_ty ax v0 y.2 (tT y hy) h
        obtain rfl := (planes ik).resolve_left (Ne.symm ni)
        exact h3 v y ⟨hv', v0⟩ hy h
      · have := (leaf he).2.1 ax v0 h
        subst this; exact hy hv'
    · have le1 : ∀ y : Ints a, T y → ¬G.Adj e.1 y.1 := fun y hy h => lm ((leaf he).2.2 (tT y hy) h)
      rcases hy with hy | hy | ⟨rfl, hy⟩ <;> rcases hw with hw | hw | ⟨rfl, hw⟩
      · exact P.out_indep hy hw h
      · exact P.no_mixed y.2 w.2 (tO y hy) (tT w hw) lm.symm h
      · exact (fr.resolve_left hw) y hy h.symm
      · exact P.no_mixed y.2 w.2 (tT y hy) (tO w hw) lm h
      · exact h2 y w hy hw h
      · exact le1 y hy h.symm
      · exact (fr.resolve_left hy) w hw h
      · exact le1 w hw h
      · exact h.ne rfl
    · obtain ⟨ax, ax', sz⟩ := Old.ax P h
      have g : ((∃ u : Ints a, Ty a b k u.1 ∧ G.Adj s u.1) ∨ ∃ u : Ints a, Ty a b k u.1 ∧ G.Adj z u.1) → M s ∨ M z := fun h' =>
        h'.imp (fun h' => Or.inl ⟨ax, ⟨i, h.2.2.1⟩, h'⟩) fun h' => Or.inl ⟨ax', ⟨i, h.2.2.2.1⟩, h'⟩
      rcases blk h with h' | ⟨rfl, rfl⟩
      · exact g (oldc k h ik h')
      · by_cases c : N s ∨ N z
        · exact c.imp Or.inl Or.inl
        · rw [not_or] at c
          exact Or.inl (Or.inr ⟨rfl, Or.inl (bz h c.1 c.2)⟩)
    · rcases typed y with hy | ⟨t, ht⟩
      · obtain ⟨rfl, c⟩ := P.un_unique uy hs0 s00 hb0 hy hs si hb
        by_cases n : M s
        · exact Or.inl n
        · right
          rcases he with rfl | rfl <;> rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [Or.inl (Or.inr (Or.inr ⟨rfl, n⟩)), Or.inr (Or.inr (Or.inr ⟨rfl, n⟩)), Or.inr (Or.inr (Or.inr ⟨rfl, n⟩)), Or.inl (Or.inr (Or.inr ⟨rfl, n⟩))]
      · rcases all3 lk lm km t with rfl | rfl | rfl
        · rcases h4 i s y w (uni _ _ _ tw0 ht) hs si hb with h | h | h
          exacts [Or.inl h.1, Or.inr (Or.inl (Or.inr (Or.inl h))), Or.inr (Or.inr (Or.inr (Or.inl h)))]
        · exact Or.inl (Or.inl ⟨fun j => (P.T.out hs j).symm, ⟨i, si⟩, y, ht, hb.1⟩)
        · by_cases c : Lab G S a l y.1 w.1 ∧ (y = q ∨ w = q)
          · left
            obtain ⟨⟨s1, hs1, s1', hb1⟩, c⟩ := c
            obtain rfl : s = s1 := P.thin hb.2.2.ne hb.1.symm hb1.1.symm hb.2.1.symm hb1.2.1.symm
            have : G.Adj s q.1 := by rcases c with rfl | rfl; exacts [hb.1, hb.2.1]
            rw [P.blocker_eq vx hs1 v00 s1' q.2 hq this]; exact Or.inl N0
          · rcases P.out_cover (uni _ _ _ tq ht) (⟨i, s, hs, si, hb⟩ : (H G S a).Adj y w) c with g | g
            exacts [Or.inr (Or.inl (Or.inl g)), Or.inr (Or.inr (Or.inl g))]

/-- **Section 2**: two untyped sides are impossible if the other interiors are on at most one path of each of two types `l` and `m`. -/
theorem Pl.no_11 (D : Deg G) {l k m : Fin 3} (lk : l ≠ k) (lm : l ≠ m) (km : k ≠ m) {s : Fin 2 → V} {y z : Fin 2 → Ints a} {g : Fin 2 → Fin 3} (uy : ∀ i, Un a b (y i).1) (hs : ∀ i, s i ∈ S) (s0 : ∀ i, a (s i) (g i) = 0)
    (hb : ∀ i, Base G (s i) (y i).1 (z i).1) (apart : ∀ i j, i ≠ j → ∀ u v : Ints a, (u = y i ∨ u = z i) → (v = y j ∨ v = z j) → u ≠ v)
    (typed : ∀ w : Ints a, (∃ i, w = y i ∨ w = z i) ∨ Ty a b l w.1 ∨ Ty a b m w.1) (uni : ∀ t (y z : Ints a), Ty a b t y.1 → Ty a b t z.1 → (H G S a).Reachable y z) : False := by
  have L : ∀ i, Lab G S a (g i) (y i).1 (z i).1 := fun i => ⟨s i, hs i, s0 i, hb i⟩
  have hb' : ∀ i, Base G (s i) (z i).1 (y i).1 := fun i => ⟨(hb i).2.1, (hb i).1, (hb i).2.2.symm⟩
  have uz := fun i => P.un_other (uy i) (L i)
  have sx : ∀ i j, s i ≠ F j := fun i j => (P.T.out (hs i) j).symm
  have leaf : ∀ {i} {e : Ints a}, (e = y i ∨ e = z i) → Un a b e.1 ∧ G.Adj (s i) e.1 ∧ (∀ {v j}, (∀ j, v ≠ F j) → a v j = 0 → G.Adj v e.1 → v = s i) ∧ ∀ {w : Ints a} {t}, Ty a b t w.1 → G.Adj e.1 w.1 → t = g i := fun {i e} he => by
    rcases he with rfl | rfl
    · exact ⟨uy i, (hb i).1, fun bx v0 h => P.un_blocker (uy i) (hs i) (s0 i) (hb i) bx v0 h, fun {w t} ht h => P.un_typed (uy i) (L i) w.2 ht h⟩
    · exact ⟨uz i, (hb i).2.1, fun bx v0 h => P.un_blocker (uz i) (hs i) (s0 i) (hb' i) bx v0 h, fun {w t} ht h => P.un_typed (uz i) (L i).symm w.2 ht h⟩
  have cl : ∀ {u : Ints a} {t}, Ty a b t u.1 → t = l ∨ t = m := fun {u t} ht => by
    rcases typed u with ⟨i, h⟩ | h | h
    exacts [absurd ht ((leaf h).1 _), Or.inl (P.ty_unique ht h), Or.inr (P.ty_unique ht h)]
  have ns : ∀ i (w : Ints a), s i ≠ w.1 := fun i w e => w.2 (g i) (e ▸ s0 i)
  -- contacts between the sides
  have q1 : ∀ i j (e : Ints a), i ≠ j → ¬(G.Adj e.1 (y j).1 ∧ G.Adj e.1 (z j).1) := fun i j e _ ⟨h, h'⟩ => (hb j).2.2.ne (P.thin (ns j e).symm h h' (hb j).1 (hb j).2.1)
  have q2 : ∀ i j, i ≠ j → ∀ w w' : Ints a, (w = y j ∨ w = z j) → (w' = y j ∨ w' = z j) → G.Adj (y i).1 w.1 → G.Adj (z i).1 w'.1 → False := fun i j ij w w' hw hw' h h' => by
    by_cases e : w = w'
    · subst e
      exact ns i w (P.thin (hb i).2.2.ne (hb i).1.symm h (hb i).2.1.symm h')
    · have ww : G.Adj w'.1 w.1 := by
        rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl
        exacts [absurd rfl e, (hb j).2.2.symm, (hb j).2.2, absurd rfl e]
      have := P.thin (fun c => apart i j ij (y i) w' (Or.inl rfl) hw' (Subtype.ext c)) h (hb i).2.2 ww h'.symm
      exact apart i j ij (z i) w (Or.inr rfl) hw (Subtype.ext this.symm)
  have two : ∀ i j : Fin 2, i ≠ j → ∀ i', i' = i ∨ i' = j := by decide
  have gk : ∀ i, g i ≠ k := fun i e => by
    obtain ⟨j, ij⟩ : ∃ j : Fin 2, i ≠ j := ⟨i + 1, (by decide : ∀ i : Fin 2, i ≠ i + 1) i⟩
    have other : ∀ {e e' w : Ints a}, (e = y i ∨ e = z i) → (∀ u : Ints a, (u = y i ∨ u = z i) → u = e ∨ u = e') → G.Adj e.1 w.1 → w ≠ e' → w = y j ∨ w = z j := fun {e1 e' w} he h hw n => by
      rcases typed w with ⟨i', h'⟩ | h' | h'
      · rcases two i j ij i' with rfl | rfl
        · rcases h w h' with rfl | h2
          exacts [absurd rfl hw.ne, absurd h2 n]
        · exact h'
      · exact absurd (((leaf he).2.2.2 h' hw).trans e) lk
      · exact absurd (((leaf he).2.2.2 h' hw).trans e) km.symm
    obtain ⟨w, hw, n⟩ := P.un_has D (uy i) (L i)
    obtain ⟨w', hw', n'⟩ := P.un_has D (uz i) (L i).symm
    exact q2 i j ij w w' (other (Or.inl rfl) (fun u h => h) hw n) (other (Or.inr rfl) (fun u h => h.symm) hw' n') hw hw'
  have glm : ∀ i, g i = l ∨ g i = m := fun i => by rcases all3 lk lm km (g i) with h | h | h; exacts [Or.inl h, absurd h (gk i), Or.inr h]
  -- the leaves and the signs
  let free : Fin 2 → Ints a → Prop → Prop := fun i e σ => ∀ t : Ints a, Ty a b (g i) t.1 → (Sg a (g i) t.1 ↔ σ) → ¬G.Adj e.1 t.1
  have f1 : ∀ i σ, free i (y i) σ ∨ free i (z i) σ := fun i σ => by
    by_contra c
    rw [not_or] at c
    obtain ⟨c1, c2⟩ := c
    simp only [free] at c1 c2
    push Not at c1 c2
    obtain ⟨t, ht, st, yt⟩ := c1; obtain ⟨u, hu, su, zu⟩ := c2
    have := P.leaves_sign (hs i) (s0 i) (hb i) t.2 u.2 ht hu yt zu
    tauto
  have f2 : ∀ i e, (e = y i ∨ e = z i) → free i e True ∨ free i e False := fun i e he => by
    by_contra c
    rw [not_or] at c
    obtain ⟨c1, c2⟩ := c
    simp only [free] at c1 c2
    push Not at c1 c2
    obtain ⟨t, ht, st, yt⟩ := c1; obtain ⟨u, hu, su, zu⟩ := c2
    have := P.un_one (leaf he).1 ht hu yt zu
    rw [this] at st; tauto
  have f3 : ∀ i, (free i (y i) True ∧ free i (z i) False) ∨ (free i (y i) False ∧ free i (z i) True) := fun i => by
    have := f1 i True; have := f1 i False; have := f2 i (y i) (Or.inl rfl); have := f2 i (z i) (Or.inr rfl); tauto
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨σ, e, he, hf, ee⟩ : ∃ (σ : Fin 3 → Prop) (e : Fin 2 → Ints a), (∀ i, e i = y i ∨ e i = z i) ∧ (∀ i, free i (e i) (σ (g i))) ∧ ¬G.Adj (e 0).1 (e 1).1 := by
    have mk : ∀ (σ : Fin 3 → Prop) (e0 e1 : Ints a), (e0 = y 0 ∨ e0 = z 0) → (e1 = y 1 ∨ e1 = z 1) → free 0 e0 (σ (g 0)) → free 1 e1 (σ (g 1)) → ¬G.Adj e0.1 e1.1 →
        ∃ (σ : Fin 3 → Prop) (e : Fin 2 → Ints a), (∀ i, e i = y i ∨ e i = z i) ∧ (∀ i, free i (e i) (σ (g i))) ∧ ¬G.Adj (e 0).1 (e 1).1 := fun σ e0 e1 h0 h1 h2 h3 h4 =>
      ⟨σ, ![e0, e1], fun i => by fin_cases i; exacts [h0, h1], fun i => by fin_cases i; exacts [h2, h3], h4⟩
    have a1 : ¬(G.Adj (y 0).1 (y 1).1 ∧ G.Adj (z 0).1 (z 1).1) := fun h => q2 0 1 h01 _ _ (Or.inl rfl) (Or.inr rfl) h.1 h.2
    have a2 : ¬(G.Adj (y 0).1 (z 1).1 ∧ G.Adj (z 0).1 (y 1).1) := fun h => q2 0 1 h01 _ _ (Or.inr rfl) (Or.inl rfl) h.1 h.2
    by_cases gg : g 0 = g 1
    · rcases f3 0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases f3 1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · by_cases c : G.Adj (y 0).1 (y 1).1
        · exact mk (fun _ => False) _ _ (Or.inr rfl) (Or.inr rfl) h2 h4 fun h => a1 ⟨c, h⟩
        · exact mk (fun _ => True) _ _ (Or.inl rfl) (Or.inl rfl) h1 h3 c
      · by_cases c : G.Adj (y 0).1 (z 1).1
        · exact mk (fun _ => False) _ _ (Or.inr rfl) (Or.inl rfl) h2 h3 fun h => a2 ⟨c, h⟩
        · exact mk (fun _ => True) _ _ (Or.inl rfl) (Or.inr rfl) h1 h4 c
      · by_cases c : G.Adj (y 0).1 (z 1).1
        · exact mk (fun _ => True) _ _ (Or.inr rfl) (Or.inl rfl) h2 h3 fun h => a2 ⟨c, h⟩
        · exact mk (fun _ => False) _ _ (Or.inl rfl) (Or.inr rfl) h1 h4 c
      · by_cases c : G.Adj (y 0).1 (y 1).1
        · exact mk (fun _ => True) _ _ (Or.inr rfl) (Or.inr rfl) h2 h4 fun h => a1 ⟨c, h⟩
        · exact mk (fun _ => False) _ _ (Or.inl rfl) (Or.inl rfl) h1 h3 c
    · obtain ⟨e1, h1, n⟩ : ∃ e1, (e1 = y 1 ∨ e1 = z 1) ∧ ¬G.Adj (y 0).1 e1.1 := by
        by_cases c : G.Adj (y 0).1 (y 1).1
        · exact ⟨z 1, Or.inr rfl, fun h => q1 0 1 (y 0) h01 ⟨c, h⟩⟩
        · exact ⟨y 1, Or.inl rfl, c⟩
      obtain ⟨σ0, g0⟩ : ∃ σ0, free 0 (y 0) σ0 := (f2 0 (y 0) (Or.inl rfl)).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
      obtain ⟨σ1, g1⟩ : ∃ σ1, free 1 e1 σ1 := (f2 1 e1 h1).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
      refine mk (fun t => if t = g 0 then σ0 else σ1) _ _ (Or.inl rfl) h1 ?_ ?_ n
      · rw [ite_eq_left rfl]; exact g0
      · rw [ite_eq_right (Ne.symm gg)]; exact g1
  let N : V → Prop := fun v => (∃ i, v = s i) ∧ ∃ i' z', i' ≠ k ∧ Old G F S a i' v z'
  refine P.assemble k N (fun w => (∃ t, Ty a b t w.1 ∧ (Sg a t w.1 ↔ σ t)) ∨ ∃ i, w = e i ∧ ¬N (s i)) (fun v hv => ?_) (fun v w i hv hw _ _ h => ?_) (fun v w hv hw h => ?_) (fun u w hu hw h => ?_) (fun i v w h ik => ?_) fun i v u w hv vi hb1 => ?_
  · obtain ⟨⟨i, rfl⟩, -⟩ := hv; exact ⟨sx i, g i, gk i, s0 i⟩
  · obtain ⟨⟨i, rfl⟩, -⟩ := hv; obtain ⟨⟨j, rfl⟩, -⟩ := hw
    exact P.T.fail.indep _ (hs i) _ (hs j) h
  · have hv' := hv
    obtain ⟨⟨i, rfl⟩, i', z', ik, ho⟩ := hv
    rcases hw with ⟨t, ht, -⟩ | ⟨j, rfl, hw⟩
    · have n1 := P.contact_ty (sx i) (ho.2.2.1) w.2 ht h
      obtain ⟨u, t', tu, n2, hu⟩ := P.old_mate D ho
      obtain ⟨ax, ax', sz⟩ := Old.ax P ho
      have : t = t' := by
        rcases cl ht with rfl | rfl <;> rcases cl tu with rfl | rfl
        · rfl
        · rcases all3 lk lm km i' with rfl | rfl | rfl; exacts [absurd rfl n1, absurd rfl ik, absurd rfl n2]
        · rcases all3 lk lm km i' with rfl | rfl | rfl; exacts [absurd rfl n2, absurd rfl ik, absurd rfl n1]
        · rfl
      subst this
      exact P.touch_once ax ax' ho.2.2.1 ho.2.2.2.1 sz (uni t _ _ ht tu) ht h hu
    · have := (leaf (he j)).2.2.1 (sx i) (s0 i) h
      exact hw (this ▸ hv')
  · rcases hu with ⟨t, ht, st⟩ | ⟨i, rfl, hu⟩ <;> rcases hw with ⟨t', ht', st'⟩ | ⟨j, rfl, hw⟩
    · by_cases q : t = t'
      · subst q; exact P.alt_indep ht (uni t _ _ ht ht') (st.trans st'.symm) h
      · exact P.no_mixed u.2 w.2 ht ht' q h
    · obtain rfl := (leaf (he j)).2.2.2 ht h.symm
      exact hf j u ht st h.symm
    · obtain rfl := (leaf (he i)).2.2.2 ht' h
      exact hf i w ht' st' h
    · fin_cases i <;> fin_cases j
      exacts [h.ne rfl, ee h, ee h.symm, h.ne rfl]
  · rcases P.old_choice D h with ⟨u, t, tu, n1, hu⟩ | ⟨u, w', uu, hb1⟩
    · exfalso
      obtain ⟨u', t', tu', n2, hu'⟩ := P.old_mate D h
      obtain ⟨ax, ax', sz⟩ := Old.ax P h
      have : t = t' := by
        rcases cl tu with rfl | rfl <;> rcases cl tu' with rfl | rfl
        · rfl
        · rcases all3 lk lm km i with rfl | rfl | rfl; exacts [absurd rfl n1, absurd rfl ik, absurd rfl n2]
        · rcases all3 lk lm km i with rfl | rfl | rfl; exacts [absurd rfl n2, absurd rfl ik, absurd rfl n1]
        · rfl
      subst this
      exact P.touch_once ax ax' h.2.2.1 h.2.2.2.1 sz (uni t _ _ tu tu') tu hu hu'
    · obtain ⟨j, hj⟩ := (typed u).resolve_right fun h => h.elim (uu _) (uu _)
      have := (P.un_unique (uy j) (hs j) (s0 j) (hb j) hj h.1 h.2.2.1 hb1).1
      exact Or.inl ⟨⟨j, this⟩, i, w, ik, h⟩
  · have ty : ∀ t, Ty a b t u.1 → N v ∨ ((∃ t, Ty a b t u.1 ∧ (Sg a t u.1 ↔ σ t)) ∨ ∃ i, u = e i ∧ ¬N (s i)) ∨ ((∃ t, Ty a b t w.1 ∧ (Sg a t w.1 ↔ σ t)) ∨ ∃ i, w = e i ∧ ¬N (s i)) := fun t ht => by
      have sg := P.sg_side u.2 w.2 ht ⟨v, hv, vi, hb1⟩; have tw := (P.lab_ty u.2 ⟨v, hv, vi, hb1⟩ ht).2
      by_cases c : Sg a t u.1 ↔ σ t
      · exact Or.inr (Or.inl (Or.inl ⟨t, ht, c⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨t, tw, by tauto⟩))
    rcases typed u with ⟨j, hu⟩ | t | t
    · obtain ⟨rfl, c⟩ := P.un_unique (uy j) (hs j) (s0 j) (hb j) hu hv vi hb1
      by_cases n : N (s j)
      · exact Or.inl n
      · right
        rcases he j with q | q <;> rcases c with ⟨r1, r2⟩ | ⟨r1, r2⟩
        exacts [Or.inl (Or.inr ⟨j, r1.trans q.symm, n⟩), Or.inr (Or.inr ⟨j, r2.trans q.symm, n⟩), Or.inr (Or.inr ⟨j, r2.trans q.symm, n⟩), Or.inl (Or.inr ⟨j, r1.trans q.symm, n⟩)]
    · exact ty _ t
    · exact ty _ t

end

end MissingSignPaths
