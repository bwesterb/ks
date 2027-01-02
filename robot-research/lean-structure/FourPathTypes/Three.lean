import FourPathTypes.Sel

/-! # Two pairs of paths; types `AB, AB, AC` and an untyped side; two untyped sides (math-model 107s, sections 5, 3, 2) -/

open OneFailure FieldRecovered
open scoped Classical

namespace MissingSignPaths

variable {V : Type} [Fintype V] {G : SimpleGraph V} {F : Fin 3 → V} {S : Set V} {a b : V → Fin 3 → ℝ}

section
variable (P : Pl G F S a b)
include P

/-- **Section 5**: types `l, l, m, m` are impossible (at most two paths of each of two types, and no others). -/
theorem Pl.no_22 (D : Deg G) {l k m : Fin 3} (lk : l ≠ k) (lm : l ≠ m) (km : k ≠ m) (typed : ∀ y : Ints a, Ty a b l y.1 ∨ Ty a b m y.1)
    (two : ∀ t, ∀ y1 y2 y3 : Ints a, Ty a b t y1.1 → Ty a b t y2.1 → Ty a b t y3.1 → (H G S a).Reachable y1 y2 ∨ (H G S a).Reachable y1 y3 ∨ (H G S a).Reachable y2 y3) : False := by
  obtain ⟨N, n1, n2, n3, n4⟩ := P.pair_sel D lk lm km (two m)
  obtain ⟨N', n1', n2', n3', n4'⟩ := P.pair_sel D km.symm lm.symm lk.symm (two l)
  obtain ⟨T, hT⟩ : ∃ T, Good G S a b N T m := by rcases n4 with ⟨σ, h⟩ | ⟨q, p, -, -, -, -, h⟩; exacts [⟨_, h⟩, ⟨_, h True⟩]
  obtain ⟨T', hT'⟩ : ∃ T, Good G S a b N' T l := by rcases n4' with ⟨σ, h⟩ | ⟨q, p, -, -, -, -, h⟩; exacts [⟨_, h⟩, ⟨_, h True⟩]
  have diff : ∀ {v w}, N v → N' w → ¬G.Adj v w := fun hv hw => P.plane_diff (n1 _ hv).1 (n1' _ hw).1 (n1 _ hv).2.1 (n1' _ hw).2.1 lm
  refine P.assemble k (fun v => N v ∨ N' v) (fun y => T y ∨ T' y) (fun v hv => ?_) (fun v w i hv hw _ _ h => ?_) (fun v y hv hy h => ?_) (fun y w hy hw h => ?_) (fun i s z h ik => ?_) fun i s y w hs s0 hb => ?_
  · rcases hv with hv | hv
    exacts [⟨(n1 v hv).1, l, lk, (n1 v hv).2.1⟩, ⟨(n1' v hv).1, m, km.symm, (n1' v hv).2.1⟩]
  · rcases hv with hv | hv <;> rcases hw with hw | hw
    · exact h.ne (n2 v w hv hw)
    · exact diff hv hw h
    · exact diff hw hv h.symm
    · exact h.ne (n2' v w hv hw)
  · rcases hv with hv | hv <;> rcases hy with hy | hy
    · exact hT.nt v y hv hy h
    · exact P.contact_ty (n1 v hv).1 (n1 v hv).2.1 y.2 (hT'.ty y hy) h rfl
    · exact P.contact_ty (n1' v hv).1 (n1' v hv).2.1 y.2 (hT.ty y hy) h rfl
    · exact hT'.nt v y hv hy h
  · rcases hy with hy | hy <;> rcases hw with hw | hw
    · exact hT.ind y w hy hw h
    · exact P.no_mixed y.2 w.2 (hT.ty y hy) (hT'.ty w hw) lm.symm h
    · exact P.no_mixed y.2 w.2 (hT'.ty y hy) (hT.ty w hw) lm h
    · exact hT'.ind y w hy hw h
  · obtain ⟨ax, ax', sz⟩ := Old.ax P h
    obtain ⟨y, hy⟩ := P.touch D ax h.2.2.1; obtain ⟨w, hw⟩ := P.touch D ax' h.2.2.2.1
    rcases all3 lk lm km i with rfl | rfl | rfl
    · have g : ∀ {v} {u : Ints a}, (∀ j, v ≠ F j) → a v i = 0 → G.Adj v u.1 → Ty a b m u.1 := fun {v u} bx v0 h => (typed u).resolve_left fun t => P.contact_ty bx v0 u.2 t h rfl
      exact (n3 s z y w h (g ax h.2.2.1 hy) (g ax' h.2.2.2.1 hw) hy hw).imp Or.inl Or.inl
    · exact absurd rfl ik
    · have g : ∀ {v} {u : Ints a}, (∀ j, v ≠ F j) → a v i = 0 → G.Adj v u.1 → Ty a b l u.1 := fun {v u} bx v0 h => (typed u).resolve_right fun t => P.contact_ty bx v0 u.2 t h rfl
      exact (n3' s z y w h (g ax h.2.2.1 hy) (g ax' h.2.2.2.1 hw) hy hw).imp Or.inr Or.inr
  · rcases typed y with t | t
    · rcases hT'.side i s y w t hs s0 hb with h | h | h
      exacts [Or.inl (Or.inr h), Or.inr (Or.inl (Or.inr h)), Or.inr (Or.inr (Or.inr h))]
    · rcases hT.side i s y w t hs s0 hb with h | h | h
      exacts [Or.inl (Or.inl h), Or.inr (Or.inl (Or.inl h)), Or.inr (Or.inr (Or.inl h))]

/-- **Section 3**: at most two paths of the type `m`, one of the type `l`, and one untyped side are impossible. -/
theorem Pl.no_211 (D : Deg G) {l k m g : Fin 3} (lk : l ≠ k) (lm : l ≠ m) (km : k ≠ m) {s0 : V} {y0 z0 : Ints a} (uy : Un a b y0.1) (hs0 : s0 ∈ S) (s00 : a s0 g = 0) (hb0 : Base G s0 y0.1 z0.1)
    (typed : ∀ y : Ints a, (y = y0 ∨ y = z0) ∨ Ty a b l y.1 ∨ Ty a b m y.1) (uni : ∀ y z : Ints a, Ty a b l y.1 → Ty a b l z.1 → (H G S a).Reachable y z)
    (two : ∀ y1 y2 y3 : Ints a, Ty a b m y1.1 → Ty a b m y2.1 → Ty a b m y3.1 → (H G S a).Reachable y1 y2 ∨ (H G S a).Reachable y1 y3 ∨ (H G S a).Reachable y2 y3) : False := by
  have L0 : Lab G S a g y0.1 z0.1 := ⟨s0, hs0, s00, hb0⟩
  have uz := P.un_other uy L0
  have hb0' : Base G s0 z0.1 y0.1 := ⟨hb0.2.1, hb0.1, hb0.2.2.symm⟩
  have ax0 : ∀ j, s0 ≠ F j := fun j => (P.T.out hs0 j).symm
  have leaf : ∀ {e : Ints a}, (e = y0 ∨ e = z0) → Un a b e.1 ∧ (∀ {v i}, (∀ j, v ≠ F j) → a v i = 0 → G.Adj v e.1 → v = s0) ∧ ∀ {w : Ints a} {t}, Ty a b t w.1 → G.Adj e.1 w.1 → t = g := fun {e} he => by
    rcases he with rfl | rfl
    · exact ⟨uy, fun bx v0 h => P.un_blocker uy hs0 s00 hb0 bx v0 h, fun {w t} ht h => P.un_typed uy L0 w.2 ht h⟩
    · exact ⟨uz, fun bx v0 h => P.un_blocker uz hs0 s00 hb0' bx v0 h, fun {w t} ht h => P.un_typed uz L0.symm w.2 ht h⟩
  have nun : ∀ {u : Ints a} {t}, Ty a b t u.1 → ¬(u = y0 ∨ u = z0) := fun ht h => (leaf h).1 _ ht
  have cl : ∀ {u : Ints a} {t}, Ty a b t u.1 → t = l ∨ t = m := fun {u t} ht => by
    rcases typed u with h | h | h
    exacts [absurd h (nun ht), Or.inl (P.ty_unique ht h), Or.inr (P.ty_unique ht h)]
  -- the label of the side is the type of a contact
  have gl : g = l ∨ g = m := by
    obtain ⟨w, yw, wz⟩ := P.un_has D uy L0
    rcases typed w with (rfl | rfl) | h | h
    · exact absurd rfl yw.ne
    · exact absurd rfl wz
    · exact Or.inl ((leaf (Or.inl rfl)).2.2 h yw).symm
    · exact Or.inr ((leaf (Or.inl rfl)).2.2 h yw).symm
  have blk : ∀ {i s z}, Old G F S a i s z → (∃ (u : Ints a) (t : Fin 3), Ty a b t u.1 ∧ t ≠ i ∧ G.Adj s u.1) ∨ (s = s0 ∧ i = g) := fun {i s z} h => by
    rcases P.old_choice D h with h' | ⟨u, w, uu, hb⟩
    · exact Or.inl h'
    · have hu : u = y0 ∨ u = z0 := (typed u).resolve_right fun h => h.elim (uu _) (uu _)
      have e := (P.un_unique uy hs0 s00 hb0 hu h.1 h.2.2.1 hb).1
      refine Or.inr ⟨e, ?_⟩
      by_contra n
      exact P.side ax0 n (e ▸ h.2.2.1) s00
  obtain ⟨N, n1, n2, n3, n4⟩ := P.pair_sel D lk lm km two
  have oldl : ∀ {s z}, Old G F S a l s z → (∃ u : Ints a, Ty a b m u.1 ∧ G.Adj s u.1) → N s ∨ N z := fun {s z} h ⟨u, tu, hu⟩ => by
    obtain ⟨w, t, tw, tl, hw⟩ := P.old_mate D h
    obtain rfl := (cl tw).resolve_left tl
    exact n3 s z u w h tu tw hu hw
  have one_l : ∀ {s z}, Old G F S a m s z → (∃ (u : Ints a) (t : Fin 3), Ty a b t u.1 ∧ t ≠ m ∧ G.Adj s u.1) → False := fun {s z} h ⟨u, t, tu, tm, hu⟩ => by
    obtain ⟨w, t', tw, tm', hw⟩ := P.old_mate D h
    obtain rfl := (cl tu).resolve_right tm
    obtain rfl := (cl tw).resolve_right tm'
    obtain ⟨ax, ax', sz⟩ := Old.ax P h
    exact P.touch_once ax ax' h.2.2.1 h.2.2.2.1 sz (uni _ _ tu tw) tu hu hw
  rcases gl with rfl | rfl
  · -- the side is in the plane `g = l`
    obtain ⟨T, hT⟩ : ∃ T, Good G S a b N T m := by rcases n4 with ⟨σ, h⟩ | ⟨q, p, -, -, -, -, h⟩; exacts [⟨_, h⟩, ⟨_, h True⟩]
    let B : Prop := ∃ z, Old G F S a g s0 z ∧ ¬N s0 ∧ ¬N z
    have bm : B → ∀ y : Ints a, Ty a b m y.1 → ¬G.Adj s0 y.1 := fun ⟨z, h, h1, h2⟩ y ty hy => (oldl h ⟨y, ty, hy⟩).elim h1 h2
    have hT' := P.good_one (m := g) uni True (fun v => (∀ j, v ≠ F j) ∧ a v g = 0) fun v y hv ty h => P.contact_ty hv.1 hv.2 y.2 ty h rfl
    obtain ⟨e, he, fr⟩ : ∃ e : Ints a, (e = y0 ∨ e = z0) ∧ ∀ w : Ints a, Ty a b g w.1 → (Sg a g w.1 ↔ True) → ¬G.Adj e.1 w.1 := by
      by_contra no
      push Not at no
      obtain ⟨t, ht, st, yt⟩ := no y0 (Or.inl rfl); obtain ⟨u, hu, su, zu⟩ := no z0 (Or.inr rfl)
      have := P.leaves_sign hs0 s00 hb0 t.2 u.2 ht hu yt zu
      tauto
    have pl : ∀ v, N v ∨ (v = s0 ∧ B) → (∀ j, v ≠ F j) ∧ a v g = 0 := fun v hv => by
      rcases hv with hv | ⟨rfl, -⟩; exacts [⟨(n1 v hv).1, (n1 v hv).2.1⟩, ⟨ax0, s00⟩]
    have NB : ∀ v, N v → B → ¬G.Adj v s0 := fun v hv hB h => by
      obtain ⟨vx, v0, w, wx, w0, vw, -, u, tu, hu⟩ := n1 v hv
      have := P.mate_unique vx v0 (wx g) (ax0 g) w0 s00 vw h
      exact bm hB u tu (this ▸ hu)
    refine P.assemble k (fun v => N v ∨ (v = s0 ∧ B)) (fun y => T y ∨ (Ty a b g y.1 ∧ (Sg a g y.1 ↔ True)) ∨ (y = e ∧ ¬(N s0 ∨ (s0 = s0 ∧ B)))) (fun v hv => ⟨(pl v hv).1, g, lk, (pl v hv).2⟩) (fun v w i hv hw _ _ h => ?_) (fun v y hv hy h => ?_)
      (fun y w hy hw h => ?_) (fun i s z h ik => ?_) fun i s y w hs si hb => ?_
    · rcases hv with hv | ⟨rfl, hB⟩ <;> rcases hw with hw | ⟨rfl, hB'⟩
      · exact h.ne (n2 v w hv hw)
      · exact NB v hv hB' h
      · exact NB w hw hB h.symm
      · exact h.ne rfl
    · rcases hy with hy | hy | ⟨rfl, hy⟩
      · rcases hv with hv | ⟨rfl, hB⟩
        · exact hT.nt v y hv hy h
        · exact bm hB y (hT.ty y hy) h
      · exact hT'.nt v y (pl v hv) hy h
      · have := (leaf he).2.1 (pl v hv).1 (pl v hv).2 h
        subst this; exact hy hv
    · have mx : ∀ y w : Ints a, T y → Ty a b g w.1 → ¬G.Adj y.1 w.1 := fun y w hy hw => P.no_mixed y.2 w.2 (hT.ty y hy) hw lm.symm
      have te : ∀ y : Ints a, T y → ¬G.Adj e.1 y.1 := fun y hy h => lm ((leaf he).2.2 (hT.ty y hy) h).symm
      rcases hy with hy | hy | ⟨rfl, hy⟩ <;> rcases hw with hw | hw | ⟨rfl, hw⟩
      · exact hT.ind y w hy hw h
      · exact mx y w hy hw.1 h
      · exact te y hy h.symm
      · exact mx w y hw hy.1 h.symm
      · exact hT'.ind y w hy hw h
      · exact fr y hy.1 hy.2 h.symm
      · exact te w hw h
      · exact fr w hw.1 hw.2 h
      · exact h.ne rfl
    · rcases all3 lk lm km i with rfl | rfl | rfl
      · by_cases c : N s ∨ N z
        · exact c.imp Or.inl Or.inl
        · rw [not_or] at c
          rcases blk h with ⟨u, t, tu, tl, hu⟩ | ⟨rfl, -⟩
          · obtain rfl := (cl tu).resolve_left tl
            exact ((oldl h ⟨u, tu, hu⟩).elim c.1 c.2).elim
          · exact Or.inl (Or.inr ⟨rfl, z, h, c.1, c.2⟩)
      · exact absurd rfl ik
      · rcases blk h with h' | ⟨-, e⟩
        · exact (one_l h h').elim
        · exact absurd e.symm lm
    · rcases typed y with hy | t | t
      · obtain ⟨rfl, c⟩ := P.un_unique uy hs0 s00 hb0 hy hs si hb
        by_cases n : N s ∨ (s = s ∧ B)
        · exact Or.inl n
        · rcases he with rfl | rfl <;> rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [Or.inr (Or.inl (Or.inr (Or.inr ⟨rfl, n⟩))), Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, n⟩))), Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, n⟩))), Or.inr (Or.inl (Or.inr (Or.inr ⟨rfl, n⟩)))]
      · rcases hT'.side i s y w t hs si hb with h | h | h
        · have L : Lab G S a i y.1 w.1 := ⟨s, hs, si, hb⟩
          exact absurd hb.1 (P.contact_ty h.1 h.2 y.2 t · rfl)
        · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · rcases hT.side i s y w t hs si hb with h | h | h
        exacts [Or.inl (Or.inl h), Or.inr (Or.inl (Or.inl h)), Or.inr (Or.inr (Or.inl h))]
  · -- the side is in the plane `g = m`
    have oldl' : ∀ {s z}, Old G F S a l s z → N s ∨ N z := fun {s z} h => by
      rcases blk h with ⟨u, t, tu, tl, hu⟩ | ⟨-, e⟩
      · obtain rfl := (cl tu).resolve_left tl
        exact oldl h ⟨u, tu, hu⟩
      · exact absurd e lm
    have oldm : ∀ {s z}, Old G F S a g s z → s = s0 := fun h => ((blk h).resolve_left (one_l h)).1
    have NT' : ∀ v (y : Ints a), N v → Ty a b l y.1 → ¬G.Adj v y.1 := fun v y hv ty h => P.contact_ty (n1 v hv).1 (n1 v hv).2.1 y.2 ty h rfl
    -- with the blocker
    have main1 : (∃ T', Good G S a b (fun v => v = s0) T' l) → False := fun ⟨T', hT'⟩ => by
      obtain ⟨T, hT⟩ : ∃ T, Good G S a b N T g := by rcases n4 with ⟨σ, h⟩ | ⟨q, p, -, -, -, -, h⟩; exacts [⟨_, h⟩, ⟨_, h True⟩]
      refine P.assemble k (fun v => N v ∨ v = s0) (fun y => T y ∨ T' y) (fun v hv => ?_) (fun v w i hv hw _ _ h => ?_) (fun v y hv hy h => ?_) (fun y w hy hw h => ?_) (fun i s z h ik => ?_) fun i s y w hs si hb => ?_
      · rcases hv with hv | rfl
        exacts [⟨(n1 v hv).1, l, lk, (n1 v hv).2.1⟩, ⟨ax0, g, km.symm, s00⟩]
      · rcases hv with hv | rfl <;> rcases hw with hw | rfl
        · exact h.ne (n2 v w hv hw)
        · exact P.plane_diff (n1 v hv).1 ax0 (n1 v hv).2.1 s00 lm h
        · exact P.plane_diff (n1 w hw).1 ax0 (n1 w hw).2.1 s00 lm h.symm
        · exact h.ne rfl
      · rcases hv with hv | rfl <;> rcases hy with hy | hy
        · exact hT.nt v y hv hy h
        · exact NT' v y hv (hT'.ty y hy) h
        · exact P.contact_ty ax0 s00 y.2 (hT.ty y hy) h rfl
        · exact hT'.nt v y rfl hy h
      · rcases hy with hy | hy <;> rcases hw with hw | hw
        · exact hT.ind y w hy hw h
        · exact P.no_mixed y.2 w.2 (hT.ty y hy) (hT'.ty w hw) lm.symm h
        · exact P.no_mixed y.2 w.2 (hT'.ty y hy) (hT.ty w hw) lm h
        · exact hT'.ind y w hy hw h
      · rcases all3 lk lm km i with rfl | rfl | rfl
        · exact (oldl' h).imp Or.inl Or.inl
        · exact absurd rfl ik
        · exact Or.inl (Or.inr (oldm h))
      · rcases typed y with hy | t | t
        · exact Or.inl (Or.inr (P.un_unique uy hs0 s00 hb0 hy hs si hb).1)
        · rcases hT'.side i s y w t hs si hb with h | h | h
          exacts [Or.inl (Or.inr h), Or.inr (Or.inl (Or.inr h)), Or.inr (Or.inr (Or.inr h))]
        · rcases hT.side i s y w t hs si hb with h | h | h
          exacts [Or.inl (Or.inl h), Or.inr (Or.inl (Or.inl h)), Or.inr (Or.inr (Or.inl h))]
    by_cases om : ∃ z, Old G F S a g s0 z
    · obtain ⟨z, h⟩ := om
      obtain ⟨u, t, tu, tg, hu⟩ := P.old_mate D h
      obtain rfl := (cl tu).resolve_right tg
      obtain ⟨-, ax', sz⟩ := Old.ax P h
      exact main1 ⟨_, P.good_one uni True _ fun v y hv ty hA => P.touch_once ax' ax0 h.2.2.2.1 s00 sz.symm (uni u y tu ty) tu hu (hv ▸ hA)⟩
    -- with a leaf
    have main2 : (∃ T, Good G S a b N T g ∧ ∃ e : Ints a, (e = y0 ∨ e = z0) ∧ ∀ w, T w → ¬G.Adj e.1 w.1) → False := fun ⟨T, hT, e, he, fr⟩ => by
      have hT' := P.good_one uni True N NT'
      have nl : ∀ y : Ints a, Ty a b l y.1 → ¬G.Adj e.1 y.1 := fun y ty h => lm ((leaf he).2.2 ty h)
      refine P.assemble k N (fun y => T y ∨ (Ty a b l y.1 ∧ (Sg a l y.1 ↔ True)) ∨ y = e) (fun v hv => ⟨(n1 v hv).1, l, lk, (n1 v hv).2.1⟩) (fun v w i hv hw _ _ h => h.ne (n2 v w hv hw)) (fun v y hv hy h => ?_) (fun y w hy hw h => ?_)
        (fun i s z h ik => ?_) fun i s y w hs si hb => ?_
      · rcases hy with hy | hy | rfl
        · exact hT.nt v y hv hy h
        · exact hT'.nt v y hv hy h
        · have := (leaf he).2.1 (n1 v hv).1 (n1 v hv).2.1 h
          exact P.side ax0 lm (this ▸ (n1 v hv).2.1) s00
      · rcases hy with hy | hy | rfl <;> rcases hw with hw | hw | rfl
        · exact hT.ind y w hy hw h
        · exact P.no_mixed y.2 w.2 (hT.ty y hy) hw.1 lm.symm h
        · exact fr y hy h.symm
        · exact P.no_mixed y.2 w.2 hy.1 (hT.ty w hw) lm h
        · exact hT'.ind y w hy hw h
        · exact nl y hy.1 h.symm
        · exact fr w hw h
        · exact nl w hw.1 h
        · exact h.ne rfl
      · rcases all3 lk lm km i with rfl | rfl | rfl
        · exact oldl' h
        · exact absurd rfl ik
        · obtain rfl := oldm h; exact absurd ⟨z, h⟩ om
      · rcases typed y with hy | t | t
        · obtain ⟨-, c⟩ := P.un_unique uy hs0 s00 hb0 hy hs si hb
          right
          rcases he with rfl | rfl <;> rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [Or.inl (Or.inr (Or.inr rfl)), Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inr (Or.inr rfl)), Or.inl (Or.inr (Or.inr rfl))]
        · rcases hT'.side i s y w t hs si hb with h | h | h
          exacts [Or.inl h, Or.inr (Or.inl (Or.inr (Or.inl h))), Or.inr (Or.inr (Or.inr (Or.inl h)))]
        · rcases hT.side i s y w t hs si hb with h | h | h
          exacts [Or.inl h, Or.inr (Or.inl (Or.inl h)), Or.inr (Or.inr (Or.inl h))]
    rcases n4 with ⟨σ, hT⟩ | ⟨q, p, tq, tp, pq, small, hT⟩
    · refine main2 ⟨_, hT, ?_⟩
      by_contra no
      push Not at no
      obtain ⟨t, ⟨ht, st⟩, yt⟩ := no y0 (Or.inl rfl); obtain ⟨u, ⟨hu, su⟩, zu⟩ := no z0 (Or.inr rfl)
      have := P.leaves_sign hs0 s00 hb0 t.2 u.2 ht hu yt zu
      tauto
    · -- a contact on the path of `p` can be avoided
      by_cases ex : ∃ e : Ints a, (e = y0 ∨ e = z0) ∧ ∃ w : Ints a, (H G S a).Reachable p w ∧ G.Adj e.1 w.1
      · obtain ⟨e, he, w, rw', ew⟩ := ex
        refine main2 ⟨_, hT (¬Sg a g w.1), e, he, fun w' hw' h => ?_⟩
        have e' := P.un_one (leaf he).1 (P.reach_ty rw' tp) ((hT _).ty w' hw') ew h
        have : w' = w := Subtype.ext e'.symm
        subst this
        rcases hw' with hw' | hw'
        · exact pq (rw'.trans hw'.reach.symm)
        · tauto
      · push Not at ex
        by_cases fr : ∃ e : Ints a, (e = y0 ∨ e = z0) ∧ ∀ w : Ints a, Out G S a q l w → ¬G.Adj e.1 w.1
        · obtain ⟨e, he, fr⟩ := fr
          refine main2 ⟨_, hT True, e, he, fun w hw h => ?_⟩
          rcases hw with hw | hw
          exacts [fr w hw h, ex e he w hw.1 h]
        · push Not at fr
          obtain ⟨t, ht, yt⟩ := fr y0 (Or.inl rfl); obtain ⟨u, hu, zu⟩ := fr z0 (Or.inr rfl)
          have sm := P.leaves_small lk lm km hs0 s00 hb0 tq small ht hu yt zu
          -- the blocker has one slot on the path of type `l`
          have le : ∀ w : Ints a, G.Adj s0 w.1 → |ra a l k w.1| ≤ 1 := fun w h => by
            have e := P.contact km.symm lm.symm lk.symm ax0 s00 w.2 h
            have n1 := P.side ax0 lm.symm s00; have n2 := P.side ax0 km.symm s00
            have e2 : ra a l k w.1 * a s0 k = -a s0 l := by
              have : ra a l k w.1 * (a s0 k / a s0 l) * a s0 l = -1 * a s0 l := by rw [e]
              rw [mul_assoc, div_mul_cancel₀ _ n1] at this; linarith
            have e3 : ra a l k w.1 ^ 2 * a s0 k ^ 2 = a s0 l ^ 2 := by rw [← mul_pow, e2, neg_sq]
            have kp := sq_pos_of_ne_zero n2
            rw [← sq_le_one_iff_abs_le_one]
            by_contra c; push Not at c; nlinarith
          by_cases el : ∃ w : Ints a, Ty a b l w.1
          · obtain ⟨w0, tw0⟩ := el
            obtain ⟨T', h1, h2, h3, h4⟩ := P.arm (l := g) tw0 (fun v => v = s0) (fun v hv => by subst hv; exact ⟨ax0, s00⟩) (fun v v' _ _ hv hv' _ _ _ _ => hv.trans hv'.symm)
              (fun v w w' hv r r' h h' => by
                subst hv
                exact P.single km.symm lm.symm lk.symm ax0 s00 (P.reach_ty r tw0) h (le w h) (r.symm.trans r') h')
            exact main1 ⟨T', fun w hw => P.reach_ty (h1 w hw) tw0, h2, h3, fun i s y w t => h4 i s y w (uni _ _ tw0 t)⟩
          · push Not at el
            exact main1 ⟨fun _ => False, fun w hw => hw.elim, fun w _ hw => hw.elim, fun _ w _ hw => hw.elim, fun i s y w t => absurd t (el y)⟩

end

end MissingSignPaths
