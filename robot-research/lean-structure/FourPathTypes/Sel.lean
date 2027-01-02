import FourPathTypes.Leaves

/-! # Selections for paths of one type (math-model 107s, section 3, from 107p section 3 and 107q section 4) -/

open OneFailure FieldRecovered
open scoped Classical

namespace MissingSignPaths

variable {V : Type} [Fintype V] {G : SimpleGraph V} {F : Fin 3 → V} {S : Set V} {a b : V → Fin 3 → ℝ}

/-- The interiors `T` of the type `m` together with the plane rays `N` are independent and meet all sides of this type. -/
structure Good (G : SimpleGraph V) (S : Set V) (a b : V → Fin 3 → ℝ) (N : V → Prop) (T : Ints a → Prop) (m : Fin 3) : Prop where
  ty : ∀ y, T y → Ty a b m y.1
  ind : ∀ y w, T y → T w → ¬G.Adj y.1 w.1
  nt : ∀ v y, N v → T y → ¬G.Adj v y.1
  side : ∀ i s (y w : Ints a), Ty a b m y.1 → s ∈ S → a s i = 0 → Base G s y.1 w.1 → N s ∨ T y ∨ T w

section
variable (P : Pl G F S a b)
include P

/-- The selection as plane rays and interiors. -/
theorem Pl.assemble (k : Fin 3) (N : V → Prop) (T : Ints a → Prop) (hN : ∀ v, N v → (∀ j, v ≠ F j) ∧ ∃ i, i ≠ k ∧ a v i = 0) (NN : ∀ v w i, N v → N w → a v i = 0 → a w i = 0 → ¬G.Adj v w)
    (NT : ∀ v y, N v → T y → ¬G.Adj v y.1) (TT : ∀ y w, T y → T w → ¬G.Adj y.1 w.1) (old : ∀ i s z, Old G F S a i s z → i ≠ k → N s ∨ N z)
    (side : ∀ i s (y w : Ints a), s ∈ S → a s i = 0 → Base G s y.1 w.1 → N s ∨ T y ∨ T w) : False := by
  refine P.select (fun v => v = F k ∨ N v ∨ ∃ y : Ints a, v = y.1 ∧ T y) (fun v w hv hw h => ?_) ⟨k, Or.inl rfl⟩ (fun l s z h => ?_) fun i s y w hs s0 hb => ?_
  · have kN : ∀ v, N v → ¬G.Adj (F k) v := fun v hv h => by obtain ⟨ax, i, ik, v0⟩ := hN v hv; exact ik (P.ax_plane ax v0 h).symm
    rcases hv with rfl | hv | ⟨y, rfl, hv⟩ <;> rcases hw with rfl | hw | ⟨w, rfl, hw⟩
    · exact h.ne rfl
    · exact kN _ hw h
    · exact P.ax_int w h
    · exact kN _ hv h.symm
    · obtain ⟨ax, i, -, v0⟩ := hN _ hv; obtain ⟨ax', i', -, w0⟩ := hN _ hw
      by_cases e : i = i'
      · subst e; exact NN _ _ _ hv hw v0 w0 h
      · exact P.plane_diff ax ax' v0 w0 e h
    · exact NT _ _ hv hw h
    · exact P.ax_int y h.symm
    · exact NT _ _ hw hv h.symm
    · exact TT _ _ hv hw h
  · by_cases lk : l = k
    · exact Or.inl (Or.inl (by rw [lk]))
    · exact Or.inr ((old l s z h lk).imp (fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inl h))
  · rcases side i s y w hs s0 hb with h | h | h
    exacts [Or.inl (Or.inr (Or.inl h)), Or.inr (Or.inl (Or.inr (Or.inr ⟨y, rfl, h⟩))), Or.inr (Or.inr (Or.inr (Or.inr ⟨w, rfl, h⟩)))]

/-- One path of a type: the alternation by a sign. -/
theorem Pl.good_one {m : Fin 3} (uni : ∀ y z : Ints a, Ty a b m y.1 → Ty a b m z.1 → (H G S a).Reachable y z) (σ : Prop) (N : V → Prop) (hN : ∀ v (y : Ints a), N v → Ty a b m y.1 → ¬G.Adj v y.1) :
    Good G S a b N (fun y => Ty a b m y.1 ∧ (Sg a m y.1 ↔ σ)) m :=
  ⟨fun _ h => h.1, fun y w hy hw => P.alt_indep hy.1 (uni y w hy.1 hw.1) (hy.2.trans hw.2.symm), fun v y hv hy => hN v y hv hy.1, fun i s y w t hs s0 hb => by
    have sg := P.sg_side y.2 w.2 t ⟨s, hs, s0, hb⟩; have tw := (P.lab_ty y.2 ⟨s, hs, s0, hb⟩ t).2
    by_cases g : Sg a m y.1 ↔ σ
    · exact Or.inr (Or.inl ⟨t, g⟩)
    · exact Or.inr (Or.inr ⟨tw, by tauto⟩)⟩

/-- **At most two paths of the type `m`**: a selection for them that takes care of the old pairs in the plane `l` with both contacts on these paths. -/
theorem Pl.pair_sel (D : Deg G) {l k m : Fin 3} (lk : l ≠ k) (lm : l ≠ m) (km : k ≠ m)
    (two : ∀ y1 y2 y3 : Ints a, Ty a b m y1.1 → Ty a b m y2.1 → Ty a b m y3.1 → (H G S a).Reachable y1 y2 ∨ (H G S a).Reachable y1 y3 ∨ (H G S a).Reachable y2 y3) :
    ∃ N : V → Prop, (∀ v, N v → (∀ j, v ≠ F j) ∧ a v l = 0 ∧ ∃ w, (∀ j, w ≠ F j) ∧ a w l = 0 ∧ G.Adj v w ∧ (∃ y : Ints a, Ty a b m y.1 ∧ G.Adj v y.1) ∧ ∃ y : Ints a, Ty a b m y.1 ∧ G.Adj w y.1) ∧
      (∀ v w, N v → N w → v = w) ∧ (∀ s z (y w : Ints a), Old G F S a l s z → Ty a b m y.1 → Ty a b m w.1 → G.Adj s y.1 → G.Adj z w.1 → N s ∨ N z) ∧
      ((∃ σ : Prop, Good G S a b N (fun y => Ty a b m y.1 ∧ (Sg a m y.1 ↔ σ)) m) ∨
        ∃ q p : Ints a, Ty a b m q.1 ∧ Ty a b m p.1 ∧ ¬(H G S a).Reachable p q ∧ |ra a m k q.1| ≤ 1 ∧ ∀ σ : Prop, Good G S a b N (fun y => Out G S a q l y ∨ ((H G S a).Reachable p y ∧ (Sg a m y.1 ↔ σ))) m) := by
  by_cases ex : ∃ (s z : V) (q p : Ints a), Old G F S a l s z ∧ Ty a b m q.1 ∧ Ty a b m p.1 ∧ G.Adj s q.1 ∧ G.Adj z p.1
  swap
  · push Not at ex
    obtain ⟨σ, hσ⟩ := P.pair_choice two
    refine ⟨fun _ => False, fun v h => h.elim, fun v w h => h.elim, fun s z y w h ty tw h1 h2 => absurd h2 (ex s z y w h ty tw h1), Or.inl ⟨σ, fun _ h => h.1, fun y w hy hw => hσ y w hy.1 hw.1 hy.2 hw.2, fun v y h => h.elim, fun i s y w t hs s0 hb => ?_⟩⟩
    have sg := P.sg_side y.2 w.2 t ⟨s, hs, s0, hb⟩; have tw := (P.lab_ty y.2 ⟨s, hs, s0, hb⟩ t).2
    by_cases g : Sg a m y.1 ↔ σ
    · exact Or.inr (Or.inl ⟨t, g⟩)
    · exact Or.inr (Or.inr ⟨tw, by tauto⟩)
  obtain ⟨s, z, q, p, h, tq, tp, hq, hp⟩ := ex
  obtain ⟨ax, ax', sz⟩ := Old.ax P h
  have s0 := h.2.2.1; have z0 := h.2.2.2.1
  have npq : ¬(H G S a).Reachable p q := fun r => P.touch_once ax' ax z0 s0 sz.symm r tp hp hq
  have split : ∀ u : Ints a, Ty a b m u.1 → (H G S a).Reachable p u ∨ (H G S a).Reachable q u := fun u t => by have := two p q u tp tq t; tauto
  have zS : z ∉ S := fun hz => P.T.fail.indep s h.1 z hz sz
  have un : ∀ s' z' (y y' : Ints a), Old G F S a l s' z' → Ty a b m y.1 → Ty a b m y'.1 → G.Adj s' y.1 → G.Adj z' y'.1 → s' = s ∧ z' = z := fun s' z' y y' h' t t' hy hy' => by
    obtain ⟨bx, bx', sz'⟩ := Old.ax P h'
    have n : ¬(H G S a).Reachable y y' := fun r => P.touch_once bx bx' h'.2.2.1 h'.2.2.2.1 sz' r t hy hy'
    rcases split y t with r | r
    · have r' := (split y' t').resolve_left fun r' => n (r.symm.trans r')
      have := (P.pair_once ax ax' bx' bx s0 z0 h'.2.2.2.1 h'.2.2.1 sz sz'.symm r' r tq tp hq hp hy' hy).2
      exact absurd (this ▸ h'.1) zS
    · have r' := (split y' t').resolve_right fun r' => n (r.symm.trans r')
      have := P.pair_once ax ax' bx bx' s0 z0 h'.2.2.1 h'.2.2.2.1 sz sz' r r' tq tp hq hp hy hy'
      exact ⟨this.1.symm, this.2.symm⟩
  have e := P.contact_perp lk lm km ax ax' s0 z0 sz q.2 p.2 hq hp
  by_cases c : 1 + ra a m k p.1 ^ 2 + ra a m l p.1 ^ 2 < |ra a m k p.1| * |ra a m k p.1 * ra a m l p.1|
  · -- the outward choice at `q`
    have x0 : 0 < |ra a m k p.1| := abs_pos.2 (ra_ne p.2)
    have y0 : 0 < |ra a m l p.1| := abs_pos.2 (ra_ne p.2)
    have x1 : 1 < |ra a m k p.1| := by
      rw [abs_mul, ← sq_abs (ra a m k p.1), ← sq_abs (ra a m l p.1)] at c
      have h1 : 1 < |ra a m l p.1| := by by_contra g; push Not at g; nlinarith [mul_le_mul_of_nonneg_left g (sq_nonneg |ra a m k p.1|)]
      by_contra k; push Not at k
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_one₀ k x0.le k) y0.le]
    have ee : |ra a m k q.1| * |ra a m k p.1| = 1 := by rw [← abs_mul, e]; norm_num
    have small : |ra a m k q.1| ≤ 1 := by by_contra k; push Not at k; nlinarith
    have cross : ∀ y w : Ints a, (H G S a).Reachable p y → Out G S a q l w → ¬G.Adj y.1 w.1 := fun y w hy hw h => by
      have d := P.out_D lk lm km tq hw
      have i := P.const lk lm km tp hy
      have ad : 1 + ra a m k y.1 * ra a m k w.1 + ra a m l y.1 * ra a m l w.1 = 0 := P.adj_coord lk.symm km lm y.2 w.2 h
      have xy : 0 < |ra a m k p.1 * ra a m l p.1| := abs_pos.2 (mul_ne_zero (ra_ne p.2) (ra_ne p.2))
      have c' : (1 + ra a m k p.1 ^ 2 + ra a m l p.1 ^ 2) / |ra a m k p.1 * ra a m l p.1| < |ra a m k p.1| := (div_lt_iff₀ xy).2 c
      have n1 := ra_ne (m := m) (j := k) y.2; have n2 := ra_ne (m := m) (j := l) y.2
      have xy' : 0 < |ra a m k y.1 * ra a m l y.1| := abs_pos.2 (mul_ne_zero n1 n2)
      rw [i, div_lt_iff₀ xy'] at c'
      have eq2 : ra a m k q.1 ^ 2 * ra a m k p.1 ^ 2 = 1 := by rw [← mul_pow, e]; norm_num
      have c2 : (1 + ra a m k y.1 ^ 2 + ra a m l y.1 ^ 2) ^ 2 < ra a m k p.1 ^ 2 * (ra a m k y.1 ^ 2 * ra a m l y.1 ^ 2) := by
        have := pow_lt_pow_left₀ c' (by positivity) two_ne_zero
        rwa [mul_pow, sq_abs, sq_abs, mul_pow] at this
      have sl := sq_pos_of_ne_zero n2; have sk := sq_pos_of_ne_zero n1
      have d1 : 1 + ra a m l y.1 ^ 2 < ra a m k p.1 ^ 2 * ra a m k y.1 ^ 2 := by
        refine lt_of_mul_lt_mul_right ?_ sl.le
        nlinarith
      have px : 0 < ra a m k p.1 ^ 2 := by have := ra_ne (m := m) (j := k) p.2; positivity
      have d2 : ra a m k p.1 ^ 2 * (1 + ra a m l w.1 ^ 2) < ra a m k w.1 ^ 2 := by
        have := mul_lt_mul_of_pos_left d px
        rwa [show ra a m k p.1 ^ 2 * (ra a m k q.1 ^ 2 * ra a m k w.1 ^ 2) = (ra a m k q.1 ^ 2 * ra a m k p.1 ^ 2) * ra a m k w.1 ^ 2 by ring, eq2, one_mul] at this
      have pr : (1 + ra a m l y.1 ^ 2) * (1 + ra a m l w.1 ^ 2) < ra a m k y.1 ^ 2 * ra a m k w.1 ^ 2 := by
        have h1 := mul_lt_mul_of_pos_right d1 (show 0 < 1 + ra a m l w.1 ^ 2 by positivity)
        have h2 := mul_lt_mul_of_pos_left d2 sk
        nlinarith
      have : ra a m k y.1 ^ 2 * ra a m k w.1 ^ 2 = (1 + ra a m l y.1 * ra a m l w.1) ^ 2 := by
        rw [← mul_pow, show ra a m k y.1 * ra a m k w.1 = -(1 + ra a m l y.1 * ra a m l w.1) by linarith, neg_sq]
      rw [this] at pr
      nlinarith [sq_nonneg (ra a m l y.1 - ra a m l w.1)]
    refine ⟨fun v => v = s, fun v hv => ?_, fun v w hv hw => hv.trans hw.symm, fun s' z' y w h' t t' h1 h2 => Or.inl (un s' z' y w h' t t' h1 h2).1, Or.inr ⟨q, p, tq, tp, npq, small, fun σ => ⟨fun y hy => ?_, fun y w hy hw hA => ?_, fun v y hv hy hA => ?_, fun i s' y w t hs' si hb => ?_⟩⟩⟩
    · subst hv; exact ⟨ax, s0, z, ax', z0, sz, ⟨q, tq, hq⟩, p, tp, hp⟩
    · rcases hy with hy | hy
      exacts [P.reach_ty hy.reach tq, P.reach_ty hy.1 tp]
    · rcases hy with hy | hy <;> rcases hw with hw | hw
      · exact P.out_indep hy hw hA
      · exact cross w y hw.1 hy hA.symm
      · exact cross y w hy.1 hw hA
      · exact P.alt_indep (P.reach_ty hy.1 tp) (hy.1.symm.trans hw.1) (hy.2.trans hw.2.symm) hA
    · subst hv
      rcases hy with hy | hy
      · exact P.out_slot hy (P.single lk lm km ax s0 tq hq small hy.reach hA)
      · exact P.touch_once ax' ax z0 s0 sz.symm hy.1 tp hp hA
    · have L : Lab G S a i y.1 w.1 := ⟨s', hs', si, hb⟩
      have hyw : (H G S a).Adj y w := ⟨i, L⟩
      rcases split y t with r | r
      · have sg := P.sg_side y.2 w.2 t L
        by_cases g : Sg a m y.1 ↔ σ
        · exact Or.inr (Or.inl (Or.inr ⟨r, g⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨r.trans hyw.reachable, by tauto⟩))
      · by_cases c : Lab G S a l y.1 w.1 ∧ (y = q ∨ w = q)
        · left
          obtain ⟨⟨s1, hs1, s1', hb1⟩, c⟩ := c
          obtain rfl : s' = s1 := P.thin hb.2.2.ne hb.1.symm hb1.1.symm hb.2.1.symm hb1.2.1.symm
          have : G.Adj s' q.1 := by rcases c with rfl | rfl; exacts [hb.1, hb.2.1]
          exact P.blocker_eq ax hs1 s0 s1' q.2 hq this
        · rcases P.out_cover r hyw c with g | g
          exacts [Or.inr (Or.inl (Or.inl g)), Or.inr (Or.inr (Or.inl g))]
  · -- the sign against the contact of `z`
    have end' : ∀ w, ¬Lab G S a l p.1 w := fun w ⟨s', hs', s0', hb⟩ => zS (P.blocker_eq ax' hs' z0 s0' p.2 hp hb.1 ▸ hs')
    have low : ∀ u : Ints a, (H G S a).Reachable p u → (Sg a m u.1 ↔ ¬Sg a m p.1) → 0 < ra a m k p.1 * ra a m k u.1 → |ra a m k u.1| ≤ |ra a m k p.1| → False := fun u r g h1 h2 =>
      c (P.low lk lm km tp r end' g h1 h2)
    have np := ra_ne (m := m) (j := k) p.2
    have cross : ∀ y w : Ints a, (H G S a).Reachable p y → (H G S a).Reachable q w → (Sg a m y.1 ↔ ¬Sg a m p.1) → (Sg a m w.1 ↔ ¬Sg a m p.1) → ¬G.Adj y.1 w.1 := fun y w hy hw gy gw h => by
      obtain ⟨neg, -, lt, -⟩ := P.perp_sign lk.symm km lm y.2 w.2 h (by tauto)
      have ee : |ra a m k q.1| * |ra a m k p.1| = 1 := by rw [← abs_mul, e]; norm_num
      have pp := abs_pos.2 np
      rw [abs_mul] at lt
      have ay := abs_nonneg (ra a m k y.1); have aw := abs_nonneg (ra a m k w.1)
      by_cases le : |ra a m k q.1 * ra a m k w.1| ≤ 1
      · have q1 := P.slot_eq lk.symm km lm hw tq le
        rw [← q1] at neg lt
        refine low y hy gy ?_ ?_
        · by_contra k'; push Not at k'
          have : 0 ≤ (ra a m k y.1 * ra a m k q.1) * (ra a m k p.1 * ra a m k p.1) := by
            rw [show (ra a m k y.1 * ra a m k q.1) * (ra a m k p.1 * ra a m k p.1) = (ra a m k q.1 * ra a m k p.1) * (ra a m k p.1 * ra a m k y.1) by ring, e]; linarith
          exact absurd (mul_neg_of_neg_of_pos neg (mul_self_pos.2 np)) (not_lt.2 this)
        · nlinarith
      · push Not at le
        rw [abs_mul] at le
        have big : |ra a m k p.1| ≤ |ra a m k w.1| := by nlinarith
        have l1 : |ra a m k p.1 * ra a m k y.1| ≤ 1 := by rw [abs_mul]; nlinarith
        have := P.slot_eq lk.symm km lm hy tp l1
        exact low y hy gy (by rw [← this]; exact mul_self_pos.2 np) (by rw [this])
    refine ⟨fun v => v = z, fun v hv => ?_, fun v w hv hw => hv.trans hw.symm, fun s' z' y w h' t t' h1 h2 => Or.inr (un s' z' y w h' t t' h1 h2).2, Or.inl ⟨¬Sg a m p.1, fun _ hy => hy.1, fun y w hy hw hA => ?_, fun v y hv hy hA => ?_, fun i s' y w t hs' si hb => ?_⟩⟩
    · subst hv; exact ⟨ax', z0, s, ax, s0, sz.symm, ⟨p, tp, hp⟩, q, tq, hq⟩
    · rcases split y hy.1 with r | r <;> rcases split w hw.1 with r' | r'
      · exact P.alt_indep hy.1 (r.symm.trans r') (by tauto) hA
      · exact cross y w r r' hy.2 hw.2 hA
      · exact cross w y r' r hw.2 hy.2 hA.symm
      · exact P.alt_indep hy.1 (r.symm.trans r') (by tauto) hA
    · subst hv
      have r := (split y hy.1).resolve_right fun r => P.touch_once ax ax' s0 z0 sz r tq hq hA
      have := P.contact_same lk lm km ax' z0 p.2 y.2 hp hA
      exact low y r hy.2 (by rw [← this]; exact mul_self_pos.2 np) (by rw [this])
    · have L : Lab G S a i y.1 w.1 := ⟨s', hs', si, hb⟩
      have sg := P.sg_side y.2 w.2 t L; have tw := (P.lab_ty y.2 L t).2
      by_cases g : Sg a m y.1 ↔ ¬Sg a m p.1
      · exact Or.inr (Or.inl ⟨t, g⟩)
      · exact Or.inr (Or.inr ⟨tw, by tauto⟩)

/-! ### Old pairs -/

/-- The member of an old pair outside `S` has a typed contact. -/
theorem Pl.old_mate (D : Deg G) {i : Fin 3} {s z : V} (h : Old G F S a i s z) : ∃ (u : Ints a) (t : Fin 3), Ty a b t u.1 ∧ t ≠ i ∧ G.Adj z u.1 := by
  obtain ⟨ax, ax', sz⟩ := Old.ax P h
  obtain ⟨u, hu⟩ := P.touch D ax' h.2.2.2.1
  by_cases uu : Un a b u.1
  · exfalso
    obtain ⟨w, l, s', hs', s0', hb'⟩ := P.has_side u
    have := P.un_blocker uu hs' s0' hb' ax' h.2.2.2.1 hu
    exact P.T.fail.indep s h.1 s' hs' (this ▸ sz)
  · unfold Un at uu; push Not at uu
    obtain ⟨t, ht⟩ := uu
    exact ⟨u, t, ht, P.contact_ty ax' h.2.2.2.1 u.2 ht hu, hu⟩

/-- The member in `S` has a typed contact or is the blocker of an untyped side. -/
theorem Pl.old_choice (D : Deg G) {i : Fin 3} {s z : V} (h : Old G F S a i s z) : (∃ (u : Ints a) (t : Fin 3), Ty a b t u.1 ∧ t ≠ i ∧ G.Adj s u.1) ∨ ∃ u w : Ints a, Un a b u.1 ∧ Base G s u.1 w.1 := by
  obtain ⟨ax, ax', sz⟩ := Old.ax P h
  obtain ⟨u, hu⟩ := P.touch D ax h.2.2.1
  by_cases uu : Un a b u.1
  · right
    obtain ⟨w, l, s', hs', s0', hb'⟩ := P.has_side u
    have := P.un_blocker uu hs' s0' hb' ax h.2.2.1 hu
    exact ⟨u, w, uu, this ▸ hb'⟩
  · unfold Un at uu; push Not at uu
    obtain ⟨t, ht⟩ := uu
    exact Or.inl ⟨u, t, ht, P.contact_ty ax h.2.2.1 u.2 ht hu, hu⟩

omit [Fintype V] in
/-- The side at an untyped interior is the only one. -/
theorem Pl.un_unique {g i : Fin 3} {s0 s : V} {y0 z0 y w : Ints a} (u : Un a b y0.1) (hs0 : s0 ∈ S) (s00 : a s0 g = 0) (hb0 : Base G s0 y0.1 z0.1) (hy : y = y0 ∨ y = z0) (hs : s ∈ S) (si : a s i = 0) (hb : Base G s y.1 w.1) :
    s = s0 ∧ ((y = y0 ∧ w = z0) ∨ (y = z0 ∧ w = y0)) := by
  have L0 : Lab G S a g y0.1 z0.1 := ⟨s0, hs0, s00, hb0⟩
  have ax : ∀ j, s ≠ F j := fun j => (P.T.out hs j).symm
  rcases hy with rfl | rfl
  · have e := P.un_blocker u hs0 s00 hb0 ax si hb.1
    subst e
    exact ⟨rfl, Or.inl ⟨rfl, Subtype.ext (P.lab_unique y.2 ⟨s, hs, s00, hb⟩ L0)⟩⟩
  · have hb0' : Base G s0 y.1 y0.1 := ⟨hb0.2.1, hb0.1, hb0.2.2.symm⟩
    have e := P.un_blocker (P.un_other u L0) hs0 s00 hb0' ax si hb.1
    subst e
    exact ⟨rfl, Or.inr ⟨rfl, Subtype.ext (P.lab_unique y.2 ⟨s, hs, s00, hb⟩ L0.symm)⟩⟩

end

end MissingSignPaths
