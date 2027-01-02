import FourSignPaths.Four

/-! # Two paths of one type, an untyped side, and the theorem (math-model 107q, sections 4 and 5) -/

open OneFailure FieldRecovered
open scoped Classical

namespace MissingSignPaths

variable {V : Type} [Fintype V] {G : SimpleGraph V} {F : Fin 3 → V} {S : Set V} {a b : V → Fin 3 → ℝ}

section
variable (P : Pl G F S a b)
include P

omit [Fintype V] in
/-- The alternation by a sign on one path. -/
theorem Pl.alt_indep {m : Fin 3} {y z : Ints a} (t : Ty a b m y.1) (r : (H G S a).Reachable y z) (s : Sg a m y.1 ↔ Sg a m z.1) : ¬G.Adj y.1 z.1 := fun k => by
  obtain ⟨i, hi⟩ := P.induced r k
  have := P.sg_side y.2 z.2 t hi; tauto

/-- **Paths of two types `l` and `m` only, one of type `l`** and at most two of type `m`. -/
theorem Pl.no_two (D : Deg G) {l k m : Fin 3} (lk : l ≠ k) (lm : l ≠ m) (km : k ≠ m) (typed : ∀ y : Ints a, Ty a b l y.1 ∨ Ty a b m y.1) (uni : ∀ y z : Ints a, Ty a b l y.1 → Ty a b l z.1 → (H G S a).Reachable y z)
    (two : ∀ y1 y2 y3 : Ints a, Ty a b m y1.1 → Ty a b m y2.1 → Ty a b m y3.1 → (H G S a).Reachable y1 y2 ∨ (H G S a).Reachable y1 y3 ∨ (H G S a).Reachable y2 y3)
    (four : ∀ i, (∀ l s z, Old G F S a l s z → l = i) → False) : False := by
  -- the old pairs outside the plane `k`
  have cont : ∀ {v : V} {y : Ints a}, (∀ j, v ≠ F j) → a v l = 0 → G.Adj v y.1 → Ty a b m y.1 := fun {v y} ax v0 h => (typed y).resolve_left fun t => P.contact_ty ax v0 y.2 t h rfl
  have old : ∀ l' s z, Old G F S a l' s z → l' = k ∨ l' = l := fun l' s z h => by
    rcases all3 lk lm km l' with rfl | rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exfalso
      obtain ⟨ax, ax', sz⟩ := Old.ax P h
      obtain ⟨y, hy⟩ := P.touch D ax h.2.2.1; obtain ⟨y', hy'⟩ := P.touch D ax' h.2.2.2.1
      have t := (typed y).resolve_right fun t => P.contact_ty ax h.2.2.1 y.2 t hy rfl
      have t' := (typed y').resolve_right fun t => P.contact_ty ax' h.2.2.2.1 y'.2 t hy' rfl
      exact P.touch_once ax ax' h.2.2.1 h.2.2.2.1 sz (uni _ _ t t') t hy hy'
  obtain ⟨s, z, h⟩ : ∃ s z, Old G F S a l s z := by
    by_contra no; push Not at no
    exact four k fun l' s z h => (old l' s z h).resolve_right fun e => no s z (e ▸ h)
  obtain ⟨ax, ax', sz⟩ := Old.ax P h
  have s0 := h.2.2.1; have z0 := h.2.2.2.1
  obtain ⟨q, hq⟩ := P.touch D ax s0; obtain ⟨p, hp⟩ := P.touch D ax' z0
  have tq := cont ax s0 hq; have tp := cont ax' z0 hp
  have npq : ¬(H G S a).Reachable p q := fun r => P.touch_once ax' ax z0 s0 sz.symm r tp hp hq
  have split : ∀ u : Ints a, Ty a b m u.1 → (H G S a).Reachable p u ∨ (H G S a).Reachable q u := fun u t => by have := two p q u tp tq t; tauto
  have zS : z ∉ S := fun hz => P.T.fail.indep s h.1 z hz sz
  have un : ∀ s' z', Old G F S a l s' z' → s' = s ∧ z' = z := fun s' z' h' => by
    obtain ⟨bx, bx', sz'⟩ := Old.ax P h'
    obtain ⟨y, hy⟩ := P.touch D bx h'.2.2.1; obtain ⟨y', hy'⟩ := P.touch D bx' h'.2.2.2.1
    have t := cont bx h'.2.2.1 hy; have t' := cont bx' h'.2.2.2.1 hy'
    have n : ¬(H G S a).Reachable y y' := fun r => P.touch_once bx bx' h'.2.2.1 h'.2.2.2.1 sz' r t hy hy'
    rcases split y t with r | r
    · have r' := (split y' t').resolve_left fun r' => n (r.symm.trans r')
      have := (P.pair_once ax ax' bx' bx s0 z0 h'.2.2.2.1 h'.2.2.1 sz sz'.symm r' r tq tp hq hp hy' hy).2
      exact absurd (this ▸ h'.1) zS
    · have r' := (split y' t').resolve_right fun r' => n (r.symm.trans r')
      have := P.pair_once ax ax' bx bx' s0 z0 h'.2.2.1 h'.2.2.2.1 sz sz' r r' tq tp hq hp hy hy'
      exact ⟨this.1.symm, this.2.symm⟩
  have e := P.contact_perp lk lm km ax ax' s0 z0 sz q.2 p.2 hq hp
  have kn : ∀ {v : V}, (∀ j, v ≠ F j) → a v l = 0 → ¬G.Adj (F k) v := fun bx v0 h => lk (P.ax_plane bx v0 h).symm
  have clash : ∀ {v : V} {y : Ints a}, (∀ j, v ≠ F j) → a v l = 0 → Ty a b l y.1 → ¬G.Adj v y.1 := fun bx v0 t h => P.contact_ty bx v0 (Subtype.prop _) t h rfl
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
    let J : V → Prop := fun v => v = F k ∨ v = s ∨ ∃ y : Ints a, v = y.1 ∧ ((Ty a b l y.1 ∧ Sg a l y.1) ∨ ((H G S a).Reachable p y ∧ Sg a m y.1) ∨ Out G S a q l y)
    have sf : ∀ y : Ints a, ((Ty a b l y.1 ∧ Sg a l y.1) ∨ ((H G S a).Reachable p y ∧ Sg a m y.1) ∨ Out G S a q l y) → ¬G.Adj s y.1 := fun y hy h => by
      rcases hy with hy | hy | hy
      · exact clash ax s0 hy.1 h
      · exact P.touch_once ax' ax z0 s0 sz.symm hy.1 tp hp h
      · exact P.out_slot hy (P.single lk lm km ax s0 tq hq small hy.reach h)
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
      -- numbers only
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
    have tyq : ∀ {w}, Out G S a q l w → Ty a b m w.1 := fun hw => P.reach_ty hw.reach tq
    refine P.select J (fun v w hv hw hA => ?_) ⟨k, Or.inl rfl⟩ (fun l' s' z' h' => ?_) fun i s' y w hs' si hb => ?_
    · rcases hv with rfl | rfl | ⟨y, rfl, hy⟩ <;> rcases hw with rfl | rfl | ⟨w, rfl, hw⟩
      · exact hA.ne rfl
      · exact kn ax s0 hA
      · exact P.ax_int w hA
      · exact kn ax s0 hA.symm
      · exact hA.ne rfl
      · exact sf w hw hA
      · exact P.ax_int y hA.symm
      · exact sf y hy hA.symm
      · rcases hy with hy | hy | hy <;> rcases hw with hw | hw | hw
        · exact P.alt_indep hy.1 (uni _ _ hy.1 hw.1) (iff_of_true hy.2 hw.2) hA
        · exact P.no_mixed y.2 w.2 hy.1 (P.reach_ty hw.1 tp) lm hA
        · exact P.no_mixed y.2 w.2 hy.1 (tyq hw) lm hA
        · exact P.no_mixed y.2 w.2 (P.reach_ty hy.1 tp) hw.1 lm.symm hA
        · exact P.alt_indep (P.reach_ty hy.1 tp) (hy.1.symm.trans hw.1) (iff_of_true hy.2 hw.2) hA
        · exact cross y w hy.1 hw hA
        · exact P.no_mixed y.2 w.2 (tyq hy) hw.1 lm.symm hA
        · exact cross w y hw.1 hy hA.symm
        · exact P.out_indep hy hw hA
    · rcases old l' s' z' h' with rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl (Or.inr (Or.inl (un _ _ h').1)))
    · have L : Lab G S a i y.1 w.1 := ⟨s', hs', si, hb⟩
      have hyw : (H G S a).Adj y w := ⟨i, L⟩
      rcases typed y with t | t
      · have sg := P.sg_side y.2 w.2 t L; have tw := (P.lab_ty y.2 L t).2
        by_cases g : Sg a l y.1
        · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨y, rfl, Or.inl ⟨t, g⟩⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨w, rfl, Or.inl ⟨tw, by tauto⟩⟩)))
      · rcases split y t with r | r
        · have sg := P.sg_side y.2 w.2 t L
          by_cases g : Sg a m y.1
          · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨y, rfl, Or.inr (Or.inl ⟨r, g⟩)⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨w, rfl, Or.inr (Or.inl ⟨r.trans hyw.reachable, by tauto⟩)⟩)))
        · by_cases c : Lab G S a l y.1 w.1 ∧ (y = q ∨ w = q)
          · left
            obtain ⟨⟨s1, hs1, s1', hb1⟩, c⟩ := c
            obtain rfl : s' = s1 := P.thin hb.2.2.ne hb.1.symm hb1.1.symm hb.2.1.symm hb1.2.1.symm
            have : G.Adj s' q.1 := by rcases c with rfl | rfl; exacts [hb.1, hb.2.1]
            exact Or.inr (Or.inl (P.blocker_eq ax hs1 s0 s1' q.2 hq this))
          · rcases P.out_cover r hyw c with g | g
            · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨y, rfl, Or.inr (Or.inr g)⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨w, rfl, Or.inr (Or.inr g)⟩)))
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
    let J : V → Prop := fun v => v = F k ∨ v = z ∨ ∃ y : Ints a, v = y.1 ∧ ((Ty a b l y.1 ∧ Sg a l y.1) ∨ (Ty a b m y.1 ∧ (Sg a m y.1 ↔ ¬Sg a m p.1)))
    have zf : ∀ y : Ints a, ((Ty a b l y.1 ∧ Sg a l y.1) ∨ (Ty a b m y.1 ∧ (Sg a m y.1 ↔ ¬Sg a m p.1))) → ¬G.Adj z y.1 := fun y hy h => by
      rcases hy with hy | hy
      · exact clash ax' z0 hy.1 h
      · have r := (split y hy.1).resolve_right fun r => P.touch_once ax ax' s0 z0 sz r tq hq h
        have := P.contact_same lk lm km ax' z0 p.2 y.2 hp h
        exact low y r hy.2 (by rw [← this]; exact mul_self_pos.2 np) (by rw [this])
    refine P.select J (fun v w hv hw hA => ?_) ⟨k, Or.inl rfl⟩ (fun l' s' z' h' => ?_) fun i s' y w hs' si hb => ?_
    · rcases hv with rfl | rfl | ⟨y, rfl, hy⟩ <;> rcases hw with rfl | rfl | ⟨w, rfl, hw⟩
      · exact hA.ne rfl
      · exact kn ax' z0 hA
      · exact P.ax_int w hA
      · exact kn ax' z0 hA.symm
      · exact hA.ne rfl
      · exact zf w hw hA
      · exact P.ax_int y hA.symm
      · exact zf y hy hA.symm
      · rcases hy with hy | hy <;> rcases hw with hw | hw
        · exact P.alt_indep hy.1 (uni _ _ hy.1 hw.1) (iff_of_true hy.2 hw.2) hA
        · exact P.no_mixed y.2 w.2 hy.1 hw.1 lm hA
        · exact P.no_mixed y.2 w.2 hy.1 hw.1 lm.symm hA
        · rcases split y hy.1 with r | r <;> rcases split w hw.1 with r' | r'
          · exact P.alt_indep hy.1 (r.symm.trans r') (by tauto) hA
          · exact cross y w r r' hy.2 hw.2 hA
          · exact cross w y r' r hw.2 hy.2 hA.symm
          · exact P.alt_indep hy.1 (r.symm.trans r') (by tauto) hA
    · rcases old l' s' z' h' with rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl (un _ _ h').2)))
    · right
      have L : Lab G S a i y.1 w.1 := ⟨s', hs', si, hb⟩
      rcases typed y with t | t
      · have sg := P.sg_side y.2 w.2 t L; have tw := (P.lab_ty y.2 L t).2
        by_cases g : Sg a l y.1
        · exact Or.inl (Or.inr (Or.inr ⟨y, rfl, Or.inl ⟨t, g⟩⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨w, rfl, Or.inl ⟨tw, by tauto⟩⟩))
      · have sg := P.sg_side y.2 w.2 t L; have tw := (P.lab_ty y.2 L t).2
        by_cases g : Sg a m y.1 ↔ ¬Sg a m p.1
        · exact Or.inl (Or.inr (Or.inr ⟨y, rfl, Or.inr ⟨t, g⟩⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨w, rfl, Or.inr ⟨tw, by tauto⟩⟩))

omit [Fintype V] in
/-- **An untyped interior has a typed neighbour**, of the type without the plane of its side. -/
theorem Pl.un_has (D : Deg G) {l : Fin 3} {y z : Ints a} (u : Un a b y.1) (h : Lab G S a l y.1 z.1) : ∃ w : Ints a, G.Adj y.1 w.1 ∧ w ≠ z := by
  have h' := h
  obtain ⟨s, hs, s0, hb⟩ := h
  obtain ⟨w, yw, ws, wz⟩ := D y.1 s z.1
  have hw : Int a w := fun i e => by
    have ax : ∀ j, w ≠ F j := fun j k => P.ax_int y (k ▸ yw.symm)
    obtain ⟨-, wz'⟩ := P.un_plane y.2 u h' ax e yw
    exact ws (P.thin hb.2.2.ne yw hb.1.symm wz'.symm hb.2.1.symm)
  exact ⟨⟨w, hw⟩, yw, fun k => wz (congrArg Subtype.val k)⟩

/-- **At least four paths.** -/
theorem Pl.four (D : Deg G) : 4 ≤ Fintype.card (H G S a).ConnectedComponent := by
  by_contra c
  have c3 : Fintype.card (H G S a).ConnectedComponent ≤ 3 := by omega
  have four : ∀ i, (∀ l s z, Old G F S a l s z → l = i) → False := fun i h => c (P.four_of_one i h)
  obtain ⟨y1, y2, m1, m2, n12, t1, t2⟩ := P.two_types
  by_cases ex : ∃ y : Ints a, Un a b y.1
  · obtain ⟨y, uy⟩ := ex
    have apart : ∀ {u w : Ints a} {m}, Un a b u.1 → Ty a b m w.1 → ¬(H G S a).Reachable u w := fun {u w m} h t r => h m (P.reach_ty r.symm t)
    have q12 := P.no_reach n12 t1 t2
    have only : ∀ w : Ints a, Un a b w.1 → (H G S a).Reachable y w := fun w uw => by
      have := reach4 c3 y w y1 y2
      have h1 := apart uy t1; have h2 := apart uy t2; have h3 := apart uw t1; have h4 := apart uw t2
      tauto
    have types : ∀ (w : Ints a) m, Ty a b m w.1 → (m = m1 ∧ (H G S a).Reachable y1 w) ∨ (m = m2 ∧ (H G S a).Reachable y2 w) := fun w m t => by
      have := reach4 c3 y w y1 y2
      have h1 := apart uy t1; have h2 := apart uy t2; have h3 := apart uy t
      have h4 : (H G S a).Reachable w y1 ∨ (H G S a).Reachable w y2 := by tauto
      rcases h4 with r | r
      · exact Or.inl ⟨P.ty_unique (P.reach_ty r t) t1, r.symm⟩
      · exact Or.inr ⟨P.ty_unique (P.reach_ty r t) t2, r.symm⟩
    obtain ⟨z, l, L⟩ := P.has_side y
    obtain ⟨w, yw, wz⟩ := P.un_has D uy L
    have tw : Ty a b l w.1 := by
      by_cases uw : Un a b w.1
      · exfalso
        rcases P.un_reach uy (only w uw) with e | ⟨i, hi⟩
        · exact yw.ne (congrArg Subtype.val e).symm
        · obtain ⟨s, hs, s0, hb⟩ := hi
          obtain rfl := (P.un_plane y.2 uy L (fun j => (P.T.out hs j).symm) s0 hb.1.symm).1
          exact wz (Subtype.ext (P.lab_unique y.2 ⟨s, hs, s0, hb⟩ L))
      · unfold Un at uw; push Not at uw
        obtain ⟨m, t⟩ := uw
        exact P.un_typed uy L w.2 t yw ▸ t
    -- the other type `n`
    obtain ⟨n, v, ln, tv, cl⟩ : ∃ (n : Fin 3) (v : Ints a), l ≠ n ∧ Ty a b n v.1 ∧ ∀ (w' : Ints a) m, Ty a b m w'.1 → (m = l ∧ (H G S a).Reachable w w') ∨ (m = n ∧ (H G S a).Reachable v w') := by
      rcases types w l tw with ⟨rfl, r⟩ | ⟨rfl, r⟩
      · exact ⟨m2, y2, n12, t2, fun w' m t => (types w' m t).imp_left fun h => ⟨h.1, r.symm.trans h.2⟩⟩
      · exact ⟨m1, y1, n12.symm, t1, fun w' m t => ((types w' m t).imp_right fun h => ⟨h.1, r.symm.trans h.2⟩).symm⟩
    obtain ⟨k, lk, nk⟩ := third3 l n ln
    obtain ⟨s, hs, s0, hb⟩ := L
    have L : Lab G S a l y.1 z.1 := ⟨s, hs, s0, hb⟩
    have ax : ∀ j, s ≠ F j := fun j => (P.T.out hs j).symm
    -- plane contacts of untyped interiors
    have unp : ∀ {v i} {u : Ints a}, Un a b u.1 → (∀ j, v ≠ F j) → a v i = 0 → G.Adj v u.1 → v = s := fun {v i u} uu bx v0 h => by
      rcases P.un_reach uy (only u uu) with e | ⟨j, hj⟩
      · subst e
        obtain ⟨-, h'⟩ := P.un_plane u.2 uu L bx v0 h.symm
        exact P.thin hb.2.2.ne h.symm hb.1.symm h'.symm hb.2.1.symm
      · obtain ⟨s', hs', s0', hb'⟩ := hj
        obtain rfl := (P.un_plane y.2 uy L (fun j => (P.T.out hs' j).symm) s0' hb'.1.symm).1
        obtain rfl : u = z := Subtype.ext (P.lab_unique y.2 ⟨s', hs', s0', hb'⟩ L)
        obtain ⟨-, h'⟩ := P.un_plane u.2 uu L.symm bx v0 h.symm
        exact P.thin hb.2.2.ne h'.symm hb.1.symm h.symm hb.2.1.symm
    -- a typed contact
    have cont : ∀ {v' i} {u : Ints a}, (∀ j, v' ≠ F j) → v' ≠ s → a v' i = 0 → G.Adj v' u.1 → (Ty a b l u.1 ∧ i ≠ l) ∨ (Ty a b n u.1 ∧ i ≠ n) := fun {v' i u} bx ns v0 h => by
      by_cases uu : Un a b u.1
      · exact absurd (unp uu bx v0 h) ns
      · unfold Un at uu; push Not at uu
        obtain ⟨t, ht⟩ := uu
        have g := P.contact_ty bx v0 u.2 ht h
        rcases cl u t ht with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [Or.inl ⟨ht, g.symm⟩, Or.inr ⟨ht, g.symm⟩]
    have uni : ∀ t (u u' : Ints a), Ty a b t u.1 → Ty a b t u'.1 → (H G S a).Reachable u u' := fun t u u' h h' => by
      rcases cl u t h with ⟨e, r⟩ | ⟨e, r⟩ <;> rcases cl u' t h' with ⟨e', r'⟩ | ⟨e', r'⟩
      · exact r.symm.trans r'
      · exact absurd (e.symm.trans e') ln
      · exact absurd (e'.symm.trans e) ln
      · exact r.symm.trans r'
    -- old pairs outside the plane `k` contain the blocker of the untyped side
    have old : ∀ i p q, Old G F S a i p q → i = k ∨ i = l ∧ (p = s ∨ q = s) := fun i p q h => by
      obtain ⟨bx, bx', pq⟩ := Old.ax P h
      obtain ⟨u, hu⟩ := P.touch D bx h.2.2.1; obtain ⟨u', hu'⟩ := P.touch D bx' h.2.2.2.1
      by_cases e : p = s ∨ q = s
      · rcases all3 ln lk nk i with rfl | rfl | rfl
        · exact Or.inr ⟨rfl, e⟩
        · exfalso
          rcases e with rfl | rfl
          · exact P.side ax ln s0 h.2.2.1
          · exact P.side ax ln s0 h.2.2.2.1
        · exact Or.inl rfl
      · rw [not_or] at e
        by_contra no
        rw [not_or] at no
        have c1 := cont bx e.1 h.2.2.1 hu; have c2 := cont bx' e.2 h.2.2.2.1 hu'
        have : ∃ t, Ty a b t u.1 ∧ Ty a b t u'.1 := by
          rcases all3 ln lk nk i with rfl | rfl | rfl
          · exact ⟨n, by tauto, by tauto⟩
          · exact ⟨l, by tauto, by tauto⟩
          · exact absurd rfl no.1
        obtain ⟨t, h1, h2⟩ := this
        exact P.touch_once bx bx' h.2.2.1 h.2.2.2.1 pq (uni t _ _ h1 h2) h1 hu hu'
    by_cases ho : ∀ i p q, Old G F S a i p q → i = k
    · exact four k ho
    push Not at ho
    obtain ⟨i, p, q, h, ik⟩ := ho
    obtain ⟨rfl, e⟩ := (old i p q h).resolve_left ik
    obtain ⟨bx, bx', pq⟩ := Old.ax P h
    -- the mate touches the path of type `n`
    obtain ⟨g, gx, g0, sg⟩ : ∃ g, (∀ j, g ≠ F j) ∧ a g i = 0 ∧ G.Adj s g := by
      rcases e with rfl | rfl; exacts [⟨q, bx', h.2.2.2.1, pq⟩, ⟨p, bx, h.2.2.1, pq.symm⟩]
    obtain ⟨u, hu⟩ := P.touch D gx g0
    have tu : Ty a b n u.1 := by have := cont gx sg.ne.symm g0 hu; tauto
    let J : V → Prop := fun v => v = F k ∨ v = s ∨ ∃ (y : Ints a) (t : Fin 3), v = y.1 ∧ Ty a b t y.1 ∧ Sg a t y.1
    have sf : ∀ (y : Ints a) t, Ty a b t y.1 → ¬G.Adj s y.1 := fun y t ty hA => by
      rcases cl y t ty with ⟨rfl, r⟩ | ⟨rfl, r⟩
      · exact P.contact_ty ax s0 y.2 ty hA rfl
      · exact P.touch_once gx ax g0 s0 sg.symm (uni _ _ _ tu ty) tu hu hA
    have ks : ¬G.Adj (F k) s := fun h => lk (P.ax_plane ax s0 h).symm
    refine P.select J (fun v w hv hw hA => ?_) ⟨k, Or.inl rfl⟩ (fun l' s' z' h' => ?_) fun i' s' y' w' hs' si hb' => ?_
    · rcases hv with rfl | rfl | ⟨y, t, rfl, ty, hy⟩ <;> rcases hw with rfl | rfl | ⟨w, t', rfl, tw', hw⟩
      · exact hA.ne rfl
      · exact ks hA
      · exact P.ax_int w hA
      · exact ks hA.symm
      · exact hA.ne rfl
      · exact sf w t' tw' hA
      · exact P.ax_int y hA.symm
      · exact sf y t ty hA.symm
      · by_cases e : t = t'
        · subst e; exact P.alt_indep ty (uni _ _ _ ty tw') (iff_of_true hy hw) hA
        · exact P.no_mixed y.2 w.2 ty tw' e hA
    · rcases old l' s' z' h' with rfl | ⟨-, rfl | rfl⟩
      exacts [Or.inl (Or.inl rfl), Or.inr (Or.inl (Or.inr (Or.inl rfl))), Or.inr (Or.inr (Or.inr (Or.inl rfl)))]
    · by_cases uy' : Un a b y'.1
      · exact Or.inl (Or.inr (Or.inl (unp uy' (fun j => (P.T.out hs' j).symm) si hb'.1)))
      · unfold Un at uy'; push Not at uy'
        obtain ⟨t, ty⟩ := uy'
        have L : Lab G S a i' y'.1 w'.1 := ⟨s', hs', si, hb'⟩
        have sg := P.sg_side y'.2 w'.2 ty L; have tw := (P.lab_ty y'.2 L ty).2
        by_cases g : Sg a t y'.1
        · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨y', t, rfl, ty, g⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨w', t, rfl, tw, by tauto⟩)))
  · push Not at ex
    have typed : ∀ y : Ints a, ∃ t, Ty a b t y.1 := fun y => by have := ex y; unfold Un at this; push Not at this; exact this
    obtain ⟨k, k1, k2⟩ := third3 m1 m2 n12
    by_cases e3 : ∃ y3 : Ints a, Ty a b k y3.1
    · obtain ⟨y3, t3⟩ := e3
      have rep : ∀ t, ∃ y : Ints a, Ty a b t y.1 := fun t => by rcases all3 n12 k1 k2 t with rfl | rfl | rfl; exacts [⟨y1, t1⟩, ⟨y2, t2⟩, ⟨y3, t3⟩]
      refine P.no_each D typed (fun t y z ty tz => ?_) rep
      obtain ⟨p, tp⟩ := rep (t + 1); obtain ⟨q, tq⟩ := rep (t + 2)
      have n1 := (by decide : ∀ t : Fin 3, t ≠ t + 1) t; have n2 := (by decide : ∀ t : Fin 3, t ≠ t + 2) t; have n3 := (by decide : ∀ t : Fin 3, t + 1 ≠ t + 2) t
      have := reach4 c3 y z p q
      have := P.no_reach n1 ty tp; have := P.no_reach n1 tz tp; have := P.no_reach n2 ty tq; have := P.no_reach n2 tz tq; have := P.no_reach n3 tp tq
      tauto
    · push Not at e3
      have ty12 : ∀ y : Ints a, Ty a b m1 y.1 ∨ Ty a b m2 y.1 := fun y => by
        obtain ⟨t, h⟩ := typed y
        rcases all3 n12 k1 k2 t with rfl | rfl | rfl; exacts [Or.inl h, Or.inr h, absurd h (e3 y)]
      by_cases one : ∀ y z : Ints a, Ty a b m1 y.1 → Ty a b m1 z.1 → (H G S a).Reachable y z
      · exact P.no_two D k1 n12 k2.symm ty12 one (P.two_of_three c3 m2) four
      · push Not at one
        obtain ⟨y, y', ty, ty', n⟩ := one
        refine P.no_two D k2 n12.symm k1.symm (fun y => (ty12 y).symm) (fun z z' tz tz' => ?_) (P.two_of_three c3 m1) four
        have := reach4 c3 y y' z z'
        have := P.no_reach n12 ty tz; have := P.no_reach n12 ty tz'; have := P.no_reach n12 ty' tz; have := P.no_reach n12 ty' tz'
        tauto

end

end MissingSignPaths
