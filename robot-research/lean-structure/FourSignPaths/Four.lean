import FourSignPaths.Arms

/-! # At least four paths (math-model 107q, sections 3 to 5) -/

open OneFailure FieldRecovered
open scoped Classical

namespace MissingSignPaths

variable {V : Type} [Fintype V] {G : SimpleGraph V} {F : Fin 3 → V} {S : Set V} {a b : V → Fin 3 → ℝ}

/-- **An arrow** from type `m` to type `n`: a plane ray with a contact of type `m` that has two slots at type `n`. -/
def Arrow (G : SimpleGraph V) (F : Fin 3 → V) (S : Set V) (a b : V → Fin 3 → ℝ) (m n : Fin 3) : Prop :=
  ∃ l v, l ≠ m ∧ l ≠ n ∧ (∀ j, v ≠ F j) ∧ a v l = 0 ∧ (∃ u : Ints a, Ty a b m u.1 ∧ G.Adj v u.1) ∧
    ∃ w w' : Ints a, Ty a b n w.1 ∧ Ty a b n w'.1 ∧ G.Adj v w.1 ∧ G.Adj v w'.1 ∧ ¬(w' = w ∨ Lab G S a l w.1 w'.1)

section
variable (P : Pl G F S a b)
include P

omit [Fintype V] in
theorem Pl.plane_diff {i i' : Fin 3} {v w : V} (ax : ∀ j, v ≠ F j) (ax' : ∀ j, w ≠ F j) (v0 : a v i = 0) (w0 : a w i' = 0) (n : i ≠ i') : ¬G.Adj v w := fun h => by
  obtain ⟨k, ik, ik'⟩ := third3 i i' n
  have e := (P.T.A.adj _ _ h.ne).1 h
  rw [dt3 _ _ n ik ik', v0, w0, zero_mul, mul_zero, zero_add, zero_add] at e
  exact mul_ne_zero (P.side ax ik v0) (P.side ax' ik' w0) e

omit [Fintype V] in
theorem Pl.ax_plane {i j : Fin 3} {v : V} (ax : ∀ j, v ≠ F j) (v0 : a v i = 0) (h : G.Adj (F j) v) : j = i := by
  by_contra n
  exact P.side ax (Ne.symm n) v0 ((P.adjF (ax j).symm).1 h)

omit [Fintype V] in
theorem Pl.ax_int {j : Fin 3} (y : Ints a) : ¬G.Adj (F j) y.1 := fun h => y.2 j ((P.adjF (P.int_ne y.2 j).symm).1 h)

/-- **One path of each type, and no arrow out of the type `m`.** -/
theorem Pl.center (D : Deg G) (m : Fin 3) (typed : ∀ y : Ints a, ∃ t, Ty a b t y.1) (uni : ∀ t (y z : Ints a), Ty a b t y.1 → Ty a b t z.1 → (H G S a).Reachable y z) (rep : ∀ t, ∃ y : Ints a, Ty a b t y.1)
    (no : ∀ n, n ≠ m → ¬Arrow G F S a b m n) : False := by
  let N : V → Prop := fun v => (∀ j, v ≠ F j) ∧ (∃ i, a v i = 0) ∧ ∃ u : Ints a, Ty a b m u.1 ∧ G.Adj v u.1
  have arms : ∀ n, n ≠ m → ∃ T : Ints a → Prop, (∀ w, T w → Ty a b n w.1) ∧ (∀ w w', T w → T w' → ¬G.Adj w.1 w'.1) ∧ (∀ v w, N v → T w → ¬G.Adj v w.1) ∧
      ∀ i s (w w' : Ints a), Ty a b n w.1 → s ∈ S → a s i = 0 → Base G s w.1 w'.1 → N s ∨ T w ∨ T w' := fun n nm => by
    obtain ⟨l, ml, nl⟩ := third3 m n nm.symm
    obtain ⟨y0, t0⟩ := rep n
    have pl : ∀ v (w : Ints a), N v → Ty a b n w.1 → G.Adj v w.1 → a v l = 0 := fun v w hv t h => by
      obtain ⟨ax, ⟨i, v0⟩, u, tu, hu⟩ := hv
      have h1 := P.contact_ty ax v0 w.2 t h; have h2 := P.contact_ty ax v0 u.2 tu hu
      have : ∀ m n l i : Fin 3, n ≠ m → m ≠ l → n ≠ l → n ≠ i → m ≠ i → i = l := by decide
      exact this m n l i nm ml nl h1 h2 ▸ v0
    obtain ⟨T, h1, h2, h3, h4⟩ := P.arm (l := l) t0 (fun v => N v ∧ a v l = 0) (fun v h => ⟨h.1.1, h.2⟩) (fun v v' w w' hv hv' r r' h h' => by
        obtain ⟨⟨ax, -, u, tu, hu⟩, v0⟩ := hv; obtain ⟨⟨ax', -, u', tu', hu'⟩, v0'⟩ := hv'
        have e := P.recip nl.symm ml.symm nm ax v0 u.2 w.2 hu h; have e' := P.recip nl.symm ml.symm nm ax' v0' u'.2 w'.2 hu' h'
        by_cases le : |ra a m n u.1 * ra a m n u'.1| ≤ 1
        · exact P.normal_eq nl.symm ml.symm nm ax ax' v0 v0' u.2 u'.2 hu hu' (P.slot_eq nl nm ml.symm (uni m _ _ tu tu') tu le)
        · push Not at le
          have pr : |ra a m n u.1 * ra a m n u'.1| * |ra a n m w.1 * ra a n m w'.1| = 1 := by
            rw [← abs_mul, show ra a m n u.1 * ra a m n u'.1 * (ra a n m w.1 * ra a n m w'.1) = (ra a m n u.1 * ra a n m w.1) * (ra a m n u'.1 * ra a n m w'.1) by ring, e, e']; norm_num
          have le' : |ra a n m w.1 * ra a n m w'.1| ≤ 1 := by by_contra q; push Not at q; nlinarith
          exact P.normal_eq ml.symm nl.symm nm.symm ax ax' v0 v0' w.2 w'.2 h h' (P.slot_eq ml nm.symm nl.symm (r.symm.trans r') (P.reach_ty r t0) le'))
      fun v w w' hv r r' h h' => by
        by_contra q
        exact no n nm ⟨l, v, ml.symm, nl.symm, hv.1.1, hv.2, hv.1.2.2, w, w', P.reach_ty r t0, P.reach_ty r' t0, h, h', q⟩
    refine ⟨T, fun w h => P.reach_ty (h1 w h) t0, h2, fun v w hv hw k => h3 v w ⟨hv, pl v w hv (P.reach_ty (h1 w hw) t0) k⟩ hw k, fun i s w w' t hs s0 hb => ?_⟩
    rcases h4 i s w w' (uni n _ _ t0 t) hs s0 hb with h | h
    exacts [Or.inl h.1, Or.inr h]
  choose T T1 T2 T3 T4 using arms
  let J : V → Prop := fun v => v = F m ∨ N v ∨ ∃ (y : Ints a) (n : Fin 3) (nm : n ≠ m), v = y.1 ∧ T n nm y
  have nm' : ∀ v, N v → ¬G.Adj (F m) v := fun v ⟨ax, ⟨i, v0⟩, u, tu, hu⟩ h => P.contact_ty ax v0 u.2 tu hu (P.ax_plane ax v0 h)
  refine P.select J (fun v w hv hw k => ?_) ⟨m, Or.inl rfl⟩ (fun l s z h => ?_) fun i s y z hs s0 hb => ?_
  · rcases hv with rfl | hv | ⟨y, n, nm, rfl, hv⟩ <;> rcases hw with rfl | hw | ⟨z, n', nm1, rfl, hw⟩
    · exact k.ne rfl
    · exact nm' _ hw k
    · exact P.ax_int z k
    · exact nm' _ hv k.symm
    · obtain ⟨ax, ⟨i, v0⟩, u, tu, hu⟩ := hv; obtain ⟨ax', ⟨i', v0'⟩, u', tu', hu'⟩ := hw
      by_cases e : i = i'
      · subst e; exact P.touch_once ax ax' v0 v0' k (uni m _ _ tu tu') tu hu hu'
      · exact P.plane_diff ax ax' v0 v0' e k
    · exact T3 _ _ _ _ hv hw k
    · exact P.ax_int y k.symm
    · exact T3 _ _ _ _ hw hv k.symm
    · by_cases e : n = n'
      · subst e; exact T2 _ _ _ _ hv hw k
      · exact P.no_mixed y.2 z.2 (T1 _ _ _ hv) (T1 _ _ _ hw) e k
  · by_cases lm : l = m
    · exact Or.inl (Or.inl (by rw [lm]))
    obtain ⟨ax, ax', sz⟩ := Old.ax P h
    obtain ⟨y, hy⟩ := P.touch D ax h.2.2.1; obtain ⟨y', hy'⟩ := P.touch D ax' h.2.2.2.1
    obtain ⟨t, ty⟩ := typed y; obtain ⟨t', ty'⟩ := typed y'
    have n1 := P.contact_ty ax h.2.2.1 y.2 ty hy; have n2 := P.contact_ty ax' h.2.2.2.1 y'.2 ty' hy'
    by_cases e : t = m
    · subst e; exact Or.inr (Or.inl (Or.inr (Or.inl ⟨ax, ⟨l, h.2.2.1⟩, y, ty, hy⟩)))
    by_cases e' : t' = m
    · subst e'; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ax', ⟨l, h.2.2.2.1⟩, y', ty', hy'⟩)))
    have : ∀ t t' l m : Fin 3, t ≠ l → t' ≠ l → t ≠ m → t' ≠ m → l ≠ m → t = t' := by decide
    have := this t t' l m n1 n2 e e' lm
    subst this
    exact (P.touch_once ax ax' h.2.2.1 h.2.2.2.1 sz (uni t _ _ ty ty') ty hy hy').elim
  · obtain ⟨t, ty⟩ := typed y
    by_cases e : t = m
    · subst e; exact Or.inl (Or.inr (Or.inl ⟨fun j => (P.T.out hs j).symm, ⟨i, s0⟩, y, ty, hb.1⟩))
    · rcases T4 t e i s y z ty hs s0 hb with h | h | h
      exacts [Or.inl (Or.inr (Or.inl h)), Or.inr (Or.inl (Or.inr (Or.inr ⟨y, t, e, rfl, h⟩))), Or.inr (Or.inr (Or.inr (Or.inr ⟨z, t, e, rfl, h⟩)))]

/-- **A path with an arrow in has no arrow out.** -/
theorem Pl.arrows (uni : ∀ t (y z : Ints a), Ty a b t y.1 → Ty a b t z.1 → (H G S a).Reachable y z) {n m n' : Fin 3} (h : Arrow G F S a b n m) (h' : Arrow G F S a b m n') (nm : n ≠ m) (nm' : n' ≠ m) : False := by
  obtain ⟨l, v, ln, lm, ax, v0, ⟨y, ty, hy⟩, w, w', tw, tw', hw, hw', q⟩ := h
  obtain ⟨l', v', lm', ln', ax', v0', ⟨u, tu, hu⟩, z, z', tz, tz', hz, hz', q'⟩ := h'
  have g := P.rep ln lm nm ax v0 tw (uni m _ _ tw tw') hw hw' q (uni m _ _ tw tu)
  -- repeated values are greater than one
  have gt : ∀ {l k m : Fin 3} (lk : l ≠ k) (lm : l ≠ m) (km : k ≠ m) {v : V} {w w' : Ints a}, (∀ j, v ≠ F j) → a v l = 0 → Ty a b m w.1 → Ty a b m w'.1 → G.Adj v w.1 → G.Adj v w'.1 → ¬(w' = w ∨ Lab G S a l w.1 w'.1) → 1 < |ra a m k w.1| :=
    fun {l k m} lk lm km {v w w'} ax v0 t t' h h' q => by
      by_contra k; push Not at k; exact q (P.single lk lm km ax v0 t h k (uni _ _ _ t t') h')
  have c : ∀ l n m l' n' : Fin 3, l ≠ n → l ≠ m → n ≠ m → l' ≠ m → l' ≠ n' → n' ≠ m → (n' = n ∧ l' = l) ∨ (n' = l ∧ l' = n) := by decide
  rcases c l n m l' n' ln lm nm lm' ln' nm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have g1 := gt ln lm nm ax v0 tw tw' hw hw' q
    have g2 := gt lm ln nm.symm ax' v0' tz tz' hz hz' q'
    have e1 := P.recip ln lm nm ax v0 w.2 y.2 hw hy; have e2 := P.recip ln lm nm ax' v0' u.2 z.2 hu hz
    have pr : |ra a m n' w.1 * ra a m n' u.1| * |ra a n' m y.1 * ra a n' m z.1| = 1 := by
      rw [← abs_mul, show ra a m n' w.1 * ra a m n' u.1 * (ra a n' m y.1 * ra a n' m z.1) = (ra a m n' w.1 * ra a n' m y.1) * (ra a m n' u.1 * ra a n' m z.1) by ring, e1, e2]; norm_num
    have f1 : |ra a m n' w.1| * |ra a n' m y.1| = 1 := by rw [← abs_mul, e1, abs_one]
    have f2 : |ra a m n' u.1| * |ra a n' m z.1| = 1 := by rw [← abs_mul, e2, abs_one]
    have ay := abs_nonneg (ra a n' m y.1); have au := abs_nonneg (ra a m n' u.1)
    have k1 : |ra a n' m y.1| < 1 := by by_contra k; push Not at k; nlinarith
    have k2 : |ra a m n' u.1| < 1 := by by_contra k; push Not at k; nlinarith
    by_cases le : |ra a m n' w.1 * ra a m n' u.1| ≤ 1
    · rw [P.slot_eq ln.symm nm lm (uni m _ _ tw tu) tw le] at g1; linarith
    · push Not at le
      have le' : |ra a n' m y.1 * ra a n' m z.1| ≤ 1 := by by_contra q; push Not at q; nlinarith
      rw [← P.slot_eq lm.symm nm.symm ln (uni n' _ _ ty tz) ty le'] at g2; linarith
  · have g2 := gt lm' ln' lm.symm ax' v0' tz tz' hz hz' q'
    have e := P.recip ln' lm' lm ax' v0' u.2 z.2 hu hz
    have f : |ra a m n' u.1| * |ra a n' m z.1| = 1 := by rw [← abs_mul, e, abs_one]
    nlinarith

omit [Fintype V] in
/-- `(1 + x² + y²) / |x y|` is constant on a path. -/
theorem Pl.const {l k m : Fin 3} (lk : l ≠ k) (lm : l ≠ m) (km : k ≠ m) {y z : Ints a} (t : Ty a b m y.1) (r : (H G S a).Reachable y z) :
    (1 + ra a m k y.1 ^ 2 + ra a m l y.1 ^ 2) / |ra a m k y.1 * ra a m l y.1| = (1 + ra a m k z.1 ^ 2 + ra a m l z.1 ^ 2) / |ra a m k z.1 * ra a m l z.1| := by
  have alg : ∀ x x' y : ℝ, x ≠ 0 → x' ≠ 0 → y ≠ 0 → x * x' = -(1 + y ^ 2) → (1 + x ^ 2 + y ^ 2) / |x * y| = (1 + x' ^ 2 + y ^ 2) / |x' * y| := fun x x' y h h' hy e => by
    have e' : |x| * |x'| = 1 + y ^ 2 := by rw [← abs_mul, e, abs_neg, abs_of_pos (by positivity)]
    have p := abs_pos.2 h; have p' := abs_pos.2 h'; have q := abs_pos.2 hy
    rw [abs_mul, abs_mul, div_eq_div_iff (by positivity) (by positivity), ← sq_abs x, ← sq_abs x']
    linear_combination (|x'| * |y| - |x| * |y|) * (-1) * e'
  obtain ⟨p⟩ := r
  induction p with
  | nil => rfl
  | cons h p ih =>
    obtain ⟨i, hi⟩ := h
    have ty := P.lab_ty (Subtype.prop _) hi t
    rw [← ih ty.2]
    rcases all3 lk lm km i with rfl | rfl | rfl
    · obtain ⟨e1, e2⟩ := P.side_alg lk lm km (Subtype.prop _) (Subtype.prop _) hi
      have := alg _ _ _ (ra_ne (Subtype.prop _)) (ra_ne (Subtype.prop _)) (ra_ne (Subtype.prop _)) e2
      change ra a m k _ = ra a m k _ at e1
      rw [e1, mul_comm (ra a m k _), mul_comm (ra a m k _), add_right_comm, this, add_right_comm]
    · obtain ⟨e1, e2⟩ := P.side_alg lk.symm km lm (Subtype.prop _) (Subtype.prop _) hi
      have := alg _ _ _ (ra_ne (Subtype.prop _)) (ra_ne (Subtype.prop _)) (ra_ne (Subtype.prop _)) e2
      change ra a m l _ = ra a m l _ at e1
      rw [e1]; exact this
    · exact absurd rfl ty.1

omit [Fintype V] in
/-- **The case `a ≤ exp t`**: a vertex of the other sign with a ratio of the same sign and at most the same size. -/
theorem Pl.low {l k m : Fin 3} (lk : l ≠ k) (lm : l ≠ m) (km : k ≠ m) {p u : Ints a} (t : Ty a b m p.1) (r : (H G S a).Reachable p u) (no : ∀ w, ¬Lab G S a l p.1 w) (s : Sg a m u.1 ↔ ¬Sg a m p.1)
    (pos : 0 < ra a m k p.1 * ra a m k u.1) (le : |ra a m k u.1| ≤ |ra a m k p.1|) : 1 + ra a m k p.1 ^ 2 + ra a m l p.1 ^ 2 < |ra a m k p.1| * |ra a m k p.1 * ra a m l p.1| := by
  obtain ⟨q, hq⟩ := r.exists_isPath
  have q0 : 0 < q.length := Nat.pos_of_ne_zero fun e => by have := SimpleGraph.Walk.eq_of_length_eq_zero e; subst this; tauto
  obtain ⟨i, hi⟩ := q.adj_getVert_succ q0
  have t0 : Ty a b m (q.getVert 0).1 := by rw [q.getVert_zero]; exact t
  have im := (P.lab_ty (q.getVert 0).2 hi t0).1
  have ik : i = k := by
    rcases all3 lk lm km i with rfl | rfl | rfl
    · rw [q.getVert_zero] at hi; exact absurd hi (no _)
    · rfl
    · exact absurd rfl im
  subst ik
  have A := P.path_alt lk.symm km lm q hq t fun _ => hi
  have o : q.length % 2 = 1 := by
    by_contra n
    have sg := (Alt.sign A (i := 0) q.length (by omega)).1 (by omega)
    simp only [Nat.zero_add, q.getVert_zero, q.getVert_length] at sg
    rw [sg_iff lk.symm km lm u.2, sg_iff lk.symm km lm p.2] at s
    have sg : 0 < ra a m i p.1 * ra a m l p.1 * (ra a m i u.1 * ra a m l u.1) := sg
    by_cases c : 0 < ra a m i p.1 * ra a m l p.1
    · exact s.1 ((mul_pos_iff_of_pos_left c).1 sg) c
    · have := s.2 c; exact absurd sg (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 c) this.le))
  have := Alt.low A o (by simpa [ra] using pos) (by simpa [ra] using le)
  simpa [ra] using this

/-- **One path of each type is impossible.** -/
theorem Pl.no_each (D : Deg G) (typed : ∀ y : Ints a, ∃ t, Ty a b t y.1) (uni : ∀ t (y z : Ints a), Ty a b t y.1 → Ty a b t z.1 → (H G S a).Reachable y z) (rep : ∀ t, ∃ y : Ints a, Ty a b t y.1) : False := by
  by_cases h : ∃ n m, n ≠ m ∧ Arrow G F S a b n m
  · obtain ⟨n, m, nm, h⟩ := h
    exact P.center D m typed uni rep fun n' nm' h' => P.arrows uni h h' nm nm'
  · push Not at h
    exact P.center D 0 typed uni rep fun n n0 => h 0 n n0.symm

end

end MissingSignPaths
