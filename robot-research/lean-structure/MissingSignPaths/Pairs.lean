import MissingSignPaths.Count

/-! # Contacts with plane rays and two paths of one type (math-model 107p, sections 2 and 3) -/

open OneFailure FieldRecovered
open scoped Classical

namespace MissingSignPaths

variable {V : Type} {G : SimpleGraph V} {F : Fin 3 → V} {S : Set V} {a b : V → Fin 3 → ℝ}

/-- Every ray is at a right angle to at least three others. -/
def Deg (G : SimpleGraph V) : Prop := ∀ v p q, ∃ w, G.Adj v w ∧ w ≠ p ∧ w ≠ q

/-- It holds in ray-critical systems. -/
theorem deg_of_critical [Fintype V] {x : V → TriangleRules.E} (hc : OneCut.RayCritical x) : Deg (TriangleRules.orthGraph x) := by
  intro v p q
  by_contra no
  push Not at no
  obtain ⟨C, hC⟩ := AnyDeletion.exists_deletion hc v
  have only : ∀ w, (TriangleRules.orthGraph x).Adj v w → w = p ∨ w = q := fun w h => by by_cases e : w = p; exacts [Or.inl e, Or.inr (no w h e)]
  have nc := noColouring_of_ks hc.ks
  by_cases k : p ∈ C ∨ q ∈ C
  · obtain ⟨r, s, t, hb, hr, hs, ht⟩ := nc (C \ {v}) fun u hu w hw => hC.indep u hu.1 w hw.1
    have av : ∀ {r s t}, Base (TriangleRules.orthGraph x) r s t → r = v → s ∉ C \ {v} → t ∉ C \ {v} → False := fun {r s t} hb e hs ht => by
      subst e
      have s1 := only s hb.1; have t1 := only t hb.2.1
      have hs' : s ∉ C := fun h => hs ⟨h, hb.1.ne.symm⟩
      have ht' : t ∉ C := fun h => ht ⟨h, hb.2.1.ne.symm⟩
      have n := hb.2.2.ne
      rcases s1 with rfl | rfl <;> rcases t1 with rfl | rfl <;> first | exact n rfl | tauto
    by_cases h1 : r = v
    · exact av hb h1 hs ht
    by_cases h2 : s = v
    · exact av (r := s) (s := r) (t := t) ⟨hb.1.symm, hb.2.2, hb.2.1⟩ h2 hr ht
    by_cases h3 : t = v
    · exact av (r := t) (s := r) (t := s) ⟨hb.2.1.symm, hb.2.2.symm, hb.1⟩ h3 hr hs
    rcases hC.met r s t hb h1 h2 h3 with k | k | k
    exacts [hr ⟨k, h1⟩, hs ⟨k, h2⟩, ht ⟨k, h3⟩]
  · rw [not_or] at k
    obtain ⟨r, s, t, hb, hr, hs, ht⟩ := nc (insert v C) fun u hu w hw h => by
      rcases hu with rfl | hu <;> rcases hw with rfl | hw
      · exact h.ne rfl
      · rcases only w h with rfl | rfl; exacts [k.1 hw, k.2 hw]
      · rcases only u h.symm with rfl | rfl; exacts [k.1 hu, k.2 hu]
      · exact hC.indep u hu w hw h
    have i : ∀ {r}, r ∉ insert v C → r ≠ v ∧ r ∉ C := fun h => ⟨fun e => h (Or.inl e), fun e => h (Or.inr e)⟩
    rcases hC.met r s t hb (i hr).1 (i hs).1 (i ht).1 with k | k | k
    exacts [(i hr).2 k, (i hs).2 k, (i ht).2 k]

section
variable (P : Pl G F S a b)
include P

/-- Two rays of one plane at a right angle to a ray of this plane are the same. -/
theorem Pl.mate_unique {v u w : V} {i : Fin 3} (ax : ∀ j, v ≠ F j) (v0 : a v i = 0) (un : u ≠ F i) (wn : w ≠ F i) (u0 : a u i = 0) (w0 : a w i = 0) (vu : G.Adj v u) (vw : G.Adj v w) : u = w :=
  P.thin (ax i) vu vw ((P.adjF un.symm).2 u0) ((P.adjF wn.symm).2 w0)

/-- **Every plane ray that is no axis has an interior neighbour.** -/
theorem Pl.touch (D : Deg G) {v : V} (ax : ∀ j, v ≠ F j) {i : Fin 3} (v0 : a v i = 0) : ∃ y : Ints a, G.Adj v y.1 := by
  by_contra no
  push Not at no
  have key : ∀ u, G.Adj v u → u ≠ F i → a u i = 0 := fun u vu un => by
    have ni : ¬Int a u := fun h => no ⟨u, h⟩ vu
    unfold Int at ni; push Not at ni
    obtain ⟨l, hl⟩ := ni
    by_cases li : l = i
    · exact li ▸ hl
    exfalso
    have ul : F l ≠ u := fun e => P.side ax (Ne.symm li) v0 ((P.adjF (ax l).symm).1 (e ▸ vu.symm))
    exact un (P.thin (ax l).symm ((P.adjF ul).2 hl) (P.T.fail.base l i li) vu ((P.adjF (ax i).symm).2 v0).symm)
  obtain ⟨p, q, hb⟩ := P.cov v
  obtain ⟨w, vw, wp, wq⟩ := D v p q
  have eq : ∀ {u w}, G.Adj v u → G.Adj v w → u ≠ F i → w ≠ F i → u = w := fun h h' n n' => P.mate_unique ax v0 n n' (key _ h n) (key _ h' n') h h'
  have pq := hb.2.2.ne
  by_cases h1 : p = F i
  · exact wq (eq vw hb.2.1 (fun e => wp (e.trans h1.symm)) fun e => pq (h1.trans e.symm))
  by_cases h2 : q = F i
  · exact wp (eq vw hb.1 (fun e => wq (e.trans h2.symm)) h1)
  · exact pq (eq hb.1 hb.2.1 h1 h2)

/-- The ratio of two coordinates. -/
noncomputable def ra (a : V → Fin 3 → ℝ) (m j : Fin 3) (v : V) : ℝ := a v j / a v m

omit P in
theorem ra_ne {m j : Fin 3} {v : V} (h : Int a v) : ra a m j v ≠ 0 := div_ne_zero (h j) (h m)

/-- **Slots**: on a path of a type, two interiors whose ratios at `j` have a product at most one are joined by a side in the plane `k`. -/
theorem Pl.slot {j k m : Fin 3} (jk : j ≠ k) (jm : j ≠ m) (km : k ≠ m) {y z : Ints a} (r : (H G S a).Reachable y z) (t : Ty a b m y.1) (n : y ≠ z) (le : |ra a m j y.1 * ra a m j z.1| ≤ 1) :
    Lab G S a k y.1 z.1 := by
  obtain ⟨p, hp⟩ := r.exists_isPath
  have pos : 0 < p.length := Nat.pos_of_ne_zero fun e => n (SimpleGraph.Walk.eq_of_length_eq_zero e)
  obtain ⟨j', k', jk', jm', km', first⟩ := P.exists_planes t p pos
  have A := P.path_alt jk' jm' km' p hp t fun _ => first
  have c : ∀ j k m j' k' : Fin 3, j ≠ k → j ≠ m → k ≠ m → j' ≠ k' → j' ≠ m → k' ≠ m → (j' = j ∧ k' = k) ∨ (j' = k ∧ k' = j) := by decide
  have s := A.slot (i := 0) (i' := p.length) (Nat.zero_le _) le_rfl
  simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length] at s
  rcases c j k m j' k' jk jm km jk' jm' km' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd le (not_le.2 (s.1 (by unfold xs; split_ifs <;> omega)))
  · by_cases l : p.length = 1
    · have e : p.getVert 1 = z := by rw [← l]; exact p.getVert_length
      rwa [p.getVert_zero, e] at first
    · exact absurd le (not_le.2 (s.2 (by unfold ys; split_ifs <;> omega)))

theorem Pl.slot_eq {j k m : Fin 3} (jk : j ≠ k) (jm : j ≠ m) (km : k ≠ m) {y z : Ints a} (r : (H G S a).Reachable y z) (t : Ty a b m y.1) (le : |ra a m j y.1 * ra a m j z.1| ≤ 1) :
    ra a m j y.1 = ra a m j z.1 := by
  by_cases n : y = z
  · rw [n]
  · exact (P.side_alg jk.symm km jm y.2 z.2 (P.slot jk jm km r t n le)).1.symm

/-- The ratio at a plane ray. -/
theorem Pl.contact {l k m : Fin 3} (lk : l ≠ k) (lm : l ≠ m) (km : k ≠ m) {v y : V} (ax : ∀ j, v ≠ F j) (v0 : a v l = 0) (hy : Int a y) (h : G.Adj v y) : ra a m k y * (a v k / a v m) = -1 := by
  have e := (P.T.A.adj _ _ h.ne).1 h
  rw [dt3 _ _ lk lm km, v0] at e
  have n1 := P.side ax lm v0; have n2 := hy m
  unfold ra
  field_simp
  linear_combination e

/-- The type of a contact contains the plane. -/
theorem Pl.contact_ty {l m : Fin 3} {v y : V} (ax : ∀ j, v ≠ F j) (v0 : a v l = 0) (hy : Int a y) (t : Ty a b m y) (h : G.Adj v y) : m ≠ l := fun e =>
  P.no_missing hy t ax (e ▸ v0) h.symm

theorem Pl.plane_perp {l k m : Fin 3} (lk : l ≠ k) (lm : l ≠ m) (km : k ≠ m) {v w : V} (ax : ∀ j, v ≠ F j) (ax' : ∀ j, w ≠ F j) (v0 : a v l = 0) (w0 : a w l = 0) (h : G.Adj v w) :
    a v k / a v m * (a w k / a w m) = -1 := by
  have e := (P.T.A.adj _ _ h.ne).1 h
  rw [dt3 _ _ lk lm km, v0] at e
  have n1 := P.side ax lm v0; have n2 := P.side ax' lm w0
  field_simp
  linear_combination e

/-- Ratios of contacts of two rays at a right angle in one plane have the product `-1`. -/
theorem Pl.contact_perp {l k m : Fin 3} (lk : l ≠ k) (lm : l ≠ m) (km : k ≠ m) {v w y z : V} (ax : ∀ j, v ≠ F j) (ax' : ∀ j, w ≠ F j) (v0 : a v l = 0) (w0 : a w l = 0) (h : G.Adj v w)
    (hy : Int a y) (hz : Int a z) (vy : G.Adj v y) (wz : G.Adj w z) : ra a m k y * ra a m k z = -1 := by
  have e1 := P.contact lk lm km ax v0 hy vy; have e2 := P.contact lk lm km ax' w0 hz wz; have e3 := P.plane_perp lk lm km ax ax' v0 w0 h
  linear_combination (ra a m k y * ra a m k z) * e3 - (ra a m k z * (a w k / a w m)) * e1 + e2

/-- **The two members of an old pair do not touch the same path.** -/
theorem Pl.touch_once {l : Fin 3} {v w : V} (ax : ∀ j, v ≠ F j) (ax' : ∀ j, w ≠ F j) (v0 : a v l = 0) (w0 : a w l = 0) (h : G.Adj v w) {y z : Ints a} (r : (H G S a).Reachable y z) {m : Fin 3}
    (t : Ty a b m y.1) (vy : G.Adj v y.1) (wz : G.Adj w z.1) : False := by
  have lm := P.contact_ty ax v0 y.2 t vy
  obtain ⟨k, mk, lk⟩ := third3 m l lm
  have e := P.contact_perp lk lm.symm mk.symm ax ax' v0 w0 h y.2 z.2 vy wz
  have := P.slot_eq lk.symm mk.symm lm.symm r t (by rw [e]; norm_num)
  rw [← this] at e
  nlinarith [sq_nonneg (ra a m k y.1)]

/-- **At most one old pair of a plane has one member touching each of two given paths of a type.** -/
theorem Pl.pair_once {l : Fin 3} {v w v' w' : V} (ax : ∀ j, v ≠ F j) (ax' : ∀ j, w ≠ F j) (bx : ∀ j, v' ≠ F j) (bx' : ∀ j, w' ≠ F j) (v0 : a v l = 0) (w0 : a w l = 0) (v0' : a v' l = 0)
    (w0' : a w' l = 0) (h : G.Adj v w) (h' : G.Adj v' w') {y z y' z' : Ints a} (r : (H G S a).Reachable y y') (r' : (H G S a).Reachable z z') {m : Fin 3} (t : Ty a b m y.1) (t' : Ty a b m z.1)
    (vy : G.Adj v y.1) (wz : G.Adj w z.1) (vy' : G.Adj v' y'.1) (wz' : G.Adj w' z'.1) : v = v' ∧ w = w' := by
  have lm := P.contact_ty ax v0 y.2 t vy
  obtain ⟨k, mk, lk⟩ := third3 m l lm
  have e := P.contact_perp lk lm.symm mk.symm ax ax' v0 w0 h y.2 z.2 vy wz
  have e' := P.contact_perp lk lm.symm mk.symm bx bx' v0' w0' h' y'.2 z'.2 vy' wz'
  -- equal ratios give equal rays
  have same : ∀ {v v' : V}, (∀ j, v ≠ F j) → (∀ j, v' ≠ F j) → a v l = 0 → a v' l = 0 → ∀ {y y' : Ints a}, G.Adj v y.1 → G.Adj v' y'.1 → ra a m k y.1 = ra a m k y'.1 → v = v' := fun {v v'} ax bx v0 v0' {y y'} h h' q => by
    have c := P.contact lk lm.symm mk.symm ax v0 y.2 h; have c' := P.contact lk lm.symm mk.symm bx v0' y'.2 h'
    rw [← q] at c'
    have := mul_left_cancel₀ (ra_ne y.2) (c.trans c'.symm)
    rw [div_eq_div_iff (P.side ax lm.symm v0) (P.side bx lm.symm v0')] at this
    exact P.T.A.para lk lm.symm mk.symm v0 v0' (this.trans (mul_comm _ _))
  have pr : |ra a m k y.1 * ra a m k y'.1| * |ra a m k z.1 * ra a m k z'.1| = 1 := by
    rw [← abs_mul, show ra a m k y.1 * ra a m k y'.1 * (ra a m k z.1 * ra a m k z'.1) = (ra a m k y.1 * ra a m k z.1) * (ra a m k y'.1 * ra a m k z'.1) by ring, e, e']; norm_num
  by_cases le : |ra a m k y.1 * ra a m k y'.1| ≤ 1
  · have := same ax bx v0 v0' vy vy' (P.slot_eq lk.symm mk.symm lm.symm r t le)
    subst this
    exact ⟨rfl, P.mate_unique ax v0 (ax' l) (bx' l) w0 w0' h h'⟩
  · push Not at le
    have le' : |ra a m k z.1 * ra a m k z'.1| ≤ 1 := by
      by_contra q; push Not at q; nlinarith
    have := same ax' bx' w0 w0' wz wz' (P.slot_eq lk.symm mk.symm lm.symm r' t' le')
    subst this
    exact ⟨P.mate_unique ax' w0 (ax l) (bx l) v0 v0' h.symm h'.symm, rfl⟩

/-- The sign of an interior in a type. -/
def Sg (a : V → Fin 3 → ℝ) (m : Fin 3) (v : V) : Prop := 0 < a v (m + 1) * a v (m + 2)

omit P in
theorem sg_iff {j k m : Fin 3} (jk : j ≠ k) (jm : j ≠ m) (km : k ≠ m) {v : V} (h : Int a v) : Sg a m v ↔ 0 < ra a m j v * ra a m k v := by
  have e : ra a m j v * ra a m k v = a v j * a v k / a v m ^ 2 := by unfold ra; rw [div_mul_div_comm, pow_two]
  rw [e, div_pos_iff_of_pos_right (sq_pos_of_ne_zero (h m))]
  have c : ∀ j k m : Fin 3, j ≠ k → j ≠ m → k ≠ m → (j = m + 1 ∧ k = m + 2) ∨ (k = m + 1 ∧ j = m + 2) := by decide
  unfold Sg
  rcases c j k m jk jm km with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [mul_comm]

/-- The signs at a side. -/
theorem Pl.sg_side' {i m : Fin 3} (im : m ≠ i) {y z : V} (hy : Int a y) (hz : Int a z) (h : Lab G S a i y z) : Sg a m y ↔ ¬Sg a m z := by
  obtain ⟨k, mk, ik⟩ := third3 m i im
  rw [sg_iff ik im.symm mk.symm hy, sg_iff ik im.symm mk.symm hz]
  obtain ⟨e1, e2⟩ := P.side_alg ik im.symm mk.symm hy hz h
  have e1 : ra a m k z = ra a m k y := e1
  have e2 : ra a m i y * ra a m i z = -(1 + ra a m k y ^ 2) := e2
  have n := ra_ne (m := m) (j := k) hy; have n1 := ra_ne (m := m) (j := i) hy; have n2 := ra_ne (m := m) (j := i) hz
  have neg : (ra a m i y * ra a m k y) * (ra a m i z * ra a m k z) < 0 := by
    rw [e1, show ra a m i y * ra a m k y * (ra a m i z * ra a m k y) = (ra a m i y * ra a m i z) * ra a m k y ^ 2 by ring, e2]
    have := sq_pos_of_ne_zero n; nlinarith
  constructor
  · intro h1 h2; exact absurd neg (not_lt.2 (mul_pos h1 h2).le)
  · intro h1
    push Not at h1
    by_contra h2; push Not at h2
    exact absurd neg (not_lt.2 (mul_nonneg_of_nonpos_of_nonpos h2 h1))

/-- **The signs alternate along a path.** -/
theorem Pl.sg_side {i m : Fin 3} {y z : V} (hy : Int a y) (hz : Int a z) (t : Ty a b m y) (h : Lab G S a i y z) : Sg a m y ↔ ¬Sg a m z := P.sg_side' (P.lab_ty hy h t).1 hy hz h

/-- **Two interiors of one type and sign at a right angle**: both products are negative and less than one. -/
theorem Pl.perp_sign {j k m : Fin 3} (jk : j ≠ k) (jm : j ≠ m) (km : k ≠ m) {y z : V} (hy : Int a y) (hz : Int a z) (h : G.Adj y z) (s : Sg a m y ↔ Sg a m z) :
    ra a m j y * ra a m j z < 0 ∧ ra a m k y * ra a m k z < 0 ∧ |ra a m j y * ra a m j z| < 1 ∧ |ra a m k y * ra a m k z| < 1 := by
  have e : 1 + ra a m j y * ra a m j z + ra a m k y * ra a m k z = 0 := P.adj_coord jk jm km hy hz h
  rw [sg_iff jk jm km hy, sg_iff jk jm km hz] at s
  have pos : 0 < (ra a m j y * ra a m j z) * (ra a m k y * ra a m k z) := by
    rw [show (ra a m j y * ra a m j z) * (ra a m k y * ra a m k z) = (ra a m j y * ra a m k y) * (ra a m j z * ra a m k z) by ring]
    have n1 := mul_ne_zero (ra_ne (m := m) (j := j) hy) (ra_ne (m := m) (j := k) hy); have n2 := mul_ne_zero (ra_ne (m := m) (j := j) hz) (ra_ne (m := m) (j := k) hz)
    rcases lt_or_gt_of_ne n1 with q | q
    · have : ¬0 < ra a m j z * ra a m k z := fun h => absurd (s.2 h) (not_lt.2 q.le)
      exact mul_pos_of_neg_of_neg q (lt_of_le_of_ne (not_lt.1 this) n2)
    · exact mul_pos q (s.1 q)
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos pos with ⟨u, v⟩ | ⟨u, v⟩
  · linarith
  · refine ⟨u, v, ?_, ?_⟩
    · rw [abs_of_neg u]; linarith
    · rw [abs_of_neg v]; linarith

/-- **Two paths of one type** (or one): for one of the two signs the interiors of this sign are independent. -/
theorem Pl.pair_choice {m : Fin 3} (two : ∀ y1 y2 y3 : Ints a, Ty a b m y1.1 → Ty a b m y2.1 → Ty a b m y3.1 → (H G S a).Reachable y1 y2 ∨ (H G S a).Reachable y1 y3 ∨ (H G S a).Reachable y2 y3) :
    ∃ σ : Prop, ∀ y z : Ints a, Ty a b m y.1 → Ty a b m z.1 → (Sg a m y.1 ↔ σ) → (Sg a m z.1 ↔ σ) → ¬G.Adj y.1 z.1 := by
  by_contra no
  push Not at no
  obtain ⟨y, z, ty, tz, sy, sz, yz⟩ := no True
  obtain ⟨y', z', ty', tz', sy', sz', yz'⟩ := no False
  simp only [iff_true, iff_false] at sy sz sy' sz'
  have far : ∀ y z : Ints a, Ty a b m y.1 → (Sg a m y.1 ↔ Sg a m z.1) → G.Adj y.1 z.1 → ¬(H G S a).Reachable y z := fun y z t s h r => by
    obtain ⟨i, hi⟩ := P.induced r h
    have := P.sg_side y.2 z.2 t hi; tauto
  have f1 := far y z ty (by tauto) yz; have f2 := far y' z' ty' (by tauto) yz'
  obtain ⟨j, k, mj, mk, jk, -⟩ := SignField.others m
  -- the two pairs in parallel
  have main : ∀ y' z' : Ints a, Ty a b m y'.1 → ¬Sg a m y'.1 → ¬Sg a m z'.1 → G.Adj y'.1 z'.1 → (H G S a).Reachable y y' → (H G S a).Reachable z z' → False := by
    intro y' z' ty' sy' sz' yz' r r'
    have ny : y ≠ y' := fun e => sy' (e ▸ sy)
    have nz : z ≠ z' := fun e => sz' (e ▸ sz)
    obtain ⟨-, -, a1, a2⟩ := P.perp_sign jk mj.symm mk.symm y.2 z.2 yz (by tauto)
    obtain ⟨-, -, b1, b2⟩ := P.perp_sign jk mj.symm mk.symm y'.2 z'.2 yz' (by tauto)
    have pr : ∀ i, |ra a m i y.1 * ra a m i z.1| < 1 → |ra a m i y'.1 * ra a m i z'.1| < 1 → |ra a m i y.1 * ra a m i y'.1| ≤ 1 ∨ |ra a m i z.1 * ra a m i z'.1| ≤ 1 := fun i h h' => by
      by_contra q
      rw [not_or, not_le, not_le] at q
      have e : |ra a m i y.1 * ra a m i y'.1| * |ra a m i z.1 * ra a m i z'.1| = |ra a m i y.1 * ra a m i z.1| * |ra a m i y'.1 * ra a m i z'.1| := by
        rw [← abs_mul, ← abs_mul]; congr 1; ring
      have h1 := mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) h h'.le
      have h2 := one_lt_mul q.1.le q.2
      rw [e] at h2; linarith
    have both : ∀ {u u' : Ints a}, u ≠ u' → Lab G S a k u.1 u'.1 → Lab G S a j u.1 u'.1 → False := fun {u u'} n h h' => by
      obtain ⟨s, hs, s0, hb⟩ := h; obtain ⟨t, ht, t0, hb'⟩ := h'
      have : s = t := P.thin (fun e => n (Subtype.ext e)) hb.1.symm hb'.1.symm hb.2.1.symm hb'.2.1.symm
      subst this; exact P.T.side hs jk t0 s0
    have yz0 : y ≠ z' := fun e => sz' (e ▸ sy)
    have fin : ∀ i i' : Fin 3, Lab G S a i y.1 y'.1 → Lab G S a i' z.1 z'.1 → False := fun i i' h h' => by
      -- `y - y' - z' - z - y`
      have := P.thin (fun e => yz0 (Subtype.ext e)) h.adj yz yz'.symm h'.adj.symm
      exact sy' (this ▸ sz)
    rcases pr j a1 b1 with h | h <;> rcases pr k a2 b2 with h' | h'
    · exact both ny (P.slot jk mj.symm mk.symm r ty ny h) (P.slot jk.symm mk.symm mj.symm r ty ny h')
    · exact fin _ _ (P.slot jk mj.symm mk.symm r ty ny h) (P.slot jk.symm mk.symm mj.symm r' tz nz h')
    · exact fin _ _ (P.slot jk.symm mk.symm mj.symm r ty ny h') (P.slot jk mj.symm mk.symm r' tz nz h)
    · exact both nz (P.slot jk mj.symm mk.symm r' tz nz h) (P.slot jk.symm mk.symm mj.symm r' tz nz h')
  have t1 := two y z y' ty tz ty'; have t2 := two y z z' ty tz tz'
  rcases t1 with h | h | h
  · exact f1 h
  · rcases t2 with h' | h' | h'
    · exact f1 h'
    · exact f2 (h.symm.trans h')
    · exact main y' z' ty' sy' sz' yz' h h'
  · rcases t2 with h' | h' | h'
    · exact f1 h'
    · exact main z' y' tz' sz' sy' yz'.symm h' h
    · exact f2 (h.symm.trans h')

/-! ### Untyped interiors -/

/-- No type. -/
def Un (a b : V → Fin 3 → ℝ) (v : V) : Prop := ∀ m, ¬Ty a b m v

/-- **An untyped interior has no plane contact except its blocker, and a typed contact only of the type without the plane of its side, at most one.** -/
theorem Pl.un_plane {i l : Fin 3} {y z v : V} (hy : Int a y) (u : Un a b y) (h : Lab G S a i y z) (ax : ∀ j, v ≠ F j) (v0 : a v l = 0) (yv : G.Adj y v) : l = i ∧ G.Adj v z := by
  obtain ⟨s, hs, s0, hb⟩ := h
  have li : l = i := by
    by_contra n
    obtain ⟨m, lm, im⟩ := third3 l i n
    exact u m (P.two_planes n lm im hy v0 s0 yv hb.1.symm)
  subst li
  have : v = s := P.thin (P.int_ne hy l).symm ((P.adjF (ax l).symm).2 v0) ((P.adjF (P.T.out hs l)).2 s0) yv hb.1.symm
  exact ⟨rfl, this ▸ hb.2.1⟩

theorem Pl.un_typed {i m : Fin 3} {y z w : V} (u : Un a b y) (h : Lab G S a i y z) (hw : Int a w) (t : Ty a b m w) (yw : G.Adj y w) : m = i := by
  obtain ⟨s, hs, s0, hb⟩ := h
  by_contra n
  exact u m (P.common (v := s) (w := w) (fun e => hw i (by rw [← e]; exact s0)) (P.turn s hs i s0 m n) t hb.1.symm yw)

/-- At most one typed contact. -/
theorem Pl.un_one {m : Fin 3} {y w w' : V} (u : Un a b y) (t : Ty a b m w) (t' : Ty a b m w') (h : G.Adj y w) (h' : G.Adj y w') : w = w' := by
  by_contra n; exact u m (P.common n t t' h h')

end

end MissingSignPaths
