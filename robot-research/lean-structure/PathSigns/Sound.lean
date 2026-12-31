import PathSigns.Rays
import PathSigns.Checker

/-!
# The checker is sound

`parity_sound`, `signs_sound`, `sizes_sound`: a certificate that passes proves that the graph with
these digits has no embedding.
-/

namespace PathSigns

open TriangleRules ThreeSquares

/-! ### Small programs -/

theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by cases x <;> rfl

theorem band_iff {a b : Bool} : band a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> decide

theorem neq_iff {i j : ℕ} : neq i j = true ↔ i ≠ j := by
  unfold neq
  cases h : Nat.beq i j
  · simp only [true_iff]; rintro rfl; rw [Nat.beq_refl] at h; exact absurd h (by decide)
  · simp only [Bool.false_eq_true, false_iff, not_not]; exact Nat.eq_of_beq_eq_true h

theorem bt_eq (c : ℕ) : bt c = c % 32 := Nat.and_two_pow_sub_one_eq_mod c 5
theorem bt_lt (c : ℕ) : bt c < 32 := by rw [bt_eq]; omega

theorem dig_iff {len bits p : ℕ} (h : dig len (2 * bits) p = true) : bitAt len bits p = true := by
  have h1 : (2 * bits) >>> (len - p) &&& 1 = 1 := Nat.eq_of_beq_eq_true h
  have h2 : (2 * bits).testBit (len - p) = true := by
    rw [Nat.testBit, Nat.and_comm]; simp [h1]
  rw [show 2 * bits = 2 ^ 1 * bits by ring, Nat.testBit_two_pow_mul] at h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  unfold bitAt
  rw [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega, by rw [show len - 1 - p = len - p - 1 by omega]; exact h2.2⟩

theorem ed_iff {len bits i j : ℕ} (h : ed len (2 * bits) i j = true) :
    i ≠ j ∧ bitAt len bits (place (min i j) (max i j)) = true := by
  unfold ed ed2 at h
  cases h1 : Nat.ble (Nat.succ i) j
  · rw [h1] at h
    change ed1 _ _ _ _ _ = true at h
    unfold ed1 at h
    cases h2 : Nat.ble (Nat.succ j) i
    · rw [h2] at h; exact absurd h (by simp)
    · rw [h2] at h
      have l : j < i := Nat.le_of_ble_eq_true h2
      rw [min_eq_right l.le, max_eq_left l.le]
      exact ⟨by omega, dig_iff h⟩
  · rw [h1] at h
    have l : i < j := Nat.le_of_ble_eq_true h1
    rw [min_eq_left l.le, max_eq_right l.le]
    exact ⟨by omega, dig_iff h⟩

/-! ### Vectors -/

/-- Number of places. -/
def places : ℕ := 65536

/-- The value of a vector. -/
def ev (f : ℕ → ZMod 2) (r : ℕ) : ZMod 2 := ∑ i ∈ Finset.range places, if r.testBit i then f i else 0

theorem ev_xor (f : ℕ → ZMod 2) (r s : ℕ) : ev f (Nat.xor r s) = ev f r + ev f s := by
  unfold ev
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (Nat.xor r s).testBit i = (r.testBit i ^^ s.testBit i) from Nat.testBit_xor r s i]
  generalize f i = z
  cases r.testBit i <;> cases s.testBit i <;> revert z <;> decide

theorem ev_zero (f : ℕ → ZMod 2) : ev f 0 = 0 := by unfold ev; simp

theorem ev_pow (f : ℕ → ZMod 2) {k : ℕ} (h : k < places) : ev f (1 <<< k) = f k := by
  unfold ev
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.2 h)]
  · simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_self]
  · intro i _ ik
    simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_of_ne (Ne.symm ik)]

/-- The vertices of `G` with their numbers; every edge that the program sees is an edge. -/
structure Read {V : Type*} (G : SimpleGraph V) (len B : ℕ) (v : ℕ → V) (P : ℕ → Prop) : Prop where
  edge : ∀ {i j}, ed len B i j = true → G.Adj (v i) (v j) ∧ P i ∧ P j
  inj : ∀ {i j}, P i → P j → v i = v j → i = j

variable {V : Type*} {G : SimpleGraph V} {len B : ℕ} {v : ℕ → V} {P : ℕ → Prop}

theorem Read.walk (R : Read G len B v P) {p a b q : ℕ} (h : walk len B p a b q = true) :
    Walk G (v p) (v a) (v b) (v q) ∧ p ≠ b ∧ a ≠ q := by
  simp only [PathSigns.walk, band_iff, neq_iff] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e1 := R.edge h1; have e2 := R.edge h2; have e3 := R.edge h3
  exact ⟨⟨e1.1, e2.1, e3.1, fun e => h4 (R.inj e1.2.1 e2.2.2 e), fun e => h5 (R.inj e2.2.1 e3.2.2 e)⟩, h4, h5⟩

/-- The value at every place. -/
def value (v : ℕ → V) (d : V → V → ZMod 2) (w : V → V → V → ZMod 2) (k : ℕ) : ZMod 2 :=
  if k = 0 then 1 else if k < 1024 then d (v (k / 32)) (v (k % 32))
  else w (v (k / 1024 - 1)) (v (k % 1024 / 32)) (v (k % 32))

theorem value_dot (d : V → V → ZMod 2) (w : V → V → V → ZMod 2) {i j : ℕ} (hi : i < 32) (hj : j < 32)
    (h : i < j) : value v d w (32 * i + j) = d (v i) (v j) := by
  unfold value
  rw [ite_eq_right (by omega), ite_eq_left (by omega), show (32 * i + j) / 32 = i by omega, show (32 * i + j) % 32 = j by omega]

theorem value_wedge (d : V → V → ZMod 2) (w : V → V → V → ZMod 2) {x i j : ℕ} (hi : i < 32) (hj : j < 32) :
    value v d w (1024 * (x + 1) + (32 * i + j)) = w (v x) (v i) (v j) := by
  unfold value
  rw [ite_eq_right (by omega), ite_eq_right (by omega), show (1024 * (x + 1) + (32 * i + j)) / 1024 - 1 = x by omega,
    show (1024 * (x + 1) + (32 * i + j)) % 1024 / 32 = i by omega, show (1024 * (x + 1) + (32 * i + j)) % 32 = j by omega]

variable {d : V → V → ZMod 2} {w : V → V → V → ZMod 2}

theorem ev_one : ev (value v d w) 1 = 1 := by
  have := ev_pow (value v d w) (k := 0) (by unfold places; omega)
  rw [Nat.shiftLeft_zero] at this
  rw [this]; rfl

theorem ev_dt (S : SignSystem G d w) {i j : ℕ} (hi : i < 32) (hj : j < 32) (acc : ℕ) :
    ev (value v d w) (dt i j acc) = ev (value v d w) acc + d (v i) (v j) := by
  unfold dt dt2
  cases h : Nat.beq i j
  · have ne : i ≠ j := by rintro rfl; rw [Nat.beq_refl] at h; exact absurd h (by decide)
    change ev _ (dt1 _ _ _ _) = _
    unfold dt1
    cases h2 : Nat.ble j i
    · have l : i < j := by
        by_contra c
        rw [Nat.ble_eq_true_of_le (not_lt.1 c)] at h2; exact absurd h2 (by decide)
      change ev _ (Nat.xor _ (1 <<< (0 + (32 * i + j)))) = _
      rw [ev_xor, ev_pow _ (by unfold places; omega), zero_add, value_dot _ _ hi hj l]
    · have l : j < i := lt_of_le_of_ne (Nat.le_of_ble_eq_true h2) (Ne.symm ne)
      change ev _ (Nat.xor _ (1 <<< (0 + (32 * j + i)))) = _
      rw [ev_xor, ev_pow _ (by unfold places; omega), zero_add, value_dot _ _ hj hi l, S.symm]
  · rw [Nat.eq_of_beq_eq_true h, S.closed, add_zero]

theorem ev_wd (S : SignSystem G d w) {x i j : ℕ} (hx : x < 32) (hi : i < 32) (hj : j < 32)
    (xi : G.Adj (v x) (v i)) (xj : G.Adj (v x) (v j)) (ij : v i ≠ v j) (acc : ℕ) :
    ev (value v d w) (wd x i j acc) = ev (value v d w) acc + w (v x) (v i) (v j) := by
  unfold wd wd1
  cases h2 : Nat.ble j i
  · change ev _ (Nat.xor _ (1 <<< (1024 * (x + 1) + (32 * i + j)))) = _
    rw [ev_xor, ev_pow _ (by unfold places; omega), value_wedge _ _ hi hj]
  · change ev _ (Nat.xor (Nat.xor _ (1 <<< (1024 * (x + 1) + (32 * j + i)))) 1) = _
    rw [ev_xor, ev_xor, ev_one, ev_pow _ (by unfold places; omega), value_wedge _ _ hj hi, S.reverse _ _ _ xi xj ij, add_assoc,
      add_assoc, show (1 : ZMod 2) + 1 = 0 from by decide, add_zero]

/-- A valid row adds nothing. -/
theorem ev_row (S : SignSystem G d w) (R : Read G len B v P) {p a b q : ℕ} (hp : p < 32) (ha : a < 32) (hb : b < 32)
    (hq : q < 32) (h : walk len B p a b q = true) (acc : ℕ) :
    ev (value v d w) (wd b a q (wd a p b (dt p q acc))) = ev (value v d w) acc := by
  obtain ⟨W, -, -⟩ := R.walk h
  rw [ev_wd S hb ha hq W.ab.symm W.bq W.aq, ev_wd S ha hp hb W.pa.symm W.ab W.pb, ev_dt S hp hq, S.path _ _ _ _ W]
  generalize w _ _ _ = r; generalize w _ _ _ = s; generalize ev _ _ = t
  revert r s t; decide

theorem go_sound (S : SignSystem G d w) (R : Read G len B v P) (fin : ℕ → Bool) (k : ℕ) :
    ∀ c acc, go len B k fin c acc = true → ∃ z, fin z = true ∧ ev (value v d w) z = ev (value v d w) acc := by
  induction k with
  | zero => exact fun c acc h => ⟨acc, h, rfl⟩
  | succ k ih =>
    intro c acc h
    change next len B (go len B k fin) c acc = true at h
    unfold next row step at h
    rw [band_iff, force_eq, force_eq] at h
    obtain ⟨z, h1, h2⟩ := ih _ _ h.2
    exact ⟨z, h1, h2.trans (ev_row S R (bt_lt _) (bt_lt _) (bt_lt _) (bt_lt _) h.1 _)⟩

theorem go_one (S : SignSystem G d w) (R : Read G len B v P) {k c acc : ℕ} (h : go len B k isOne c acc = true) :
    ev (value v d w) acc = 1 := by
  obtain ⟨z, h1, h2⟩ := go_sound S R _ _ _ _ h
  rw [← h2, show z = 1 from Nat.eq_of_beq_eq_true h1, ev_one]

/-- **Rows that add up to 1 refute the affine system.** -/
theorem rows_refute (R : Read G len B v P) {k c : ℕ} (h : go len B k isOne c 0 = true) (d : V → V → ZMod 2)
    (w : V → V → V → ZMod 2) : ¬SignSystem G d w := fun S => by
  have := go_one S R h
  rw [ev_zero] at this; exact absurd this (by decide)

/-! ### Trees -/

theorem fromTo_walk (R : Read G len B v P) {r u z : ℕ} (h : fromTo len B r u z = true) :
    ∃ s t, Walk G (v u) s t (v z) := by
  simp only [fromTo, Bool.and_eq_true] at h
  have := (R.walk h.2).1
  rw [Nat.eq_of_beq_eq_true h.1.1, Nat.eq_of_beq_eq_true h.1.2] at this
  exact ⟨_, _, this⟩

theorem ev_sel (f : ℕ → ZMod 2) (H : List ℕ) (hH : ∀ h ∈ H, ev f h = 0) (l : List ℕ) : ev f (sel H l) = 0 := by
  induction l with
  | nil => exact ev_zero f
  | cons i l ih =>
    rw [sel, ev_xor, ih, add_zero, List.getD_eq_getElem?_getD]
    cases h : H[i]? with
    | none => exact ev_zero f
    | some x => exact hH x (List.mem_of_getElem? h)

theorem ev_four (S : SignSystem G d w) {i j a b : ℕ} (hi : i < 32) (hj : j < 32) (ha : a < 32) (hb : b < 32) :
    ev (value v d w) (four i j a b) = d (v i) (v b) + d (v j) (v b) + (d (v i) (v a) + d (v j) (v a)) := by
  unfold four
  rw [ev_dt S hi ha, ev_dt S hj ha, ev_dt S hi hb, ev_dt S hj hb, ev_zero]; ring

theorem tree_sound (S : SignSystem G d w) (D : EdgeTest G d) (R : Read G len B v P) (t : Tree) :
    ∀ H : List ℕ, (∀ h ∈ H, ev (value v d w) h = 0) → tree len B t H ≠ true := by
  induction t with
  | leaf h k c =>
    intro H hH e
    have := go_one S R (show go len B k isOne c (sel H h) = true from e)
    rw [ev_sel _ H hH] at this; exact absurd this (by decide)
  | node r1 r2 r3 r4 r5 r6 s t is it =>
    intro H hH e
    simp only [tree, Bool.and_eq_true] at e
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩, w6⟩, uv⟩, ab⟩, ac⟩, bc⟩, es⟩, et⟩ := e
    have E1 := ev_four (v := v) S (bt_lt r1) (bt_lt r2) (bt_lt (r1 >>> 15)) (bt_lt (r3 >>> 15))
    have E2 := ev_four (v := v) S (bt_lt r1) (bt_lt r2) (bt_lt (r3 >>> 15)) (bt_lt (r5 >>> 15))
    have T := D _ _ _ _ _ (R.edge uv).1 (R.edge ab).1 (R.edge ac).1 (R.edge bc).1 (by
      rintro z (rfl | rfl | rfl)
      · exact ⟨fromTo_walk R w1, fromTo_walk R w2⟩
      · exact ⟨fromTo_walk R w3, fromTo_walk R w4⟩
      · exact ⟨fromTo_walk R w5, fromTo_walk R w6⟩)
    have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have eq0 : ∀ y z : ZMod 2, y + z = 0 → z = y := by decide
    have x1 : ∀ r, ev (value v d w) r = 1 → ev (value v d w) (Nat.xor r 1) = 0 := fun r h => by
      rw [ev_xor, h, ev_one]; decide
    rcases two (ev (value v d w) (four (bt r1) (bt r2) (bt (r1 >>> 15)) (bt (r3 >>> 15)))) with h | h
    · rcases two (ev (value v d w) (four (bt r1) (bt r2) (bt (r3 >>> 15)) (bt (r5 >>> 15)))) with h' | h'
      · rw [E1] at h; rw [E2] at h'
        exact T ⟨eq0 _ _ h, eq0 _ _ h'⟩
      · refine it _ (fun x hx => ?_) et
        rcases List.mem_cons.1 hx with rfl | hx
        · exact x1 _ h'
        rcases List.mem_cons.1 hx with rfl | hx
        · exact h
        · exact hH x hx
    · refine is _ (fun x hx => ?_) es
      rcases List.mem_cons.1 hx with rfl | hx
      · exact x1 _ h
      · exact hH x hx

/-! ### Magnitudes -/

/-- The logarithm at every place. -/
noncomputable def lval (v : ℕ → V) (e : V → V → ℝ) (l : V → V → V → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k < 1024 then e (v (k / 32)) (v (k % 32))
  else l (v (k / 1024 - 1)) (v (k % 1024 / 32)) (v (k % 32))

variable {e : V → V → ℝ} {l : V → V → V → ℝ}

theorem pk_cases (i j : ℕ) : (i < j ∧ kD.pk i j = 32 * i + j) ∨ (j ≤ i ∧ kD.pk i j = 32 * j + i) := by
  unfold kD.pk
  cases h : Nat.ble j i
  · left
    refine ⟨?_, rfl⟩
    by_contra c
    rw [Nat.ble_eq_true_of_le (not_lt.1 c)] at h; exact absurd h (by decide)
  · exact Or.inr ⟨Nat.le_of_ble_eq_true h, rfl⟩

theorem lval_wedge0 {x i j : ℕ} (hi : i < 32) (hj : j < 32) :
    lval v e l (1024 * (x + 1) + (32 * i + j)) = l (v x) (v i) (v j) := by
  unfold lval
  rw [ite_eq_right (by omega), ite_eq_right (by omega), show (1024 * (x + 1) + (32 * i + j)) / 1024 - 1 = x by omega,
    show (1024 * (x + 1) + (32 * i + j)) % 1024 / 32 = i by omega, show (1024 * (x + 1) + (32 * i + j)) % 32 = j by omega]

theorem lval_wedge (S : SizeSystem G e l) {x i j : ℕ} (hi : i < 32) (hj : j < 32) :
    lval v e l (1024 * (x + 1) + kD.pk i j) = l (v x) (v i) (v j) := by
  rcases pk_cases i j with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h]
  · exact lval_wedge0 hi hj
  · rw [lval_wedge0 hj hi, S.reverse]

theorem lval_dot (S : SizeSystem G e l) (r : ℕ) :
    lval v e l (kD r) = e (v (bt r)) (v (bt (r >>> 15))) := by
  unfold kD
  have h1 := bt_lt r; have h2 := bt_lt (r >>> 15)
  generalize bt r = i at *; generalize bt (r >>> 15) = j at *
  cases h : Nat.beq i j
  · have ne : i ≠ j := by rintro rfl; rw [Nat.beq_refl] at h; exact absurd h (by decide)
    change lval v e l (kD.pk i j) = _
    rcases pk_cases i j with ⟨k, h⟩ | ⟨k, h⟩ <;> rw [h] <;> unfold lval
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), show (32 * i + j) / 32 = i by omega, show (32 * i + j) % 32 = j by omega]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), show (32 * j + i) / 32 = j by omega, show (32 * j + i) % 32 = i by omega, S.symm]
  · rw [Nat.eq_of_beq_eq_true h, S.closed]; rfl

theorem pk_lt {i j : ℕ} (hi : i < 32) (hj : j < 32) : kD.pk i j < 1024 := by
  rcases pk_cases i j with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
theorem k1_lt (r : ℕ) : k1 r < places := by
  have := pk_lt (bt_lt r) (bt_lt (r >>> 10)); have := bt_lt (r >>> 5); unfold k1 places; omega
theorem k2_lt (r : ℕ) : k2 r < places := by
  have := pk_lt (bt_lt (r >>> 5)) (bt_lt (r >>> 15)); have := bt_lt (r >>> 10); unfold k2 places; omega
theorem kD_lt (r : ℕ) : kD r < places := by
  have := pk_lt (bt_lt r) (bt_lt (r >>> 15)); unfold kD places
  cases Nat.beq (bt r) (bt (r >>> 15))
  · change kD.pk _ _ < _; omega
  · change 0 < _; omega

theorem beq_eq (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false h, ← Bool.not_eq_true]; exact fun k => h (Nat.eq_of_beq_eq_true k)

theorem sum_one (L : ℕ → ℝ) {k₀ : ℕ} (h : k₀ < places) (m : ℕ) :
    ∑ k ∈ Finset.range places, ((bif Nat.beq k₀ k then m else 0 : ℕ) : ℝ) * L k = m * L k₀ := by
  rw [Finset.sum_eq_single_of_mem k₀ (Finset.mem_range.2 h)]
  · simp
  · intro k _ hk; rw [beq_eq, decide_eq_false (Ne.symm hk)]; simp

theorem sum_coef (L : ℕ → ℝ) (Q : List (ℕ × ℕ)) :
    ∑ k ∈ Finset.range places, (coef k Q : ℝ) * L k = (Q.map fun x => (x.1 : ℝ) * (L (k1 x.2) + L (k2 x.2))).sum := by
  induction Q with
  | nil => simp [coef]
  | cons x Q ih =>
    obtain ⟨m, r⟩ := x
    simp only [coef, Nat.cast_add, add_mul, Finset.sum_add_distrib, List.map_cons, List.sum_cons]
    rw [ih, sum_one L (k1_lt r), sum_one L (k2_lt r)]; ring

theorem sum_coefD (L : ℕ → ℝ) (Q : List (ℕ × ℕ)) :
    ∑ k ∈ Finset.range places, (coefD k Q : ℝ) * L k = (Q.map fun x => (x.1 : ℝ) * L (kD x.2)).sum := by
  induction Q with
  | nil => simp [coefD]
  | cons x Q ih =>
    obtain ⟨m, r⟩ := x
    simp only [coefD, Nat.cast_add, add_mul, Finset.sum_add_distrib, List.map_cons, List.sum_cons]
    rw [ih, sum_one L (kD_lt r)]

theorem coef_zero {k : ℕ} {Q : List (ℕ × ℕ)} (h : ∀ x ∈ Q, k1 x.2 ≠ k ∧ k2 x.2 ≠ k) : coef k Q = 0 := by
  induction Q with
  | nil => rfl
  | cons x Q ih =>
    have := h x (by simp)
    rw [coef, beq_eq, beq_eq, decide_eq_false this.1, decide_eq_false this.2, ih fun y hy => h y (by simp [hy])]; rfl

theorem coefD_zero {k : ℕ} {Q : List (ℕ × ℕ)} (h : ∀ x ∈ Q, kD x.2 ≠ k) : coefD k Q = 0 := by
  induction Q with
  | nil => rfl
  | cons x Q ih =>
    rw [coefD, beq_eq, decide_eq_false (h x (by simp)), ih fun y hy => h y (by simp [hy])]; rfl

theorem okPlace_nonpos (S : SizeSystem G e l) (R : Read G len B v P) {Q N : List (ℕ × ℕ)} {x i j : ℕ} (hi : i < 32)
    (hj : j < 32) (xi : G.Adj (v x) (v i)) (xj : G.Adj (v x) (v j)) (ij : v i ≠ v j)
    (h : okPlace len B Q N (1024 * (x + 1) + kD.pk i j) = true) :
    ((coef (1024 * (x + 1) + kD.pk i j) Q : ℝ) - coef (1024 * (x + 1) + kD.pk i j) N) *
      lval v e l (1024 * (x + 1) + kD.pk i j) ≤ 0 := by
  rw [lval_wedge S hi hj]
  rcases Bool.or_eq_true_iff.1 h with h | h
  · have a : G.Adj (v i) (v j) := by
      unfold inBase at h
      rcases pk_cases i j with ⟨_, k⟩ | ⟨_, k⟩ <;> rw [k] at h
      · rw [show (1024 * (x + 1) + (32 * i + j)) % 1024 / 32 = i by omega, show (1024 * (x + 1) + (32 * i + j)) % 32 = j by omega] at h
        exact (R.edge h).1
      · rw [show (1024 * (x + 1) + (32 * j + i)) % 1024 / 32 = j by omega, show (1024 * (x + 1) + (32 * j + i)) % 32 = i by omega] at h
        exact (R.edge h).1.symm
    rw [S.base _ _ _ xi xj a, mul_zero]
  · have := Nat.le_of_ble_eq_true h
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (by exact_mod_cast this)) (S.nonpos _ _ _ xi xj ij)

/-- **Farkas**: such a combination makes every term zero. -/
theorem sizes_terms (S : SizeSystem G e l) (R : Read G len B v P) {Q N : List (ℕ × ℕ)}
    (h : ∀ x ∈ Q ++ N, okSize len B Q N x.2 = true) {k : ℕ} (hk : k < places) :
    ((coef k Q : ℝ) - coef k N) * lval v e l k = 0 := by
  have rowEq : ∀ x ∈ Q ++ N, lval v e l (k1 x.2) + lval v e l (k2 x.2) = lval v e l (kD x.2) := fun x hx => by
    have := h x hx
    simp only [okSize, Bool.and_eq_true] at this
    rw [lval_dot S, S.path _ _ _ _ (R.walk this.1.1.1).1]
    unfold k1 k2
    rw [lval_wedge S (bt_lt _) (bt_lt _), lval_wedge S (bt_lt _) (bt_lt _)]
  have eqL : ∀ L : List (ℕ × ℕ), (∀ x ∈ L, x ∈ Q ++ N) →
      ∑ k ∈ Finset.range places, (coef k L : ℝ) * lval v e l k = ∑ k ∈ Finset.range places, (coefD k L : ℝ) * lval v e l k := fun L hL => by
    rw [sum_coef, sum_coefD]
    congr 1
    exact List.map_congr_left fun x hx => by rw [rowEq x (hL x hx)]
  have dots : ∑ k ∈ Finset.range places, ((coefD k Q : ℝ) - coefD k N) * lval v e l k = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases c : ∃ x ∈ Q ++ N, kD x.2 = k
    · obtain ⟨x, hx, rfl⟩ := c
      have := h x hx
      simp only [okSize, Bool.and_eq_true, Bool.or_eq_true] at this
      rcases this.1.1.2 with z | z
      · rw [Nat.eq_of_beq_eq_true z]; simp [lval]
      · rw [Nat.eq_of_beq_eq_true z]; ring
    · push Not at c
      rw [coefD_zero fun x hx => c x (by simp [hx]), coefD_zero fun x hx => c x (by simp [hx])]; simp
  have total : ∑ k ∈ Finset.range places, ((coef k Q : ℝ) - coef k N) * lval v e l k = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib] at dots ⊢
    rw [eqL Q fun x hx => by simp [hx], eqL N fun x hx => by simp [hx]]; exact dots
  refine (Finset.sum_eq_zero_iff_of_nonpos fun k _ => ?_).1 total k (Finset.mem_range.2 hk)
  by_cases c : ∃ x ∈ Q ++ N, k1 x.2 = k ∨ k2 x.2 = k
  · obtain ⟨x, hx, hk⟩ := c
    have := h x hx
    simp only [okSize, Bool.and_eq_true] at this
    have w := (R.walk this.1.1.1).1
    rcases hk with rfl | rfl
    · exact okPlace_nonpos S R (bt_lt _) (bt_lt _) w.pa.symm w.ab w.pb this.1.2
    · exact okPlace_nonpos S R (bt_lt _) (bt_lt _) w.ab.symm w.bq w.aq this.2
  · push Not at c
    rw [coef_zero fun x hx => c x (by simp [hx]), coef_zero fun x hx => c x (by simp [hx])]; simp

theorem forced_zero (S : SizeSystem G e l) (R : Read G len B v P) (small : ∀ {i}, P i → i < 32) {Q N : List (ℕ × ℕ)}
    (h : ∀ x ∈ Q ++ N, okSize len B Q N x.2 = true) {x a b : ℕ} (f : forced len B Q N x a b = true) :
    G.Adj (v x) (v a) ∧ G.Adj (v x) (v b) ∧ v a ≠ v b ∧ l (v x) (v a) (v b) = 0 := by
  simp only [forced, Bool.and_eq_true, Bool.or_eq_true, neq_iff] at f
  obtain ⟨⟨⟨xa, xb⟩, ab⟩, c⟩ := f
  have A := R.edge xa; have B' := R.edge xb
  have ha := small A.2.2; have hb := small B'.2.2; have hx := small A.2.1
  refine ⟨A.1, B'.1, fun e => ab (R.inj A.2.2 B'.2.2 e), ?_⟩
  rcases c with c | c
  · exact S.base _ _ _ A.1 B'.1 (R.edge c).1
  · have := pk_lt ha hb
    have t := sizes_terms S R h (k := 1024 * (x + 1) + kD.pk a b) (by unfold places; omega)
    rw [lval_wedge S ha hb] at t
    have p := Nat.le_of_ble_eq_true c
    refine (mul_eq_zero.1 t).resolve_left (ne_of_gt (sub_pos.2 ?_))
    exact_mod_cast p

/-! ### Graphs given by digits -/

theorem read_digits {n len bits : ℕ} (hn : 0 < n) (h : okPad n len bits = true) :
    Read (digitGraph n len bits) len (2 * bits) (fun i => ⟨i % n, Nat.mod_lt _ hn⟩) (· < n) := by
  have low : ∀ {i j}, i < j → bitAt len bits (place i j) = true → j < n := fun {i j} ij b => by
    by_contra c
    have p := tri_mono' (not_lt.1 c)
    unfold bitAt at b
    rw [Bool.and_eq_true, decide_eq_true_eq] at b
    have z : bits % 2 ^ (len - n * (n - 1) / 2) = 0 := Nat.eq_of_beq_eq_true h
    have t := Nat.testBit_mod_two_pow bits (len - n * (n - 1) / 2) (len - 1 - place i j)
    rw [z, Nat.zero_testBit, b.2] at t
    have : len - 1 - place i j < len - n * (n - 1) / 2 := by unfold place at b ⊢; omega
    simp [this] at t
  refine ⟨fun {i j} e => ?_, fun {i j} hi hj e => ?_⟩
  · obtain ⟨ne, b⟩ := ed_iff e
    have m := low (by omega) b
    have hi : i < n := by omega
    have hj : j < n := by omega
    refine ⟨⟨fun c => ne ?_, ?_⟩, hi, hj⟩
    · have := congrArg Fin.val c
      simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using this
    · simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using b
  · have := congrArg Fin.val e
    simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using this
where
  tri_mono' {n j : ℕ} (h : n ≤ j) : n * (n - 1) / 2 ≤ j * (j - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem parity_go {n len bits c : ℕ} (h : parity n len bits c = true) :
    okPad n len bits = true ∧ go len (2 * bits) (c % 1024) isOne (c >>> 10) 0 = true := by
  unfold parity at h
  rw [band_iff, force_eq, force_eq, force_eq] at h
  exact ⟨h.1, by rw [← show Nat.land c 1023 = c % 1024 from Nat.and_two_pow_sub_one_eq_mod c 10]; exact h.2⟩

/-- **The affine system is inconsistent.** -/
theorem parity_system {n len bits c : ℕ} (hn : 0 < n) (h : parity n len bits c = true) (d) (w) :
    ¬SignSystem (digitGraph n len bits) d w :=
  rows_refute (read_digits hn (parity_go h).1) (parity_go h).2 d w

theorem parity_sound {n len bits c : ℕ} (hn : 0 < n) (h : parity n len bits c = true) :
    ¬∃ x, IsEmbedding (digitGraph n len bits) x := fun ⟨_, hx⟩ => by
  obtain ⟨y, hy⟩ := exists_unit hx
  exact parity_system hn h _ _ hy.signSystem

theorem signs_sound {n len bits : ℕ} {t : Tree} (hn : 0 < n) (h : signs n len bits t = true) :
    ¬∃ x, IsEmbedding (digitGraph n len bits) x := fun ⟨_, hx⟩ => by
  obtain ⟨y, hy⟩ := exists_unit hx
  rw [signs, Bool.and_eq_true] at h
  exact tree_sound hy.signSystem hy.edgeTest (read_digits hn h.1) t [] (by simp) h.2

theorem sizes_sound {n len bits x a b c : ℕ} {Q N : List (ℕ × ℕ)} (hn : 0 < n) (h32 : n ≤ 32)
    (h : sizes n len bits x a b c Q N = true) : ¬∃ x, IsEmbedding (digitGraph n len bits) x := fun ⟨_, hx⟩ => by
  obtain ⟨y, hy⟩ := exists_unit hx
  simp only [sizes, Bool.and_eq_true, List.all_eq_true, neq_iff] at h
  obtain ⟨⟨⟨⟨pad, ok⟩, bc⟩, f1⟩, f2⟩ := h
  have R := read_digits hn pad
  have S := hy.sizeSystem
  obtain ⟨xa, xb, ab, z1⟩ := forced_zero S R (fun hi => lt_of_lt_of_le hi h32) ok f1
  obtain ⟨_, xc, ac, z2⟩ := forced_zero S R (fun hi => lt_of_lt_of_le hi h32) ok f2
  simp only [forced, Bool.and_eq_true] at f1 f2
  exact S.once _ _ _ _ xa xb xc ab ac (fun e => bc (R.inj (R.edge f1.1.1.2).2.2 (R.edge f2.1.1.2).2.2 e)) ⟨z1, z2⟩

theorem check_sound {n len bits : ℕ} (hn : 0 < n) (h32 : n ≤ 32) {c : Cert} (h : check n len bits c = true) :
    ¬∃ x, IsEmbedding (digitGraph n len bits) x := by
  cases c with
  | parity c => exact parity_sound hn h
  | signs t => exact signs_sound hn h
  | sizes x a b c P N => exact sizes_sound hn h32 h

/-! ### Graph6 -/

theorem g6Graph_eq (s : String) : g6Graph s = digitGraph (g6Order s) (g6Len s) (g6Bits s) := rfl

theorem char_toNat {k : ℕ} (h : k < 128) : (Char.ofNat k).toNat = k := by
  have all : ∀ k < 128, (Char.ofNat k).toNat = k := by decide
  exact all k h

theorem g6Chars_spec (m : ℕ) : ∀ bits, bits < 64 ^ m → ∀ l : List Char,
    (g6Chars m bits l).length = m + l.length ∧ ∀ s, (g6Chars m bits l).foldl (fun k ch => 64 * k + (ch.toNat - 63)) s =
      l.foldl (fun k ch => 64 * k + (ch.toNat - 63)) (64 ^ m * s + bits) := by
  induction m with
  | zero => intro bits h l; have : bits = 0 := by simpa using h
            subst this; simp [g6Chars]
  | succ m ih =>
    intro bits h l
    have h' : bits / 64 < 64 ^ m := by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rwa [pow_succ] at h
    obtain ⟨h1, h2⟩ := ih _ h' (Char.ofNat (bits % 64 + 63) :: l)
    refine ⟨by rw [g6Chars, h1, List.length_cons]; omega, fun s => ?_⟩
    rw [g6Chars, h2, List.foldl_cons, char_toNat (by omega)]
    congr 1
    rw [pow_succ]; have := Nat.div_add_mod bits 64
    generalize 64 ^ m = z; rw [show z * 64 * s = 64 * (z * s) by ring]; omega

/-- **The graph of the string is the graph of the digits.** -/
theorem notEmbeddable_iff {n m bits : ℕ} (hn : n ≤ 62) (h : bits < 64 ^ m) :
    NotEmbeddable (g6Of n m bits) ↔ ¬∃ x, IsEmbedding (digitGraph n (6 * m) bits) x := by
  have o : g6Order (g6Of n m bits) = n := by
    simp only [g6Order, g6Of, String.toList_ofList, List.headD_cons]; rw [char_toNat (by omega)]; omega
  have s := g6Chars_spec m bits h []
  have a : g6Len (g6Of n m bits) = 6 * m := by
    simp only [g6Len, g6Of, String.toList_ofList, List.tail_cons]; rw [s.1]; simp
  have b : g6Bits (g6Of n m bits) = bits := by
    simp only [g6Bits, g6Of, String.toList_ofList, List.tail_cons]; rw [s.2]; simp
  unfold NotEmbeddable
  rw [g6Graph_eq, o, a, b]

/-- Used by the tables: a list of graphs with parity certificates. -/
theorem parityAll_sound {n m : ℕ} (hn : 0 < n) (h62 : n ≤ 62) {l cs : List ℕ} (h : parityAll n (6 * m) l cs = true)
    (small : (l.all fun b => Nat.blt b (64 ^ m)) = true) : ∀ b ∈ l, NotEmbeddable (g6Of n m b) := by
  intro b hb
  rw [notEmbeddable_iff h62 (by
    have := List.all_eq_true.1 small b hb; exact Nat.le_of_ble_eq_true this)]
  clear small
  induction l generalizing cs with
  | nil => simp at hb
  | cons s l ih =>
    cases cs with
    | nil => exact absurd h (by change ¬false = true; decide)
    | cons c cs =>
      have h : band (parity n (6 * m) s c) (parityAll n (6 * m) l cs) = true := h
      rw [band_iff] at h
      rcases List.mem_cons.1 hb with rfl | hb
      · exact parity_sound hn h.1
      · exact ih h.2 hb

theorem checkAll_sound {n m : ℕ} (hn : 0 < n) (h32 : n ≤ 32) {l : List ℕ} {cs : List Cert} (h : checkAll n (6 * m) l cs = true)
    (small : (l.all fun b => Nat.blt b (64 ^ m)) = true) : ∀ b ∈ l, NotEmbeddable (g6Of n m b) := by
  intro b hb
  rw [notEmbeddable_iff (by omega) (by
    have := List.all_eq_true.1 small b hb; exact Nat.le_of_ble_eq_true this)]
  clear small
  induction l generalizing cs with
  | nil => simp at hb
  | cons s l ih =>
    cases cs with
    | nil => exact absurd h (by simp [checkAll])
    | cons c cs =>
      rw [checkAll, Bool.and_eq_true] at h
      rcases List.mem_cons.1 hb with rfl | hb
      · exact check_sound hn h32 h.1
      · exact ih h.2 hb

end PathSigns
