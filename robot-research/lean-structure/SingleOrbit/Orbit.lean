import SingleOrbit.Statement

/-!
# The orbit of a central triple under the side moves (math-model 061, sections 1 and 2)

Only numbers.  `Inv p i q`: what holds after a reduced word of moves from `p` that ends with the move `i`.
-/

open EqualProducts

namespace SingleOrbit

variable {p q r : Fin 3 → ℝ}

theorem Triple.sum (h : Triple q) {i j k : Fin 3} (d : D i j k) : q i + q j + q k = 1 := by
  have := h.2
  revert d; unfold D
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> linarith

theorem Triple.lt (h : Triple q) (i : Fin 3) : q i < 1 := by
  obtain ⟨j, k, d⟩ := ex_D i
  have := h.sum d; have := h.1 j; have := h.1 k; linarith

theorem triple_of {i j k : Fin 3} (d : D i j k) (h1 : 0 < q i) (h2 : 0 < q j) (h3 : 0 < q k) (s : q i + q j + q k = 1) :
    Triple q := by
  constructor
  · intro l; rcases d.cov l with e | e | e <;> subst e <;> assumption
  · revert d; unfold D; revert s
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> intro s <;> linarith

@[simp] theorem move_same (i : Fin 3) (q : Fin 3 → ℝ) : move i q i = 1 - q i := by simp [move]
theorem move_ne {i j : Fin 3} (h : j ≠ i) (q : Fin 3 → ℝ) : move i q j = q i * q j / (1 - q i) := by simp [move, h]

theorem Triple.move (h : Triple q) (i : Fin 3) : Triple (move i q) := by
  obtain ⟨j, k, d⟩ := ex_D i
  have a := h.1 i; have b := h.1 j; have c := h.1 k; have e := h.lt i; have s := h.sum d
  have e' : 0 < 1 - q i := by linarith
  refine triple_of d (by simpa) (by rw [move_ne d.1.symm]; positivity) (by rw [move_ne d.2.1.symm]; positivity) ?_
  rw [move_same, move_ne d.1.symm, move_ne d.2.1.symm]
  field_simp
  linear_combination q i * s

/-- The moves are involutions. -/
theorem move_move (h : Triple q) (i : Fin 3) : move i (move i q) = q := by
  ext j
  have a := h.1 i; have e := h.lt i
  by_cases hj : j = i
  · subst hj; simp
  · rw [move_ne hj, move_same, move_ne hj]
    have : (1 : ℝ) - q i ≠ 0 := by linarith
    have : q i ≠ 0 := a.ne'
    field_simp; ring_nf; field_simp

theorem Orbit.triple (h : Orbit p q) (hp : Triple p) : Triple q := by
  induction h with
  | refl => exact hp
  | move i _ ih => exact ih.move i

theorem Orbit.trans (h : Orbit p q) (h' : Orbit q r) : Orbit p r := by
  induction h' with
  | refl => exact h
  | move i _ ih => exact ih.move i

theorem Orbit.symm (h : Orbit p q) (hp : Triple p) : Orbit q p := by
  induction h with
  | refl => exact .refl
  | @move i q h ih =>
    have := (Orbit.refl (p := SingleOrbit.move i q)).move i
    rw [move_move (h.triple hp)] at this
    exact this.trans ih

/-- `q` is reached from `p` by a reduced word (no two equal moves in a row) that ends with the move `i`. -/
inductive Red (p : Fin 3 → ℝ) : Fin 3 → (Fin 3 → ℝ) → Prop
  | one (i : Fin 3) : Red p i (move i p)
  | step {i j : Fin 3} {q : Fin 3 → ℝ} : Red p i q → j ≠ i → Red p j (move j q)

theorem Red.orbit {i : Fin 3} (h : Red p i q) : Orbit p q := by
  induction h with
  | one i => exact .move i .refl
  | step _ _ ih => exact ih.move _

theorem Orbit.red (h : Orbit p q) (hp : Triple p) : q = p ∨ ∃ i, Red p i q := by
  induction h with
  | refl => exact .inl rfl
  | @move j q h ih =>
    rcases ih with rfl | ⟨i, hi⟩
    · exact .inr ⟨j, .one j⟩
    by_cases e : j = i
    · subst e
      cases hi with
      | one => exact .inl (move_move hp j)
      | @step i' _ q' hq hne =>
        rw [move_move (hq.orbit.triple hp)]
        exact .inr ⟨i', hq⟩
    · exact .inr ⟨j, .step hi e⟩

/-- After a reduced word that ends with the move `i`: inequalities (1) and the products. -/
structure Inv (p : Fin 3 → ℝ) (i : Fin 3) (q : Fin 3 → ℝ) : Prop where
  t : Triple q
  big : 1 - p i ≤ q i
  small : ∀ j, j ≠ i → q j ≤ p j
  prod : ∀ j k, j ≠ k → q j * q k ≤ p j * p k
  strict : q = p ∨ ∀ j, j ≠ i → q j < p j
  eq : q = move i p ∨ 1 - p i < q i

theorem Red.inv {i : Fin 3} (h : Red p i q) (hp : Triple p) (hc : ∀ i, p i ≤ 1 / 2) : Inv p i q := by
  induction h with
  | one i =>
    have a := hp.1 i; have a' := hc i
    have e' : 0 < 1 - p i := by linarith
    have sm : ∀ j, j ≠ i → move i p j ≤ p j := fun j hj => by
      have := hp.1 j
      rw [move_ne hj, div_le_iff₀ e']; nlinarith
    refine ⟨hp.move i, by simp, sm, ?_, ?_, .inl rfl⟩
    · intro j k hjk
      have pj := hp.1 j; have pk := hp.1 k
      by_cases hj : j = i
      · subst hj; rw [move_same, move_ne hjk.symm]; apply le_of_eq; field_simp
      by_cases hk : k = i
      · subst hk; rw [move_same, move_ne hjk]; apply le_of_eq; field_simp
      · exact mul_le_mul (sm j hj) (sm k hk) ((hp.move i).1 k).le pj.le
    · rcases a'.lt_or_eq with l | l
      · right; intro j hj
        have := hp.1 j
        rw [move_ne hj, div_lt_iff₀ e']; nlinarith
      · left; ext j
        by_cases hj : j = i
        · subst hj; rw [move_same, l]; norm_num
        · rw [move_ne hj, l]; ring
  | @step i j q h hj ih =>
    obtain ⟨tq, big, small, prod, strict, eq⟩ := ih
    obtain ⟨l, d⟩ := ex_D2 hj
    have pj := hp.1 j; have pi := hp.1 i; have pl := hp.1 l
    have qj := tq.1 j; have qi := tq.1 i; have ql := tq.1 l
    have sj := small j hj; have sl := small l d.2.2.symm
    have cj := hc j; have ci := hc i
    have e' : 0 < 1 - q j := by linarith
    have P := prod i j hj.symm
    have ri : move j q i ≤ p i := by
      rw [move_ne hj.symm, div_le_iff₀ e']; nlinarith
    have rl : move j q l ≤ q l := by
      rw [move_ne d.2.1.symm, div_le_iff₀ e']; nlinarith
    refine ⟨tq.move j, by rw [move_same]; linarith, ?_, ?_, ?_, ?_⟩
    · intro m hm
      rcases d.cov m with e | e | e
      · exact absurd e hm
      · rw [e]; exact ri
      · rw [e]; exact rl.trans sl
    · have k1 : move j q j * move j q i ≤ p j * p i := by
        rw [move_same, move_ne hj.symm]
        have : (1 - q j) * (q j * q i / (1 - q j)) = q i * q j := by field_simp
        rw [this]; linarith
      have k2 : move j q j * move j q l ≤ p j * p l := by
        rw [move_same, move_ne d.2.1.symm]
        have : (1 - q j) * (q j * q l / (1 - q j)) = q j * q l := by field_simp
        rw [this]; exact prod j l d.2.1
      have k3 : move j q i * move j q l ≤ p i * p l :=
        mul_le_mul ri (rl.trans sl) ((tq.move j).1 l).le pi.le
      intro m n hmn
      rcases d.cov m with e | e | e <;> rcases d.cov n with e2 | e2 | e2 <;> subst e <;> subst e2 <;>
        first | exact absurd rfl hmn | assumption | rwa [mul_comm, mul_comm (p _)]
    · rcases strict with rfl | s
      · rcases cj.lt_or_eq with l | l
        · right; intro m hm
          have := hp.1 m
          rw [move_ne hm, div_lt_iff₀ e']; nlinarith
        · left; ext m
          by_cases hm : m = j
          · subst hm; rw [move_same, l]; norm_num
          · rw [move_ne hm, l]; ring
      · right; intro m hm
        have s1 := s j hj
        rcases d.cov m with e | e | e
        · exact absurd e hm
        · rw [e, move_ne hj.symm, div_lt_iff₀ e']
          have : p j < 1 - q j := by linarith
          nlinarith
        · rw [e, move_ne d.2.1.symm, div_lt_iff₀ e']; nlinarith
    · rcases strict with rfl | s
      · exact .inl rfl
      · right; rw [move_same]; have := s j hj; linarith

theorem Orbit.inv (h : Orbit p q) (hp : Triple p) (hc : ∀ i, p i ≤ 1 / 2) : q = p ∨ ∃ i, Inv p i q :=
  (h.red hp).imp id fun ⟨i, hi⟩ => ⟨i, hi.inv hp hc⟩

/-- **One central triple per orbit** (section 1). -/
theorem central_unique (hp : Triple p) (hc : ∀ i, p i ≤ 1 / 2) (h : Orbit p q) (hq : ∀ i, q i ≤ 1 / 2) : q = p := by
  rcases h.inv hp hc with e | ⟨i, I⟩
  · exact e
  rcases I.strict with e | s
  · exact e
  obtain ⟨j, k, d⟩ := ex_D i
  have := I.big; have := hq i; have := hc i
  have := s j d.1.symm; have := s k d.2.1.symm
  have := hp.sum d; have := I.t.sum d
  linarith

/-- **The inverse ratio never occurs** (section 2): if `p` is central and `p k ≠ p l`, no triple of the orbit has
`q k : q l = p l : p k`.  No upper bound `p < 1/2` is needed. -/
theorem no_inverse (hp : Triple p) (hc : ∀ i, p i ≤ 1 / 2) (h : Orbit p q) {k l : Fin 3} (hkl : k ≠ l)
    (hne : p k ≠ p l) : p k * q k ≠ p l * q l := by
  -- the last move at `k` or `l` decides
  have good : ∀ {q}, Orbit p q → p k * q k ≠ p l * q l := by
    have one : ∀ {k l : Fin 3} {q}, k ≠ l → Inv p k q → p k * q k ≠ p l * q l := by
      intro k l q hkl I e
      obtain ⟨m, d⟩ := ex_D2 hkl
      have pk := hp.1 k; have pl := hp.1 l; have pm := hp.1 m
      have := hp.sum d
      have a := I.prod k l hkl
      have b := I.big
      have qk := I.t.1 k
      have c : p l < q k := by linarith
      have : q k * q k * p k ≤ p k * p l * p l := by nlinarith
      nlinarith [mul_lt_mul'' c c pl.le pl.le]
    intro q h
    rcases h.red hp with rfl | ⟨i, hi⟩
    · intro e
      have pk := hp.1 k; have pl := hp.1 l
      exact hne (by nlinarith [mul_self_inj_of_nonneg pk.le pl.le |>.1 e])
    induction hi with
    | one i =>
      have I := (Red.one (p := p) i).inv hp hc
      by_cases a : i = k
      · subst a; exact one hkl I
      by_cases b : i = l
      · subst b; exact (one hkl.symm I).symm
      · rw [move_ne (Ne.symm a), move_ne (Ne.symm b)]
        intro e
        have := hp.1 i; have e' : (1 : ℝ) - p i ≠ 0 := by have := hc i; linarith
        field_simp at e
        exact hne ((sq_eq_sq₀ (hp.1 k).le (hp.1 l).le).1 e)
    | @step j i q hq hj ih =>
      have I := (hq.step hj).inv hp hc
      by_cases a : i = k
      · subst a; exact one hkl I
      by_cases b : i = l
      · subst b; exact (one hkl.symm I).symm
      · rw [move_ne (Ne.symm a), move_ne (Ne.symm b)]
        intro e
        have t := hq.orbit.triple hp
        have := t.1 i; have e' : (1 : ℝ) - q i ≠ 0 := by have := t.lt i; linarith
        refine ih hq.orbit ?_
        field_simp at e
        linarith
  exact good h

/-- **The initial ratio does not occur at a `k`-dominant triple** (section 2). -/
theorem no_ratio (hp : Triple p) (hc : ∀ i, p i ≤ 1 / 2) (h : Orbit p q) {k l : Fin 3} (hkl : k ≠ l)
    (hk : p k < 1 / 2) (hq : 1 / 2 < q k) : p k * q l ≠ p l * q k := by
  intro e
  rcases h.inv hp hc with rfl | ⟨i, I⟩
  · linarith
  by_cases a : i = k
  · subst a
    have pk := hp.1 i; have pl := hp.1 l
    have := I.prod i l hkl
    have c : p i < q i := by linarith
    have : q i * q i * p l ≤ p i * p i * p l := by nlinarith
    nlinarith [mul_lt_mul'' c c pk.le pk.le]
  · have := I.small k (Ne.symm a); linarith

end SingleOrbit
