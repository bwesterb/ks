import ExceptionalProducts.Shapes
/-!
# Section 2 of 050c: the colouring rule on the components of the rays that are not standard

`sb s t`: the bit `f(t)` of the text.  One function `t ↦ (⌊t⌋ is even)` on the numbers that are not integers has `f(t+2k) = f(t)` and
`f(-t) ≠ f(t)`; the two conventions of a component are this function and its opposite (`s = True`, `s = False`).  So the statement of
the text that all logarithms of one component lie in one class `{±t+2k}` is not needed.
-/

open scoped InnerProductSpace
open TriangleRules EqualProducts

namespace ExceptionalProducts

/-- Not an integer. -/
def NonInt (t : ℝ) : Prop := ∀ m : ℤ, t ≠ m

theorem NonInt.neg {t : ℝ} (h : NonInt t) : NonInt (-t) := fun m e => h (-m) (by push_cast; linarith)

/-- The bit of `t` for the convention `s`. -/
def sb (s : Prop) (t : ℝ) : Prop := (Even ⌊t⌋ ↔ s)

theorem sb_neg {s : Prop} {t : ℝ} (h : NonInt t) : sb s (-t) ↔ ¬sb s t := by
  have h1 : ⌊-t⌋ = -⌊t⌋ - 1 := by
    rw [Int.floor_eq_iff]; push_cast
    have a := Int.floor_le t; have c := Int.lt_floor_add_one t
    have := h ⌊t⌋
    exact ⟨by linarith, by have := lt_of_le_of_ne a (Ne.symm this); linarith⟩
  have h2 : Even (-⌊t⌋ - 1) ↔ ¬Even ⌊t⌋ := by rw [Int.even_sub]; simp
  unfold sb; rw [h1, h2]; tauto

theorem sb_two {s : Prop} {t : ℝ} (h : NonInt t) : sb s (2 - t) ↔ ¬sb s t := by
  rw [← sb_neg h]; unfold sb
  rw [show (2 : ℝ) - t = -t + ((2 : ℤ) : ℝ) by push_cast; ring, Int.floor_add_intCast, Int.even_add]; simp

/-! ### Standard rays in exponents -/

/-- All exponents are integers. -/
def Std (v : R3) : Prop := ∀ i j, v i ≠ 0 → v j ≠ 0 → ∃ m : ℤ, ex v i j = m

theorem standard_iff (b : OrthonormalBasis (Fin 3) ℝ E) {p : E} : Standard b p ↔ Std (co b p) := by
  unfold Standard Std
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun hi => forall_congr' fun hj => exists_congr fun m => ?_
  unfold ex
  have pos : 0 < |co b p i| / |co b p j| := div_pos (abs_pos.2 hi) (abs_pos.2 hj)
  rw [Real.logb_eq_iff_rpow_eq lam_pos lam_one.ne' pos, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num), eq_comm]
  rw [show (1 / 2 : ℝ) * m = m / 2 by ring]

theorem ex_self {v : R3} {i : Fin 3} (h : v i ≠ 0) : ex v i i = 0 := (ex_zero_iff h h).2 rfl

theorem std_ax {v : R3} {i : Fin 3} (h : Ax i v) : Std v := by
  intro a c ha hc
  have e : ∀ a, v a ≠ 0 → a = i := fun a ha => by_contra fun q => ha (h.2 a q)
  rw [e a ha, e c hc]; exact ⟨0, by rw [ex_self h.1]; simp⟩

theorem std_pl {v : R3} {i j k : Fin 3} (d : D i j k) (h : Pl i v) {m : ℤ} (e : ex v j k = m) : Std v := by
  have vj := h.2 j d.1.symm; have vk := h.2 k d.2.1.symm
  intro a c ha hc
  rcases d.cov a with rfl | rfl | rfl
  · exact absurd h.1 ha
  · rcases d.cov c with rfl | rfl | rfl
    · exact absurd h.1 hc
    · exact ⟨0, by rw [ex_self vj]; simp⟩
    · exact ⟨m, e⟩
  · rcases d.cov c with rfl | rfl | rfl
    · exact absurd h.1 hc
    · exact ⟨-m, by rw [ex_swap vj vk, e]; push_cast; rfl⟩
    · exact ⟨0, by rw [ex_self vk]; simp⟩

theorem std_in {v : R3} {i j : Fin 3} (hj : j ≠ i) (h : InI i v) {m : ℤ} (e : ex v i j = m) : Std v := by
  have key : ∀ l, l ≠ i → ex v i l = m := fun l hl => by rw [h.ex_eq hl hj, e]
  intro a c _ _
  by_cases ha : a = i
  · subst ha
    by_cases hc : c = a
    · subst hc; exact ⟨0, by rw [ex_self (h.1 c)]; simp⟩
    · exact ⟨m, key c hc⟩
  · by_cases hc : c = i
    · subst hc; exact ⟨-m, by rw [ex_swap (h.1 c) (h.1 a), key a ha]; push_cast; rfl⟩
    · exact ⟨0, by rw [(ex_zero_iff (h.1 a) (h.1 c)).2 (h.2 a c ha hc)]; simp⟩

theorem out_pl {v : R3} {i j k : Fin 3} (d : D i j k) (h : Pl i v) (o : ¬Std v) : NonInt (ex v j k) := fun _ e => o (std_pl d h e)
theorem out_in {v : R3} {i j : Fin 3} (hj : j ≠ i) (h : InI i v) (o : ¬Std v) : NonInt (ex v i j) := fun _ e => o (std_in hj h e)

theorem inI_uniq {v : R3} {i q : Fin 3} (h : InI i v) (h' : InI q v) (o : ¬Std v) : i = q := by
  by_contra ne
  obtain ⟨k, d⟩ := ex_D2 ne
  apply out_in d.1.symm h o 0
  rw [Int.cast_zero, ex_zero_iff (h.1 i) (h.1 q), h'.2 i k d.1 d.2.2.symm]
  exact h.2 k q d.2.1.symm d.1.symm

theorem pl_uniq {v : R3} {i q : Fin 3} (h : Pl i v) (h' : Pl q v) : i = q := by
  by_contra ne; exact h'.2 i ne h.1

theorem D_third {i j k k' : Fin 3} (d : D i j k) (d' : D i j k') : k = k' := by
  rcases d.cov k' with h | h | h
  · exact absurd h.symm d'.2.1
  · exact absurd h.symm d'.2.2
  · exact h.symm

/-! ### The rule -/

variable {V : Type} (y : V → R3) (c : Set V) (A : Fin 3) (s : Prop)

/-- **The rule of 050c**, for the selected axis `A` and the chosen set `c` outside: a plane ray in plane `i ≠ A` gets the bit of the ratio of its
`A`-coordinate to the other one, in plane `A` it gets 0; `Xᵢ(u)`, `t = log u`, gets `f(t)` if `i = A` and `f(-t)` if not, but 0 if a ray of `c` in
plane `i` is orthogonal to it. -/
def Rule (v : V) : Prop :=
  (∃ i k, Pl i (y v) ∧ D i A k ∧ sb s (ex (y v) A k)) ∨
    ∃ i j, InI i (y v) ∧ j ≠ i ∧ (∀ u ∈ c, Pl i (y u) → dot (y u) (y v) ≠ 0) ∧ sb s (if i = A then ex (y v) i j else -ex (y v) i j)

variable {y c A s}

theorem rule_pl {v : V} {i k : Fin 3} (d : D i A k) (h : Pl i (y v)) : Rule y c A s v ↔ sb s (ex (y v) A k) := by
  constructor
  · rintro (⟨i', k', h', d', e⟩ | ⟨i', j', h', -⟩)
    · obtain rfl := pl_uniq h h'; obtain rfl := D_third d d'; exact e
    · exact absurd h.1 (h'.1 i)
  · intro e; exact .inl ⟨i, k, h, d, e⟩

theorem rule_plA {v : V} (h : Pl A (y v)) : ¬Rule y c A s v := by
  rintro (⟨i', k', h', d', -⟩ | ⟨i', j', h', -⟩)
  · exact d'.1 (pl_uniq h h').symm
  · exact h'.1 A h.1

theorem rule_in {v : V} {i j : Fin 3} (hj : j ≠ i) (h : InI i (y v)) (o : ¬Std (y v)) :
    Rule y c A s v ↔ (∀ u ∈ c, Pl i (y u) → dot (y u) (y v) ≠ 0) ∧ sb s (if i = A then ex (y v) i j else -ex (y v) i j) := by
  constructor
  · rintro (⟨i', k', h', -⟩ | ⟨i', j', h', hj', e1, e2⟩)
    · exact absurd h'.1 (h.1 i')
    · obtain rfl := inI_uniq h h' o; rw [h.ex_eq hj hj']; exact ⟨e1, e2⟩
  · rintro ⟨e1, e2⟩; exact .inr ⟨i, j, h, hj, e1, e2⟩

/-- **One designated ray can be made 0** by the choice of the convention. -/
theorem rule_flip {v : V} (o : ¬Std (y v)) : ∃ s : Prop, ¬Rule y c A s v := by
  by_contra q
  push Not at q
  have a := q True; have a' := q False
  rcases a with ⟨i, k, h, d, e⟩ | ⟨i, j, h, hj, -, e⟩
  · rw [rule_pl d h] at a'; unfold sb at e a'; tauto
  · rw [rule_in hj h o] at a'; have := a'.2; unfold sb at e this; tauto

/-! ### Right angles -/

/-- **Two orthogonal rays that are not standard**, same convention, not both chosen. -/
theorem rule_pair {v w : V} (hv : y v ≠ 0) (hw : y w ≠ 0) (tv : In (y v) → ∃ i, InI i (y v)) (tw : In (y w) → ∃ i, InI i (y w))
    (eq : In (y v) → In (y w) → EqProd (y v) (y w)) (h0 : dot (y v) (y w) = 0) (ov : ¬Std (y v)) (ow : ¬Std (y w)) :
    ¬(Rule y c A s v ∧ Rule y c A s w) := by
  have pi : ∀ {v w : V} {i l : Fin 3}, Pl i (y v) → InI l (y w) → ¬Std (y v) → ¬Std (y w) → dot (y v) (y w) = 0 →
      ¬(Rule y c A s v ∧ Rule y c A s w) := by
    intro v w i l kv kw ov ow h0
    rintro ⟨r1, r2⟩
    by_cases iA : i = A
    · subst iA; exact rule_plA kv r1
    obtain ⟨k, d⟩ := ex_D2 iA
    have e := pl_other d kv (kw.1 A) (kw.1 k) h0
    rw [rule_pl d kv] at r1
    have li : l ≠ i := by
      rintro rfl
      exact out_pl d kv ov 0 (by rw [pl_diag d kv kw h0]; simp)
    rcases d.cov l with h | h | h
    · exact li h
    · subst h
      rw [rule_in d.2.2.symm kw ow, ite_eq_left rfl] at r2
      rw [e, sb_neg (out_in d.2.2.symm kw ow)] at r1
      exact r1 r2.2
    · subst h
      rw [rule_in d.2.2 kw ow, ite_eq_right d.2.2.symm] at r2
      rw [e, ← ex_swap (kw.1 A) (kw.1 l), ] at r1
      rw [sb_neg (out_in d.2.2 kw ow)] at r2
      exact r2.2 r1
  rcases kinds hv with ⟨i, kv⟩ | ⟨i, kv⟩ | kv
  · exact absurd (std_ax kv) ov
  · rcases kinds hw with ⟨l, kw⟩ | ⟨l, kw⟩ | kw
    · exact absurd (std_ax kw) ow
    · rintro ⟨r1, r2⟩
      have := pl_pl kv kw h0; subst this
      by_cases iA : l = A
      · subst iA; exact rule_plA kv r1
      obtain ⟨k, d⟩ := ex_D2 iA
      rw [rule_pl d kv] at r1; rw [rule_pl d kw] at r2
      rw [pl_other d kv (kw.2 A d.1.symm) (kw.2 k d.2.1.symm) h0, sb_neg (out_pl d kw ow)] at r1
      exact r1 r2
    · obtain ⟨l, iw⟩ := tw kw; exact pi kv iw ov ow h0
  · rcases kinds hw with ⟨l, kw⟩ | ⟨l, kw⟩ | kw
    · exact absurd (std_ax kw) ow
    · obtain ⟨i, iv⟩ := tv kv
      rw [and_comm]; exact pi kw iv ow ov (by rw [EqualProducts.dot_comm]; exact h0)
    · rintro ⟨r1, r2⟩
      obtain ⟨i, iv⟩ := tv kv; obtain ⟨l, iw⟩ := tw kw
      rcases pair_InI iv iw h0 (eq kv kw) with ⟨q, r, t, d, a1, a2, e, -⟩ | ⟨h, -⟩
      · rw [rule_in d.1.symm a1 ov] at r1; rw [rule_in d.1.symm a2 ow] at r2
        have e : ex (y w) q r = 2 - ex (y v) q r := by linarith
        have n := out_in d.1.symm a1 ov
        have r1 := r1.2; have r2 := r2.2
        rw [e] at r2
        split_ifs at r1 r2
        · exact (sb_two n).1 r2 r1
        · rw [← e, sb_neg (out_in d.1.symm a2 ow), e, sb_two n] at r2
          exact r2 ((sb_neg n).1 r1)
      · obtain ⟨j, k, d⟩ := ex_D i
        exact ov (std_in d.1.symm iv (m := -2) (by rw [h j d.1.symm]; norm_num))

/-- **A right angle between a ray that is not standard and a standard one of `c`**: the first is not chosen. -/
theorem rule_std {v w : V} (hw : y w ≠ 0) (tw : In (y w) → ∃ i, InI i (y w))
    (eq : In (y v) → In (y w) → EqProd (y v) (y w)) (h0 : dot (y v) (y w) = 0) (ov : ¬Std (y v)) (sw : Std (y w))
    (hc : w ∈ c) (ax : ∀ i, Ax i (y w) → i = A) : ¬Rule y c A s v := by
  rintro (⟨i, k, h, d, -⟩ | ⟨i, j, h, hj, e1, -⟩)
  · have n := out_pl d h ov
    have a := h.2 A d.1.symm; have a' := h.2 k d.2.1.symm
    rcases kinds hw with ⟨l, kw⟩ | ⟨l, kw⟩ | kw
    · exact d.1 ((pl_ax h kw h0).symm.trans (ax l kw))
    · have := pl_pl h kw h0; subst this
      obtain ⟨m, hm⟩ := sw A k (kw.2 A d.1.symm) (kw.2 k d.2.1.symm)
      exact n (-m) (by rw [pl_other d h (kw.2 A d.1.symm) (kw.2 k d.2.1.symm) h0, hm]; push_cast; rfl)
    · obtain ⟨m, hm⟩ := sw A k (kw A) (kw k)
      exact n (-m) (by rw [pl_other d h (kw A) (kw k) h0, hm]; push_cast; rfl)
  · rcases kinds hw with ⟨l, kw⟩ | ⟨l, kw⟩ | kw
    · exact in_ax h.1 kw h0
    · rw [EqualProducts.dot_comm] at h0
      by_cases li : l = i
      · subst li; exact e1 w hc kw h0
      · obtain ⟨k, d⟩ := ex_D2 li
        obtain ⟨m, hm⟩ := sw i k (kw.2 i d.1.symm) (kw.2 k d.2.1.symm)
        have := pl_other d kw (h.1 i) (h.1 k) h0
        exact out_in d.2.2.symm h ov (-m) (by push_cast; linarith)
    · obtain ⟨l, iw⟩ := tw kw
      rcases pair_InI h iw h0 (eq h.1 kw) with ⟨q, r, t, d, a1, a2, e, -⟩ | ⟨h', -⟩
      · obtain ⟨m, hm⟩ := sw q r (kw q) (kw r)
        exact out_in d.1.symm a1 ov (2 - m) (by push_cast; linarith)
      · exact out_in hj h ov (-2) (by rw [h' j hj]; norm_num)

/-! ### Bases -/

/-- The mate of a plane ray: one of the two is chosen, or the axis is `A`. -/
theorem rule_mates {v w : V} {i : Fin 3} (hv : Pl i (y v)) (hw : Pl i (y w)) (h0 : dot (y v) (y w) = 0) (ov : ¬Std (y v)) (iA : i ≠ A) :
    ¬Std (y w) ∧ (Rule y c A s v ∨ Rule y c A s w) := by
  obtain ⟨k, d⟩ := ex_D2 iA
  have e := pl_other d hv (hw.2 A d.1.symm) (hw.2 k d.2.1.symm) h0
  have n := out_pl d hv ov
  have ow : ¬Std (y w) := fun q => by
    obtain ⟨m, hm⟩ := q A k (hw.2 A d.1.symm) (hw.2 k d.2.1.symm)
    exact n (-m) (by rw [e, hm]; push_cast; rfl)
  refine ⟨ow, ?_⟩
  rw [rule_pl d hv, rule_pl d hw, e, sb_neg (out_pl d hw ow)]; tauto

/-- The partner of an interior ray in a side base: both are not standard, the diagonal is, and one of the three is chosen. -/
theorem rule_side {v u w : V} {i : Fin 3} (hv : In (y v)) (hw : In (y w)) (hu : Pl i (y u)) (eq : EqProd (y v) (y w))
    (vu : dot (y v) (y u) = 0) (vw : dot (y v) (y w) = 0) (uw : dot (y u) (y w) = 0) (ov : ¬Std (y v))
    (only : ∀ u' ∈ c, Pl i (y u') → (dot (y u') (y v) = 0 ∨ dot (y u') (y w) = 0) → u ∈ c) :
    ¬Std (y w) ∧ Std (y u) ∧ (u ∈ c ∨ Rule y c A s v ∨ Rule y c A s w) := by
  obtain ⟨j, k, d⟩ := ex_D i
  have uv : dot (y u) (y v) = 0 := by rw [EqualProducts.dot_comm]; exact vu
  have b := base_plane d hu hv hw uv uw vw eq
  have iv := InI.of d hv b.1; have iw := InI.of d hw b.2
  have su : Std (y u) := std_pl d hu (m := 0) (by rw [pl_diag d hu iv uv]; simp)
  rcases pair_InI iv iw vw eq with ⟨q, r, t, d', h1, h2, h3, -⟩ | ⟨h, -⟩
  · have := inI_uniq iv h1 ov; subst this
    have n := out_in d'.1.symm h1 ov
    have e2 : ex (y w) i r = 2 - ex (y v) i r := by linarith
    have ow : ¬Std (y w) := fun q => by
      obtain ⟨m, hm⟩ := q i r (hw i) (hw r)
      exact n (2 - m) (by push_cast; linarith)
    refine ⟨ow, su, ?_⟩
    by_cases hc : u ∈ c
    · exact .inl hc
    right
    rw [rule_in d'.1.symm h1 ov, rule_in d'.1.symm h2 ow]
    have c1 : ∀ u' ∈ c, Pl i (y u') → dot (y u') (y v) ≠ 0 := fun u' h p q => hc (only u' h p (.inl q))
    have c2 : ∀ u' ∈ c, Pl i (y u') → dot (y u') (y w) ≠ 0 := fun u' h p q => hc (only u' h p (.inr q))
    have n2 := out_in d'.1.symm h2 ow
    by_cases iA : i = A
    · rw [ite_eq_left iA, ite_eq_left iA, e2, sb_two n]; tauto
    · rw [ite_eq_right iA, ite_eq_right iA, sb_neg n2, e2, sb_two n, sb_neg n]; tauto
  · exact absurd (std_in d.1.symm iv (m := -2) (by rw [h j d.1.symm]; norm_num)) ov

end ExceptionalProducts
