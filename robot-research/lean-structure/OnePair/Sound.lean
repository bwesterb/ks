import OnePair.Machine

/-! # Soundness of the enumeration of labelled boards -/

namespace OnePair.Mach
open OneSide.Machine

/-! ### Bits -/

theorem z0_iff {a : ℕ} : z0 a = true ↔ ∀ i, tb a i = false := by
  refine ⟨fun h => zero_bits h, fun h => ?_⟩
  have : a = 0 := Nat.eq_of_testBit_eq fun i => by rw [← tb_eq, h i, Nat.zero_testBit]
  rw [this]; rfl

theorem z0_land {a b : ℕ} : z0 (Nat.land a b) = true ↔ ∀ i, tb a i = true → tb b i = true → False := by
  rw [z0_iff]
  refine forall_congr' fun i => ?_
  rw [tb_and]; cases tb a i <;> cases tb b i <;> simp

theorem z0_not {a : ℕ} : (!z0 a) = true ↔ ∃ i, tb a i = true := by
  rw [Bool.not_eq_true', ← Bool.not_eq_true, z0_iff]; push Not
  simp

theorem z0_land_not {a b : ℕ} : (!z0 (Nat.land a b)) = true ↔ ∃ i, tb a i = true ∧ tb b i = true := by
  rw [z0_not]; simp only [tb_and, Bool.and_eq_true]

theorem tb_bp {x i : ℕ} : tb (bp x) i = true ↔ i = x := by rw [bp, tb_one, decide_eq_true_eq]

theorem tb_r8 {R x y : ℕ} : tb (r8 R x) y = true ↔ y < 8 ∧ tb R (8 * x + y) = true := by
  rw [r8, tb_and, tb_shr, Bool.and_eq_true, tb_eq 255, show 255 = 2 ^ 8 - 1 by norm_num, Nat.testBit_two_pow_sub_one,
    decide_eq_true_eq, and_comm]; rfl

theorem r8_lt (R x : ℕ) : r8 R x < 2 ^ 8 := by
  have h1 : (Nat.shiftRight R (Nat.mul 8 x)) &&& 255 ≤ 255 := Nat.and_le_right
  exact lt_of_le_of_lt h1 (by norm_num)

theorem below_iff {p : ℕ → Bool} {n : ℕ} : below n p = true ↔ ∀ i < n, p i = true := by
  refine ⟨below_spec, ?_⟩
  induction n with
  | zero => intro _; rfl
  | succ n ih => intro h; rw [below, h n (by omega), ih fun i hi => h i (by omega)]; rfl

theorem p8_any {p : ℕ → Bool} : p8.any p = true ↔ ∃ x < 8, p x = true := by
  rw [List.any_eq_true]
  exact ⟨fun ⟨x, h, k⟩ => ⟨x, by revert h; simp only [p8]; intro h; fin_cases h <;> norm_num, k⟩,
    fun ⟨x, h, k⟩ => ⟨x, by interval_cases x <;> decide, k⟩⟩

theorem bimp_iff {a b : Bool} : bimp a b = true ↔ (a = true → b = true) := by cases a <;> cases b <;> simp [bimp]

/-! ### Labelled boards on the points `0, ..., n - 1` -/

/-- A full board on `n ≤ 8` points of the graph `A`, with labels `l` (0: none) and the relation `m` of mates. -/
structure Lab8 (n A : ℕ) (l : ℕ → ℕ) (m : ℕ → ℕ → Prop) : Prop where
  n8 : n ≤ 8
  pts : ∀ x y, Ad A x y → x < n ∧ y < n
  symm : ∀ x y, Ad A x y → Ad A y x
  irr : ∀ x, ¬Ad A x x
  same : ∀ x y d, x ≠ y → l x = l y → l x ≠ 0 → Ad A x d → ¬Ad A y d
  mate : ∀ x y, Ad A x y → ¬m (l x) (l y)
  deg0 : ∀ x < n, l x = 0 → ∃ b d e, b ≠ d ∧ b ≠ e ∧ d ≠ e ∧ Ad A x b ∧ Ad A x d ∧ Ad A x e
  cov : ∀ x < n, (∃ b d, Ad A x b ∧ Ad A b d ∧ Ad A x d) ∨ ∃ y, Ad A x y ∧ l x = l y ∧ l x ≠ 0
  sign : ∀ i i' j j' k, k ≠ 0 → m i i' → m j j' → (∃ a b c, Ad A a b ∧ Ad A b c ∧ Ad A a c ∧ l a = i ∧ l b = j' ∧ l c = k) →
    ¬∃ a b c, Ad A a b ∧ Ad A b c ∧ Ad A a c ∧ l a = i' ∧ l b = j ∧ l c = k
  msymm : ∀ i j, m i j → m j i
  mne : ∀ i j, m i j → i ≠ 0 ∧ i ≠ j
  muniq : ∀ i j k, m i j → m i k → j = k

/-- A choice of labels that no independent set solves. -/
structure Uns (n A : ℕ) (l : ℕ → ℕ) (m : ℕ → ℕ → Prop) (S : Set ℕ) : Prop where
  one : ∀ i j, m i j → (i ∈ S ↔ j ∉ S)
  fail : ∀ I : ℕ → Prop, (∀ x, I x → x < n) → (∀ x y, I x → I y → ¬Ad A x y) → (∀ x, I x → l x ≠ 0 → l x ∉ S) →
    (∀ x y z, Ad A x y → Ad A y z → Ad A x z → I x ∨ I y ∨ I z) →
    ∃ x y, Ad A x y ∧ l x = l y ∧ l x ≠ 0 ∧ l x ∉ S ∧ ¬I x ∧ ¬I y

/-- Two points with labels that are different and not mates, one of them in each choice of `F`. -/
def Hits (n : ℕ) (l : ℕ → ℕ) (m : ℕ → ℕ → Prop) (F : Set (Set ℕ)) (x y : ℕ) : Prop :=
  x < n ∧ y < n ∧ l x ≠ 0 ∧ l y ≠ 0 ∧ l x ≠ l y ∧ ¬m (l x) (l y) ∧ ∀ S ∈ F, l x ∈ S ∨ l y ∈ S

/-- What the check shows for the unsolvable choices `F`. -/
def Concl (n : ℕ) (l : ℕ → ℕ) (m : ℕ → ℕ → Prop) (F : Set (Set ℕ)) : Prop :=
  F = ∅ ∨ (∃ x < n, l x ≠ 0 ∧ ∀ S ∈ F, l x ∈ S) ∨ ∃ x y, Hits n l m F x y ∧
    ((∃ z w, Hits n l m F z w ∧ ¬(l x = l z ∧ l y = l w) ∧ ¬(l x = l w ∧ l y = l z)) ∨
      (n = 8 ∧ ∃ s : Finset ℕ, s.card = 6 ∧ (∀ x ∈ s, x < n ∧ l x ≠ 0) ∧ Set.InjOn l s))

section
variable {n A : ℕ} {l : ℕ → ℕ} {m : ℕ → ℕ → Prop} {D : Dat}

/-! ### The data -/

structure Good8 (n A : ℕ) (D : Dat) : Prop where
  r : ∀ {x y}, x < 8 → (tb (r8 D.R x) y = true ↔ y < 8 ∧ Ad A x y)
  c : ∀ {x y}, x < 8 → tb (r8 D.C x) y = true → x ≠ y ∧ ∃ d, Ad A x d ∧ Ad A y d
  z : ∀ x < n, tb D.Z x = true ∨ OneSide.Machine.two (row A x) = true ∨ noTri A x = true
  t : ∀ x < n, tb D.T x = true ∨ noTri A x = true
  i1 : ∀ i ∈ D.I, ∀ x < 8, ∀ y < 8, tb i x = true → tb i y = true → ¬Ad A x y
  i2 : ∀ i ∈ D.I, ∀ x < 8, ∀ y < 8, ∀ z < 8, Ad A x y → Ad A y z → Ad A x z → tb i x = true ∨ tb i y = true ∨ tb i z = true
  q : ∀ q ∈ D.t, ∀ x < 8, ∀ y < 8, tb q x = true → tb q y = true → x ≠ y → Ad A x y

theorem good8_of (h : okD n A D = true) : Good8 n A D := by
  simp only [okD, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have a8 : ∀ {R x y : ℕ}, y < 8 → (ad8 R x y = true ↔ tb (r8 R x) y = true) := fun {R x y} hy => by
    rw [tb_r8]; exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩
  have hr : ∀ {x y}, x < 8 → (tb (r8 D.R x) y = true ↔ y < 8 ∧ Ad A x y) := by
    intro x y hx
    by_cases hy : y < 8
    · have := below_spec (below_spec h1 x hx) y hy
      rw [← a8 hy]
      cases e : ad8 D.R x y
      · rw [e, Bool.cond_false, Bool.not_eq_true'] at this
        simp only [Bool.false_eq_true, false_iff, not_and]
        intro _ k; rw [adj_iff.2 k] at this; exact absurd this (by decide)
      · rw [e, Bool.cond_true] at this
        exact ⟨fun _ => ⟨hy, adj_iff.1 this⟩, fun _ => rfl⟩
    · exact ⟨fun h => absurd (tb_r8.1 h).1 hy, fun h => absurd h.1 hy⟩
  have rs : ∀ {x y}, x < 8 → y < 8 → (ad8 D.R x y = true ↔ Ad A x y) := fun hx hy => by
    rw [a8 hy, hr hx]; exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
  refine ⟨hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx h
    have hy := (tb_r8.1 h).1
    have := bimp_iff.1 (below_spec (below_spec h2 x hx) y hy) ((a8 hy).2 h)
    rw [Bool.and_eq_true, z0_land_not] at this
    obtain ⟨n1, d, d1, d2⟩ := this
    exact ⟨fun e => by rw [e, Nat.beq_refl] at n1; exact absurd n1 (by decide), d, ((hr hx).1 d1).2, ((hr hy).1 d2).2⟩
  · intro x hx
    have := below_spec h3 x hx
    rwa [Bool.or_eq_true, Bool.or_eq_true] at this
  · intro x hx
    have := below_spec h4 x hx
    rwa [Bool.or_eq_true] at this
  · intro i hi x hx y hy ix iy a
    have := below_spec (List.all_eq_true.1 h5 i hi) x hx
    rw [ix, Bool.cond_true] at this
    exact z0_land.1 this y iy ((hr hx).2 ⟨hy, a⟩)
  · intro i hi x hx y hy z hz a b c
    have := below_spec (List.all_eq_true.1 h5 i hi) x hx
    by_cases ix : tb i x = true
    · exact Or.inl ix
    rw [Bool.not_eq_true] at ix
    rw [ix, Bool.cond_false] at this
    have := bimp_iff.1 (below_spec this y hy) ((rs hx hy).2 a)
    rw [Bool.or_eq_true] at this
    refine Or.inr (this.imp_right fun h => ?_)
    refine bimp_iff.1 (below_spec h z hz) ?_
    rw [Bool.and_eq_true]; exact ⟨(rs hx hz).2 c, (rs hy hz).2 b⟩
  · intro q hq x hx y hy qx qy hne
    have := bimp_iff.1 (below_spec (bimp_iff.1 (below_spec (List.all_eq_true.1 h6 q hq) x hx) qx) y hy) qy
    rw [Bool.or_eq_true] at this
    exact (rs hx hy).1 (this.resolve_left fun h => hne (Nat.eq_of_beq_eq_true h))

/-! ### The states -/

/-- The axis `a` holds the points before `x` with the label `p` and with its mate. -/
def Ex (l : ℕ → ℕ) (m : ℕ → ℕ → Prop) (x : ℕ) (a : ℕ × ℕ) (p : ℕ) : Prop :=
  p ≠ 0 ∧ (∀ y, tb a.1 y = true ↔ y < x ∧ l y = p) ∧ ∀ y, tb a.2 y = true ↔ y < x ∧ m p (l y)

structure Rep (l : ℕ → ℕ) (m : ℕ → ℕ → Prop) (x : ℕ) (as : Ax) (ps : List ℕ) : Prop where
  ax : List.Forall₂ (Ex l m x) as ps
  sep : ps.Pairwise fun p q => p ≠ q ∧ ¬m p q
  all : ∀ y < x, l y ≠ 0 → ∃ p ∈ ps, l y = p ∨ m p (l y)

theorem f2_left {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : List.Forall₂ R as bs) :
    ∀ a ∈ as, ∃ b ∈ bs, R a b := by
  induction h with
  | nil => intro a h; exact absurd h List.not_mem_nil
  | cons h1 _ ih =>
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, h1⟩
    · obtain ⟨b, hb, r⟩ := ih a ha; exact ⟨b, List.mem_cons_of_mem _ hb, r⟩

theorem f2_right {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : List.Forall₂ R as bs) :
    ∀ b ∈ bs, ∃ a ∈ as, R a b := by
  induction h with
  | nil => intro a h; exact absurd h List.not_mem_nil
  | cons h1 _ ih =>
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, h1⟩
    · obtain ⟨b, hb, r⟩ := ih a ha; exact ⟨b, List.mem_cons_of_mem _ hb, r⟩

theorem Ex.keep {x : ℕ} {a : ℕ × ℕ} {p : ℕ} (h : Ex l m x a p) (h1 : l x ≠ p) (h2 : ¬m p (l x)) : Ex l m (x + 1) a p := by
  obtain ⟨h0, a1, a2⟩ := h
  refine ⟨h0, fun y => ?_, fun y => ?_⟩
  · rw [a1]
    refine ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 h.1 with k | rfl
    exacts [k, absurd h.2 h1]
  · rw [a2]
    refine ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 h.1 with k | rfl
    exacts [k, absurd h.2 h2]

variable (L : Lab8 n A l m) (G : Good8 n A D)
include L G

theorem ins_spec {x : ℕ} (hx : x < n) : ∀ {as : Ax} {ps : List ℕ}, List.Forall₂ (Ex l m x) as ps →
    ps.Pairwise (fun p q => p ≠ q ∧ ¬m p q) → (∃ p ∈ ps, l x = p ∨ m p (l x)) →
    ∃ as' ∈ ins (r8 D.R x) (r8 D.C x) (bp x) as, List.Forall₂ (Ex l m (x + 1)) as' ps := by
  intro as ps h
  have x8 : x < 8 := lt_of_lt_of_le hx L.n8
  induction h with
  | nil => rintro - ⟨p, hp, -⟩; exact absurd hp List.not_mem_nil
  | @cons a p as ps h1 h2 ih =>
    intro hs hp
    rw [List.pairwise_cons] at hs
    obtain ⟨p0, a1, a2⟩ := h1
    have rest : (l x = p ∨ m p (l x)) → List.Forall₂ (Ex l m (x + 1)) as ps := by
      intro hl
      have : ∀ q ∈ ps, l x ≠ q ∧ ¬m q (l x) := by
        intro q hq
        obtain ⟨k1, k2⟩ := hs.1 q hq
        rcases hl with rfl | hl
        · exact ⟨k1, fun k => k2 (L.msymm _ _ k)⟩
        · refine ⟨fun e => k2 (e ▸ hl), fun k => k1 ?_⟩
          exact L.muniq _ _ _ (L.msymm _ _ hl) (L.msymm _ _ k)
      clear ih hs hp
      induction h2 with
      | nil => exact .nil
      | cons e1 _ ih' =>
        exact .cons (e1.keep (this _ List.mem_cons_self).1 (this _ List.mem_cons_self).2)
          (ih' fun q hq => this q (List.mem_cons_of_mem _ hq))
    rw [ins]
    by_cases c1 : l x = p
    · refine ⟨(Nat.lor a.1 (bp x), a.2) :: as, List.mem_append_left _ ?_, .cons ⟨p0, fun y => ?_, fun y => ?_⟩ (rest (Or.inl c1))⟩
      · have k1 : z0 (Nat.land (r8 D.C x) a.1) = true := z0_land.2 fun y h1 h2 => by
          obtain ⟨ne, d, d1, d2⟩ := G.c x8 h1
          have := ((a1 y).1 h2).2
          exact L.same x y d ne (by rw [c1, this]) (by rw [c1]; exact p0) d1 d2
        have k2 : z0 (Nat.land (r8 D.R x) a.2) = true := z0_land.2 fun y h1 h2 => by
          exact L.mate x y ((G.r x8).1 h1).2 (c1 ▸ ((a2 y).1 h2).2)
        rw [k1, k2]; exact List.mem_cons_self
      · change tb (Nat.lor a.1 (bp x)) y = true ↔ _
        rw [tb_or, Bool.or_eq_true, a1, tb_bp]
        constructor
        · rintro (h | rfl); exacts [⟨by omega, h.2⟩, ⟨by omega, c1⟩]
        · rintro ⟨h1, h2⟩; rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with k | k
          exacts [Or.inl ⟨k, h2⟩, Or.inr k]
      · change tb a.2 y = true ↔ _
        rw [a2]
        refine ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨?_, h.2⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h.1 with k | rfl
        exacts [k, absurd (c1 ▸ h.2) fun k => (L.mne _ _ k).2 rfl]
    by_cases c2 : m p (l x)
    · refine ⟨(a.1, Nat.lor a.2 (bp x)) :: as, List.mem_append_right _ (List.mem_append_left _ ?_),
        .cons ⟨p0, fun y => ?_, fun y => ?_⟩ (rest (Or.inr c2))⟩
      · have k1 : z0 (Nat.land (r8 D.C x) a.2) = true := z0_land.2 fun y h1 h2 => by
          obtain ⟨ne, d, d1, d2⟩ := G.c x8 h1
          have := L.muniq _ _ _ ((a2 y).1 h2).2 c2
          exact L.same x y d ne this.symm (L.mne _ _ (L.msymm _ _ c2)).1 d1 d2
        have k2 : z0 (Nat.land (r8 D.R x) a.1) = true := z0_land.2 fun y h1 h2 => by
          exact L.mate x y ((G.r x8).1 h1).2 (((a1 y).1 h2).2 ▸ L.msymm _ _ c2)
        rw [k1, k2]; exact List.mem_cons_self
      · change tb a.1 y = true ↔ _
        rw [a1]
        refine ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨?_, h.2⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h.1 with k | rfl
        exacts [k, absurd h.2 c1]
      · change tb (Nat.lor a.2 (bp x)) y = true ↔ _
        rw [tb_or, Bool.or_eq_true, a2, tb_bp]
        constructor
        · rintro (h | rfl); exacts [⟨by omega, h.2⟩, ⟨by omega, c2⟩]
        · rintro ⟨h1, h2⟩; rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with k | k
          exacts [Or.inl ⟨k, h2⟩, Or.inr k]
    obtain ⟨as', h3, h4⟩ := ih hs.2 (by
      obtain ⟨q, hq, hl⟩ := hp
      rcases List.mem_cons.1 hq with rfl | hq
      exacts [absurd hl (not_or.2 ⟨c1, c2⟩), ⟨q, hq, hl⟩])
    exact ⟨a :: as', List.mem_append_right _ (List.mem_append_right _ (List.mem_map.2 ⟨as', h3, rfl⟩)),
      .cons (Ex.keep ⟨p0, a1, a2⟩ c1 c2) h4⟩

omit G in
theorem tri_lt {x b d : ℕ} (h1 : Ad A x b) (h2 : Ad A b d) : x < 8 ∧ b < 8 ∧ d < 8 := by
  have a := L.pts _ _ h1; have b := L.pts _ _ h2; have := L.n8; omega

omit L G in
theorem noTri8 {x : ℕ} (h : noTri A x = true) {y z : ℕ} (hA : Shape A) (xy : Ad A x y) (yz : Ad A y z)
    (xz : Ad A x z) : False := by
  have h2 := zero_bits (List.all_eq_true.1 h (7 * y) (mem_bits (row_lt A x) ((row_bit hA xy.1).2 xy))) (7 * z)
  rw [tb_and, (row_bit hA xy.1).2 xz, div7, (row_bit hA yz.1).2 yz] at h2
  exact absurd h2 (by decide)

/-- In a board every point is covered, as soon as its neighbours are placed. -/
theorem cov_spec (hA : Shape A) {x : ℕ} {as : Ax} {ps : List ℕ} (R : Rep l m x as ps) {y : ℕ} (hy : y < x) (yn : y < n)
    (hN : ∀ z, Ad A y z → z < x) : cov D.R D.T as y = true := by
  have y8 : y < 8 := lt_of_lt_of_le yn L.n8
  rw [cov, Bool.or_eq_true]
  rcases L.cov y yn with ⟨b, d, h1, h2, h3⟩ | ⟨z, h1, h2, h3⟩
  · exact Or.inl ((G.t y yn).resolve_right fun h => noTri8 h hA h1 h2 h3)
  · refine Or.inr (List.any_eq_true.2 ?_)
    obtain ⟨p, hp, hl⟩ := R.all y hy h3
    obtain ⟨a, ha, -, a1, a2⟩ := f2_right R.ax p hp
    refine ⟨a, ha, ?_⟩
    have z8 : z < 8 := lt_of_lt_of_le (L.pts _ _ h1).2 L.n8
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, z0_land_not, z0_land_not]
    rcases hl with hl | hl
    · exact Or.inl ⟨(a1 y).2 ⟨hy, hl⟩, z, (a1 z).2 ⟨hN z h1, h2 ▸ hl⟩, (G.r y8).2 ⟨z8, h1⟩⟩
    · exact Or.inr ⟨(a2 y).2 ⟨hy, hl⟩, z, (a2 z).2 ⟨hN z h1, h2 ▸ hl⟩, (G.r y8).2 ⟨z8, h1⟩⟩

theorem lost_spec (hA : Shape A) {x : ℕ} (hx : x ≤ n) {as : Ax} {ps : List ℕ} (R : Rep l m x as ps) : lost D x as = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨y, -, h⟩ := List.any_eq_true.1 h
  rw [Bool.and_eq_true, Bool.and_eq_true, blt_iff, blt_iff, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have y8 : y < 8 := by have := L.n8; omega
  rw [cov_spec L G hA R h2 (by omega) fun z hz => ?_] at h3
  · exact absurd h3 (by decide)
  · by_contra k
    have z8 : z < 8 := lt_of_lt_of_le (L.pts _ _ hz).2 L.n8
    have := (G.r y8).2 ⟨z8, hz⟩
    rw [tb_eq, Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 ?_)] at this
    · exact absurd this (by decide)
    · rw [bp]; change 1 <<< x ≤ _; rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- One step. -/
theorem step_spec (hA : Shape A) {x : ℕ} (hx : x < n) {as : Ax} {ps : List ℕ} (R : Rep l m x as ps) :
    (tb D.Z x = true ∧ Rep l m (x + 1) as ps) ∨ (∃ as' ∈ ins (r8 D.R x) (r8 D.C x) (bp x) as, Rep l m (x + 1) as' ps) ∨
      ∃ ps', Rep l m (x + 1) ((bp x, 0) :: as) ps' := by
  have ks : ∀ {ps : List ℕ}, (∀ p ∈ ps, l x ≠ p ∧ ¬m p (l x)) → ∀ {as : Ax}, List.Forall₂ (Ex l m x) as ps →
      List.Forall₂ (Ex l m (x + 1)) as ps := by
    intro ps h as H
    induction H with
    | nil => exact .nil
    | cons e _ ih =>
      exact .cons (e.keep (h _ List.mem_cons_self).1 (h _ List.mem_cons_self).2)
        (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
  by_cases h0 : l x = 0
  · refine Or.inl ⟨?_, ks (fun p hp => ?_) R.ax, R.sep, fun y hy hl => ?_⟩
    · rcases G.z x hx with h | h | h
      · exact h
      · obtain ⟨b, d, e, n1, n2, n3, a1, a2, a3⟩ := L.deg0 x hx h0
        have x10 : x < 10 := a1.1
        exact (two_spec h ((row_bit hA x10).2 a1) ((row_bit hA x10).2 a2) ((row_bit hA x10).2 a3)
          (by omega) (by omega) (by omega)).elim
      · rcases L.cov x hx with ⟨b, d, h1, h2, h3⟩ | ⟨y, -, -, h3⟩
        exacts [(noTri8 h hA h1 h2 h3).elim, absurd h0 h3]
    · obtain ⟨a, -, e0, -⟩ := f2_right R.ax p hp
      rw [h0]
      exact ⟨e0.symm, fun k => (L.mne _ _ (L.msymm _ _ k)).1 rfl⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hy with k | rfl
      exacts [R.all y k hl, absurd h0 hl]
  refine Or.inr ?_
  by_cases hp : ∃ p ∈ ps, l x = p ∨ m p (l x)
  · obtain ⟨as', h1, h2⟩ := ins_spec L G hx R.ax R.sep hp
    refine Or.inl ⟨as', h1, h2, R.sep, fun y hy hl => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hy with k | rfl
    exacts [R.all y k hl, hp]
  · push Not at hp
    refine Or.inr ⟨l x :: ps, .cons ⟨h0, fun y => ?_, fun y => ?_⟩ (ks hp R.ax), ?_, fun y hy hl => ?_⟩
    · change tb (bp x) y = true ↔ _
      rw [tb_bp]
      refine ⟨by rintro rfl; exact ⟨by omega, rfl⟩, fun ⟨h1, h2⟩ => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with k | k
      · obtain ⟨p, hp', h3⟩ := R.all y k (h2 ▸ h0)
        rw [h2] at h3
        exact absurd h3 (not_or.2 (hp p hp'))
      · exact k
    · change tb 0 y = true ↔ _
      rw [tb_zero]
      refine ⟨fun h => absurd h (by decide), fun ⟨h1, h2⟩ => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with k | rfl
      · obtain ⟨p, hp', h3⟩ := R.all y k (L.mne _ _ (L.msymm _ _ h2)).1
        rcases h3 with h3 | h3
        · exact absurd (h3 ▸ L.msymm _ _ h2) (hp p hp').2
        · exact absurd (L.muniq _ _ _ (L.msymm _ _ h2) (L.msymm _ _ h3)) (hp p hp').1
      · exact absurd rfl (L.mne _ _ h2).2
    · refine List.pairwise_cons.2 ⟨fun p hp' => ⟨(hp p hp').1, fun k => (hp p hp').2 (L.msymm _ _ k)⟩, R.sep⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hy with k | rfl
      · obtain ⟨p, hp', h3⟩ := R.all y k hl; exact ⟨p, List.mem_cons_of_mem _ hp', h3⟩
      · exact ⟨_, List.mem_cons_self, Or.inl rfl⟩

omit L G in
theorem and_true' {a b : Bool} (h : and a b = true) : a = true ∧ b = true := by rwa [Bool.and_eq_true] at h

/-- The enumeration reaches the board. -/
theorem go_spec (hA : Shape A) : ∀ {f x : ℕ} {as : Ax} {ps : List ℕ}, x + f = n → Rep l m x as ps → go n D f x as = true →
    ∃ as ps, Rep l m n as ps ∧ fin n D as = true
  | 0, x, as, ps, hx, R, h => ⟨as, ps, (by simpa using hx) ▸ R, h⟩
  | f + 1, x, as, ps, hx, R, h => by
    rw [go, lost_spec L G hA (by omega) R, Bool.cond_false] at h
    obtain ⟨h1, h2⟩ := and_true' h
    obtain ⟨h2, h3⟩ := and_true' h2
    rcases step_spec L G hA (by omega : x < n) R with ⟨k, R'⟩ | ⟨as', k, R'⟩ | ⟨ps', R'⟩
    · rw [k, Bool.cond_true] at h1
      exact go_spec hA (by omega) R' h1
    · exact go_spec hA (by omega) R' (List.all_eq_true.1 h2 as' k)
    · exact go_spec hA (by omega) R' h3

theorem nod_spec (hA : Shape A) : ∀ {d x : ℕ} {as : Ax} {ps : List ℕ}, x + d ≤ n → Rep l m x as ps →
    ∃ as' ∈ nod D d x as, ∃ ps', Rep l m (x + d) as' ps'
  | 0, x, as, ps, hx, R => ⟨as, by rw [nod]; exact List.mem_cons_self, ps, R⟩
  | d + 1, x, as, ps, hx, R => by
    rw [nod, lost_spec L G hA (by omega) R, Bool.cond_false, show x + (d + 1) = x + 1 + d by omega]
    rcases step_spec L G hA (by omega : x < n) R with ⟨k, R'⟩ | ⟨as', k, R'⟩ | ⟨ps', R'⟩
    · obtain ⟨b, h1, h2⟩ := nod_spec hA (d := d) (by omega) R'
      exact ⟨b, List.mem_append_left _ (by rw [k, Bool.cond_true]; exact h1), h2⟩
    · obtain ⟨b, h1, h2⟩ := nod_spec hA (d := d) (by omega) R'
      exact ⟨b, List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨as', k, h1⟩)), h2⟩
    · obtain ⟨b, h1, h2⟩ := nod_spec hA (d := d) (by omega) R'
      exact ⟨b, List.mem_append_right _ (List.mem_append_right _ h1), h2⟩

omit L G in
theorem rep_nil : Rep l m 0 [] [] := ⟨.nil, List.Pairwise.nil, fun y hy => absurd hy (by omega)⟩

/-! ### The last step -/

omit L G in
theorem prs_mem {R x y M : ℕ} (hx : x < 8) (h1 : tb M x = true) (h2 : tb M y = true) (h3 : tb (r8 R x) y = true) :
    Nat.lor (bp x) (bp y) ∈ prs R M := by
  refine List.mem_flatMap.2 ⟨x, by interval_cases x <;> decide, ?_⟩
  rw [prs1, h1, Bool.cond_true]
  exact List.mem_map.2 ⟨y, mem_bits (lt_of_le_of_lt (Nat.and_le_right : M &&& r8 R x ≤ _) (r8_lt R x))
    (by change tb (Nat.land M (r8 R x)) y = true; rw [tb_and, h2, h3]; rfl), rfl⟩

/-- The end of the axis whose label is in `S`, and the other end. -/
def Side (l : ℕ → ℕ) (m : ℕ → ℕ → Prop) (n : ℕ) (S : Set ℕ) (a : ℕ × ℕ) (p : ℕ) (P Q : ℕ) : Prop :=
  (P = a.1 ∧ Q = a.2 ∨ P = a.2 ∧ Q = a.1) ∧ (∀ y, tb P y = true ↔ y < n ∧ (l y = p ∨ m p (l y)) ∧ l y ∈ S) ∧
    ∀ y, tb Q y = true ↔ y < n ∧ (l y = p ∨ m p (l y)) ∧ l y ∉ S

omit L G in
theorem side_of {S : Set ℕ} (hS : ∀ i j, m i j → (i ∈ S ↔ j ∉ S)) {a : ℕ × ℕ} {p : ℕ} (h : Ex l m n a p) :
    ∃ P Q, Side l m n S a p P Q := by
  obtain ⟨p0, a1, a2⟩ := h
  by_cases hp : p ∈ S
  · refine ⟨a.1, a.2, Or.inl ⟨rfl, rfl⟩, fun y => ?_, fun y => ?_⟩
    · rw [a1]
      exact ⟨fun h => ⟨h.1, Or.inl h.2, h.2 ▸ hp⟩, fun h => ⟨h.1, h.2.1.resolve_right fun k => (hS _ _ k).1 hp h.2.2⟩⟩
    · rw [a2]
      exact ⟨fun h => ⟨h.1, Or.inr h.2, (hS _ _ h.2).1 hp⟩, fun h => ⟨h.1, h.2.1.resolve_left fun k => h.2.2 (k ▸ hp)⟩⟩
  · have hm : ∀ {y}, m p (l y) → l y ∈ S := fun k => by_contra fun k' => hp ((hS _ _ k).2 k')
    refine ⟨a.2, a.1, Or.inr ⟨rfl, rfl⟩, fun y => ?_, fun y => ?_⟩
    · rw [a2]
      exact ⟨fun h => ⟨h.1, Or.inr h.2, hm h.2⟩, fun h => ⟨h.1, h.2.1.resolve_left fun k => hp (k ▸ h.2.2)⟩⟩
    · rw [a1]
      exact ⟨fun h => ⟨h.1, Or.inl h.2, fun k => hp (h.2 ▸ k)⟩, fun h => ⟨h.1, h.2.1.resolve_right fun k => h.2.2 (hm k)⟩⟩

/-- The set `i` fails for the choice `S` at a label of one of the axes `ps`. -/
def Viol (l : ℕ → ℕ) (m : ℕ → ℕ → Prop) (n R : ℕ) (S : Set ℕ) (ps : List ℕ) (i : ℕ) : Prop :=
  (∃ y < n, tb i y = true ∧ (∃ p ∈ ps, l y = p ∨ m p (l y)) ∧ l y ∈ S) ∨ ∃ y < n, ∃ z < n, y < 8 ∧ tb (r8 R y) z = true ∧
    l y = l z ∧ (∃ p ∈ ps, l y = p ∨ m p (l y)) ∧ l y ∉ S ∧ tb i y = false ∧ tb i z = false

omit L G in
theorem bad_spec {R : ℕ} {S : Set ℕ} (hS : ∀ i j, m i j → (i ∈ S ↔ j ∉ S)) {as : Ax} {ps : List ℕ}
    (h : List.Forall₂ (Ex l m n) as ps) : ∀ {I : List ℕ} {M : ℕ},
    (∀ i ∈ I, Viol l m n R S ps i) →
    ∃ B ∈ bad R as I M, ∀ y, tb B y = true ↔ tb M y = true ∨ y < n ∧ (∃ p ∈ ps, l y = p ∨ m p (l y)) ∧ l y ∈ S := by
  induction h with
  | nil =>
    intro I M hI
    cases I with
    | nil => exact ⟨M, List.mem_cons_self, fun y => ⟨Or.inl, fun h => h.resolve_right fun ⟨_, ⟨p, hp, _⟩, _⟩ => absurd hp List.not_mem_nil⟩⟩
    | cons i I => 
      rcases hI i List.mem_cons_self with ⟨_, _, _, ⟨p, hp, _⟩, _⟩ | ⟨_, _, _, _, _, _, _, ⟨p, hp, _⟩, _⟩ <;>
        exact absurd hp List.not_mem_nil
  | @cons a p as ps h1 h2 ih =>
    intro I M hI
    obtain ⟨P, Q, hs⟩ := side_of hS h1
    obtain ⟨B, hB, hb⟩ := ih (I := I.filter (fits R P Q)) (M := Nat.lor P M) (by
      intro i hi
      obtain ⟨hi, hf⟩ := List.mem_filter.1 hi
      rw [fits, Bool.and_eq_true, z0_land] at hf
      obtain ⟨f1, f2⟩ := hf
      rcases hI i hi with ⟨y, yn, iy, ⟨q, hq, hl⟩, yS⟩ | ⟨y, yn, z, zn, y8, yz, e, ⟨q, hq, hl⟩, yS, iy, iz⟩
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact (f1 y iy ((hs.2.1 y).2 ⟨yn, hl, yS⟩)).elim
        · exact Or.inl ⟨y, yn, iy, ⟨q, hq, hl⟩, yS⟩
      · rcases List.mem_cons.1 hq with rfl | hq
        · have := List.all_eq_true.1 f2 _ (prs_mem y8 ((hs.2.2 y).2 ⟨yn, hl, yS⟩) ((hs.2.2 z).2 ⟨zn, e ▸ hl, e ▸ yS⟩) yz)
          rw [z0_land_not] at this
          obtain ⟨u, u1, u2⟩ := this
          rw [tb_or, Bool.or_eq_true, tb_bp, tb_bp] at u1
          rcases u1 with rfl | rfl
          · rw [iy] at u2; exact absurd u2 (by decide)
          · rw [iz] at u2; exact absurd u2 (by decide)
        · exact Or.inr ⟨y, yn, z, zn, y8, yz, e, ⟨q, hq, hl⟩, yS, iy, iz⟩)
    refine ⟨B, ?_, fun y => ?_⟩
    · rw [bad]
      rcases hs.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [List.mem_append_left _ hB, List.mem_append_right _ hB]
    · rw [hb, tb_or, Bool.or_eq_true, hs.2.1]
      constructor
      · rintro ((⟨k1, k2, k3⟩ | h) | ⟨k1, ⟨q, hq, k2⟩, k3⟩)
        exacts [Or.inr ⟨k1, ⟨p, List.mem_cons_self, k2⟩, k3⟩, Or.inl h, Or.inr ⟨k1, ⟨q, List.mem_cons_of_mem _ hq, k2⟩, k3⟩]
      · rintro (h | ⟨k1, ⟨q, hq, k2⟩, k3⟩)
        · exact Or.inl (Or.inr h)
        · rcases List.mem_cons.1 hq with rfl | hq
          exacts [Or.inl (Or.inl ⟨k1, k2, k3⟩), Or.inr ⟨k1, ⟨q, hq, k2⟩, k3⟩]

/-- **Each unsolvable choice is in the list.** -/
theorem bad_all {as : Ax} {ps : List ℕ} (R : Rep l m n as ps) {S : Set ℕ} (hS : Uns n A l m S) :
    ∃ B ∈ bad D.R as D.I 0, ∀ y, tb B y = true ↔ y < n ∧ l y ≠ 0 ∧ l y ∈ S := by
  have n8 := L.n8
  have pos : ∀ {y}, (∃ p ∈ ps, l y = p ∨ m p (l y)) → l y ≠ 0 := by
    rintro y ⟨p, hp, h | h⟩
    · obtain ⟨a, -, e0, -⟩ := f2_right R.ax p hp; exact h ▸ e0
    · exact (L.mne _ _ (L.msymm _ _ h)).1
  obtain ⟨B, h1, h2⟩ := bad_spec (R := D.R) hS.one R.ax (I := D.I) (M := 0) (by
    intro i hi
    by_contra hv
    rw [Viol, not_or] at hv
    obtain ⟨v1, v2⟩ := hv
    push Not at v1 v2
    obtain ⟨x, y, a, e, e0, eS, ix, iy⟩ := hS.fail (fun x => x < n ∧ tb i x = true) (fun x h => h.1)
      (fun x y h k => G.i1 i hi x (by omega) y (by omega) h.2 k.2)
      (fun x h h0 => v1 x h.1 h.2 (R.all x h.1 h0))
      (fun x y z a b c => by
        have h1 := L.pts _ _ a; have h2 := L.pts _ _ b
        rcases G.i2 i hi x (by omega) y (by omega) z (by omega) a b c with h | h | h
        exacts [Or.inl ⟨h1.1, h⟩, Or.inr (Or.inl ⟨h1.2, h⟩), Or.inr (Or.inr ⟨h2.2, h⟩)])
    have h1 := L.pts _ _ a
    refine v2 x h1.1 y h1.2 (by omega) ((G.r (by omega)).2 ⟨by omega, a⟩) e (R.all x h1.1 e0) eS ?_ ?_
    · rw [← Bool.not_eq_true]; exact fun h => ix ⟨h1.1, h⟩
    · rw [← Bool.not_eq_true]; exact fun h => iy ⟨h1.2, h⟩)
  refine ⟨B, h1, fun y => ?_⟩
  rw [h2, tb_zero]
  exact ⟨fun h => (h.resolve_left (by decide)).imp_right fun k => ⟨pos k.1, k.2⟩,
    fun h => Or.inr ⟨h.1, R.all y h.1 h.2.1, h.2.2⟩⟩

section
variable {as : Ax} {ps : List ℕ} (R : Rep l m n as ps)
include R

omit G in
theorem sm_iff {x y : ℕ} : sm as x y = true ↔ x < n ∧ y < n ∧ l x = l y ∧ l x ≠ 0 := by
  rw [sm, List.any_eq_true]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨p, -, p0, a1, a2⟩ := f2_left R.ax a ha
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, a1, a1, a2, a2] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1.1, h2.1, h1.2.trans h2.2.symm, h1.2 ▸ p0⟩
    · exact ⟨h1.1, h2.1, L.muniq _ _ _ h1.2 h2.2, (L.mne _ _ (L.msymm _ _ h1.2)).1⟩
  · rintro ⟨hx, hy, e, e0⟩
    obtain ⟨p, hp, h⟩ := R.all x hx e0
    obtain ⟨a, ha, -, a1, a2⟩ := f2_right R.ax p hp
    refine ⟨a, ha, ?_⟩
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, a1, a1, a2, a2]
    exact h.imp (fun h => ⟨⟨hx, h⟩, hy, e ▸ h⟩) fun h => ⟨⟨hx, h⟩, hy, e ▸ h⟩

omit G in
theorem mt_of {x y : ℕ} (hx : x < n) (hy : y < n) (h : m (l x) (l y)) : mt as x y = true := by
  obtain ⟨p, hp, k⟩ := R.all x hx (L.mne _ _ h).1
  obtain ⟨a, ha, -, a1, a2⟩ := f2_right R.ax p hp
  refine List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, a1, a1, a2, a2]
  rcases k with k | k
  · exact Or.inl ⟨⟨hx, k⟩, hy, k ▸ h⟩
  · exact Or.inr ⟨⟨hx, k⟩, hy, L.muniq _ _ _ h (L.msymm _ _ k)⟩

omit G in
theorem lb_iff {x : ℕ} : lb as x = true ↔ x < n ∧ l x ≠ 0 := by
  have : lb as x = sm as x x := by
    simp only [lb, sm, Bool.and_self]
  rw [this, sm_iff L R]; tauto

omit G in
theorem apart_spec : ∀ {xs : List ℕ}, apart as xs = true → xs.Nodup ∧ (∀ x ∈ xs, x < n ∧ l x ≠ 0) ∧
    ∀ x ∈ xs, ∀ y ∈ xs, l x = l y → x = y
  | [], _ => ⟨List.nodup_nil, by simp, by simp⟩
  | x :: xs, h => by
    rw [apart, Bool.and_eq_true, Bool.and_eq_true, lb_iff L R] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨k1, k2, k3⟩ := apart_spec h3
    have key : ∀ y ∈ xs, l x ≠ l y := by
      intro y hy e
      have := List.all_eq_true.1 h2 y hy
      rw [(sm_iff L R).2 ⟨h1.1, (k2 y hy).1, e, h1.2⟩] at this
      exact absurd this (by decide)
    refine ⟨List.nodup_cons.2 ⟨fun h => key x h rfl, k1⟩, ?_, ?_⟩
    · intro y hy; rcases List.mem_cons.1 hy with rfl | hy
      exacts [h1, k2 y hy]
    · intro y hy z hz e
      rcases List.mem_cons.1 hy with ey | hy <;> rcases List.mem_cons.1 hz with ez | hz
      · rw [ey, ez]
      · exact absurd (ey ▸ e) (key z hz)
      · exact absurd (ez ▸ e.symm) (key y hy)
      · exact k3 y hy z hz e

theorem hit_spec {F : Set (Set ℕ)} (hF : ∀ S ∈ F, Uns n A l m S) {q : ℕ × ℕ}
    (h : hit as (bad D.R as D.I 0) q = true) : Hits n l m F q.1 q.2 := by
  rw [hit, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, lb_iff L R, lb_iff L R, Bool.not_eq_true',
    Bool.or_eq_false_iff] at h
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
  refine ⟨h2.1, h3.1, h2.2, h3.2, fun e => ?_, fun e => ?_, fun S hS => ?_⟩
  · rw [(sm_iff L R).2 ⟨h2.1, h3.1, e, h2.2⟩] at h4; exact absurd h4 (by decide)
  · rw [mt_of L R h2.1 h3.1 e] at h5; exact absurd h5 (by decide)
  · obtain ⟨B, b1, b2⟩ := bad_all L G R (hF S hS)
    have := List.all_eq_true.1 h1 B b1
    rw [Bool.or_eq_true, b2, b2] at this
    exact this.imp (fun h => h.2.2) fun h => h.2.2

omit L G R in
theorem sgn_and {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by rwa [Bool.and_eq_true] at h

theorem sgn_false (h : sgn D.t as = true) : False := by
  have n8 := L.n8
  obtain ⟨a, ha, h⟩ := List.any_eq_true.1 h
  obtain ⟨b, hb, h⟩ := List.any_eq_true.1 h
  obtain ⟨h0, h⟩ := sgn_and h
  obtain ⟨d1, h⟩ := sgn_and h
  obtain ⟨d2, h⟩ := sgn_and h
  obtain ⟨q, hq, h⟩ := List.any_eq_true.1 h
  obtain ⟨q1, h⟩ := sgn_and h
  obtain ⟨q2, h⟩ := sgn_and h
  obtain ⟨r, hr, h⟩ := List.any_eq_true.1 h
  obtain ⟨r1, h⟩ := sgn_and h
  obtain ⟨r2, h⟩ := sgn_and h
  obtain ⟨x, x8, h⟩ := p8_any.1 h
  obtain ⟨x1, h⟩ := sgn_and h
  obtain ⟨x2, h⟩ := sgn_and h
  obtain ⟨x3, h⟩ := sgn_and h
  obtain ⟨y, y8, h⟩ := p8_any.1 h
  obtain ⟨y1, h⟩ := sgn_and h
  obtain ⟨y2, h⟩ := sgn_and h
  obtain ⟨y3, xy⟩ := sgn_and h
  rw [z0_land_not] at q1 q2 r1 r2
  rw [z0_land] at d1 d2
  rw [Bool.not_eq_true'] at x2 x3 y2 y3
  obtain ⟨p, -, p0, a1, a2⟩ := f2_left R.ax a ha
  obtain ⟨p', -, p0', b1, b2⟩ := f2_left R.ax b hb
  obtain ⟨u, u1, u2⟩ := q1
  obtain ⟨w, w1, w2⟩ := q2
  obtain ⟨u', u1', u2'⟩ := r1
  obtain ⟨w', w1', w2'⟩ := r2
  have ne : ∀ {M x u : ℕ}, tb M x = false → tb M u = true → u ≠ x := by
    rintro M x u h k rfl; rw [h] at k; exact absurd k (by decide)
  have lu := (a1 u).1 u2
  have lw := (b2 w).1 w2
  have lu' := (a2 u').1 u2'
  have lw' := (b1 w').1 w2'
  have e := (sm_iff L R).1 xy
  have T := G.q q hq
  have T' := G.q r hr
  refine L.sign p (l u') p' (l w) (l x) e.2.2.2 lu'.2 lw.2
    ⟨u, w, x, T u (by omega) w (by omega) u1 w1 (fun e => d1 u u2 (e ▸ w2)), T w (by omega) x x8 w1 x1 (ne x3 w2),
      T u (by omega) x x8 u1 x1 (ne x2 u2), lu.2, rfl, rfl⟩
    ⟨u', w', y, T' u' (by omega) w' (by omega) u1' w1' (fun e => d2 u' u2' (e ▸ w2')), T' w' (by omega) y y8 w1' y1 (ne y3 w2'),
      T' u' (by omega) y y8 u1' y1 (ne y2 u2'), rfl, lw'.2, e.2.2.1.symm⟩

/-- **The last step is sound.** -/
theorem fin_spec (hA : Shape A) (h : fin n D as = true) {F : Set (Set ℕ)} (hF : ∀ S ∈ F, Uns n A l m S) :
    Concl n l m F := by
  have hc : below n (cov D.R D.T as) = true := below_iff.2 fun y hy =>
    cov_spec L G hA R hy hy fun z hz => (L.pts _ _ hz).2
  rw [fin, hc, Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with h | h | h
  · exact absurd h (by decide)
  swap
  · exact (sgn_false L G R h).elim
  rw [con, Bool.or_eq_true, Bool.or_eq_true, p8_any] at h
  rcases h with ⟨x, x8, h⟩ | h | h
  · obtain ⟨h1, h2⟩ := and_true' h
    rw [lb_iff L R] at h1
    refine Or.inr (Or.inl ⟨x, h1.1, h1.2, fun S hS => ?_⟩)
    obtain ⟨B, b1, b2⟩ := bad_all L G R (hF S hS)
    exact ((b2 x).1 (List.all_eq_true.1 h2 B b1)).2.2
  · refine Or.inl (Set.eq_empty_of_forall_notMem fun S hS => ?_)
    obtain ⟨B, b1, b2⟩ := bad_all L G R (hF S hS)
    revert h b1
    generalize bad D.R as D.I 0 = X
    intro h b1
    cases X with
    | nil => exact absurd b1 List.not_mem_nil
    | cons _ _ => exact absurd h (by simp [isNil])
  · refine Or.inr (Or.inr ?_)
    generalize hX : q8.filter (hit as (bad D.R as D.I 0)) = X at h
    have all : ∀ q ∈ X, Hits n l m F q.1 q.2 := fun q hq => hit_spec L G R hF (List.mem_filter.1 (hX ▸ hq)).2
    cases X with
    | nil => exact absurd h (by simp [two])
    | cons p X =>
      have hp := all p List.mem_cons_self
      refine ⟨p.1, p.2, hp, ?_⟩
      rw [two, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨q, hq, h⟩ := List.any_eq_true.1 h
        have hq' := all q (List.mem_cons_of_mem _ hq)
        rw [dif, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.and_eq_false_iff] at h
        refine Or.inl ⟨q.1, q.2, hq', fun ⟨e1, e2⟩ => ?_, fun ⟨e1, e2⟩ => ?_⟩
        · rw [(sm_iff L R).2 ⟨hp.1, hq'.1, e1, hp.2.2.1⟩, (sm_iff L R).2 ⟨hp.2.1, hq'.2.1, e2, hp.2.2.2.1⟩] at h
          exact absurd h.1 (by decide)
        · rw [(sm_iff L R).2 ⟨hp.1, hq'.2.1, e1, hp.2.2.1⟩, (sm_iff L R).2 ⟨hp.2.1, hq'.1, e2, hp.2.2.2.1⟩] at h
          exact absurd h.2 (by decide)
      · obtain ⟨h1, h⟩ := and_true' h
        obtain ⟨h2, h3⟩ := and_true' h
        refine Or.inr ⟨Nat.eq_of_beq_eq_true h1, ?_⟩
        obtain ⟨k1, k2, k3⟩ := apart_spec L R h3
        have hc : 6 ≤ (reps as).toFinset.card := by
          rw [List.toFinset_card_of_nodup k1]
          revert h2
          rcases reps as with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;> simp [ge6]
        obtain ⟨s, hs, s6⟩ := Finset.exists_subset_card_eq hc
        refine ⟨s, s6, fun x hx => k2 x (List.mem_toFinset.1 (hs hx)), fun x hx y hy e => ?_⟩
        exact k3 x (List.mem_toFinset.1 (hs hx)) y (List.mem_toFinset.1 (hs hy)) e

end

end

/-! ### One graph of the list -/

/-- A graph passes: a point with at most one neighbour, or all its labelled boards are as claimed. -/
def Pass (n A : ℕ) : Prop := (∃ x < n, one (row A x) = true) ∨ ∃ D, okD n A D = true ∧ ∃ d f, d + f = n ∧
  ∀ as ∈ nod D d 0 [], go n D f d as = true

def okX (n A : ℕ) : ℕ ⊕ Dat → Bool
  | .inl x => and (Nat.blt x n) (one (row A x))
  | .inr D => and (okD n A D) (go n D n 0 [])
def nthD (k : ℕ) (L : List (ℕ ⊕ Dat)) : ℕ ⊕ Dat := nth (.inl 100) k L
/-- The graphs `lo, ..., lo + c - 1`. -/
def okR (n : ℕ) (L : List (ℕ ⊕ Dat)) (lo c : ℕ) : Bool :=
  below c fun i => okX n (entry (gD n) (Nat.add lo i)) (nthD (Nat.add lo i) L)

theorem pass_of_okX {n A : ℕ} {a : ℕ ⊕ Dat} (h : okX n A a = true) : Pass n A := by
  cases a with
  | inl x => obtain ⟨h1, h2⟩ := and_true' h; exact Or.inl ⟨x, blt_iff.1 h1, h2⟩
  | inr D =>
    obtain ⟨h1, h2⟩ := and_true' h
    refine Or.inr ⟨D, h1, 0, n, by omega, fun as ha => ?_⟩
    rw [nod, List.mem_singleton] at ha
    exact ha ▸ h2

theorem pass_of_okR {n : ℕ} {L : List (ℕ ⊕ Dat)} {lo c : ℕ} (h : okR n L lo c = true) (k : ℕ) (h1 : lo ≤ k) (h2 : k < lo + c) :
    Pass n (entry (gD n) k) := by
  have := below_spec h (k - lo) (by omega)
  have e : Nat.add lo (k - lo) = k := by change lo + (k - lo) = k; omega
  rw [e] at this
  exact pass_of_okX this

def getD' : ℕ ⊕ Dat → Dat
  | .inl _ => ⟨0, 0, 0, 0, [], [], []⟩
  | .inr D => D
/-- A part of the states after `d` steps. -/
def okP (n d f j c : ℕ) (D : Dat) : Bool := (((nod D d 0 []).drop j).take c).all (go n D f d)
def okE (n d f j : ℕ) (D : Dat) : Bool := ((nod D d 0 []).drop j).all (go n D f d)

theorem part {n d f j c : ℕ} {D : Dat} (h : okP n d f j c D = true) (h' : okE n d f (j + c) D = true) :
    okE n d f j D = true := by
  rw [okE, List.all_eq_true] at *
  intro x hx
  rw [← List.take_append_drop c ((nod D d 0 []).drop j), List.mem_append, List.drop_drop] at hx
  exact hx.elim (List.all_eq_true.1 h x) (h' x)

theorem pass_of_okE {n d f A : ℕ} {D : Dat} (h : okD n A D = true) (hn : d + f = n) (h' : okE n d f 0 D = true) : Pass n A :=
  Or.inr ⟨D, h, d, f, hn, List.all_eq_true.1 h'⟩

/-- **A graph that passes: its labelled boards are as claimed.** -/
theorem pass_spec {n A : ℕ} (h : Pass n A) (hA : Shape A) {l : ℕ → ℕ} {m : ℕ → ℕ → Prop} (L : Lab8 n A l m)
    (two : ∀ x < n, ∃ b d, b ≠ d ∧ Ad A x b ∧ Ad A x d) {F : Set (Set ℕ)} (hF : ∀ S ∈ F, Uns n A l m S) : Concl n l m F := by
  rcases h with ⟨x, hx, h⟩ | ⟨D, hD, d, f, e, h⟩
  · obtain ⟨b, d, hne, a1, a2⟩ := two x hx
    have := one_spec h ((row_bit hA a1.1).2 a1) ((row_bit hA a1.1).2 a2)
    omega
  · have G := good8_of hD
    obtain ⟨as, h1, ps, R⟩ := nod_spec L G hA (d := d) (x := 0) (by omega) rep_nil
    obtain ⟨as', ps', R', hf⟩ := go_spec L G hA (x := 0 + d) (f := f) (by omega) R (by rw [Nat.zero_add]; exact h as h1)
    exact fin_spec L G R' hA hf hF

end OnePair.Mach
