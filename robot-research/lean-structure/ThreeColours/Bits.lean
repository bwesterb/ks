import ThreeColours.Statement

/-! Checkers with bit masks: KS colourings, all of them, and no proper three-colouring. -/

namespace ThreeColours

/-- Joined in the masks. -/
def adjb (g : List ℕ) (i j : ℕ) : Bool := (g.getD i 0).testBit j || (g.getD j 0).testBit i

theorem adj_mask {n : ℕ} {g : List ℕ} {i j : Fin n} : (maskGraph n g).Adj i j ↔ i ≠ j ∧ adjb g i j = true := Iff.rfl

theorem mkAdj {n : ℕ} {g : List ℕ} {i j : ℕ} (hi : i < n) (hj : j < n) (h : i ≠ j) (ha : adjb g i j = true) : (maskGraph n g).Adj ⟨i, hi⟩ ⟨j, hj⟩ :=
  ⟨fun e => h (Fin.ext_iff.1 e), ha⟩

theorem adjb_left {g : List ℕ} {i j : ℕ} (h : (g.getD i 0).testBit j = true) : adjb g i j = true := by rw [adjb, h, Bool.true_or]

/-- The set of the bits of `m`. -/
def setOf (n m : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => m.testBit i

theorem mem_setOf {n m : ℕ} {i : Fin n} : i ∈ setOf n m ↔ m.testBit i = true := by simp [setOf]

/-- `m` is a KS colouring of the mask graph. -/
def okCol (n : ℕ) (g : List ℕ) (m : ℕ) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j => i == j || !adjb g i j || (!(m.testBit i && m.testBit j) &&
    (m.testBit i || m.testBit j || (List.range n).all fun k => k == i || k == j || !(adjb g i k && adjb g j k) || m.testBit k))

theorem okCol_iff {n : ℕ} {g : List ℕ} {m : ℕ} : okCol n g m = true ↔ IsColouring (maskGraph n g) (setOf n m) := by
  constructor
  · intro h
    simp only [okCol, List.all_eq_true, List.mem_range] at h
    refine ⟨fun v hv w hw hvw => ?_, fun t ht => ?_⟩
    · have := h v v.2 w w.2
      rw [mem_setOf] at hv hw
      have h1 : (v : ℕ) ≠ w := fun e => hvw.1 (Fin.ext e)
      simp [hv, hw, (adj_mask.1 hvw).2, h1] at this
    · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
      have := h a a.2 b b.2
      have h1 : (a : ℕ) ≠ b := fun e => hab.1 (Fin.ext e)
      have h2 : (c : ℕ) ≠ a := fun e => hac.1 (Fin.ext e.symm)
      have h3 : (c : ℕ) ≠ b := fun e => hbc.1 (Fin.ext e.symm)
      simp only [(adj_mask.1 hab).2, beq_iff_eq, h1, Bool.not_true, Bool.or_false, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range] at this
      simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, mem_setOf]
      rcases this with h | ⟨_, (h | h) | h⟩
      · simp [h1] at h
      · exact .inl h
      · exact .inr (.inl h)
      · have := h c c.2
        simp [h2, h3, (adj_mask.1 hac).2, (adj_mask.1 hbc).2] at this
        exact .inr (.inr this)
  · intro h
    simp only [okCol, List.all_eq_true, List.mem_range]
    intro i hi j hj
    by_cases e : i = j
    · simp [e]
    by_cases ha : adjb g i j = true
    swap
    · simp [ha]
    have hij : (maskGraph n g).Adj ⟨i, hi⟩ ⟨j, hj⟩ := ⟨fun h => e (Fin.ext_iff.1 h), ha⟩
    have h1 : (m.testBit i && m.testBit j) = false := by
      by_contra h'
      simp only [Bool.not_eq_false, Bool.and_eq_true] at h'
      exact h.apart ⟨i, hi⟩ (mem_setOf.2 h'.1) ⟨j, hj⟩ (mem_setOf.2 h'.2) hij
    simp only [h1, Bool.not_false, Bool.true_and, Bool.or_eq_true, List.all_eq_true, List.mem_range]
    right
    by_cases h2 : m.testBit i = true
    · simp [h2]
    by_cases h3 : m.testBit j = true
    · simp [h3]
    right
    intro k hk
    by_cases h4 : k = i
    · simp [h4]
    by_cases h5 : k = j
    · simp [h5]
    by_cases h6 : adjb g i k = true ∧ adjb g j k = true
    · right
      have hik : (maskGraph n g).Adj ⟨i, hi⟩ ⟨k, hk⟩ := ⟨fun h => h4 (Fin.ext_iff.1 h).symm, h6.1⟩
      have hjk : (maskGraph n g).Adj ⟨j, hj⟩ ⟨k, hk⟩ := ⟨fun h => h5 (Fin.ext_iff.1 h).symm, h6.2⟩
      obtain ⟨v, hv, hm⟩ := h.meets _ (SimpleGraph.is3Clique_iff.2 ⟨_, _, _, hij, hik, hjk, rfl⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rw [mem_setOf] at hm
      rcases hv with rfl | rfl | rfl
      · exact absurd hm h2
      · exact absurd hm h3
      · exact hm
    · rw [not_and_or, Bool.not_eq_true, Bool.not_eq_true] at h6
      rcases h6 with h6 | h6 <;> simp [h6]

/-! ### All KS colourings -/

/-- Every KS colouring that contains the bits of `m` and otherwise only vertices from `i` on satisfies `P`. -/
def allCol (n : ℕ) (g : List ℕ) (P : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, m => !okCol n g m || P m
  | f + 1, i, m => allCol n g P f (i + 1) m && ((g.getD i 0) &&& m != 0 || allCol n g P f (i + 1) (m ||| 1 <<< i))

theorem testBit_or_shift (m i j : ℕ) : (m ||| 1 <<< i).testBit j = (m.testBit j || decide (i = j)) := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem exists_bit {a b : ℕ} (h : a &&& b ≠ 0) : ∃ j, a.testBit j = true ∧ b.testBit j = true := by
  by_contra h'
  push Not at h'
  apply h
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases ha : a.testBit j = true
  · simp [h' j ha]
  · simp [ha]

theorem allCol_sound {n : ℕ} {g : List ℕ} {P : ℕ → Bool} {c : Finset (Fin n)} (hc : IsColouring (maskGraph n g) c) : ∀ f i m, i + f = n → allCol n g P f i m = true →
    (∀ j, m.testBit j = true ↔ j < i ∧ ∃ h : j < n, (⟨j, h⟩ : Fin n) ∈ c) → ∃ m, P m = true ∧ c = setOf n m := by
  intro f
  induction f with
  | zero =>
    intro i m hi h hm
    have e : c = setOf n m := by
      ext j; rw [mem_setOf, hm]
      exact ⟨fun h => ⟨by omega, j.2, h⟩, fun h => h.2.2⟩
    refine ⟨m, ?_, e⟩
    have : okCol n g m = true := okCol_iff.2 (e ▸ hc)
    simpa [allCol, this] using h
  | succ f ih =>
    intro i m hi h hm
    simp only [allCol, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at h
    have hin : i < n := by omega
    by_cases hic : (⟨i, hin⟩ : Fin n) ∈ c
    · refine ih (i + 1) (m ||| 1 <<< i) (by omega) (h.2.resolve_left fun h0 => ?_) fun j => ?_
      · obtain ⟨j, h1, h2⟩ := exists_bit h0
        obtain ⟨h3, h4, h5⟩ := (hm j).1 h2
        exact hc.apart _ hic _ h5 (mkAdj hin h4 (by omega) (adjb_left h1))
      · rw [testBit_or_shift]
        simp only [Bool.or_eq_true, hm, decide_eq_true_eq]
        constructor
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨by omega, h2⟩
          · exact ⟨by omega, hin, hic⟩
        · rintro ⟨h1, h2⟩
          by_cases e : i = j
          · exact .inr e
          · exact .inl ⟨by omega, h2⟩
    · refine ih (i + 1) m (by omega) h.1 fun j => ?_
      rw [hm]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨?_, h2, h3⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | rfl
        · exact h
        · exact absurd h3 hic

theorem all_colourings {n : ℕ} {g : List ℕ} {P : ℕ → Bool} (h : allCol n g P n 0 0 = true) {c : Finset (Fin n)} (hc : IsColouring (maskGraph n g) c) : ∃ m, P m = true ∧ c = setOf n m :=
  allCol_sound hc n 0 0 (by omega) h (by simp)

/-! ### No proper three-colouring -/

/-- No proper three-colouring extends the classes `a`, `b`, `c` of the vertices before `i`. -/
def stuck (g : List ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, i, a, b, c => ((g.getD i 0) &&& a != 0 || stuck g f (i + 1) (a ||| 1 <<< i) b c) && ((g.getD i 0) &&& b != 0 || stuck g f (i + 1) a (b ||| 1 <<< i) c) &&
      ((g.getD i 0) &&& c != 0 || stuck g f (i + 1) a b (c ||| 1 <<< i))

/-- `a` is the class `k` before `i`. -/
def ClassOf {n : ℕ} (χ : Fin n → Fin 3) (i : ℕ) (k : Fin 3) (a : ℕ) : Prop := ∀ j, a.testBit j = true ↔ j < i ∧ ∃ h : j < n, χ ⟨j, h⟩ = k

theorem ClassOf.same {n : ℕ} {χ : Fin n → Fin 3} {i a : ℕ} {k : Fin 3} (h : ClassOf χ i k a) (hi : i < n) (hk : χ ⟨i, hi⟩ = k) : ClassOf χ (i + 1) k (a ||| 1 <<< i) := by
  intro j
  rw [testBit_or_shift]
  simp only [Bool.or_eq_true, h j, decide_eq_true_eq]
  constructor
  · rintro (⟨h1, h2⟩ | rfl)
    · exact ⟨by omega, h2⟩
    · exact ⟨by omega, hi, hk⟩
  · rintro ⟨h1, h2⟩
    by_cases e : i = j
    · exact .inr e
    · exact .inl ⟨by omega, h2⟩

theorem ClassOf.other {n : ℕ} {χ : Fin n → Fin 3} {i a : ℕ} {k : Fin 3} (h : ClassOf χ i k a) (hi : i < n) (hk : χ ⟨i, hi⟩ ≠ k) : ClassOf χ (i + 1) k a := by
  intro j
  rw [h j]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h2, h3⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | rfl
    · exact h
    · exact absurd h3 hk

theorem ClassOf.free {n : ℕ} {g : List ℕ} {χ : (maskGraph n g).Coloring (Fin 3)} {i a : ℕ} {k : Fin 3} (h : ClassOf χ i k a) (hi : i < n) (hk : χ ⟨i, hi⟩ = k) : ¬(g.getD i 0) &&& a ≠ 0 := by
  intro h0
  obtain ⟨j, h1, h2⟩ := exists_bit h0
  obtain ⟨h3, h4, h5⟩ := (h j).1 h2
  have : (maskGraph n g).Adj ⟨i, hi⟩ ⟨j, h4⟩ := mkAdj hi h4 (by omega) (adjb_left h1)
  exact χ.valid this (hk.trans h5.symm)

theorem stuck_sound {n : ℕ} {g : List ℕ} (χ : (maskGraph n g).Coloring (Fin 3)) : ∀ f i a b c, i + f = n → stuck g f i a b c = true → ClassOf χ i 0 a → ClassOf χ i 1 b → ClassOf χ i 2 c → False := by
  intro f
  induction f with
  | zero => intro i a b c _ h; simp [stuck] at h
  | succ f ih =>
    intro i a b c hi h ha hb hc
    have hin : i < n := by omega
    simp only [stuck, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at h
    have h3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases h3 (χ ⟨i, hin⟩) with e | e | e
    · exact ih _ _ _ _ (by omega) (h.1.1.resolve_left (ha.free hin e)) (ha.same hin e) (hb.other hin (by rw [e]; decide)) (hc.other hin (by rw [e]; decide))
    · exact ih _ _ _ _ (by omega) (h.1.2.resolve_left (hb.free hin e)) (ha.other hin (by rw [e]; decide)) (hb.same hin e) (hc.other hin (by rw [e]; decide))
    · exact ih _ _ _ _ (by omega) (h.2.resolve_left (hc.free hin e)) (ha.other hin (by rw [e]; decide)) (hb.other hin (by rw [e]; decide)) (hc.same hin e)

theorem not_colorable {n : ℕ} {g : List ℕ} (h : stuck g n 0 0 0 0 = true) : ¬(maskGraph n g).Colorable 3 := by
  rintro ⟨χ⟩
  exact stuck_sound χ n 0 0 0 0 (by omega) h (by intro j; simp) (by intro j; simp) (by intro j; simp)

/-! ### Coverage -/

/-- Every vertex is in a triangle. -/
def okCover (n : ℕ) (g : List ℕ) : Bool := (List.range n).all fun i => (List.range n).any fun j => i != j && adjb g i j && (List.range n).any fun k => k != i && k != j && adjb g i k && adjb g j k

theorem covered_of {n : ℕ} {g : List ℕ} (h : okCover n g = true) : Covered (maskGraph n g) := by
  intro i
  simp only [okCover, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨j, hj, ⟨h1, h2⟩, k, hk, ⟨⟨h3, h4⟩, h5⟩, h6⟩ := h i i.2
  refine ⟨{i, ⟨j, hj⟩, ⟨k, hk⟩}, SimpleGraph.is3Clique_iff.2 ⟨_, _, _, mkAdj i.2 hj h1 h2, mkAdj i.2 hk (Ne.symm h3) h5, mkAdj hj hk (Ne.symm h4) h6, rfl⟩, by simp⟩

end ThreeColours
