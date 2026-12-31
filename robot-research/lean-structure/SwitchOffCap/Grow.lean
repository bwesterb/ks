import SwitchOffCap.Bits

/-!
# The lists contain every graph without a four-cycle

By induction on the order: take away a vertex of least degree.
-/

namespace SwitchOffCap

variable {V : Type} {adj : V → V → Prop}

/-- Two different vertices have at most one common neighbour; joined is symmetric and irreflexive. -/
structure FourFree (adj : V → V → Prop) : Prop where
  symm : ∀ a b, adj a b → adj b a
  irrefl : ∀ a, ¬adj a a
  one : ∀ a b c d, a ≠ b → adj a c → adj b c → adj a d → adj b d → c = d

/-! ### The sets of possible neighbours -/

theorem mem_grow1 {g i m : ℕ} {l : List ℕ} (h : m ∈ l) : m ∈ grow1 g i l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rw [grow1, force_eq]
    rcases List.mem_cons.1 h with rfl | h
    · cases dis (row g i) (Nat.shiftRight m 16) <;> simp
    · cases dis (row g i) (Nat.shiftRight x 16) <;> simp [ih h]

theorem mem_grow1' {g i m : ℕ} {l : List ℕ} (h : m ∈ l) (hd : dis (row g i) (Nat.shiftRight m 16) = true) :
    Nat.lor m (Nat.lor (bit i) (Nat.shiftLeft (row g i) 16)) ∈ grow1 g i l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rw [grow1, force_eq]
    rcases List.mem_cons.1 h with rfl | h
    · rw [hd]; simp
    · have := ih h
      cases dis (row g i) (Nat.shiftRight x 16)
      exacts [List.mem_cons_of_mem _ this, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ this)]

theorem masks_complete (g : ℕ) (S : ℕ → Prop) (hS : ∀ i j, S i → S j → i ≠ j → dis (row g i) (row g j) = true) (n : ℕ) (hn : n ≤ 16) :
    ∃ m ∈ masks g n, (∀ i < 16, m.testBit i = true ↔ i < n ∧ S i) ∧
      ∀ k, m.testBit (16 + k) = true ↔ ∃ i < n, S i ∧ (row g i).testBit k = true := by
  induction n with
  | zero => exact ⟨0, by simp [masks], by simp, by simp⟩
  | succ n ih =>
    obtain ⟨m, hm, h1, h2⟩ := ih (by omega)
    by_cases s : S n
    · have hd : dis (row g n) (Nat.shiftRight m 16) = true := by
        refine dis_iff.2 fun k hk => ?_
        rw [shr_eq, Nat.testBit_shiftRight]
        by_contra c
        obtain ⟨i, hi, si, hb⟩ := (h2 k).1 (by simpa using c)
        rw [dis_iff.1 (hS n i s si (by omega)) k hk] at hb
        exact absurd hb (by decide)
      refine ⟨_, mem_grow1' hm hd, fun i hi => ?_, fun k => ?_⟩
      · rw [lor_eq, lor_eq, shl_eq, Nat.testBit_or, Nat.testBit_or, tb_bit, Nat.testBit_shiftLeft]
        simp only [Bool.or_eq_true, h1 i hi, decide_eq_true_eq, Bool.and_eq_true]
        constructor
        · rintro (⟨a, b⟩ | rfl | ⟨a, -⟩)
          exacts [⟨by omega, b⟩, ⟨by omega, s⟩, by omega]
        · rintro ⟨a, b⟩
          by_cases e : n = i
          exacts [Or.inr (Or.inl e), Or.inl ⟨by omega, b⟩]
      · rw [lor_eq, lor_eq, shl_eq, Nat.testBit_or, Nat.testBit_or, tb_bit, Nat.testBit_shiftLeft, Nat.add_sub_cancel_left]
        simp only [Bool.or_eq_true, h2 k, decide_eq_true_eq, Bool.and_eq_true]
        constructor
        · rintro (⟨i, a, b⟩ | a | ⟨-, a⟩)
          exacts [⟨i, by omega, b⟩, by omega, ⟨n, by omega, s, a⟩]
        · rintro ⟨i, a, b, c⟩
          by_cases e : i = n
          · subst e; exact Or.inr (Or.inr ⟨by omega, c⟩)
          · exact Or.inl ⟨i, by omega, b, c⟩
    · refine ⟨m, mem_grow1 hm, fun i hi => ?_, fun k => ?_⟩
      · rw [h1 i hi]
        constructor
        · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
        · rintro ⟨a, b⟩; exact ⟨by rcases Nat.lt_succ_iff_lt_or_eq.1 a with h | rfl; exacts [h, absurd b s], b⟩
      · rw [h2 k]
        constructor
        · rintro ⟨i, a, b⟩; exact ⟨i, by omega, b⟩
        · rintro ⟨i, a, b, c⟩; exact ⟨i, by rcases Nat.lt_succ_iff_lt_or_eq.1 a with h | rfl; exacts [h, absurd b s], b, c⟩

/-! ### The extended graph -/

theorem col_bit (n M k t : ℕ) : (col n M k).testBit t = true ↔ ∃ i < k, M.testBit i = true ∧ 16 * i + n = t := by
  induction k with
  | zero => simp [col]
  | succ k ih =>
    rw [col, tb_eq]
    have e : bit (Nat.add (Nat.mul 16 k) n) = bit (16 * k + n) := rfl
    cases h : M.testBit k
    · rw [Bool.cond_false, ih]
      constructor
      · rintro ⟨i, a, b⟩; exact ⟨i, by omega, b⟩
      · rintro ⟨i, a, b, c⟩; exact ⟨i, by rcases Nat.lt_succ_iff_lt_or_eq.1 a with h' | rfl; exacts [h', by rw [h] at b; exact absurd b (by decide)], b, c⟩
    · rw [Bool.cond_true, lor_eq, Nat.testBit_or, e, tb_bit, Bool.or_eq_true, ih, decide_eq_true_eq]
      constructor
      · rintro (⟨i, a, b⟩ | a); exacts [⟨i, by omega, b⟩, ⟨k, by omega, h, a⟩]
      · rintro ⟨i, a, b, c⟩
        by_cases e : i = k
        · subst e; exact Or.inr c
        · exact Or.inl ⟨i, by omega, b, c⟩

theorem ext_old {n g M i j : ℕ} (hn : n < 16) (hi : i < n) (hj : j < 16) :
    (row (ext n g M) i).testBit j = true ↔ (row g i).testBit j = true ∨ (j = n ∧ M.testBit i = true) := by
  have e : Nat.mod g (Nat.pow 2 (Nat.mul 16 n)) = g % 2 ^ (16 * n) := rfl
  have e' : Nat.shiftLeft M (Nat.mul 16 n) = M <<< (16 * n) := rfl
  rw [row_bit, row_bit, ext, lor_eq, lor_eq, e, e', Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, col_bit]
  constructor
  · rintro ⟨⟨-, a⟩ | ⟨a, -⟩ | ⟨k, a, b, c⟩, -⟩
    · exact Or.inl ⟨a, hj⟩
    · omega
    · obtain rfl : k = i := by omega
      exact Or.inr ⟨by omega, b⟩
  · rintro (⟨a, -⟩ | ⟨a, b⟩)
    · exact ⟨Or.inl ⟨by omega, a⟩, hj⟩
    · exact ⟨Or.inr (Or.inr ⟨i, hi, b, by omega⟩), hj⟩

theorem ext_new {n g M j : ℕ} (hn : n < 16) (hj : j < 16) : (row (ext n g M) n).testBit j = M.testBit j := by
  have e : Nat.mod g (Nat.pow 2 (Nat.mul 16 n)) = g % 2 ^ (16 * n) := rfl
  have e' : Nat.shiftLeft M (Nat.mul 16 n) = M <<< (16 * n) := rfl
  rw [Bool.eq_iff_iff, row_bit, ext, lor_eq, lor_eq, e, e', Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
    Nat.add_sub_cancel_left]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, col_bit]
  constructor
  · rintro ⟨⟨a, -⟩ | ⟨-, a⟩ | ⟨k, a, b, c⟩, -⟩
    · omega
    · exact a
    · omega
  · intro a; exact ⟨Or.inr (Or.inl ⟨by omega, a⟩), hj⟩

theorem row_lt {g i j : ℕ} (h : (row g i).testBit j = true) : j < 16 := by
  rw [row_bit] at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2

theorem mem_candsOf {n g T m : ℕ} {l : List ℕ} (h : m ∈ l) (h0 : row T (cnt (Nat.land m 65535) - 1) = 0)
    (h1 : Nat.land (row T (cnt (Nat.land m 65535))) (Nat.land m 65535) = row T (cnt (Nat.land m 65535))) :
    ext n g (Nat.land m 65535) ∈ candsOf n g T l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    simp only [candsOf, force_eq, Bool.cond_eq_ite, Nat.beq_eq, Nat.pred_eq_sub_one]
    rcases List.mem_cons.1 h with rfl | h
    · rw [ite_eq_left h0, ite_eq_left h1]; exact List.mem_cons_self
    · split_ifs
      exacts [List.mem_cons_of_mem _ (ih h), ih h, ih h]

open Classical in
/-- **One step.**  If the graphs on `n` vertices are represented in the list `L`, then a graph on `n + 1` vertices is represented by a candidate. -/
theorem exists_cand (F : FourFree adj) {n : ℕ} (hn9 : n ≤ 9) {L : List ℕ} {N : ℕ}
    (ih : ∀ W : Finset V, W.card = n → ∃ i < N, ∃ f, Rep adj W n f (nth L i)) {W : Finset V} (hW : W.card = n + 1) :
    ∃ i < N, ∃ e ∈ cands n (nth L i), ∃ f, Rep adj W (n + 1) f e := by
  have hn : n < 16 := by omega
  obtain ⟨v, hv, least_v⟩ := W.exists_min_image (fun v => (W.filter fun w => adj v w).card) (Finset.card_pos.1 (by omega))
  obtain ⟨i, hi, f, R⟩ := ih (W.erase v) (by rw [Finset.card_erase_of_mem hv]; omega)
  set g := nth L i
  obtain ⟨m, hm, h1, -⟩ := masks_complete g (fun j => j < n ∧ adj v (f j)) (by
    rintro a b ⟨ha, va⟩ ⟨hb, vb⟩ ne
    refine dis_iff.2 fun k hk => ?_
    by_contra c
    have c' : (row g b).testBit k = true := by simpa using c
    have hk' := R.small a ha k hk
    have := F.one (f a) (f b) v (f k) (fun e => ne (R.inj a ha b hb e)) (F.symm _ _ va) (F.symm _ _ vb) ((R.adj a ha k hk').1 hk)
      ((R.adj b hb k hk').1 c')
    exact (Finset.mem_erase.1 (R.mem k hk')).1 this.symm) n hn.le
  set M := Nat.land m 65535
  have hM : ∀ j, M.testBit j = true ↔ j < n ∧ adj v (f j) := fun j => by
    rw [low16, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨a, b⟩; exact ((h1 j b).1 a).2
    · intro a; have : j < 16 := by omega
      exact ⟨(h1 j this).2 ⟨a.1, a⟩, this⟩
  let f' : ℕ → V := fun j => if j = n then v else f j
  have fn : f' n = v := by simp [f']
  have fo : ∀ j < n, f' j = f j := fun j hj => by simp [f', show j ≠ n by omega]
  have R' : Rep adj W (n + 1) f' (ext n g M) := by
    refine ⟨fun a ha b hb e => ?_, fun a ha => ?_, fun w hw => ?_, fun a ha b hb => ?_, fun a ha b hab => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | rfl
      · rw [fo a ha, fo b hb] at e; exact R.inj a ha b hb e
      · rw [fo a ha, fn] at e; exact absurd e (Finset.mem_erase.1 (R.mem a ha)).1
      · rw [fo b hb, fn] at e; exact absurd e.symm (Finset.mem_erase.1 (R.mem b hb)).1
      · rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
      · rw [fo a ha]; exact (Finset.mem_erase.1 (R.mem a ha)).2
      · rwa [fn]
    · by_cases e : w = v
      · exact ⟨n, by omega, by rw [fn, e]⟩
      · obtain ⟨j, hj, h⟩ := R.surj w (Finset.mem_erase.2 ⟨e, hw⟩)
        exact ⟨j, by omega, by rw [fo j hj, h]⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
      · rw [ext_old hn ha (by omega), fo a ha]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | rfl
        · rw [fo b hb, R.adj a ha b hb]
          exact ⟨fun h => h.resolve_right (by omega), Or.inl⟩
        · rw [fn, hM]
          constructor
          · rintro (h | ⟨-, -, h⟩)
            exacts [absurd (R.small a ha b h) (lt_irrefl _), F.symm _ _ h]
          · intro h; exact Or.inr ⟨rfl, ha, F.symm _ _ h⟩
      · rw [ext_new hn (by omega), fn, hM]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | rfl
        · rw [fo b hb]; exact ⟨fun h => h.2, fun h => ⟨hb, h⟩⟩
        · rw [fn]; exact ⟨fun h => absurd h.1 (lt_irrefl _), fun h => absurd h (F.irrefl v)⟩
    · have hb := row_lt hab
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
      · rcases (ext_old hn ha hb).1 hab with h | h
        · have := R.small a ha b h; omega
        · omega
      · rw [ext_new hn hb] at hab; have := ((hM b).1 hab).1; omega
  -- the degrees
  have dM : cnt M = (W.filter fun w => adj v w).card := by
    rw [cnt_card (by omega) fun j h => ((hM j).1 h).1]
    refine Finset.card_bij (fun j _ => f j) (fun j hj => ?_) (fun j hj k hk e => ?_) fun w hw => ?_
    · have := (hM j).1 (Finset.mem_filter.1 hj).2
      exact Finset.mem_filter.2 ⟨(Finset.mem_erase.1 (R.mem j this.1)).2, this.2⟩
    · exact R.inj j (Finset.mem_range.1 (Finset.mem_filter.1 hj).1) k (Finset.mem_range.1 (Finset.mem_filter.1 hk).1) e
    · obtain ⟨a, b⟩ := Finset.mem_filter.1 hw
      obtain ⟨j, hj, rfl⟩ := R.surj w (Finset.mem_erase.2 ⟨fun e => F.irrefl v (e ▸ b), a⟩)
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, (hM j).2 ⟨hj, b⟩⟩, rfl⟩
  have dg : ∀ j < n, cnt M ≤ cnt (row g j) + if adj v (f j) then 1 else 0 := by
    intro j hj
    rw [dM, cnt_card (by omega) (R.small j hj), R.deg hj]
    have k := least_v (f j) (Finset.mem_erase.1 (R.mem j hj)).2
    refine k.trans ?_
    rw [Finset.filter_erase]
    split_ifs with c
    · have hm := Finset.mem_filter.2 ⟨hv, F.symm _ _ c⟩
      rw [Finset.card_erase_of_mem hm]
      exact (Nat.sub_add_cancel (Finset.card_pos.2 ⟨v, hm⟩)).ge
    · rw [Finset.erase_eq_of_notMem fun h => c (F.symm _ _ (Finset.mem_filter.1 h).2)]; exact le_rfl
  have d16 : cnt M < 16 := by
    rw [cnt_card (n := n) (by omega) fun j h => ((hM j).1 h).1]
    exact lt_of_le_of_lt (Finset.card_filter_le _ _) (by rw [Finset.card_range]; exact hn)
  refine ⟨i, hi, _, ?_, f', R'⟩
  rw [cands, force_eq]
  refine mem_candsOf hm (Nat.eq_of_testBit_eq fun j => ?_) (Nat.eq_of_testBit_eq fun j => ?_)
  · rw [Nat.zero_testBit, ← Bool.not_eq_true]
    intro h
    obtain ⟨a, b⟩ := (low_bit hn.le (lt_of_le_of_lt (Nat.sub_le _ _) d16) (row_lt h)).1 h
    have b : cnt (row g j) < cnt M - 1 := b
    have := dg j a
    split_ifs at this <;> omega
  · rw [land_eq, Nat.testBit_and]
    cases h : (row (low g n) (cnt M)).testBit j
    · rfl
    · obtain ⟨a, b⟩ := (low_bit hn.le d16 (row_lt h)).1 h
      have b : cnt (row g j) < cnt M := b
      have := dg j a
      split_ifs at this with c
      · rw [(hM j).2 ⟨a, c⟩]; rfl
      · omega

/-! ### Renaming -/

theorem isoOk_sound (F : FourFree adj) {W : Finset V} {n e k c : ℕ} {f : ℕ → V} (R : Rep adj W n f e) (h : isoOk n e k c = true) :
    Rep adj W n (fun i => f (dig c i)) k := by
  rw [isoOk, all_iff] at h
  have lt : ∀ i < n, dig c i < n ∧ row k i < 2 ^ n := by
    intro i hi
    have := h i hi
    simp only [force_eq, Bool.cond_eq_ite] at this
    split_ifs at this with h1 h2
    exact ⟨by simpa [Nat.blt_eq] using h1, by simpa [Nat.blt_eq, bit_eq] using h2⟩
  have key : ∀ i < n, ∀ j < n, (i ≠ j → dig c i ≠ dig c j ∧ (row k i).testBit j = (row e (dig c i)).testBit (dig c j)) ∧
      (i = j → (row k i).testBit j = false) := by
    intro i hi j hj
    have := h i hi
    simp only [force_eq, Bool.cond_eq_ite] at this
    split_ifs at this with h1 h2
    have := (all_iff.1 this) j hj
    simp only [tb_eq, Nat.beq_eq] at this
    constructor
    · intro ne
      rw [ite_eq_right ne] at this
      split_ifs at this with h3 h4 h5
      · exact ⟨h3, by rw [h4, this]⟩
      · exact ⟨h3, by simp_all⟩
    · intro e
      rw [ite_eq_left e] at this
      split_ifs at this with h3
      simpa using h3
  have inj : ∀ i < n, ∀ j < n, dig c i = dig c j → i = j := fun i hi j hj e => by
    by_contra ne; exact ((key i hi j hj).1 ne).1 e
  have im : (Finset.range n).image (dig c) = Finset.range n := by
    refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
      exact Finset.mem_range.2 (lt i (Finset.mem_range.1 hi)).1
    · rw [Finset.card_image_of_injOn fun i hi j hj e => inj i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) e]
  refine ⟨fun i hi j hj e => inj i hi j hj (R.inj _ (lt i hi).1 _ (lt j hj).1 e), fun i hi => R.mem _ (lt i hi).1, fun w hw => ?_,
    fun i hi j hj => ?_, fun i hi j hj => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := R.surj w hw
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 (im ▸ Finset.mem_range.2 hj)
    exact ⟨i, Finset.mem_range.1 hi, by rw [e]⟩
  · by_cases ne : i = j
    · rw [(key i hi j hj).2 ne, ne]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (F.irrefl _)⟩
    · rw [((key i hi j hj).1 ne).2]; exact R.adj _ (lt i hi).1 _ (lt j hj).1
  · by_contra c'
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (lt i hi).2 (Nat.pow_le_pow_right (by norm_num) (not_lt.1 c')))] at hj
    exact absurd hj (by decide)

theorem fits_sound {n N : ℕ} {L' es cs : List ℕ} (h : fits n N L' es cs = true) {e : ℕ} (he : e ∈ es) :
    ∃ j < N, ∃ c, isoOk n e (nth L' j) c = true := by
  induction es generalizing cs with
  | nil => simp at he
  | cons x es ih =>
    cases cs with
    | nil => simp [fits] at h
    | cons c cs =>
      simp only [fits, force_eq, Bool.cond_eq_ite] at h
      split_ifs at h with h1 h2
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨_, by simpa [Nat.blt_eq] using h1, c, h2⟩
      · exact ih h he

/-- The graphs of order `n` are represented by the first `N` members of `L`. -/
def Lists (n N : ℕ) (L : List ℕ) : Prop := ∀ {V : Type} [Nonempty V] {adj : V → V → Prop}, FourFree adj → ∀ W : Finset V, W.card = n →
  ∃ i < N, ∃ f, Rep adj W n f (nth L i)

theorem lists_zero {N : ℕ} {L : List ℕ} (h : 0 < N) : Lists 0 N L := by
  intro V _ adj _ W hW
  refine ⟨0, h, fun _ => Classical.arbitrary V, ?_⟩
  refine ⟨by omega, by omega, fun w hw => ?_, by omega, by omega⟩
  rw [Finset.card_eq_zero.1 hW] at hw; simp at hw

theorem Lists.next {n N N' : ℕ} {L L' : List ℕ} {C : List (List ℕ)} (hn : n ≤ 9) (h : Lists n N L)
    (hc : ∀ i < N, lvl n N' L' L C i 1 = true) : Lists (n + 1) N' L' := by
  intro V _ adj F W hW
  obtain ⟨i, hi, e, he, f, R⟩ := exists_cand F hn (h F) hW
  have := all_iff.1 (hc i hi) 0 (by norm_num)
  obtain ⟨j, hj, c, hc⟩ := fits_sound this he
  exact ⟨j, hj, _, isoOk_sound F R hc⟩

end SwitchOffCap
