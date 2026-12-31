import FiveMoreRays.Push

/-! # The tests of the search and what they exclude -/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace FiveMoreRays.Machine

variable {Y : Type} {y : Y → E} {S : Sy} {l : ℕ → Y} {H : Geo S y l} {p : ℕ → Y}

/-- The rays `p 0, ..., p (k-1)`. -/
def TS (p : ℕ → Y) (k : ℕ) : Set Y := {x | ∃ i < k, p i = x}
/-- The 1s of the world `w`. -/
def Col (S : Sy) (p : ℕ → Y) (k w : ℕ) : Set Y := {x | ∃ i < k, p i = x ∧ vl S w i = true}

lemma mem_TS {k i : ℕ} (hi : i < k) : p i ∈ TS p k := ⟨i, hi, rfl⟩

lemma TS_update {k : ℕ} {r : Y} : TS (Function.update p k r) (k + 1) = insert r (TS p k) := by
  ext x; constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i = k
    · subst h; simp
    · exact Or.inr ⟨i, by omega, by rw [Function.update_of_ne h]⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨k, by omega, Function.update_self ..⟩
    · exact ⟨i, by omega, Function.update_of_ne (by omega) _ _⟩

lemma TS_update_n {k n : ℕ} (hn : n ≤ k) {r : Y} : TS (Function.update p k r) n = TS p n := by
  ext x; constructor <;> rintro ⟨i, hi, rfl⟩ <;> exact ⟨i, hi, by rw [Function.update_of_ne (by omega)]⟩

lemma Good.isCol {k w : ℕ} (g : Good S y p k w) : IsColouring y (TS p k) (Col S p k w) := by
  refine isCol_iff.2 ⟨fun x ⟨i, hi, e, _⟩ => ⟨i, hi, e⟩, ?_, ?_⟩
  · rintro _ ⟨i, hi, rfl, vi⟩ _ ⟨j, hj, rfl, vj⟩ -
    exact g.1 i hi j hj vi vj
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ _ ⟨t, ht, rfl⟩ o1 o2 o3
    rcases g.2 i hi j hj t ht o1 o2 o3 with h | h | h
    exacts [Or.inl ⟨i, hi, rfl, h⟩, Or.inr (Or.inl ⟨j, hj, rfl, h⟩), Or.inr (Or.inr ⟨t, ht, rfl, h⟩)]

lemma not_col {T : St} {m : ℕ} (I : Inv H p T m) {i w : ℕ} (hi : i < S.n + m) (hv : vl S w i = false) :
    p i ∉ Col S p (S.n + m) w := by
  rintro ⟨j, hj, e, v⟩
  rw [I.inj j hj i hi e, hv] at v; exact absurd v (by simp)

lemma tb_loose {T : St} {m : ℕ} (I : Inv H p T m) {i : ℕ} :
    (loose S T).testBit i = true ↔ S.n ≤ i ∧ i < S.n + m ∧ T.cov.testBit i = false := by
  unfold loose
  rw [tb_shl, tb_shr, tb_clr, tb_low, I.k]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [Nat.add_sub_cancel' h1] at h2 h3; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    rw [Nat.add_sub_cancel' h1]; exact ⟨h1, h2, h3⟩

/-- A loose ray lies in no base of the state. -/
lemma loose_no {T : St} {m : ℕ} (I : Inv H p T m) {i : ℕ} (hi : (loose S T).testBit i = true) {a b : Y} (ha : a ∈ TS p (S.n + m))
    (hb : b ∈ TS p (S.n + m)) (o1 : Orth y (p i) a) (o2 : Orth y (p i) b) (o3 : Orth y a b) : False := by
  obtain ⟨i, hi', rfl⟩ := ha
  obtain ⟨j, hj, rfl⟩ := hb
  obtain ⟨h1, h2, h3⟩ := (tb_loose I).1 hi
  rw [I.cov _ h2 _ hi' _ hj h1 o1 o2 o3] at h3; exact absurd h3 (by simp)

section
variable {adj : ℕ → ℕ → Bool} (h : SyOK S adj)
include h

lemma zeros_spec {g i : ℕ} (hi : i < S.n) (hz : (zeros S (flat S g)).testBit (128 * i + 32) = true) :
    ∃ w, g.testBit w = true ∧ vl S w i = false := by
  have hf : ∀ c, (flat S g).testBit c = true → c < S.nc ∧ ∃ J, g.testBit (c + S.nc * J) = true := by
    intro c hc
    have H1 : ∀ x s t, (half x (Nat.mul s S.nc)).testBit t = true → ∃ J, x.testBit (t + S.nc * J) = true := fun x s t ht => by
      unfold half at ht
      rw [tb_lor, tb_shr, Bool.or_eq_true] at ht
      rcases ht with ht | ht
      · exact ⟨0, by simpa using ht⟩
      · have e : t + S.nc * s = s * S.nc + t := by ring
        exact ⟨s, by rw [e]; exact ht⟩
    unfold flat at hc
    rw [tb_land, tb_low, Bool.and_eq_true, decide_eq_true_eq] at hc
    refine ⟨hc.2, ?_⟩
    obtain ⟨J1, h1⟩ := H1 _ 1 c (by rw [show Nat.mul 1 S.nc = S.nc from Nat.one_mul _]; exact hc.1)
    obtain ⟨J2, h2⟩ := H1 _ _ _ h1
    obtain ⟨J3, h3⟩ := H1 _ _ _ h2
    obtain ⟨J4, h4⟩ := H1 _ _ _ h3
    obtain ⟨J5, h5⟩ := H1 _ _ _ h4
    exact ⟨J1 + J2 + J3 + J4 + J5, by rw [mul_add, mul_add, mul_add, mul_add]; simpa only [add_assoc] using h5⟩
  have hlt : flat S g < 2 ^ 32 := Nat.lt_pow_two_of_testBit _ fun c hc => by
    by_contra hh
    have := (hf c (by simpa using hh)).1
    have := h.nc32
    omega
  have n26 : i < 26 := by have := h.n21; omega
  have hc32 : ∀ i, col S.NC i < 2 ^ 128 := fun i => (Nat.lt_of_le_of_lt (Nat.and_le_right : col S.NC i ≤ M32) (by decide))
  have e : zeros S (flat S g) = pack 128 26 fun i => Nat.land (Nat.land (flat S g) (col S.NC i) + (2 ^ 32 - 1)) (2 ^ 32) := by
    unfold zeros
    have e1 : Nat.mul (flat S g) ones = pack 128 26 fun _ => flat S g := by
      change flat S g * ones = _
      rw [ones_eq, mul_pack]; simp
    have e2 : Nat.land (Nat.mul (flat S g) ones) S.NC = pack 128 26 fun i => Nat.land (flat S g) (col S.NC i) := by
      rw [e1, h.NC, land_pack (by norm_num) (fun _ _ => hlt.trans (by norm_num)) (fun i _ => hc32 i)]
      refine pack_congr fun i hi => ?_
      rw [← h.NC]
    rw [e2, all32_eq, carry_eq]
    change Nat.land (_ + _) _ = _
    rw [pack_add, land_pack (by norm_num) (fun i _ => ?_) fun _ _ => by norm_num]
    have := land_le (flat S g) (col S.NC i)
    change _ + (2 ^ 32 - 1) < _
    omega
  rw [e, testBit_pack' (fun i _ => (land_le_right _ _).trans_lt (by norm_num)) n26 (by norm_num), tb_land] at hz
  have hz := (Bool.and_eq_true _ _ ▸ hz).1
  have hne : Nat.land (flat S g) (col S.NC i) ≠ 0 := by
    intro h0
    rw [h0] at hz; revert hz; decide
  obtain ⟨c, hc⟩ : ∃ c, (Nat.land (flat S g) (col S.NC i)).testBit c = true := by
    by_contra hh
    push Not at hh
    exact hne (Nat.eq_of_testBit_eq fun t => by simpa using hh t)
  rw [tb_land, Bool.and_eq_true] at hc
  obtain ⟨hcn, J, hJ⟩ := hf c hc.1
  refine ⟨_, hJ, ?_⟩
  rw [vl_S hi, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcn]
  have := h.colNC i hi c hcn
  rw [hc.2] at this
  simpa using this

lemma K_bit {i : ℕ} (hi : i < S.n) : S.K.testBit (128 * i + 32) = true := by
  have := h.n21
  rw [h.K, testBit_pack' (fun i _ => by split_ifs <;> norm_num) (by omega) (by norm_num)]
  simp only [hi, ite_true]; decide

lemma zeroP_spec {m : ℕ} (hm : m ≤ 5) {L : List Pt} (hL : PsOK S H p m L) {g : ℕ} (hg : ∀ w, g.testBit w = true → w < 32 * S.nc) {i : ℕ}
    (hi : S.n ≤ i) (hi' : i < S.n + m) :
    (zeroP g L = true → ∃ w, g.testBit w = true ∧ vl S w i = false) ∧
      ((∀ w, g.testBit w = true → vl S w i = true) → (oneP g L).testBit i = true) := by
  induction m generalizing L with
  | zero => omega
  | succ m ih =>
    obtain ⟨q, L', rfl, e1, -, -, e2, h'⟩ := hL
    have hz : zeroP g (q :: L') = cond (Nat.beq (clr g q.c) 0) false (zeroP g L') := rfl
    have ho : oneP g (q :: L') = cond (Nat.beq (clr g q.c) 0) (Nat.lor (Nat.shiftLeft 1 q.k) (oneP g L')) (oneP g L') := rfl
    have vq : ∀ w < 32 * S.nc, q.c.testBit w = vl S w (S.n + m) := by
      intro w hw
      rw [e2, h.P m (by omega) w hw, vl_add]
    rw [hz, ho]
    by_cases hh : i = S.n + m
    · subst hh
      constructor
      · intro hc
        cases hb : Nat.beq (clr g q.c) 0
        · obtain ⟨w, hw⟩ := beq0'.1 hb
          rw [tb_clr, Bool.and_eq_true, Bool.not_eq_true'] at hw
          exact ⟨w, hw.1, by rw [← vq w (hg w hw.1)]; exact hw.2⟩
        · rw [hb] at hc; exact absurd hc (by simp)
      · intro hc
        have : Nat.beq (clr g q.c) 0 = true := by
          rw [beq0]
          intro w
          rw [tb_clr]
          cases hw : g.testBit w
          · rfl
          · rw [vq w (hg w hw), hc w hw]; rfl
        rw [this, Bool.cond_true, tb_lor, tb_one_shl]; simp [e1]
    · obtain ⟨i1, i2⟩ := ih (by omega) h' (by omega)
      constructor
      · intro hc
        cases hb : Nat.beq (clr g q.c) 0 <;> rw [hb] at hc
        · exact i1 hc
        · exact absurd hc (by simp)
      · intro hc
        have := i2 hc
        cases Nat.beq (clr g q.c) 0 <;> simp [this]

lemma allZero_spec {m : ℕ} (hm : m ≤ 5) {L : List Pt} (hL : PsOK S H p m L) {g : ℕ} (hg : ∀ w, g.testBit w = true → w < 32 * S.nc)
    (hz : allZero S L g = true) {i : ℕ} (hi : i < S.n + m) : ∃ w, g.testBit w = true ∧ vl S w i = false := by
  unfold allZero at hz
  cases hb : Nat.beq (zeros S (flat S g)) S.K <;> rw [hb] at hz
  · exact absurd hz (by simp)
  · by_cases hin : i < S.n
    · rw [Nat.beq_eq] at hb
      exact zeros_spec h hin (hb ▸ K_bit h hin)
    · exact (zeroP_spec h hm hL hg (by omega) hi).1 hz

lemma twoOnes_spec {m : ℕ} (hm : m ≤ 5) {L : List Pt} (hL : PsOK S H p m L) {g : ℕ} (hg : ∀ w, g.testBit w = true → w < 32 * S.nc)
    (hz : twoOnes S L g = true) {a b d : ℕ} (ha : a < S.n + m) (hb : b < S.n + m) (hd : d < S.n + m) (ab : a ≠ b) (ad : a ≠ d)
    (bd : b ≠ d) : ∃ w, g.testBit w = true ∧ (vl S w a = false ∨ vl S w b = false ∨ vl S w d = false) := by
  by_contra hno
  push Not at hno
  have hn := h.n21
  let pos : ℕ → ℕ := fun i => if i < S.n then 128 * i + 32 else i
  have key : ∀ i < S.n + m, (∀ w, g.testBit w = true → vl S w i = true) →
      (Nat.lor (clr S.K (zeros S (flat S g))) (oneP g L)).testBit (pos i) = true := by
    intro i hi hall
    rw [tb_lor]
    by_cases hin : i < S.n
    · simp only [pos, hin, ite_true]
      rw [tb_clr, K_bit h hin]
      cases e : (zeros S (flat S g)).testBit (128 * i + 32)
      · simp
      · obtain ⟨w, h1, h2⟩ := zeros_spec h hin e
        rw [hall w h1] at h2; exact absurd h2 (by simp)
    · simp only [pos, hin, ite_false]
      rw [(zeroP_spec h hm hL hg (by omega) hi).2 hall]; simp
  have pinj : ∀ i < S.n + m, ∀ j < S.n + m, pos i = pos j → i = j := by
    intro i hi j hj e
    simp only [pos] at e
    split_ifs at e <;> omega
  rcases two_spec hz (key a ha fun w hw => by simpa using (hno w hw).1) (key b hb fun w hw => by simpa using (hno w hw).2.1)
    (key d hd fun w hw => by simpa using (hno w hw).2.2) with e | e | e
  exacts [ab (pinj a ha b hb e), ad (pinj a ha d hd e), bd (pinj b hb d hd e)]

/-- What `allPartners` says. -/
theorem allPartners_spec {T : St} {m : ℕ} (I : Inv H p T m) (hz : allPartners S T = true) {u a b d : ℕ} (hu : u < S.n + m)
    (ha : a < S.n + m) (hb : b < S.n + m) (hd : d < S.n + m) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) :
    ∃ w, T.g.testBit w = true ∧ vl S w u = false ∧ (vl S w a = false ∨ vl S w b = false ∨ vl S w d = false) := by
  unfold allPartners at hz
  rw [allR_iff, I.k] at hz
  have := hz u ((mem_upto _ _ _).2 ⟨by omega, by omega⟩)
  obtain ⟨w, h1, h2⟩ := twoOnes_spec h I.m5 I.ps (g := clr T.g (wd S u T.ps)) (fun w hw => by
    rw [tb_clr, Bool.and_eq_true] at hw; exact w32 I.m5 (I.g w hw.1).1) this ha hb hd ab ad bd
  rw [tb_clr, Bool.and_eq_true, Bool.not_eq_true'] at h1
  exact ⟨w, h1.1, by rw [← wd_spec h I.m5 I.ps hu (w32 I.m5 (I.g w h1.1).1)]; exact h1.2, h2⟩

theorem allPartners_few {T : St} {m : ℕ} (I : Inv H p T m) (hz : allPartners S T = true) : FewPartners y (TS p (S.n + m)) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨d, hd, rfl⟩ ab ad bd
  obtain ⟨w, h1, h2, h3⟩ := allPartners_spec h I hz hu ha hb hd (fun e => ab (e ▸ rfl)) (fun e => ad (e ▸ rfl)) (fun e => bd (e ▸ rfl))
  refine ⟨_, (I.g w h1).2.isCol, not_col I hu h2, ?_⟩
  rcases h3 with h3 | h3 | h3
  exacts [Or.inl (not_col I ha h3), Or.inr (Or.inl (not_col I hb h3)), Or.inr (Or.inr (not_col I hd h3))]

theorem allPartners_zero {T : St} {m : ℕ} (I : Inv H p T m) (hz : allPartners S T = true) : EveryZero y (TS p (S.n + m)) := by
  rintro _ ⟨u, hu, rfl⟩
  have := h.n3
  obtain ⟨w, h1, h2, -⟩ := allPartners_spec h I hz hu (a := 0) (b := 1) (d := 2) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  exact ⟨_, (I.g w h1).2.isCol, not_col I hu h2⟩

/-! ### The test of a complete system -/

omit h in
lemma degs_zero {ad : ℕ} {m : ℕ} {L : List Pt} (hL : PsOK S H p m L) (hd : degs ad 0 L = false) :
    ∃ i, S.n ≤ i ∧ i < S.n + m ∧ two (row ad i) = true := by
  induction m generalizing L with
  | zero => obtain rfl : L = [] := hL; exact absurd (show true = false from hd) (by simp)
  | succ m ih =>
    obtain ⟨q, L', rfl, e1, -, -, -, h'⟩ := hL
    have : degs ad 0 (q :: L') = cond (two (row ad q.k)) false (degs ad 0 L') := rfl
    rw [this] at hd
    cases ht : two (row ad q.k) <;> rw [ht] at hd
    · obtain ⟨i, a, b, c⟩ := ih h' hd
      exact ⟨i, a, by omega, c⟩
    · exact ⟨q.k, by omega, by omega, ht⟩

omit h in
lemma degs_one {ad : ℕ} {m : ℕ} {L : List Pt} (hL : PsOK S H p m L) (hd : degs ad 1 L = false) :
    ∃ i j, i ≠ j ∧ S.n ≤ i ∧ i < S.n + m ∧ S.n ≤ j ∧ j < S.n + m ∧ two (row ad i) = true ∧ two (row ad j) = true := by
  induction m generalizing L with
  | zero => obtain rfl : L = [] := hL; exact absurd (show true = false from hd) (by simp)
  | succ m ih =>
    obtain ⟨q, L', rfl, e1, -, -, -, h'⟩ := hL
    have : degs ad 1 (q :: L') = cond (two (row ad q.k)) (degs ad 0 L') (degs ad 1 L') := rfl
    rw [this] at hd
    cases ht : two (row ad q.k) <;> rw [ht] at hd
    · obtain ⟨i, j, a, b, c, d, e, f, g⟩ := ih h' hd
      exact ⟨i, j, a, b, by omega, d, by omega, f, g⟩
    · obtain ⟨i, a, b, c⟩ := degs_zero h' hd
      exact ⟨q.k, i, by omega, by omega, by omega, a, by omega, ht, c⟩

variable {M : Set Y} {u : Y}

omit h in
lemma cond3 {a b c : Bool} (hh : cond a (cond b c true) true = true) : a = false ∨ b = false ∨ c = true := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- **A complete system that passes the test is no counterexample.** -/
theorem final_false {T : St} {m : ℕ} (I : Inv H p T m) (hL : Least y (TS p S.n) (TS p (S.n + m)) 5 u) (hf : final S T = true) :
    False := by
  have hn := h.n21
  have out : ∀ i, S.n ≤ i → i < S.n + m → p i ∈ TS p (S.n + m) \ TS p S.n := by
    intro i hi hi'
    refine ⟨mem_TS hi', ?_⟩
    rintro ⟨j, hj, e⟩
    have := I.inj j (by omega) i hi' e
    omega
  rcases cond3 (show cond (Nat.beq (loose S T) 0) (cond (degs T.ad 1 T.ps) (allZero S T.ps T.g) true) true = true from hf) with hl | hd | hz
  · obtain ⟨i, hi⟩ := beq0'.1 hl
    obtain ⟨h1, h2, -⟩ := (tb_loose I).1 hi
    obtain ⟨a, ha, b, hb, o1, o2, o3⟩ := hL.base (out i h1 h2)
    exact loose_no I hi ha hb o1 o2 o3
  · obtain ⟨i, j, hij, i1, i2, j1, j2, t1, t2⟩ := degs_one I.ps hd
    have key : ∀ i, S.n ≤ i → i < S.n + m → two (row T.ad i) = true → p i = u := by
        intro i i1 i2 ht
        by_contra hu
        obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, _, ⟨d, hd, rfl⟩, ab, ad, bd, o1, o2, o3⟩ := hL.three H.hy (out i i1 i2) hu
        rcases two_spec ht (I.ad i i1 i2 a ha o1) (I.ad i i1 i2 b hb o2) (I.ad i i1 i2 d hd o3) with e | e | e
        exacts [ab (e ▸ rfl), ad (e ▸ rfl), bd (e ▸ rfl)]
    exact hij (I.inj i i2 j j2 ((key i i1 i2 t1).trans (key j j1 j2 t2).symm))
  · obtain ⟨i, hi, rfl⟩ := hL.mem
    obtain ⟨w, hw, hv⟩ := allZero_spec h I.m5 I.ps (g := T.g) (fun w hw => w32 I.m5 (I.g w hw).1) hz hi
    exact not_col I hi hv (hL.stuck _ (I.g w hw).2.isCol)

end

end FiveMoreRays.Machine
