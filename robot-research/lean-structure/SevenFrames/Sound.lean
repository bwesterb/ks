import SevenFrames.Search
import Mathlib.Tactic

/-!
# Every named clause holds in every world
-/

namespace SevenFrames
open TwelveInterior (Lit True' AllFalse)

/-! ### Truth of atoms, and their numbers -/

/-- `+1` or `-1`. -/
def sgn (e : ℕ) : ℝ := if e = 0 then 1 else -1

/-- The value of a quantity. -/
def Qty.val (G : ℕ → ℕ → ℝ) : Qty → ℝ
  | .v x y => G x y
  | .t x z y => G x z * G z y
  | .c x y h => if h = 0 then G (rot x) (rot y) * G (rot (rot x)) (rot (rot y))
      else G (rot x) (rot (rot y)) * G (rot (rot x)) (rot y)

def Atom.T (G : ℕ → ℕ → ℝ) (sl : ℕ → ℕ → ℕ) : Atom → Prop
  | .s i j a => sl i j = a
  | .q Q e => 0 < sgn e * Q.val G

/-- Truth of a literal. -/
def Ltl.T (G : ℕ → ℕ → ℝ) (sl : ℕ → ℕ → ℕ) (l : Ltl) : Prop := l.2.T G sl ↔ l.1 = true

/-- What the number `v` says. -/
def Hold (G : ℕ → ℕ → ℝ) (sl : ℕ → ℕ → ℕ) (v : ℕ) : Prop := ∃ a : Atom, a.ok = true ∧ a.code = v ∧ a.T G sl

lemma blt_iff {a b : ℕ} : blt a b = true ↔ a < b := by unfold blt; simp [Nat.blt_eq]
lemma beq_iff {a b : ℕ} : beq a b = true ↔ a = b := by unfold beq; simp [Nat.beq_eq]
lemma bne_iff {a b : ℕ} : bne a b = true ↔ a ≠ b := by unfold bne; simp [← Nat.beq_eq]
lemma beq_false {a b : ℕ} : beq a b = false ↔ a ≠ b := by rw [← Bool.not_eq_true, beq_iff]
lemma beq_ite (a b : ℕ) : beq a b = decide (a = b) := by
  by_cases h : a = b
  · rw [beq_iff.2 h]; simp [h]
  · rw [beq_false.2 h]; simp [h]

/-- The pair with a given number. -/
def unp (n : ℕ) : ℕ × ℕ := ((List.range 21).flatMap fun y => (List.range y).map fun x => (x, y)).getD n (0, 0)

lemma unp_pr : ∀ y < 21, ∀ x < y, unp (pr x y) = (x, y) := by decide +kernel

lemma pr_lt : ∀ y < 21, ∀ x < y, pr x y < 210 := by decide +kernel

lemma pr_inj {x y x' y' : ℕ} (h : x < y) (hy : y < 21) (h' : x' < y') (hy' : y' < 21) (e : pr x y = pr x' y') :
    x = x' ∧ y = y' := by
  have h1 := unp_pr y hy x h
  rw [e, unp_pr y' hy' x' h'] at h1
  simpa [eq_comm] using h1

lemma code_lt {a : Atom} (h : a.ok = true) : a.code < N := by
  rcases a with ⟨i, j, a⟩ | ⟨⟨x, y⟩ | ⟨x, z, y⟩ | ⟨x, y, h'⟩, e⟩ <;>
    simp only [Atom.ok, Bool.and_eq_true, blt_iff] at h <;>
    simp only [Atom.code, Nat.add_eq, Nat.mul_eq, N]
  · omega
  · have := pr_lt y h.1.2 x h.1.1; omega
  · have := pr_lt y h.1.1.2 x h.1.1.1; omega
  · have := pr_lt y h.1.1.2 x h.1.1.1; omega

lemma arith_q {p e p' e' : ℕ} (he : e < 2) (he' : e' < 2) (h : 147 + (2 * p + e) = 147 + (2 * p' + e')) :
    p = p' ∧ e = e' := by omega
lemma arith_c {p z e p' z' e' : ℕ} (hz : z < 2) (hz' : z' < 2) (he : e < 2) (he' : e' < 2)
    (h : 567 + (2 * (2 * p + z) + e) = 567 + (2 * (2 * p' + z') + e')) : p = p' ∧ z = z' ∧ e = e' := by omega
lemma arith_t {p z e p' z' e' : ℕ} (hz : z < 21) (hz' : z' < 21) (he : e < 2) (he' : e' < 2)
    (h : 1407 + (2 * (21 * p + z) + e) = 1407 + (2 * (21 * p' + z') + e')) : p = p' ∧ z = z' ∧ e = e' := by omega
lemma arith_s {i j a i' j' a' : ℕ} (hj : j < 7) (hj' : j' < 7) (ha : a < 3) (ha' : a' < 3)
    (h : 3 * (7 * i + j) + a = 3 * (7 * i' + j') + a') : i = i' ∧ j = j' ∧ a = a' := by omega

/-- The kind of an atom, read from its number. -/
def kind (n : ℕ) : ℕ := if n < 147 then 0 else if n < 567 then 1 else if n < 1407 then 2 else 3

lemma kind_s {i j a : ℕ} (h : (Atom.s i j a).ok = true) : kind (Atom.s i j a).code = 0 := by
  simp only [Atom.ok, Bool.and_eq_true, blt_iff] at h
  have : (Atom.s i j a).code < 147 := by simp only [Atom.code, Nat.add_eq, Nat.mul_eq]; omega
  simp [kind, this]
lemma kind_v {x y e : ℕ} (h : (Atom.q (.v x y) e).ok = true) : kind (Atom.q (.v x y) e).code = 1 := by
  simp only [Atom.ok, Bool.and_eq_true, blt_iff] at h
  have h1 := pr_lt y h.1.2 x h.1.1
  simp only [Atom.code, Nat.add_eq, Nat.mul_eq]
  generalize pr x y = p at h1
  rw [kind, ite_eq_right (by omega), ite_eq_left (by omega)]
lemma kind_c {x y z e : ℕ} (h : (Atom.q (.c x y z) e).ok = true) : kind (Atom.q (.c x y z) e).code = 2 := by
  simp only [Atom.ok, Bool.and_eq_true, blt_iff] at h
  have h1 := pr_lt y h.1.1.2 x h.1.1.1
  simp only [Atom.code, Nat.add_eq, Nat.mul_eq]
  generalize pr x y = p at h1
  rw [kind, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
lemma kind_t {x y z e : ℕ} (_ : (Atom.q (.t x z y) e).ok = true) : kind (Atom.q (.t x z y) e).code = 3 := by
  simp only [Atom.code, Nat.add_eq, Nat.mul_eq]
  generalize pr x y = p
  rw [kind, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

lemma code_inj {a b : Atom} (ha : a.ok = true) (hb : b.ok = true) (e : a.code = b.code) : a = b := by
  have hk := congrArg kind e
  rcases a with ⟨i, j, a⟩ | ⟨⟨x, y⟩ | ⟨x, z, y⟩ | ⟨x, y, h⟩, f⟩ <;>
  rcases b with ⟨i', j', a'⟩ | ⟨⟨x', y'⟩ | ⟨x', z', y'⟩ | ⟨x', y', h'⟩, f'⟩ <;>
    simp only [kind_s, kind_v, kind_c, kind_t, ha, hb] at hk <;> try omega
  all_goals
    simp only [Atom.ok, Bool.and_eq_true, blt_iff] at ha hb
    simp only [Atom.code, Nat.add_eq, Nat.mul_eq] at e
  · obtain ⟨rfl, rfl, rfl⟩ := arith_s ha.1.2 hb.1.2 ha.2 hb.2 e
    rfl
  · obtain ⟨h1, rfl⟩ := arith_q ha.2 hb.2 e
    obtain ⟨rfl, rfl⟩ := pr_inj ha.1.1 ha.1.2 hb.1.1 hb.1.2 h1
    rfl
  · obtain ⟨h1, rfl, rfl⟩ := arith_t ha.1.2 hb.1.2 ha.2 hb.2 e
    obtain ⟨rfl, rfl⟩ := pr_inj ha.1.1.1 ha.1.1.2 hb.1.1.1 hb.1.1.2 h1
    rfl
  · obtain ⟨h1, rfl, rfl⟩ := arith_c ha.1.2 hb.1.2 ha.2 hb.2 e
    obtain ⟨rfl, rfl⟩ := pr_inj ha.1.1.1 ha.1.1.2 hb.1.1.1 hb.1.1.2 h1
    rfl

variable {G : ℕ → ℕ → ℝ} {sl : ℕ → ℕ → ℕ}

lemma lit_neg_of {n c : ℕ} {H : ℕ → Prop} (h : c < n) (hn : ¬H c) : Lit n H (Nat.add c n) := by
  refine Or.inr ⟨Nat.le_add_left n c, ?_, ?_⟩
  · rw [Nat.add_eq]; omega
  · rw [Nat.add_eq, Nat.add_sub_cancel]; exact hn

lemma lit_of {l : Ltl} (hk : l.2.ok = true) (h : l.T G sl) : Lit N (Hold G sl) l.code := by
  obtain ⟨b, a⟩ := l
  have hlt : a.code < N := code_lt hk
  cases b
  · refine lit_neg_of hlt ?_
    rintro ⟨b, hb, e, ht⟩
    rw [code_inj hb hk e] at ht
    simpa [Ltl.T] using h.1 ht
  · exact Or.inl ⟨hlt, a, hk, rfl, h.2 rfl⟩

lemma testBit_mask {ls : List Ltl} {l : ℕ} : (mask ls).testBit l = true ↔ ∃ m ∈ ls, Ltl.code m = l := by
  induction ls with
  | nil => simp [mask]
  | cons a ls ih =>
    have : mask (a :: ls) = 1 <<< Ltl.code a ||| mask ls := rfl
    rw [this, Nat.testBit_or, Bool.or_eq_true, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp

/-! ### Clauses as disjunctions -/

/-- Some literal of the list is true. -/
def Some' (G : ℕ → ℕ → ℝ) (sl : ℕ → ℕ → ℕ) (L : List Ltl) : Prop := ∃ l ∈ L, l.T G sl

lemma some_cons {l : Ltl} {L : List Ltl} : Some' G sl (l :: L) ↔ (¬l.T G sl → Some' G sl L) := by
  unfold Some'
  constructor
  · rintro ⟨m, hm, h⟩ hn
    rcases List.mem_cons.1 hm with rfl | hm
    · exact absurd h hn
    · exact ⟨m, hm, h⟩
  · intro h
    by_cases hl : l.T G sl
    · exact ⟨l, by simp, hl⟩
    · obtain ⟨m, hm, h⟩ := h hl; exact ⟨m, by simp [hm], h⟩

lemma some_nil : Some' G sl [] ↔ False := by simp [Some']

lemma some_app {L M : List Ltl} : Some' G sl (L ++ M) ↔ (Some' G sl L ∨ Some' G sl M) := by
  simp [Some', or_and_right, exists_or]

lemma T_s1 {i j a : ℕ} : (s1 i j a).T G sl ↔ sl i j = a := by simp [Ltl.T, s1, Atom.T]
lemma T_s0 {i j a : ℕ} : (s0 i j a).T G sl ↔ sl i j ≠ a := by simp [Ltl.T, s0, Atom.T]
lemma T_q1 {Q : Qty} {e : ℕ} : (q1 Q e).T G sl ↔ 0 < sgn e * Q.val G := by simp [Ltl.T, q1, Atom.T]
lemma T_q0 {Q : Qty} {e : ℕ} : (q0 Q e).T G sl ↔ ¬0 < sgn e * Q.val G := by
  show ((0 < sgn e * Q.val G) ↔ false = true) ↔ _
  simp

lemma sgn0 : sgn 0 = 1 := by simp [sgn]
lemma sgn1 : sgn 1 = -1 := by simp [sgn]
lemma two {e : ℕ} (h : e < 2) : e = 0 ∨ e = 1 := by omega

/-! ### Values -/

variable {P : Pat} {excs : List ℕ}

lemma val_qv (hp : World P excs G sl) (x y : ℕ) : (qv x y).val G = G x y := by
  unfold qv; cases blt x y
  · exact hp.symm y x
  · rfl

lemma val_qt (hp : World P excs G sl) (x z y : ℕ) : (qt x z y).val G = G x z * G z y := by
  unfold qt; cases blt x y
  · show G y z * G z x = _
    rw [hp.symm y z, hp.symm z x, mul_comm]
  · rfl

lemma val_c (hp : World P excs G sl) (x y h : ℕ) : (Qty.c x y h).val G = (cA x y h).val G * (cB x y h).val G := by
  unfold cA cB
  rw [beq_ite]
  by_cases h0 : h = 0
  · simp only [h0, decide_true, Bool.cond_true, val_qv hp]; simp [Qty.val]
  · simp only [h0, decide_false, Bool.cond_false, val_qv hp]; simp [Qty.val, h0]

lemma intro_true {A B C : Qty} (h : C.val G = A.val G * B.val G) {f g : ℕ} (hf : f < 2) (hg : g < 2) :
    Some' G sl (intro A B C f g) := by
  unfold intro
  rw [some_cons, some_cons, some_cons, some_nil, T_q0, T_q0, T_q1]
  intro h1 h2 h3
  rw [not_not] at h1 h2
  apply h3
  have := mul_pos h1 h2
  rw [h]
  rcases two hf with rfl | rfl <;> rcases two hg with rfl | rfl <;> simp [mu, beq_ite, sgn] at * <;> nlinarith

lemma elim_true {A B C : Qty} (h : C.val G = A.val G * B.val G) {e : ℕ} (he : e < 2) (u w : Bool) :
    Some' G sl (elim A B C e u w) := by
  unfold elim
  rw [some_cons, some_cons, some_cons, some_nil, T_q0]
  intro h1 h2 h3
  rw [not_not, h] at h1
  rcases lt_trichotomy (A.val G) 0 with h0 | h0 | h0
  · apply h3
    cases w
    · simp only [Bool.cond_false, T_q1]
      rcases two he with rfl | rfl <;> simp [fl, sgn] at * <;> nlinarith
    · simp only [Bool.cond_true, T_q1, sgn1]; linarith
  · rw [h0] at h1; simp at h1
  · apply h2
    cases u
    · simp only [Bool.cond_false, T_q1]
      rcases two he with rfl | rfl <;> simp [sgn] at * <;> nlinarith
    · simp only [Bool.cond_true, T_q1, sgn0]; linarith

/-- The sum of the terms. -/
def tsum (G : ℕ → ℕ → ℝ) : List (Qty × Bool) → ℝ
  | [] => 0
  | (Q, m) :: ts => (if m then -Q.val G else Q.val G) + tsum G ts

lemma fl_sgn {e : ℕ} (he : e < 2) : sgn (fl e) = -sgn e := by
  rcases two he with rfl | rfl <;> simp [fl, sgn]

/-- If no other term has the sign `-e`, the sum of the others is ≥ 0 after multiplication by the sign `e`. -/
lemma zeroL_true {e : ℕ} (he : e < 2) : ∀ (ts : List (Qty × Bool)) (k : ℕ), ¬Some' G sl (zeroL k e ts) →
    0 ≤ sgn e * tsum G ts ∧ (k < ts.length → 0 < sgn e * tsum G ts) := by
  intro ts
  induction ts with
  | nil => intro k _; simp [tsum]
  | cons a ts ih =>
    obtain ⟨Q, m⟩ := a
    intro k h
    rcases k with _ | k
    · simp only [zeroL] at h
      rw [some_cons, Classical.not_imp, T_q0] at h
      have h1 := (ih 100 h.2).1
      have h2 := not_not.1 h.1
      have h3 : 0 < sgn e * (if m then -Q.val G else Q.val G) := by
        cases m
        · simpa using h2
        · simp only [Bool.cond_true, fl_sgn he] at h2; simpa using h2
      simp only [tsum]
      constructor
      · linarith
      · intro _; linarith
    · simp only [zeroL] at h
      rw [some_cons, Classical.not_imp, T_q1] at h
      have h1 := ih k h.2
      have h3 : 0 ≤ sgn e * (if m then -Q.val G else Q.val G) := by
        cases m
        · have := h.1; simp only [Bool.cond_false, fl_sgn he] at this; simp; linarith
        · have := h.1; simp only [Bool.cond_true] at this; simp; linarith
      simp only [tsum]
      constructor
      · linarith [h1.1]
      · intro hk
        have := h1.2 (by simpa using hk)
        linarith

lemma zeroL_some {e k : ℕ} (he : e < 2) {ts : List (Qty × Bool)} (hk : k < ts.length) (h : tsum G ts = 0) :
    Some' G sl (zeroL k e ts) := by
  by_contra hn
  have := (zeroL_true he ts k hn).2 hk
  rw [h] at this; simp at this

/-! ### Rays -/

lemma bs_eq (x : ℕ) : bs x = x / 3 := rfl
lemma st_eq (x : ℕ) : st x = x % 3 := rfl
lemma ry_eq (i a : ℕ) : ry i a = 3 * i + a := rfl
lemma st_lt (x : ℕ) : st x < 3 := Nat.mod_lt _ (by norm_num)
lemma ray (x : ℕ) : ry (bs x) (st x) = x := by rw [ry_eq, bs_eq, st_eq]; omega
lemma bs_ry {i a : ℕ} (h : a < 3) : bs (ry i a) = i := by rw [ry_eq, bs_eq]; omega
lemma st_ry {i a : ℕ} (h : a < 3) : st (ry i a) = a := by rw [ry_eq, st_eq]; omega
lemma bs_lt {x : ℕ} (h : x < 21) : bs x < 7 := by rw [bs_eq]; omega
lemma ry_lt {i a : ℕ} (h : i < 7) (ha : a < 3) : ry i a < 21 := by rw [ry_eq]; omega
lemma bs_rot (x : ℕ) : bs (rot x) = bs x := bs_ry (Nat.mod_lt _ (by norm_num))
lemma rot_lt {x : ℕ} (h : x < 21) : rot x < 21 := ry_lt (bs_lt h) (Nat.mod_lt _ (by norm_num))

lemma one' (hp : World P excs G sl) {x y : ℕ} (hx : x < 21) (h : bs x = bs y) : G x y = if x = y then 1 else 0 := by
  conv_lhs => rw [← ray x, ← ray y, ← h]
  rw [hp.one _ _ _ (bs_lt hx) (st_lt x) (st_lt y)]
  have : st x = st y ↔ x = y := by
    constructor
    · intro h1; rw [← ray x, ← ray y, h, h1]
    · rintro rfl; rfl
  simp [this]

lemma zero' (hp : World P excs G sl) {x y : ℕ} (h : P.dj (bs x) (bs y) = true) :
    G x y = 0 ↔ sl (bs x) (bs y) = st x ∧ sl (bs y) (bs x) = st y := by
  rw [← hp.zero _ _ _ _ h (st_lt x) (st_lt y), ray, ray]

lemma dj_iff {i j : ℕ} : P.dj i j = true ↔ i < 7 ∧ j < 7 ∧ i ≠ j ∧ P.sp i j = false := by
  unfold Pat.dj; simp only [Bool.and_eq_true, blt_iff, bne_iff, Bool.not_eq_true']; tauto

lemma sp_iff {i j : ℕ} : P.sp i j = true ↔ P.sh = true ∧ ((i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5)) := by
  unfold Pat.sp; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff]

lemma dj5 {i : ℕ} (h : i < 5) : P.dj i 5 = true ∧ P.dj 5 i = true ∧ P.dj i 6 = true ∧ P.dj 6 i = true := by
  simp only [dj_iff, ← Bool.not_eq_true, sp_iff]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> omega

/-- The shared ray. -/
lemma shared (hp : World P excs G sl) (hs : P.sh = true) {x : ℕ} (hx : x < 21) : G x 18 = G x 15 := by
  have h := hp.par x 18 5 hx (by norm_num) (by norm_num)
  obtain ⟨h1, -, -, h2, h3⟩ := hp.sh1 hs
  simp only [ry_eq] at h
  norm_num at h
  rw [h1, h2, h3] at h
  linarith

/-! ### Certificates enter here; proved in `Logs.lean` -/

lemma some_tabRow {t i : ℕ} {V : List ℕ} (h : ∃ j ∈ V, P.dj i j = true ∧ sl i j ≠ tab t i j) : Some' G sl (tabRow P t i V) := by
  induction V with
  | nil => simp at h
  | cons j js ih =>
    obtain ⟨k, hk, h1, h2⟩ := h
    unfold tabRow
    rcases List.mem_cons.1 hk with rfl | hk
    · rw [h1, Bool.cond_true, some_cons, T_s0]; intro h3; exact absurd h2 h3
    · have := ih ⟨k, hk, h1, h2⟩
      cases P.dj i j
      · exact this
      · rw [Bool.cond_true, some_cons]; exact fun _ => this

lemma some_tabLits {t : ℕ} {V U : List ℕ} (h : ∃ i ∈ U, ∃ j ∈ V, P.dj i j = true ∧ sl i j ≠ tab t i j) :
    Some' G sl (tabLits P t V U) := by
  induction U with
  | nil => simp at h
  | cons j js ih =>
    obtain ⟨k, hk, h1⟩ := h
    unfold tabLits
    rw [some_app]
    rcases List.mem_cons.1 hk with rfl | hk
    · exact Or.inl (some_tabRow h1)
    · exact Or.inr (ih ⟨k, hk, h1⟩)

lemma memB_iff {a : ℕ} {l : List ℕ} : memB a l = true ↔ a ∈ l := by
  induction l with
  | nil => simp [memB]
  | cons b l ih => simp [memB, ih, beq_iff]

lemma nodupB_iff {l : List ℕ} : nodupB l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [nodupB]
  | cons b l ih => simp [nodupB, ih, ← memB_iff]

lemma some_before (i j : ℕ) (h : ∃ h < j, h ≠ i ∧ sl i h = 1) : Some' G sl (before i j) := by
  induction j with
  | zero => simp at h
  | succ j ih =>
    obtain ⟨k, hk, h1, h2⟩ := h
    unfold before
    rw [beq_ite]
    by_cases hj : k = j
    · subst hj
      simp only [h1, decide_false, Bool.cond_false]
      rw [some_cons, T_s1]; intro h3; exact absurd h2 h3
    · have := ih ⟨k, by omega, h1, h2⟩
      by_cases h3 : j = i
      · simpa [h3] using this
      · simp only [h3, decide_false, Bool.cond_false]; rw [some_cons]; exact fun _ => this

lemma some_load (i a : ℕ) {L : List ℕ} (h : ∃ j ∈ L, sl i j ≠ a) : Some' G sl (loadL i a L) := by
  induction L with
  | nil => simp at h
  | cons j js ih =>
    obtain ⟨k, hk, h1⟩ := h
    unfold loadL
    rw [some_cons, T_s0]
    intro h2
    rcases List.mem_cons.1 hk with rfl | hk
    · exact absurd h1 h2
    · exact ih ⟨k, hk, h1⟩

/-- What a certificate must prove. -/
def CertSound : Prop := ∀ (P : Pat) (excs : List ℕ) (G : ℕ → ℕ → ℝ) (sl : ℕ → ℕ → ℕ), World P excs G sl →
  ∀ c : Cert, c.ok P.sh = true → ∃ i ∈ c.V, ∃ j ∈ c.V, P.dj i j = true ∧ sl i j ≠ tab c.t i j

/-- **Every named clause holds in every world.** -/
theorem desc_true (hC : CertSound) (hp : World P excs G sl) (d : Desc) (hd : d.good P excs = true) :
    Some' G sl (d.lits P) := by
  cases d with
  | sl1 i j =>
    simp only [Desc.lits]; rw [some_cons, some_cons, some_cons, some_nil, T_s1, T_s1, T_s1]
    have := hp.lt i j; omega
  | sl2 i j a b =>
    simp only [Desc.good, bne_iff] at hd
    simp only [Desc.lits]; rw [some_cons, some_cons, some_nil, T_s0, T_s0]; omega
  | pm x y =>
    simp only [Desc.lits]; rw [some_cons, some_cons, some_nil, T_q0, T_q0, sgn0, sgn1]
    intro h1 h2; rw [not_not] at h1 h2; linarith
  | nzr x y =>
    simp only [Desc.good] at hd
    simp only [Desc.lits]; rw [some_cons, some_cons, some_cons, some_nil, T_q1, T_q1, T_s1, sgn0, sgn1, val_qv hp]
    intro h1 h2 h3
    exact h3 ((zero' hp hd).1 (by linarith)).1
  | zr x y e =>
    simp only [Desc.good] at hd
    simp only [Desc.lits]; rw [some_cons, some_cons, some_cons, some_nil, T_q0, T_s0, T_s0, val_qv hp]
    intro h1 h2 h3
    rw [not_not] at h1 h2 h3
    rw [(zero' hp hd).2 ⟨h2, h3⟩] at h1; simp at h1
  | ti x z y f g =>
    simp only [Desc.good, Bool.and_eq_true, blt_iff] at hd
    exact intro_true (by rw [val_qt hp, val_qv hp, val_qv hp]) hd.1 hd.2
  | te x z y e u w =>
    simp only [Desc.good, blt_iff] at hd
    exact elim_true (by rw [val_qt hp, val_qv hp, val_qv hp]) hd u w
  | ci x y h f g =>
    simp only [Desc.good, Bool.and_eq_true, blt_iff] at hd
    exact intro_true (val_c hp x y h) hd.1 hd.2
  | ce x y h e u w =>
    simp only [Desc.good, blt_iff] at hd
    exact elim_true (val_c hp x y h) hd u w
  | par x y j k e =>
    simp only [Desc.good, Bool.and_eq_true, blt_iff, bne_iff] at hd
    obtain ⟨⟨⟨⟨⟨hx, hy⟩, hxy⟩, hj⟩, hk⟩, he⟩ := hd
    have h := hp.par x y j hx hy hj
    rw [beq_ite] at hk
    by_cases hb : bs x = bs y
    · rw [one' hp hx hb, ite_eq_right hxy] at h
      refine zeroL_some he ?_ ?_
      · simpa [parT, beq_ite, hb] using hk
      · simp [parT, beq_ite, hb, tsum, val_qt hp]; linarith
    · refine zeroL_some he ?_ ?_
      · simpa [parT, beq_ite, hb] using hk
      · simp [parT, beq_ite, hb, tsum, val_qt hp, val_qv hp]; linarith
  | cof x y k e =>
    simp only [Desc.good, Bool.and_eq_true, blt_iff, bne_iff] at hd
    obtain ⟨⟨⟨⟨hx, hy⟩, hxy⟩, hk⟩, he⟩ := hd
    have h := hp.cof x y hx hy hxy
    refine zeroL_some he (by simpa [cofT] using hk) ?_
    simp only [cofT, tsum, Qty.val]
    simp; linarith
  | tri i j k a b =>
    simp only [Desc.good, Bool.and_eq_true] at hd
    simp only [Desc.lits]; rw [some_cons, some_cons, some_cons, some_cons, some_nil, T_s0, T_s0, T_s0, T_s0]
    have := hp.tri i j k hd.1.1 hd.1.2 hd.2
    intro h1 h2 h3 h4
    rw [not_not] at h1 h2 h3 h4
    exact this ⟨h1.trans h2.symm, h3.trans h4.symm⟩
  | quad i j k l a b c d =>
    simp only [Desc.good, Bool.and_eq_true] at hd
    simp only [Desc.lits]
    rw [some_cons, some_cons, some_cons, some_cons, some_cons, some_cons, some_cons, some_cons, some_nil]
    simp only [T_s0, not_not]
    have := hp.quad i j k l hd.1.1.1.1.1 hd.1.1.1.1.2 hd.1.1.1.2 hd.1.1.2 hd.1.2 hd.2
    intro h1 h2 h3 h4 h5 h6 h7 h8
    exact this ⟨h1.trans h2.symm, h3.trans h4.symm, h5.trans h6.symm, h7.trans h8.symm⟩
  | shs i a d e =>
    simp only [Desc.good, Bool.and_eq_true, blt_iff] at hd
    obtain ⟨d1, d2, d3, d4⟩ := dj5 (P := P) hd.2
    simp only [Desc.lits]; rw [some_cons, some_cons, some_cons, some_nil, T_s0, T_s0, not_not, not_not]
    intro h1 h2 h3
    have ha : a < 3 := by rw [← h1]; exact hp.lt _ _
    have hx : ry i a < 21 := ry_lt (by omega) ha
    have h4 := shared hp hd.1 hx
    apply h3
    cases d
    · simp only [Bool.cond_false] at *
      have h5 := (hp.zero i 6 a 0 d3 ha (by norm_num)).2 ⟨h1, h2⟩
      have h6 := (hp.zero i 5 a 0 d1 ha (by norm_num)).1 (h4.symm.trans h5)
      cases e
      · simp only [Bool.cond_false, T_s1]; exact h6.2
      · simp only [Bool.cond_true, T_s1]; exact h6.1
    · simp only [Bool.cond_true] at *
      have h5 := (hp.zero i 5 a 0 d1 ha (by norm_num)).2 ⟨h1, h2⟩
      have h6 := (hp.zero i 6 a 0 d3 ha (by norm_num)).1 (h4.trans h5)
      cases e
      · simp only [Bool.cond_false, T_s1]; exact h6.2
      · simp only [Bool.cond_true, T_s1]; exact h6.1
  | shv x e d =>
    simp only [Desc.good, Bool.and_eq_true, blt_iff] at hd
    have h := shared hp hd.1 (x := x) (by omega)
    simp only [Desc.lits]
    cases d <;> simp only [Bool.cond_false, Bool.cond_true] <;>
      rw [some_cons, some_cons, some_nil, T_q0, T_q1, not_not, val_qv hp, val_qv hp, h] <;> exact fun a b => b a
  | sh1 e =>
    simp only [Desc.good, Bool.and_eq_true, blt_iff] at hd
    have h := (hp.sh1 hd.1).1
    simp only [Desc.lits]
    rcases two hd.2 with rfl | rfl
    · simp only [beq_ite]; norm_num
      rw [some_cons, some_nil, T_q1, sgn0]; simp [Qty.val, h]
    · simp only [beq_ite]; norm_num
      rw [some_cons, some_nil, T_q0, sgn1]; simp [Qty.val, h]
  | sh0 x y e =>
    simp only [Desc.good, Bool.and_eq_true, Bool.or_eq_true, beq_iff] at hd
    obtain ⟨-, h1, h2, h3, h4⟩ := hp.sh1 hd.1
    simp only [Desc.lits]
    rw [some_cons, some_nil, T_q0]
    have : G x y = 0 := by rcases hd.2 with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ <;> assumption
    simp [Qty.val, this]
  | shn x y =>
    simp only [Desc.good, Bool.and_eq_true, Bool.or_eq_true, beq_iff] at hd
    obtain ⟨h1, h2, h3, h4⟩ := hp.sh2 hd.1.1
    simp only [Desc.lits]
    rw [some_cons, some_cons, some_nil, T_q1, T_q1, sgn0, sgn1]
    have : G x y ≠ 0 := by rcases hd with ⟨⟨-, rfl | rfl⟩, rfl | rfl⟩ <;> assumption
    intro h1 h2
    exact this (by simp only [Qty.val] at h1 h2; linarith)
  | use0 i =>
    simp only [Desc.good, blt_iff] at hd
    simp only [Desc.lits]
    rw [some_cons, some_nil, T_s1, beq_ite]
    have := hp.use0 i (by revert hd; cases P.sh <;> simp <;> omega) (by intro h; rw [h] at hd; exact hd)
    by_cases h : i = 0
    · subst h; simpa using this
    · simpa [h] using this
  | use i j =>
    simp only [Desc.good, Bool.and_eq_true, blt_iff, bne_iff] at hd
    simp only [Desc.lits]
    rw [some_cons, T_s0, not_not]
    intro h
    exact some_before i j (hp.use i j (by have := hd.1.1; revert this; cases P.sh <;> simp <;> omega) hd.1.2 hd.2
      (by intro h; have := hd.1.1; rw [h] at this; exact this) h)
  | fact f =>
    simp only [Desc.good, List.any_eq_true] at hd
    obtain ⟨g, hg, h⟩ := hd
    have e : f = g := by
      obtain ⟨b, i, j, a⟩ := f
      obtain ⟨b', i', j', a'⟩ := g
      cases b' <;> cases b <;> simp_all [beq_iff]
    subst e
    simp only [Desc.lits]
    rw [some_cons, some_nil]
    exact fun h => h (hp.facts f hg)
  | load i a L =>
    simp only [Desc.good, Bool.and_eq_true, blt_iff, nodupB_iff, List.all_eq_true, bne_iff] at hd
    exact some_load i a (hp.load i a L hd.1.1.1 hd.1.1.2 hd.1.2 hd.2)
  | g0 j b d =>
    simp only [Desc.good, Bool.and_eq_true, blt_iff] at hd
    simp only [Desc.lits]
    rw [some_cons, some_cons, some_nil, T_q1, sgn0, one_mul]
    intro h1 h2
    rcases hp.gauge j b hd.1.1 hd.1.2 hd.2 with h | ⟨h, -⟩
    · exact h1 h
    · have hdj : P.dj 0 j = true := by
        rw [dj_iff, ← Bool.not_eq_true, sp_iff]; omega
      have := (hp.zero 0 j 0 b hdj (by norm_num) (by omega)).1 h
      cases d
      · simp only [Bool.cond_false, T_s1] at h2; exact h2 this.2
      · simp only [Bool.cond_true, T_s1] at h2; exact h2 this.1
  | g1 j b =>
    simp only [Desc.good, Bool.and_eq_true, blt_iff] at hd
    simp only [Desc.lits]
    rw [some_cons, some_cons, some_cons, some_nil, T_s0, T_s0, T_q1, sgn0, one_mul, not_not, not_not]
    intro h1 h2 h3
    have hdj : P.dj 0 j = true := by
      rw [dj_iff, ← Bool.not_eq_true, sp_iff]; omega
    have := (hp.zero 0 j 0 b hdj (by norm_num) (by omega)).2 ⟨h1, h2⟩
    rcases hp.gauge j b hd.1.1 hd.1.2 hd.2 with h | ⟨-, h⟩
    · rw [show (0 : ℕ) = ry 0 0 from rfl, this] at h; exact lt_irrefl _ h
    · exact h3 h
  | exc t =>
    simp only [Desc.good, memB_iff] at hd
    have := hp.exc t hd
    push Not at this
    obtain ⟨i, j, h1, h2⟩ := this
    have h3 := dj_iff.1 h1
    exact some_tabLits ⟨i, by have := h3.1; simp; omega, j, by have := h3.2.1; simp; omega, h1, h2⟩
  | log c =>
    simp only [Desc.good] at hd
    exact some_tabLits (hC P excs G sl hp c hd)

/-- The clause as a number holds. -/
theorem check_true (hC : CertSound) (hp : World P excs G sl) (d : Desc) (A : ℕ) (hd : d.check P excs A = true) :
    True' N (Hold G sl) A := by
  simp only [Desc.check, Bool.and_eq_true, beq_iff, List.all_eq_true] at hd
  obtain ⟨⟨h1, h2⟩, rfl⟩ := hd
  obtain ⟨l, hl, h⟩ := desc_true hC hp d h1
  exact ⟨l.code, testBit_mask.2 ⟨l, hl, rfl⟩, lit_of (h2 l hl) h⟩

end SevenFrames
