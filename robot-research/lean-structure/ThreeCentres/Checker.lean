import ThreeCentres.Statement

/-!
# The search checker

A set of labels `0, …, n-1` stands for rays `y 0, …, y (n-1)` with a list of bases (as bit masks) and marked labels.  Claim to be proved: some set of
labels without a right angle meets every base and contains, of the marks, exactly those of `tg`.  A certificate proposes such a set; if it fails, then two
of its members are at a right angle.  The checker goes through all these pairs (a pair can be ruled out: it would close a square of right angles, or
a new base, or it exceeds the allowed number of extra pairs), adds the pair and reads the next proposal.  Everything is a computation with natural
numbers; `visit_sound` is the proof that it is right.
-/

open scoped InnerProductSpace
open TriangleRules

namespace ThreeCentres.Check

/-! ### Tables of 16 × 16 bits -/

/-- Bit `i` of `m`, written with operations that the kernel does at once. -/
def tb (m i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1
/-- `m` and `m'` have a common bit. -/
def meet (m m' : ℕ) : Bool := !Nat.beq (Nat.land m m') 0
def adj (g i j : ℕ) : Bool := tb g (Nat.add (Nat.mul 16 i) j)
def row (g i : ℕ) : ℕ := Nat.land (Nat.shiftRight g (Nat.mul 16 i)) 65535
def put (g i j : ℕ) : ℕ := Nat.lor (Nat.lor g (Nat.pow 2 (Nat.add (Nat.mul 16 i) j))) (Nat.pow 2 (Nat.add (Nat.mul 16 j) i))
/-- `f m`, but the kernel computes `m` first. -/
def force {α : Type} (m : ℕ) (f : ℕ → α) : α := Nat.rec (motive := fun _ => α) (f 0) (fun k _ => f (Nat.succ k)) m

theorem force_eq {α : Type} (m : ℕ) (f : ℕ → α) : force m f = f m := by cases m <;> rfl

theorem tb_eq (m i : ℕ) : tb m i = m.testBit i := by
  have h : Nat.land (Nat.shiftRight m i) 1 = (m >>> i) % 2 := Nat.and_one_is_mod _
  rw [tb, h, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]

theorem meet_ne {m m' : ℕ} (h : meet m m' = true) : m &&& m' ≠ 0 := by
  intro e
  have e' : Nat.land m m' = 0 := e
  rw [meet, e'] at h; cases h

theorem adj_eq (g i j : ℕ) : adj g i j = g.testBit (16 * i + j) := tb_eq _ _
theorem row_eq (g i : ℕ) : row g i = (g >>> (16 * i)) &&& 65535 := rfl
theorem put_eq (g i j : ℕ) : put g i j = (g ||| 2 ^ (16 * i + j)) ||| 2 ^ (16 * j + i) := rfl

theorem adj_put {g i j a b : ℕ} (hi : i < 16) (hj : j < 16) (_ : a < 16) (hb : b < 16) :
    adj (put g i j) a b = true ↔ adj g a b = true ∨ a = i ∧ b = j ∨ a = j ∧ b = i := by
  simp only [adj_eq, put_eq, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr rfl

theorem exists_bit {m : ℕ} (h : m ≠ 0) : ∃ a, m.testBit a = true := by
  by_contra n
  push Not at n
  exact h (Nat.eq_of_testBit_eq fun i => by simp [n i])

theorem row_bit {g i a : ℕ} : (row g i).testBit a = true ↔ a < 16 ∧ adj g i a = true := by
  have e : (65535 : ℕ) = 2 ^ 16 - 1 := by norm_num
  rw [row_eq, Nat.testBit_and, Nat.testBit_shiftRight, e, Nat.testBit_two_pow_sub_one, adj_eq, Bool.and_eq_true, decide_eq_true_eq, and_comm]

/-- Bits 0, 16, 32, …, 240. -/
def col : ℕ := 0x1000100010001000100010001000100010001000100010001000100010001

theorem col_bit {t : ℕ} (h : col.testBit t = true) : t < 256 ∧ t % 16 = 0 := by
  have h1 : t < 256 := by
    by_contra n
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : col < 2 ^ 256) (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
    cases h
  have key : ∀ t < 256, col.testBit t = true → t % 16 = 0 := by decide +kernel
  exact ⟨h1, key t h1 h⟩

def up (k m : ℕ) : ℕ := Nat.lor m (Nat.shiftLeft m k)
def down (k m : ℕ) : ℕ := Nat.lor m (Nat.shiftRight m k)

theorem up_bit {k m t : ℕ} (h : (up k m).testBit t = true) : m.testBit t = true ∨ k ≤ t ∧ m.testBit (t - k) = true := by
  have e : up k m = m ||| m <<< k := rfl
  rw [e, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem down_bit {k m t : ℕ} (h : (down k m).testBit t = true) : m.testBit t = true ∨ m.testBit (k + t) = true := by
  have e : down k m = m ||| m >>> k := rfl
  rwa [e, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true] at h

/-- The labels at two steps from `i`: the rows of all neighbours of `i` together (`g` is symmetric), without a loop. -/
def nb (g i : ℕ) : ℕ :=
  force (Nat.land (Nat.shiftRight g i) col) fun m => force (up 1 m) fun m => force (up 2 m) fun m => force (up 4 m) fun m => force (Nat.land g (up 8 m)) fun m =>
    force (down 128 m) fun m => force (down 64 m) fun m => force (down 32 m) fun m => Nat.land (down 16 m) 65535

theorem nb_bit {g i b : ℕ} (h : (nb g i).testBit b = true) : b < 16 ∧ ∃ a < 16, adj g a i = true ∧ adj g a b = true := by
  simp only [nb, force_eq] at h
  set m0 := Nat.land (Nat.shiftRight g i) col with e0
  set m1 := up 8 (up 4 (up 2 (up 1 m0))) with e1
  set m2 := Nat.land g m1 with e2
  have e : (65535 : ℕ) = 2 ^ 16 - 1 := by norm_num
  have h1 : ((down 16 (down 32 (down 64 (down 128 m2)))) &&& 65535).testBit b = true := h
  rw [Nat.testBit_and, e, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨h1, hb⟩ := h1
  refine ⟨hb, ?_⟩
  have k1 : ∃ a < 16, m2.testBit (16 * a + b) = true := by
    have D : ∀ (k n : ℕ) (m : ℕ), (∃ a < n, (down (16 * k) m).testBit (16 * a + b) = true) → ∃ a < n + k, m.testBit (16 * a + b) = true := by
      rintro k n m ⟨a, ha, h⟩
      rcases down_bit h with h | h
      · exact ⟨a, by omega, h⟩
      · exact ⟨a + k, by omega, by rw [show 16 * (a + k) + b = 16 * k + (16 * a + b) by ring]; exact h⟩
    exact D 8 8 _ (D 4 4 _ (D 2 2 _ (D 1 1 _ ⟨0, by omega, by simpa using h1⟩)))
  obtain ⟨a, ha, h2⟩ := k1
  have h2' : (g &&& m1).testBit (16 * a + b) = true := h2
  rw [Nat.testBit_and, Bool.and_eq_true] at h2'
  obtain ⟨h3, h4⟩ := h2'
  refine ⟨a, ha, ?_, by rw [adj_eq]; exact h3⟩
  have k2 : ∃ s < 16, s ≤ 16 * a + b ∧ m0.testBit (16 * a + b - s) = true := by
    have U : ∀ (k n t : ℕ) (m : ℕ), (∃ s < n, s ≤ t ∧ (up k m).testBit (t - s) = true) → ∃ s < n + k, s ≤ t ∧ m.testBit (t - s) = true := by
      rintro k n t m ⟨s, hs, hst, h⟩
      rcases up_bit h with h | ⟨h', h⟩
      · exact ⟨s, by omega, hst, h⟩
      · exact ⟨s + k, by omega, by omega, by rw [show t - (s + k) = t - s - k by omega]; exact h⟩
    exact U 1 15 _ _ (U 2 13 _ _ (U 4 9 _ _ (U 8 1 _ _ ⟨0, by omega, by omega, h4⟩)))
  obtain ⟨s, hs, hst, h5⟩ := k2
  have h5' : ((g >>> i) &&& col).testBit (16 * a + b - s) = true := h5
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at h5'
  have := col_bit h5'.2
  have es : 16 * a + b - s = 16 * a := by omega
  rw [adj_eq, add_comm, ← es]; exact h5'.1

/-- The number with the bits of a list. -/
def maskOf (l : List ℕ) : ℕ := l.foldr (fun i m => Nat.lor m (Nat.pow 2 i)) 0

theorem maskOf_bit {i : ℕ} : ∀ {l : List ℕ}, (maskOf l).testBit i = true ↔ i ∈ l
  | [] => by simp [maskOf]
  | a :: r => by
    rw [show maskOf (a :: r) = maskOf r ||| 2 ^ a from rfl, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, maskOf_bit, List.mem_cons,
      decide_eq_true_eq]
    constructor
    · rintro (h | rfl); exacts [Or.inr h, Or.inl rfl]
    · rintro (rfl | h); exacts [Or.inr rfl, Or.inl h]

/-- All pairs of members of a list, in order. -/
def pairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | i :: r => r.map (fun j => (i, j)) ++ pairs r

theorem of_mem_pairs {p : ℕ × ℕ} : ∀ {l : List ℕ}, p ∈ pairs l → p.1 ∈ l ∧ p.2 ∈ l
  | [], h => by simp [pairs] at h
  | i :: r, h => by
    rw [pairs, List.mem_append, List.mem_map] at h
    rcases h with ⟨j, hj, rfl⟩ | h
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hj⟩
    · exact ⟨List.mem_cons_of_mem _ (of_mem_pairs h).1, List.mem_cons_of_mem _ (of_mem_pairs h).2⟩

theorem mem_pairs {i j : ℕ} : ∀ {l : List ℕ}, i ∈ l → j ∈ l → i ≠ j → (i, j) ∈ pairs l ∨ (j, i) ∈ pairs l
  | [], h, _, _ => by simp at h
  | a :: r, hi, hj, n => by
    rw [pairs, List.mem_append, List.mem_append, List.mem_map, List.mem_map]
    rcases List.mem_cons.1 hi with rfl | hi'
    · rcases List.mem_cons.1 hj with rfl | hj'
      · exact absurd rfl n
      · exact Or.inl (Or.inl ⟨j, hj', rfl⟩)
    · rcases List.mem_cons.1 hj with rfl | hj'
      · exact Or.inr (Or.inl ⟨i, hi', rfl⟩)
      · exact (mem_pairs hi' hj' n).imp Or.inr Or.inr

theorem pairs_range {i j n : ℕ} (h : i < j) (hj : j < n) : (i, j) ∈ pairs (List.range n) := by
  have key : ∀ (l : List ℕ), l.Pairwise (· < ·) → ∀ p ∈ pairs l, p.1 < p.2 := by
    intro l
    induction l with
    | nil => intro _ p hp; simp [pairs] at hp
    | cons a r ih =>
      intro hl p hp
      rw [List.pairwise_cons] at hl
      rw [pairs, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨b, hb, rfl⟩ | hp
      · exact hl.1 b hb
      · exact ih hl.2 p hp
  rcases mem_pairs (l := List.range n) (List.mem_range.2 (h.trans hj)) (List.mem_range.2 hj) h.ne with k | k
  · exact k
  · exact absurd (key _ List.pairwise_lt_range _ k) (by simp; omega)

/-- The table of a list of pairs. -/
def table (l : List (ℕ × ℕ)) : ℕ := l.foldr (fun p g => put g p.1 p.2) 0

theorem table_bit {a b : ℕ} (ha : a < 16) (hb : b < 16) : ∀ {l : List (ℕ × ℕ)}, (∀ p ∈ l, p.1 < 16 ∧ p.2 < 16) →
    (adj (table l) a b = true ↔ (a, b) ∈ l ∨ (b, a) ∈ l)
  | [], _ => by simp [table, adj_eq]
  | p :: r, h => by
    have h1 := h p List.mem_cons_self
    have ih := table_bit ha hb (l := r) fun q hq => h q (List.mem_cons_of_mem _ hq)
    rw [show table (p :: r) = put (table r) p.1 p.2 from rfl, adj_put h1.1 h1.2 ha hb, ih, List.mem_cons, List.mem_cons]
    obtain ⟨u, v⟩ := p
    simp only [Prod.mk.injEq]
    tauto

/-! ### The task and its meaning -/

/-- A task: `n` labels, bases `B` (bit masks), marks `ms`, and those of them that must be 1, `tg`; `geo`: every base among the labels is in the list;
`flag`, `bud`: at most `bud` extra pairs with a mark (`flag = true`) or without a mark (`flag = false`). -/
structure Job where
  n : ℕ
  B : List ℕ
  ms : List ℕ
  tg : List ℕ
  geo : Bool
  flag : Bool
  bud : ℕ

def isIn (i : ℕ) : List ℕ → Bool
  | [] => false
  | a :: r => Nat.beq i a || isIn i r

theorem isIn_iff {i : ℕ} : ∀ {l : List ℕ}, isIn i l = true ↔ i ∈ l
  | [] => by simp [isIn]
  | a :: r => by rw [isIn, Bool.or_eq_true, isIn_iff, List.mem_cons, Nat.beq_eq]

/-- Does the pair `i, j` count? -/
def counts (J : Job) (i j : ℕ) : Bool := bif isIn i J.ms || isIn j J.ms then J.flag else !J.flag

/-- `i, j` are together in a base of the list. -/
def InBase (J : Job) (i j : ℕ) : Prop := ∃ b ∈ J.B, b.testBit i = true ∧ b.testBit j = true

/-- An extra pair that counts. -/
def Extra (J : Job) (y : ℕ → E) (p : ℕ × ℕ) : Prop :=
  p.1 < p.2 ∧ p.2 < J.n ∧ ⟪y p.1, y p.2⟫_ℝ = 0 ∧ ¬InBase J p.1 p.2 ∧ counts J p.1 p.2 = true

/-- The rays `y` fit the task. -/
structure Fits (J : Job) (y : ℕ → E) : Prop where
  small : J.n ≤ 16
  ne_zero : ∀ i < J.n, y i ≠ 0
  ne : ∀ i < J.n, ∀ j < J.n, i ≠ j → ∀ r : ℝ, y j ≠ r • y i
  orth : ∀ i < J.n, ∀ j < J.n, i ≠ j → InBase J i j → ⟪y i, y j⟫_ℝ = 0
  marks : ∀ i ∈ J.ms, ∀ j ∈ J.ms, i ≠ j → ⟪y i, y j⟫_ℝ ≠ 0
  all : J.geo = true → ∀ i < J.n, ∀ j < J.n, ∀ k < J.n, i ≠ j → i ≠ k → j ≠ k → ⟪y i, y j⟫_ℝ = 0 → ⟪y i, y k⟫_ℝ = 0 → ⟪y j, y k⟫_ℝ = 0 → InBase J i j
  few : ∀ F : Finset (ℕ × ℕ), (∀ p ∈ F, Extra J y p) → F.card ≤ J.bud

/-- **The claim**: a set of labels without a right angle that meets every base and contains exactly the marks of `tg`. -/
def Sol (J : Job) (y : ℕ → E) : Prop :=
  ∃ s : List ℕ, (∀ i ∈ s, i < J.n ∧ (i ∈ J.ms → i ∈ J.tg)) ∧ (∀ i ∈ J.tg, i ∈ s) ∧ (∀ b ∈ J.B, ∃ i ∈ s, b.testBit i = true) ∧
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪y i, y j⟫_ℝ ≠ 0

/-- A pattern: `k` labels and right angles between them. -/
structure Pat where
  k : ℕ
  E : List (ℕ × ℕ)

/-- No `k` different rays have the right angles of the pattern. -/
def Pat.Bad (p : Pat) : Prop :=
  ∀ z : ℕ → TriangleRules.E, (∀ i < p.k, z i ≠ 0) → (∀ i < p.k, ∀ j < p.k, i ≠ j → ∀ r : ℝ, z j ≠ r • z i) → ¬∀ q ∈ p.E, ⟪z q.1, z q.2⟫_ℝ = 0

/-! ### The checker -/

/-- The pair cannot be at a right angle. -/
def dead (J : Job) (g e c i j : ℕ) : Bool :=
  tb (bif J.geo then Nat.lor (row e i) (nb g i) else row e i) j || meet (nb g i) (row g j) || (Nat.ble J.bud c && counts J i j)

/-- The pairs `i, j` with `j` in the list that are not dead, then the pairs `t`. -/
def liveRow (J : Job) (g c i u q : ℕ) (t : List (ℕ × ℕ)) : List ℕ → List (ℕ × ℕ)
  | [] => t
  | j :: r => bif tb u j || meet q (row g j) || (Nat.ble J.bud c && counts J i j) then liveRow J g c i u q t r else (i, j) :: liveRow J g c i u q t r

/-- The pairs of the list that are not dead (`live_eq`). -/
def live (J : Job) (g e c : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | i :: r => force (nb g i) fun q => force (bif J.geo then Nat.lor (row e i) q else row e i) fun u => liveRow J g c i u q (live J g e c r) r

theorem liveRow_eq {J : Job} {g e c i : ℕ} {t : List (ℕ × ℕ)} : ∀ {r : List ℕ},
    liveRow J g c i (bif J.geo then Nat.lor (row e i) (nb g i) else row e i) (nb g i) t r =
      ((r.map fun j => (i, j)).filter fun p => !dead J g e c p.1 p.2) ++ t
  | [] => rfl
  | j :: r => by
    rw [liveRow, liveRow_eq, List.map_cons, List.filter_cons]
    change (bif dead J g e c i j then _ else _) = _
    cases dead J g e c i j <;> rfl

theorem live_eq {J : Job} {g e c : ℕ} : ∀ {s : List ℕ}, live J g e c s = (pairs s).filter fun p => !dead J g e c p.1 p.2
  | [] => rfl
  | i :: r => by rw [live, force_eq, force_eq, liveRow_eq, live_eq, pairs, List.filter_append]

/-- Reads `k` digits (base 16) of the certificate; `f` gets their list (the last one first) and the rest. -/
def read {α : Type} (f : List ℕ → ℕ → α) : ℕ → ℕ → List ℕ → α
  | 0, st, l => f l st
  | k + 1, st, l => force (Nat.land st 15) fun d => force (Nat.shiftRight st 4) fun st' => read f k st' (d :: l)

theorem read_eq {α : Type} (f : List ℕ → ℕ → α) : ∀ (k st : ℕ) (l : List ℕ), ∃ l' st', read f k st l = f l' st'
  | 0, st, l => ⟨l, st, rfl⟩
  | k + 1, st, l => by rw [read, force_eq, force_eq]; exact read_eq f k _ _

/-- Ascending from `a` on. -/
def ascFrom (a : ℕ) : List ℕ → Bool
  | [] => true
  | b :: r => Nat.blt a b && ascFrom b r

def asc : List ℕ → Bool
  | [] => true
  | a :: r => ascFrom a r

theorem ascFrom_pairs : ∀ {l : List ℕ} {a : ℕ}, ascFrom a l = true → (∀ b ∈ l, a < b) ∧ ∀ p ∈ pairs l, p.1 < p.2
  | [], _, _ => by simp [pairs]
  | b :: r, a, h => by
    rw [ascFrom, Bool.and_eq_true] at h
    have h1 : a < b := Nat.le_of_ble_eq_true h.1
    obtain ⟨h2, h3⟩ := ascFrom_pairs h.2
    refine ⟨fun c hc => ?_, fun p hp => ?_⟩
    · rcases List.mem_cons.1 hc with rfl | hc
      exacts [h1, h1.trans (h2 c hc)]
    · rw [pairs, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨c, hc, rfl⟩ | hp
      exacts [h2 c hc, h3 p hp]

theorem asc_pairs {l : List ℕ} (h : asc l = true) : ∀ p ∈ pairs l, p.1 < p.2 := by
  cases l with
  | nil => simp [pairs]
  | cons a r =>
    intro p hp
    obtain ⟨h2, h3⟩ := ascFrom_pairs h
    rw [pairs, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨c, hc, rfl⟩ | hp
    exacts [h2 c hc, h3 p hp]

/-- The proposal meets the bases and has the right marks. -/
def okSel (J : Job) (g : ℕ) (s : List ℕ) : Bool :=
  force (maskOf s) fun m => Nat.blt m (Nat.pow 2 J.n) && asc s && s.all (fun i => Nat.beq (Nat.land (row g i) m) 0) && J.B.all (fun b => meet b m) &&
    Nat.beq (Nat.land m (maskOf J.ms)) (maskOf J.tg)

def okPat (J : Job) (g : ℕ) (p : Pat) (d : List ℕ) : Bool :=
  Nat.beq d.length p.k && d.all (fun i => Nat.blt i J.n) && (pairs d).all (fun q => !Nat.beq q.1 q.2) &&
    p.E.all fun q => adj g (d.getD q.1 0) (d.getD q.2 0)

def sibs (J : Job) (v : ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)) (g c : ℕ) : List (ℕ × ℕ) → ℕ → List ℕ → Option (List ℕ)
  | [], _, st => some st
  | p :: r, e, st => match force (put g p.1 p.2) fun g' => force (bif counts J p.1 p.2 then c + 1 else c) fun c' => v g' e c' st with
    | none => none
    | some st' => force (put e p.1 p.2) fun e' => sibs J v g c r e' st'

/-- `visit`: the table `g` of known right angles, the table `e` of pairs known not to be at a right angle, the number `c` of extra pairs so far that
count, the certificate `st`; `Q`: positions `(g, e, c)` that have been settled elsewhere. -/
def visit (P : List Pat) (J : Job) (Q : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _, _ => none
  | _ + 1, _, _, _, [] => none
  | f + 1, g, e, c, t :: st =>
    bif Nat.beq (Nat.land t 255) 240 then
      match Q[Nat.shiftRight t 8]? with
      | none => none
      | some q => bif Nat.beq q.1 g && Nat.beq q.2.1 e && Nat.beq q.2.2 c then some st else none
    else bif Nat.beq (Nat.land t 15) 0 then
      match P[Nat.land (Nat.shiftRight t 4) 15]? with
      | none => none
      | some p => read (fun d _ => bif okPat J g p d then some st else none) p.k (Nat.shiftRight t 8) []
    else read (fun s _ => bif okSel J g s then sibs J (visit P J Q f) g c (live J g e c s) e st else none) (Nat.land t 15) (Nat.shiftRight t 4) []

/-- The table of the bases. -/
def start (J : Job) : ℕ := table ((pairs (List.range J.n)).filter fun p => J.B.any fun b => tb b p.1 && tb b p.2)

def run (P : List Pat) (J : Job) (Q : List (ℕ × ℕ × ℕ)) (st : List ℕ) : Bool := Nat.ble J.n 16 && J.ms.all (fun i => Nat.blt i J.n) && (visit P J Q 40 (start J) (table (pairs J.ms)) 0 st).isSome

/-! ### It is right -/

structure Inv (J : Job) (y : ℕ → E) (g e c : ℕ) : Prop where
  base : ∀ i < J.n, ∀ j < J.n, i ≠ j → InBase J i j → adj g i j = true
  orth : ∀ i < 16, ∀ j < 16, adj g i j = true → i < J.n ∧ j < J.n ∧ i ≠ j ∧ ⟪y i, y j⟫_ℝ = 0
  symm : ∀ i < 16, ∀ j < 16, adj g i j = true → adj g j i = true
  exc : ∀ i < 16, ∀ j < 16, adj e i j = true → ⟪y i, y j⟫_ℝ ≠ 0
  num : ∃ F : Finset (ℕ × ℕ), F.card = c ∧ ∀ p ∈ F, Extra J y p ∧ adj g p.1 p.2 = true

variable {J : Job} {y : ℕ → E} {g e c : ℕ}

theorem sy {a b : E} (h : ⟪a, b⟫_ℝ = 0) : ⟪b, a⟫_ℝ = 0 := by rwa [real_inner_comm]

/-- No square of right angles. -/
theorem Fits.no_square (hy : Fits J y) {i j a b : ℕ} (hi : i < J.n) (hj : j < J.n) (ha : a < J.n) (hb : b < J.n) (ij : ⟪y i, y j⟫_ℝ = 0)
    (ia : ⟪y i, y a⟫_ℝ = 0) (ab : ⟪y a, y b⟫_ℝ = 0) (jb : ⟪y j, y b⟫_ℝ = 0) (n1 : i ≠ b) (n2 : a ≠ j) : False := by
  obtain ⟨r, hr⟩ := BowTies.perp_unique (hy.ne_zero a ha) (hy.ne_zero i hi) (hy.ne a ha j hj n2) ia ij (sy ab) (sy jb)
  exact hy.ne i hi b hb n1 r hr

theorem dead_sound (hy : Fits J y) (I : Inv J y g e c) {i j : ℕ} (hij : i < j) (hj : j < J.n) (h0 : adj g i j = false) (h : dead J g e c i j = true) :
    ⟪y i, y j⟫_ℝ ≠ 0 := by
  have h16 := hy.small
  have i16 : i < 16 := by omega
  have j16 : j < 16 := by omega
  intro o
  have nin : ¬InBase J i j := fun b => by rw [I.base i (by omega) j hj hij.ne b] at h0; cases h0
  have two : ∀ {b}, b < 16 → (nb g i).testBit b = true → ∃ a < J.n, i ≠ a ∧ ⟪y i, y a⟫_ℝ = 0 ∧ adj g i a = true ∧ adj g a b = true := fun _ h => by
    obtain ⟨-, a, a16, h1, h2⟩ := nb_bit h
    have h1' := I.symm _ a16 _ i16 h1
    obtain ⟨-, an, ia, oa⟩ := I.orth _ i16 _ a16 h1'
    exact ⟨a, an, ia, oa, h1', h2⟩
  have exc : (row e i).testBit j = true → False := fun h => I.exc i i16 j j16 (row_bit.1 h).2 o
  simp only [dead, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (h | h) | ⟨h2, h1⟩
  · rw [tb_eq] at h
    cases hg : J.geo
    · rw [hg] at h; exact exc h
    · rw [hg, Bool.cond_true, show Nat.lor (row e i) (nb g i) = row e i ||| nb g i from rfl, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact exc h
      obtain ⟨a, an, ia, oa, -, h2⟩ := two j16 h
      obtain ⟨-, -, ja, ob⟩ := I.orth _ (by omega) _ j16 h2
      exact nin (hy.all hg i (by omega) j hj a an hij.ne ia ja.symm o oa (sy ob))
  · obtain ⟨b, hb⟩ := exists_bit (meet_ne h)
    rw [Nat.testBit_and, Bool.and_eq_true, row_bit] at hb
    obtain ⟨hb, b16, h3⟩ := hb
    obtain ⟨a, an, ia, oa, h1, h2⟩ := two b16 hb
    obtain ⟨-, bn, nab, oab⟩ := I.orth _ (by omega) _ b16 h2
    obtain ⟨-, -, jb, ob⟩ := I.orth _ j16 _ b16 h3
    refine hy.no_square (by omega) hj an bn o oa oab ob ?_ ?_
    · rintro rfl
      rw [I.symm _ j16 _ i16 h3] at h0; cases h0
    · rintro rfl; rw [h1] at h0; cases h0
  · obtain ⟨F, hF, h3⟩ := I.num
    have hn : (i, j) ∉ F := fun m => by have := (h3 _ m).2; simp only at this; rw [h0] at this; cases this
    have := hy.few (insert (i, j) F) fun p hp => by
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact ⟨hij, hj, o, nin, h1⟩
      · exact (h3 p hp).1
    rw [Finset.card_insert_of_notMem hn, hF] at this
    have := Nat.le_of_ble_eq_true h2
    omega


/-- One more right angle. -/
theorem Inv.add (I : Inv J y g e c) (hy : Fits J y) {i j : ℕ} (hij : i < j) (hj : j < J.n) (h0 : adj g i j = false) (o : ⟪y i, y j⟫_ℝ = 0) :
    Inv J y (put g i j) e (bif counts J i j then c + 1 else c) := by
  have h16 := hy.small
  have i16 : i < 16 := by omega
  have j16 : j < 16 := by omega
  have nin : ¬InBase J i j := fun b => by rw [I.base i (by omega) j hj hij.ne b] at h0; cases h0
  have mono : ∀ {a b}, a < 16 → b < 16 → adj g a b = true → adj (put g i j) a b = true := fun ha hb h => (adj_put i16 j16 ha hb).2 (Or.inl h)
  refine ⟨fun a ha b hb n h => mono (by omega) (by omega) (I.base a ha b hb n h), fun a ha b hb h => ?_, fun a ha b hb h => ?_, I.exc, ?_⟩
  · rcases (adj_put i16 j16 ha hb).1 h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact I.orth a ha b hb h
    · exact ⟨by omega, hj, hij.ne, o⟩
    · exact ⟨hj, by omega, hij.ne', sy o⟩
  · rcases (adj_put i16 j16 ha hb).1 h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact mono hb ha (I.symm a ha b hb h)
    · exact (adj_put i16 j16 hb ha).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact (adj_put i16 j16 hb ha).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · obtain ⟨F, hF, h3⟩ := I.num
    have old : ∀ p ∈ F, Extra J y p ∧ adj (put g i j) p.1 p.2 = true := fun p hp =>
      ⟨(h3 p hp).1, mono (by have := (h3 p hp).1.1; have := (h3 p hp).1.2.1; omega) (by have := (h3 p hp).1.2.1; omega) (h3 p hp).2⟩
    cases hc : counts J i j
    · exact ⟨F, hF, old⟩
    · have hn : (i, j) ∉ F := fun m => by have := (h3 _ m).2; simp only at this; rw [h0] at this; cases this
      refine ⟨insert (i, j) F, by rw [Finset.card_insert_of_notMem hn, hF]; rfl, fun p hp => ?_⟩
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact ⟨⟨hij, hj, o, nin, hc⟩, (adj_put i16 j16 i16 j16).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · exact old p hp

/-- One more pair that is not at a right angle. -/
theorem Inv.exclude (I : Inv J y g e c) {i j : ℕ} (i16 : i < 16) (j16 : j < 16) (o : ⟪y i, y j⟫_ℝ ≠ 0) : Inv J y g (put e i j) c := by
  refine ⟨I.base, I.orth, I.symm, fun a ha b hb h => ?_, I.num⟩
  rcases (adj_put i16 j16 ha hb).1 h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact I.exc a ha b hb h
  · exact o
  · exact fun h => o (sy h)

theorem sibs_sound (hy : Fits J y) {v : ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)}
    (hv : ∀ g e c st st', Inv J y g e c → v g e c st = some st' → Sol J y) : ∀ (l : List (ℕ × ℕ)) (e : ℕ) (st st' : List ℕ), Inv J y g e c →
      (∀ p ∈ l, p.1 < p.2 ∧ p.2 < J.n ∧ adj g p.1 p.2 = false) → sibs J v g c l e st = some st' → Sol J y ∨ ∀ p ∈ l, ⟪y p.1, y p.2⟫_ℝ ≠ 0
  | [], _, _, _, _, _, _ => Or.inr (by simp)
  | p :: r, e, st, st', I, hl, h => by
    obtain ⟨h1, h2, h3⟩ := hl p List.mem_cons_self
    have h16 := hy.small
    rw [sibs, force_eq, force_eq] at h
    cases hk : v (put g p.1 p.2) e (bif counts J p.1 p.2 then c + 1 else c) st with
    | none => rw [hk] at h; cases h
    | some st1 =>
      rw [hk] at h
      simp only [force_eq] at h
      by_cases o : ⟪y p.1, y p.2⟫_ℝ = 0
      · exact Or.inl (hv _ _ _ _ _ (I.add hy h1 h2 h3 o) hk)
      · refine (sibs_sound hy hv r _ _ _ (I.exclude (by omega) (by omega) o) (fun q hq => hl q (List.mem_cons_of_mem _ hq)) h).imp_right fun k q hq => ?_
        rcases List.mem_cons.1 hq with rfl | hq
        exacts [o, k q hq]

/-- The position `q = (g, e, c)` is settled. -/
def Done (J : Job) (q : ℕ × ℕ × ℕ) : Prop := ∀ y, Fits J y → Inv J y q.1 q.2.1 q.2.2 → Sol J y

theorem visit_sound {P : List Pat} (hP : ∀ p ∈ P, p.Bad) {Q : List (ℕ × ℕ × ℕ)} (hQ : ∀ q ∈ Q, Done J q) (hy : Fits J y) : ∀ f g e c st st', Inv J y g e c → visit P J Q f g e c st = some st' → Sol J y
  | 0, _, _, _, _, _, _, h => by simp [visit] at h
  | _ + 1, _, _, _, [], _, _, h => by simp [visit] at h
  | f + 1, g, e, c, t :: st, st', I, h => by
    have h16 := hy.small
    rw [visit] at h
    cases hr : Nat.beq (Nat.land t 255) 240
    swap
    · rw [hr, Bool.cond_true] at h
      cases h1 : Q[Nat.shiftRight t 8]? with
      | none => rw [h1] at h; cases h
      | some q =>
        rw [h1] at h
        simp only at h
        cases h2 : (Nat.beq q.1 g && Nat.beq q.2.1 e && Nat.beq q.2.2 c)
        · rw [h2] at h; cases h
        simp only [Bool.and_eq_true, Nat.beq_eq] at h2
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
        exact hQ q (List.mem_of_getElem? h1) y hy I
    rw [hr, Bool.cond_false] at h
    cases h0 : Nat.beq (Nat.land t 15) 0
    · rw [h0, Bool.cond_false] at h
      obtain ⟨s, st2, e2⟩ := read_eq (fun s _ => bif okSel J g s then sibs J (visit P J Q f) g c (live J g e c s) e st else none) (Nat.land t 15)
        (Nat.shiftRight t 4) []
      rw [e2] at h
      cases h1 : okSel J g s
      · rw [h1] at h; cases h
      rw [h1, Bool.cond_true, live_eq] at h
      simp only [okSel, force_eq, Bool.and_eq_true, List.all_eq_true] at h1
      obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := h1
      have lt : ∀ i ∈ s, i < J.n := fun i hi => by
        by_contra n
        have h1 : maskOf s < 2 ^ J.n := Nat.le_of_ble_eq_true a1
        have h2 := maskOf_bit.2 hi
        rw [Nat.testBit_lt_two_pow (h1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h2
        cases h2
      have a5' : maskOf s &&& maskOf J.ms = maskOf J.tg := Nat.eq_of_beq_eq_true a5
      have tg : ∀ i, i ∈ J.tg ↔ i ∈ s ∧ i ∈ J.ms := fun i => by
        rw [← maskOf_bit, ← a5', Nat.testBit_and, Bool.and_eq_true, maskOf_bit, maskOf_bit]
      have p1 := asc_pairs a2
      have p2 : ∀ p ∈ pairs s, adj g p.1 p.2 = false := fun p hp => by
        have h1 : row g p.1 &&& maskOf s = 0 := Nat.eq_of_beq_eq_true (a3 _ (of_mem_pairs hp).1)
        rw [Bool.eq_false_iff]
        intro h2
        have : (row g p.1 &&& maskOf s).testBit p.2 = true := by
          rw [Nat.testBit_and, Bool.and_eq_true, row_bit, maskOf_bit]
          exact ⟨⟨by have := lt _ (of_mem_pairs hp).2; omega, h2⟩, (of_mem_pairs hp).2⟩
        rw [h1, Nat.zero_testBit] at this; cases this
      have hl : ∀ p ∈ (pairs s).filter fun p => !dead J g e c p.1 p.2, p.1 < p.2 ∧ p.2 < J.n ∧ adj g p.1 p.2 = false := fun p hp => by
        have hp' := (List.mem_filter.1 hp).1
        exact ⟨p1 p hp', lt _ (of_mem_pairs hp').2, p2 p hp'⟩
      rcases sibs_sound hy (visit_sound hP hQ hy f) _ _ _ _ I hl h with k | k
      · exact k
      · have key : ∀ p ∈ pairs s, ⟪y p.1, y p.2⟫_ℝ ≠ 0 := fun p hp => by
          cases hd : dead J g e c p.1 p.2
          · exact k p (List.mem_filter.2 ⟨hp, by simp [hd]⟩)
          · exact dead_sound hy I (p1 p hp) (lt _ (of_mem_pairs hp).2) (p2 p hp) hd
        refine ⟨s, fun i hi => ⟨lt i hi, fun hm => (tg i).2 ⟨hi, hm⟩⟩, fun i hi => ((tg i).1 hi).1, fun b hb => ?_, fun i hi j hj n => ?_⟩
        · obtain ⟨i, hi⟩ := exists_bit (meet_ne (a4 b hb))
          rw [Nat.testBit_and, Bool.and_eq_true, maskOf_bit] at hi
          exact ⟨i, hi.2, hi.1⟩
        rcases mem_pairs hi hj n with m | m
        · exact key _ m
        · exact fun o => key _ m (sy o)
    · rw [h0, Bool.cond_true] at h
      cases h1 : P[Nat.land (Nat.shiftRight t 4) 15]? with
      | none => rw [h1] at h; cases h
      | some p =>
        rw [h1] at h
        simp only at h
        obtain ⟨d, st2, e2⟩ := read_eq (fun d _ => bif okPat J g p d then some st else none) p.k (Nat.shiftRight t 8) []
        rw [e2] at h
        cases h2 : okPat J g p d
        · rw [h2] at h; cases h
        exfalso
        simp only [okPat, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h2
        obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := h2
        have len : d.length = p.k := Nat.eq_of_beq_eq_true b1
        have get : ∀ i < p.k, d.getD i 0 ∈ d := fun i hi => by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        have lt : ∀ i < p.k, d.getD i 0 < J.n := fun i hi => Nat.le_of_ble_eq_true (b2 _ (get i hi))
        have nd : d.Nodup := by
          have key : ∀ l : List ℕ, (∀ q ∈ pairs l, Nat.beq q.1 q.2 = false) → l.Nodup := by
            intro l
            induction l with
            | nil => intro _; exact List.nodup_nil
            | cons a r ih =>
              intro hl
              refine List.nodup_cons.2 ⟨fun m => ?_, ih fun q hq => hl q (by rw [pairs, List.mem_append]; exact Or.inr hq)⟩
              have := hl (a, a) (by rw [pairs, List.mem_append]; exact Or.inl (List.mem_map.2 ⟨a, m, rfl⟩))
              simp at this
          exact key d b3
        have inj : ∀ i < p.k, ∀ j < p.k, i ≠ j → d.getD i 0 ≠ d.getD j 0 := fun i hi j hj n e => by
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at e
          exact n (nd.getElem_inj_iff.1 e)
        have dl : ∀ i, d.getD i 0 < 16 := fun i => by
          by_cases hi : i < p.k
          · have := lt i hi; omega
          · rw [List.getD_eq_default _ _ (by omega)]; omega
        exact hP p (List.mem_of_getElem? h1) (fun i => y (d.getD i 0)) (fun i hi => hy.ne_zero _ (lt i hi))
          (fun i hi j hj n => hy.ne _ (lt i hi) _ (lt j hj) (inj i hi j hj n)) fun q hq => (I.orth _ (dl _) _ (dl _) (b4 q hq)).2.2.2

theorem start_bit {J : Job} (h16 : J.n ≤ 16) {i : ℕ} (hi : i < 16) {j : ℕ} (hj : j < 16) :
    adj (start J) i j = true ↔ i < J.n ∧ j < J.n ∧ i ≠ j ∧ InBase J i j := by
  have bs : ∀ p ∈ (pairs (List.range J.n)).filter fun p => J.B.any fun b => tb b p.1 && tb b p.2, p.1 < 16 ∧ p.2 < 16 := fun p hp =>
    by
    have := of_mem_pairs (List.mem_filter.1 hp).1
    rw [List.mem_range, List.mem_range] at this; omega
  have mem : ∀ {i j}, (i, j) ∈ (pairs (List.range J.n)).filter (fun p => J.B.any fun b => tb b p.1 && tb b p.2) → i < J.n ∧ j < J.n ∧ i ≠ j ∧ InBase J i j := by
    intro i j h
    rw [List.mem_filter] at h
    have h1 := of_mem_pairs h.1
    refine ⟨List.mem_range.1 h1.1, List.mem_range.1 h1.2, ?_, by simpa [InBase, tb_eq] using h.2⟩
    rintro rfl
    have : ∀ l : List ℕ, l.Nodup → (i, i) ∉ pairs l := by
      intro l
      induction l with
      | nil => intro _ h; simp [pairs] at h
      | cons a r ih =>
        intro hl m
        rw [pairs, List.mem_append, List.mem_map] at m
        rcases m with ⟨b, hb, e⟩ | m
        · rw [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; exact (List.nodup_cons.1 hl).1 hb
        · exact ih (List.nodup_cons.1 hl).2 m
    exact this _ List.nodup_range h.1
  rw [start, table_bit hi hj bs]
  constructor
  · rintro (h | h)
    · exact mem h
    · obtain ⟨h1, h2, h3, b, h4, h5, h6⟩ := mem h; exact ⟨h2, h1, h3.symm, b, h4, h6, h5⟩
  · rintro ⟨h1, h2, h3, b, h4, h5, h6⟩
    rcases lt_or_gt_of_ne h3 with h | h
    · exact Or.inl (List.mem_filter.2 ⟨pairs_range h h2, by simp only [List.any_eq_true, Bool.and_eq_true, tb_eq]; exact ⟨b, h4, h5, h6⟩⟩)
    · exact Or.inr (List.mem_filter.2 ⟨pairs_range h h1, by simp only [List.any_eq_true, Bool.and_eq_true, tb_eq]; exact ⟨b, h4, h6, h5⟩⟩)

/-- **The checker is right.** -/
theorem run_sound {P : List Pat} (hP : ∀ p ∈ P, p.Bad) {Q : List (ℕ × ℕ × ℕ)} (hQ : ∀ q ∈ Q, Done J q) {st : List ℕ} (h : run P J Q st = true)
    (y : ℕ → E) (hy : Fits J y) : Sol J y := by
  simp only [run, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h16, hm⟩, h⟩ := h
  have h16 := hy.small
  obtain ⟨st', h⟩ := Option.isSome_iff_exists.1 h
  have hm' : ∀ i ∈ J.ms, i < J.n := fun i hi => Nat.le_of_ble_eq_true (hm i hi)
  have key : ∀ l : List ℕ, (∀ i ∈ l, i < J.n) → ∀ p ∈ pairs l, p.1 < 16 ∧ p.2 < 16 := fun l hl p hp => by
    have := hl _ (of_mem_pairs hp).1; have := hl _ (of_mem_pairs hp).2; omega
  have sb : ∀ {i}, i < 16 → ∀ {j}, j < 16 → _ := fun {i} hi {j} hj => start_bit (J := J) h16 (i := i) hi (j := j) hj
  refine visit_sound hP hQ hy _ _ _ _ _ _ ⟨fun i hi j hj n b => (sb (i := i) (by omega) (j := j) (by omega)).2 ⟨hi, hj, n, b⟩, fun i hi j hj h => ?_, fun i hi j hj h => ?_,
    fun i hi j hj h => ?_, ∅, rfl, by simp⟩ h
  · obtain ⟨h1, h2, h3, h4⟩ := (sb hi hj).1 h
    exact ⟨h1, h2, h3, hy.orth i h1 j h2 h3 h4⟩
  · obtain ⟨h1, h2, h3, b, h4, h5, h6⟩ := (sb hi hj).1 h
    exact (sb hj hi).2 ⟨h2, h1, h3.symm, b, h4, h6, h5⟩
  · by_cases n : i = j
    · subst n
      have : y i ≠ 0 := by
        rcases (table_bit hi hj (key _ hm')).1 h with h | h <;> exact hy.ne_zero i (hm' _ (of_mem_pairs h).1)
      exact fun o => this (inner_self_eq_zero.1 o)
    · rcases (table_bit hi hj (key _ hm')).1 h with h | h
      · exact hy.marks i (of_mem_pairs h).1 j (of_mem_pairs h).2 n
      · exact hy.marks i (of_mem_pairs h).2 j (of_mem_pairs h).1 n

/-- A part of a large search. -/
theorem Done.of {P : List Pat} (hP : ∀ p ∈ P, p.Bad) {q : ℕ × ℕ × ℕ} {st : List ℕ} (h : (visit P J [] 40 q.1 q.2.1 q.2.2 st).isSome = true) : Done J q := by
  obtain ⟨st', h⟩ := Option.isSome_iff_exists.1 h
  exact fun y hy I => visit_sound hP (by simp) hy _ _ _ _ _ _ I h

end ThreeCentres.Check
