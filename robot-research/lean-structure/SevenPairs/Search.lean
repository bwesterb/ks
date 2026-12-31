import SevenApart.Statement

/-!
# A checked search through the graphs without triangle, ring of four and large independent set

A *position* of the search names some vertices of an unknown graph `G`: label `i < k` stands for the vertex `f i`, different labels
for different vertices.  `Y` and `N` record what is known: bit `16 i + j` of `Y` = "`f i` and `f j` are joined", of `N` = "not joined".
`run` reads the moves of a certificate from a stream of numbers and checks that all cases end in a contradiction, or in one of
the tables of `T`.  The certificate need not be trusted: `run_sound` holds for every stream.
-/

open SevenApart

namespace SevenPairs

/-! ### Computable part -/

/-- A bit, as a computation that the kernel does quickly. -/
def bit (x i : ℕ) : Bool := Nat.beq ((x >>> i) % 2) 1

/-- Row `i` of a table. -/
def row (Y i : ℕ) : ℕ := (Y >>> (16 * i)) % 65536

def mark (Y i j : ℕ) : ℕ := (Y ||| 2 ^ (16 * i + j)) ||| 2 ^ (16 * j + i)

def any : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | n + 1, p => p n || any n p

def all : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && all n p

/-- Number of the bits below `n`. -/
def cnt : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => x % 2 + cnt n (x / 2)

def meet (a b : ℕ) : Bool := !Nat.beq (a &&& b) 0

/-- `f i` and `f j` cannot be joined (or are equal): recorded; a common neighbour; a path with three edges; or one of them has
its `m` neighbours already. -/
def apart (m Y N i j : ℕ) : Bool :=
  !bit (row Y i) j && !bit (row Y j) i && (bit (row N i) j || meet (row Y i) (row Y j) || any 16 (fun w => bit (row Y i) w && meet (row Y w) (row Y j))
    || Nat.ble m (cnt 16 (row Y i)) || Nat.ble m (cnt 16 (row Y j)))

/-- The first `n` digits of `c` in base 16. -/
def digits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, c => c % 16 :: digits n (c / 16)

def pairwise (p : ℕ → ℕ → Bool) : List ℕ → Bool
  | [] => true
  | a :: l => l.all (p a) && pairwise p l

/-- The certificate: chunks of numbers in base `2 ^ 28`, each chunk with a leading 1. -/
abbrev Stream := List ℕ

def next : Stream → ℕ × Stream
  | [] => (0, [])
  | c :: l => let q := c >>> 28
    (c % 2 ^ 28, if Nat.beq q 1 then l else q :: l)

/-- The table `t` of a complete graph, read through the renaming `r` (digits: the label of each vertex of the table). -/
def isTable (m n Y N t : ℕ) (r : List ℕ) : Bool :=
  all n fun a => let i := r.getD a 0
    Nat.blt i n && all a fun b => let j := r.getD b 0
      !Nat.beq i j && if bit (row t a) b then bit (row Y i) j else apart m Y N i j

/-- The check: `n` vertices, no independent set of `s` vertices, at least `d` and at most `m` neighbours, target tables `T`;
`L`: positions `(k, Y, N)` that are treated elsewhere. -/
def run (n s d m : ℕ) (T : List ℕ) (L : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → Stream → Option Stream
  | 0, _, _, _, _ => none
  | fuel + 1, k, Y, N, c =>
    let (w, c) := next c
    let o := w % 8
    let v := w / 8
    bif Nat.beq o 0 then      -- are `i` and `j` joined?
      let i := v % 16
      let j := v / 16 % 16
      bif Nat.blt i k && Nat.blt j k && !Nat.beq i j then
        match run n s d m T L fuel k (mark Y i j) N c with
        | none => none
        | some c => run n s d m T L fuel k Y (mark N i j) c
      else none
    else bif Nat.beq o 1 then -- an independent set
      let l := digits s v
      bif l.all (fun i => Nat.blt i k) && pairwise (fun i j => !Nat.beq i j && apart m Y N i j) l then some c else none
    else bif Nat.beq o 2 then -- a neighbour of `i` without a label
      let i := v % 16
      bif Nat.blt i k && Nat.blt k 16 && Nat.blt (cnt 16 (row Y i)) d
          && all k (fun j => Nat.beq i j || bit (row Y i) j || apart m Y N i j) then
        bif Nat.beq k n then some c else run n s d m T L fuel (k + 1) (mark Y i k) N c
      else none
    else bif Nat.beq o 3 then -- any vertex without a label
      bif Nat.blt k n && Nat.blt k 16 then run n s d m T L fuel (k + 1) Y N c else none
    else bif Nat.beq o 4 then -- a table of the list
      let (p, c) := next c
      let (q, c) := next c
      bif Nat.ble n k && isTable m n Y N (T.getD v 0) (digits 7 p ++ digits 7 q) && Nat.blt v T.length then some c else none
    else                      -- a position of the list
      let q := L.getD v (0, 0, 0)
      bif Nat.blt v L.length && Nat.beq q.1 k && Nat.beq q.2.1 Y && Nat.beq q.2.2 N then some c else none

def closes (n s d m : ℕ) (T : List ℕ) (L : List (ℕ × ℕ × ℕ)) (q : ℕ × ℕ × ℕ) (c : Stream) : Bool :=
  match run n s d m T L 100 q.1 q.2.1 q.2.2 c with
  | some [] => true
  | _ => false

/-- The three graphs: bit `16 i + j` = "`i` and `j` are joined". -/
def graphs : List ℕ :=
  [0x6800540130008a0013080c0405300228011a0025001180064002a0,
   0x264011300d0002a2018100c0805280224011a0007002180144010a0,
   0x49010a0064003200911014020c28020c0107003080098014402220]

/-- The start with five labels: 0 is joined to 1, 2, 3, 4. -/
def star : ℕ := mark (mark (mark (mark 0 0 1) 0 2) 0 3) 0 4

/-! ### What the computation means -/

theorem bit_eq (x i : ℕ) : bit x i = x.testBit i := by
  rw [bit, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  exact Bool.eq_iff_iff.2 (by simp [Nat.beq_eq])

theorem row_bit (Y i j : ℕ) : (row Y i).testBit j = (decide (j < 16) && Y.testBit (16 * i + j)) := by
  rw [row, show 65536 = 2 ^ 16 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem mark_bit {Y i j a b : ℕ} (hj : j < 16) (hi : i < 16) (hb : b < 16) :
    (mark Y i j).testBit (16 * a + b) = true ↔ Y.testBit (16 * a + b) = true ∨ (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  rw [mark, Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  rw [or_assoc, show 16 * i + j = 16 * a + b ↔ a = i ∧ b = j by omega, show 16 * j + i = 16 * a + b ↔ a = j ∧ b = i by omega]

theorem any_eq {n : ℕ} {p : ℕ → Bool} : any n p = true ↔ ∃ i < n, p i = true := by
  induction n with
  | zero => simp [any]
  | succ n ih =>
    rw [any, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨i, h, h'⟩)
      exacts [⟨n, by omega, h⟩, ⟨i, by omega, h'⟩]
    · rintro ⟨i, h, h'⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
      exacts [Or.inr ⟨i, h, h'⟩, Or.inl h']

theorem all_eq {n : ℕ} {p : ℕ → Bool} : all n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [all]
  | succ n ih =>
    rw [all, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, h'⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      exacts [h' i hi, h]
    · exact fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩

theorem cnt_eq (n x : ℕ) : cnt n x = ((Finset.range n).filter fun i => x.testBit i = true).card := by
  induction n generalizing x with
  | zero => simp [cnt]
  | succ n ih =>
    have r : Finset.range (n + 1) = insert 0 (Finset.Ico (0 + 1) (n + 1)) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [cnt, ih, r, Finset.filter_insert]
    have e : ((Finset.Ico (0 + 1) (n + 1)).filter fun i => x.testBit i = true) =
        ((Finset.range n).filter fun i => (x / 2).testBit i = true).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        exact ⟨j, ⟨by omega, by rwa [Nat.testBit_succ] at h3⟩, rfl⟩
      · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
        exact ⟨⟨by omega, by omega⟩, by rw [Nat.succ_eq_add_one, Nat.testBit_succ]; exact h2⟩
    have nm : 0 ∉ ((Finset.Ico (0 + 1) (n + 1)).filter fun i => x.testBit i = true) := by simp
    rw [Nat.testBit_zero]
    by_cases h : x % 2 = 1
    · rw [ite_eq_left (by simpa using h), Finset.card_insert_of_notMem nm, e, Finset.card_map, h]; ring
    · rw [ite_eq_right (by simpa using h), e, Finset.card_map, show x % 2 = 0 by omega]; ring

theorem meet_eq {a b : ℕ} (h : meet a b = true) : ∃ i, a.testBit i = true ∧ b.testBit i = true := by
  have : a &&& b ≠ 0 := fun h0 => by rw [meet, h0] at h; simp at h
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero this
  rw [Nat.testBit_and, Bool.and_eq_true] at hi
  exact ⟨i, hi⟩

variable {W : Type} [Fintype W] {G : SimpleGraph W}

/-- The unknown graph. -/
structure Unknown (G : SimpleGraph W) (n s d m : ℕ) : Prop where
  card : Fintype.card W = n
  square : NoSquare G
  tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬G.Adj c a
  indep : ∀ t : Finset W, t.card = s → ∃ v ∈ t, ∃ w ∈ t, G.Adj v w
  low : ∀ v, ∃ t : Finset W, t.card = d ∧ ∀ w ∈ t, G.Adj v w
  high : ∀ v, ∀ t : Finset W, (∀ w ∈ t, G.Adj v w) → t.card ≤ m

/-- What a position of the search says about the graph. -/
structure Pos (G : SimpleGraph W) (k Y N : ℕ) (f : ℕ → W) : Prop where
  le : k ≤ 16
  inj : ∀ i < k, ∀ j < k, f i = f j → i = j
  yes : ∀ i j, j < 16 → Y.testBit (16 * i + j) = true → i < k ∧ j < k ∧ G.Adj (f i) (f j)
  no : ∀ i j, j < 16 → N.testBit (16 * i + j) = true → i < k ∧ j < k ∧ ¬G.Adj (f i) (f j)

/-- The graph is the one of the table `t`. -/
def Fits (G : SimpleGraph W) (n t : ℕ) : Prop :=
  ∃ g : Fin n → W, Function.Injective g ∧ ∀ a b : Fin n, b < a → (G.Adj (g a) (g b) ↔ (row t a).testBit b = true)

namespace Pos

variable {n s d m k Y N : ℕ} {f : ℕ → W} (h : Pos G k Y N f) (U : Unknown G n s d m)
include h

omit [Fintype W] in
theorem ry {i j : ℕ} (hb : (row Y i).testBit j = true) : i < k ∧ j < k ∧ G.Adj (f i) (f j) := by
  rw [row_bit, Bool.and_eq_true, decide_eq_true_eq] at hb
  exact h.yes i j hb.1 hb.2

omit [Fintype W] in
theorem image_card [DecidableEq W] {p : ℕ → Prop} [DecidablePred p] (hp : ∀ i, p i → i < k) :
    (((Finset.range 16).filter p).image f).card = ((Finset.range 16).filter p).card :=
  Finset.card_image_of_injOn fun i hi j hj e =>
    h.inj i (hp i (Finset.mem_filter.1 hi).2) j (hp j (Finset.mem_filter.1 hj).2) e

include U

theorem full {i j : ℕ} (hc : m ≤ cnt 16 (row Y i)) (hj : j < k) (hn : ¬(row Y i).testBit j = true) :
    ¬G.Adj (f i) (f j) := by
  classical
  intro a
  have e := h.image_card (p := fun j => (row Y i).testBit j = true) (fun j hj => (h.ry hj).2.1)
  have := U.high (f i) (insert (f j) (((Finset.range 16).filter fun j => (row Y i).testBit j = true).image f)) (by
    intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact a
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hw
      exact (h.ry (Finset.mem_filter.1 hl).2).2.2)
  rw [Finset.card_insert_of_notMem, e, ← cnt_eq] at this
  · omega
  · intro hw
    obtain ⟨l, hl, e⟩ := Finset.mem_image.1 hw
    have hl := (Finset.mem_filter.1 hl).2
    exact hn (h.inj l (h.ry hl).2.1 j hj e ▸ hl)

theorem not_adj {i j : ℕ} (hi : i < k) (hj : j < k) (hq : apart m Y N i j = true) : ¬G.Adj (f i) (f j) := by
  simp only [apart, bit_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hq
  obtain ⟨⟨hn, hm⟩, hq⟩ := hq
  have hn' : ¬(row Y i).testBit j = true := by simp [hn]
  have hm' : ¬(row Y j).testBit i = true := by simp [hm]
  rcases hq with (((hq | hq) | hq) | hq) | hq
  · rw [row_bit, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact (h.no i j hq.1 hq.2).2.2
  · obtain ⟨w, h1, h2⟩ := meet_eq hq
    exact fun a => U.tri _ _ _ a (h.ry h2).2.2 (h.ry h1).2.2.symm
  · obtain ⟨w, -, hw⟩ := any_eq.1 hq
    rw [Bool.and_eq_true] at hw
    obtain ⟨u, h1, h2⟩ := meet_eq hw.2
    intro a
    refine U.square (f i) (f w) (f u) (f j) (fun e => ?_) (fun e => ?_) (h.ry hw.1).2.2 (h.ry h1).2.2 (h.ry h2).2.2.symm a.symm
    · rw [← h.inj i hi u (h.ry h1).2.1 e] at h2; exact hm' h2
    · rw [h.inj w (h.ry h1).1 j hj e] at hw; exact hn' hw.1
  · exact h.full U (Nat.le_of_ble_eq_true hq) hj hn'
  · exact fun a => h.full U (Nat.le_of_ble_eq_true hq) hi hm' a.symm

omit [Fintype W] U in
theorem mark_yes {i j : ℕ} (hi : i < k) (hj : j < k) (a : G.Adj (f i) (f j)) : Pos G k (mark Y i j) N f :=
  { h with
    yes := fun p q hq hb => by
      have := h.le
      rcases (mark_bit (by omega) (by omega) hq).1 hb with hb | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h.yes p q hq hb, ⟨hi, hj, a⟩, ⟨hj, hi, a.symm⟩] }

omit [Fintype W] U in
theorem mark_no {i j : ℕ} (hi : i < k) (hj : j < k) (a : ¬G.Adj (f i) (f j)) : Pos G k Y (mark N i j) f :=
  { h with
    no := fun p q hq hb => by
      have := h.le
      rcases (mark_bit (by omega) (by omega) hq).1 hb with hb | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h.no p q hq hb, ⟨hi, hj, a⟩, ⟨hj, hi, fun b => a b.symm⟩] }

omit [Fintype W] U in
theorem extend (hk : k < 16) {w : W} (hw : ∀ i < k, f i ≠ w) : Pos G (k + 1) Y N (Function.update f k w) where
  le := hk
  inj := fun i hi j hj e => by
    by_cases h1 : i = k <;> by_cases h2 : j = k
    · omega
    · subst h1; rw [Function.update_self, Function.update_of_ne h2] at e; exact absurd e.symm (hw j (by omega))
    · subst h2; rw [Function.update_self, Function.update_of_ne h1] at e; exact absurd e (hw i (by omega))
    · rw [Function.update_of_ne h1, Function.update_of_ne h2] at e; exact h.inj i (by omega) j (by omega) e
  yes := fun i j hj hb => by
    obtain ⟨h1, h2, h3⟩ := h.yes i j hj hb
    rw [Function.update_of_ne h1.ne, Function.update_of_ne h2.ne]; exact ⟨by omega, by omega, h3⟩
  no := fun i j hj hb => by
    obtain ⟨h1, h2, h3⟩ := h.no i j hj hb
    rw [Function.update_of_ne h1.ne, Function.update_of_ne h2.ne]; exact ⟨by omega, by omega, h3⟩

omit [Fintype W] U in
theorem labels_card [DecidableEq W] : ((Finset.range k).image f).card = k := by
  rw [Finset.card_image_of_injOn fun i hi j hj e => h.inj i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) e, Finset.card_range]

/-- A vertex without a label, as long as there are fewer than `n` labels. -/
theorem fresh (hk : k < n) : ∃ w, ∀ i < k, f i ≠ w := by
  classical
  by_contra hcon
  push Not at hcon
  have : (Finset.univ : Finset W) ⊆ (Finset.range k).image f := fun w _ => by
    obtain ⟨i, hi, e⟩ := hcon w; exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, e⟩
  have := Finset.card_le_card this
  rw [h.labels_card, Finset.card_univ, U.card] at this
  omega

/-- A neighbour of `i` without a label. -/
theorem fresh_neighbour {i : ℕ} (hi : i < k) (hc : cnt 16 (row Y i) < d)
    (hall : ∀ j < k, i = j ∨ (row Y i).testBit j = true ∨ apart m Y N i j = true) : ∃ w, G.Adj (f i) w ∧ ∀ j < k, f j ≠ w := by
  classical
  obtain ⟨t, ht, ha⟩ := U.low (f i)
  have e := h.image_card (p := fun j => (row Y i).testBit j = true) (fun j hj => (h.ry hj).2.1)
  rw [← cnt_eq] at e
  obtain ⟨w, hw, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (((Finset.range 16).filter fun j => (row Y i).testBit j = true).image f).card < t.card by omega)
  refine ⟨w, ha w hw, fun j hj e => ?_⟩
  subst e
  rcases hall j hj with rfl | h' | h'
  · exact G.loopless.irrefl _ (ha _ hw)
  · exact hn (Finset.mem_image_of_mem f (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := (h.ry h').2.1; have := h.le; omega), h'⟩))
  · exact h.not_adj U hi hj h' (ha _ hw)

end Pos

theorem pairwise_eq {p : ℕ → ℕ → Bool} : ∀ {l : List ℕ}, pairwise p l = true → l.Pairwise fun i j => p i j = true
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    rw [pairwise, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons (fun b hb => h.1 b hb) (pairwise_eq h.2)

theorem digits_length (n c : ℕ) : (digits n c).length = n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [digits, List.length_cons, ih]

theorem beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b := by rw [Nat.beq_eq]
theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := by rw [Nat.blt_eq]

/-- **The search is sound**, for every certificate. -/
theorem run_sound {n s d m : ℕ} {T : List ℕ} {L : List (ℕ × ℕ × ℕ)} (U : Unknown G n s d m)
    (hL : ∀ q ∈ L, ∀ f, Pos G q.1 q.2.1 q.2.2 f → ∃ t ∈ T, Fits G n t) : ∀ (fuel k Y N : ℕ) (c c' : Stream) (f : ℕ → W),
    run n s d m T L fuel k Y N c = some c' → Pos G k Y N f → ∃ t ∈ T, Fits G n t := by
  classical
  intro fuel
  induction fuel with
  | zero => intro k Y N c c' f h; simp [run] at h
  | succ fuel ih =>
    intro k Y N c c' f h P
    rw [run] at h
    generalize next c = wc at h
    obtain ⟨w, c⟩ := wc
    dsimp only at h
    simp only [cond_eq_ite] at h
    split_ifs at h with o0 g0 o1 g1 o2 g2 gn o3 g3 o4 g4 g5
    · -- are they joined?
      simp only [Bool.and_eq_true, blt_iff, Bool.not_eq_true', ← Bool.not_eq_true, beq_iff] at g0
      obtain ⟨⟨hi, hj⟩, hne⟩ := g0
      by_cases a : G.Adj (f (w / 8 % 16)) (f (w / 8 / 16 % 16))
      · split at h
        · exact absurd h (by simp)
        · next h1 => exact ih _ _ _ _ _ f h1 (P.mark_yes hi hj a)
      · split at h
        · exact absurd h (by simp)
        · exact ih _ _ _ _ _ f h (P.mark_no hi hj a)
    · -- an independent set
      exfalso
      simp only [Bool.and_eq_true, List.all_eq_true, blt_iff] at g1
      obtain ⟨g1, g2⟩ := g1
      have pw := pairwise_eq g2
      set l := digits s (w / 8) with hl
      have pw' : (l.map f).Pairwise fun a b => a ≠ b ∧ ¬G.Adj a b := by
        rw [List.pairwise_map]
        refine pw.imp_of_mem fun {i j} hi hj hij => ?_
        simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, beq_iff] at hij
        exact ⟨fun e => hij.1 (P.inj i (g1 i hi) j (g1 j hj) e), P.not_adj U (g1 i hi) (g1 j hj) hij.2⟩
      have nd : (l.map f).Nodup := pw'.imp fun h => h.1
      obtain ⟨v, hv, w', hw, a⟩ := U.indep (l.map f).toFinset (by
        rw [List.toFinset_card_of_nodup nd, List.length_map, hl, digits_length])
      rw [List.mem_toFinset] at hv hw
      have : Std.Symm fun a b => ¬G.Adj a b := ⟨fun _ _ h h' => h h'.symm⟩
      exact List.Pairwise.forall_of_forall (R := fun a b => ¬G.Adj a b) (fun a _ => G.loopless.irrefl a) (pw'.imp fun h => h.2) hv hw a
    · -- a new neighbour, but all vertices have a label
      exfalso
      simp only [Bool.and_eq_true, Bool.or_eq_true, blt_iff, beq_iff, bit_eq, all_eq] at g2 gn
      obtain ⟨⟨⟨hi, hk⟩, hc⟩, hall⟩ := g2
      obtain ⟨w, -, hw⟩ := P.fresh_neighbour U hi hc fun j hj => by have := hall j hj; tauto
      have := Finset.card_le_univ (insert w ((Finset.range k).image f))
      rw [Finset.card_insert_of_notMem (by
        intro h'; obtain ⟨j, hj, e⟩ := Finset.mem_image.1 h'; exact hw j (Finset.mem_range.1 hj) e), P.labels_card, U.card] at this
      omega
    · -- a new neighbour
      simp only [Bool.and_eq_true, Bool.or_eq_true, blt_iff, beq_iff, bit_eq, all_eq] at g2
      obtain ⟨⟨⟨hi, hk⟩, hc⟩, hall⟩ := g2
      obtain ⟨w, a, hw⟩ := P.fresh_neighbour U hi hc fun j hj => by have := hall j hj; tauto
      refine ih _ _ _ _ _ _ h ((P.extend hk hw).mark_yes (by omega) (by omega) ?_)
      rw [Function.update_self, Function.update_of_ne hi.ne]; exact a
    · -- a new vertex
      simp only [Bool.and_eq_true, blt_iff] at g3
      obtain ⟨w, hw⟩ := P.fresh U g3.1
      exact ih _ _ _ _ _ _ h (P.extend g3.2 hw)
    · -- a table
      simp only [Bool.and_eq_true, blt_iff] at g4
      obtain ⟨⟨hk, g4⟩, hv⟩ := g4
      have hk := Nat.le_of_ble_eq_true hk
      set r := digits 7 (next c).1 ++ digits 7 (next (next c).2).1
      refine ⟨T.getD (w / 8) 0, by simp [List.getD, List.getElem?_eq_getElem hv], fun a => f (r.getD a 0), ?_, ?_⟩
      all_goals
        simp only [isTable, all_eq, Bool.and_eq_true, blt_iff, Bool.not_eq_true', ← Bool.not_eq_true, beq_iff, bit_eq] at g4
      · intro a b e
        have e := P.inj _ ((g4 a a.2).1.trans_le hk) _ ((g4 b b.2).1.trans_le hk) e
        rcases lt_trichotomy a b with h' | h' | h'
        · exact absurd e.symm ((g4 b b.2).2 a h').1
        · exact h'
        · exact absurd e ((g4 a a.2).2 b h').1
      · intro a b hab
        have h1 := (g4 a a.2).1.trans_le hk
        have h2 := (g4 b b.2).1.trans_le hk
        have := ((g4 a a.2).2 b hab).2
        by_cases ht : (row (T.getD (w / 8) 0) a).testBit b = true
        · rw [ite_eq_left ht] at this
          exact iff_of_true (P.ry this).2.2 ht
        · rw [ite_eq_right ht] at this
          exact iff_of_false (P.not_adj U h1 h2 this) ht
    · -- a position of the list
      simp only [Bool.and_eq_true, blt_iff, beq_iff] at g5
      obtain ⟨⟨⟨hv, e1⟩, e2⟩, e3⟩ := g5
      refine hL (L.getD (w / 8) (0, 0, 0)) (by simp [List.getD, List.getElem?_eq_getElem hv]) f ?_
      rw [e1, e2, e3]; exact P

theorem closes_sound {n s d m : ℕ} {T : List ℕ} {L : List (ℕ × ℕ × ℕ)} (U : Unknown G n s d m)
    (hL : ∀ q ∈ L, ∀ f, Pos G q.1 q.2.1 q.2.2 f → ∃ t ∈ T, Fits G n t) {q : ℕ × ℕ × ℕ} {c : Stream} {f : ℕ → W}
    (h : closes n s d m T L q c = true) (P : Pos G q.1 q.2.1 q.2.2 f) : ∃ t ∈ T, Fits G n t := by
  rw [closes] at h
  split at h
  · next h1 => exact run_sound U hL _ _ _ _ _ _ _ h1 P
  · exact absurd h (by simp)

/-- A search with a list of positions that are treated by their own certificates. -/
theorem closes_all {n s d m : ℕ} {T : List ℕ} {L : List (ℕ × ℕ × ℕ)} (U : Unknown G n s d m)
    (hL : ∀ q ∈ L, ∃ c, closes n s d m T [] q c = true) {q : ℕ × ℕ × ℕ} {c : Stream} {f : ℕ → W}
    (h : closes n s d m T L q c = true) (P : Pos G q.1 q.2.1 q.2.2 f) : ∃ t ∈ T, Fits G n t :=
  closes_sound U (fun q hq f p => by obtain ⟨c, hc⟩ := hL q hq; exact closes_sound U (by simp) hc p) h P

omit [Fintype W] in
theorem Pos.start [Nonempty W] : ∃ f, Pos G 0 0 0 f :=
  ⟨fun _ => Classical.arbitrary W, by omega, fun i hi => by omega, fun i j _ h => by simp at h, fun i j _ h => by simp at h⟩


end SevenPairs
