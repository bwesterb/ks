import OneSide.Final
import ForcedOne.Seventeen

/-! # Finite facts about the closure of the example with fifteen active rays (math-model 051d, section 2A)

`fam27` are 27 of the 848 colourings of the closure: the 24 of `SeventeenActive.fam` and three more.  `outs` are the 692
active directions outside the closure with two neighbours in it. -/

open scoped InnerProductSpace
open TriangleRules FifteenActive SeventeenActive EighteenActive

namespace OnePair

def fam27 : List ℕ := fam ++ [5250634295292426, 5378033762838817, 3615797676182802]

/-- A colouring of the closure with the state at 0, with the partner of each horizontal direction that a chosen active
ray forbids. -/
def Cs (s : ℕ) : Prop := Good (bit rowsC) 53 19 actC horC (famS s) (famK s) ∧
  ∀ i ∈ famS s, ∀ h ∈ horC, bit rowsC h i = true → ∀ m ∈ horC, bit rowsC h m = true → m ∈ famK s

theorem more_good : ∀ s ∈ [5250634295292426, 5378033762838817, 3615797676182802],
    Good (bit rowsC) 53 19 actC horC (famS s) (famK s) := by
  have h : ∀ s ∈ [5250634295292426, 5378033762838817, 3615797676182802],
      (∀ i ∈ famS s, ∀ j ∈ famS s, i ≠ j → bit rowsC i j = false) ∧
      (∀ i ∈ famS s, ∀ k ∈ famK s, bit rowsC k i = false) ∧
      (∀ k ∈ famK s, ∀ m ∈ famK s, k ≠ m → bit rowsC k m = false) ∧
      (∀ i ∈ famS s, ∀ j ∈ famS s, ∀ h ∈ horC, bit rowsC h i = true → ∀ k ∈ horC,
        bit rowsC k j = true → bit rowsC h k = false) ∧
      (∀ i ∈ actC, ∀ j ∈ actC, bit rowsC i j = true → i ∈ famS s ∨ j ∈ famS s ∨
        ∃ k ∈ famS s ∪ famK s, bit rowsC k i = true ∧ bit rowsC k j = true) := by decide +kernel
  have h1 : ∀ i ∈ actC, ∃ u ∈ Finset.range 53, bit rowsC i u ≠ bit rowsC 19 u := by decide +kernel
  have h2 : ∀ i ∈ actC, ∃ h ∈ horC, bit rowsC h i = true := by decide +kernel
  intro s hs
  obtain ⟨a1, a2, a3, a4, a5⟩ := h s hs
  exact ⟨goodC.lt, ⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩, goodC.active, goodC.horiz, a1,
    a2, a3, fun i hi => h1 i (Finset.mem_filter.1 hi).1, fun i hi => h2 i (Finset.mem_filter.1 hi).1,
    a4, a5⟩

theorem more_mate : ∀ s ∈ [5250634295292426, 5378033762838817, 3615797676182802], ∀ i ∈ famS s, ∀ h ∈ horC,
    bit rowsC h i = true → ∀ m ∈ horC, bit rowsC h m = true → m ∈ famK s := by decide +kernel

theorem fam27_cs {s : ℕ} (hs : s ∈ fam27) : Cs s := by
  rcases List.mem_append.1 hs with h | h
  exacts [⟨fam_good s h, fam_mate s h⟩, ⟨more_good s h, more_mate s h⟩]

/-! ### Unions of colourings -/

/-- All labels that the members of `fam27` with the property `f` give a 1. -/
def uni (f : ℕ → Bool) : ℕ := fam27.foldr (fun m a => bif f m then Nat.lor m a else a) 0

theorem uni_spec {f : ℕ → Bool} {j : ℕ} (h : (uni f).testBit j = true) : ∃ s ∈ fam27, f s = true ∧ s.testBit j = true := by
  unfold uni at h
  revert h
  generalize fam27 = l
  induction l with
  | nil => intro h; simp at h
  | cons m l ih =>
    intro h
    rw [List.foldr_cons] at h
    cases hm : f m <;> rw [hm] at h
    · obtain ⟨k, hk, g⟩ := ih h; exact ⟨k, List.mem_cons_of_mem _ hk, g⟩
    · change (m ||| _).testBit j = true at h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ⟨m, List.mem_cons_self, hm, h⟩
      · obtain ⟨k, hk, g⟩ := ih h; exact ⟨k, List.mem_cons_of_mem _ hk, g⟩

/-- The horizontal labels as a mask. -/
def horM : ℕ := horC.sum fun i => 2 ^ i
theorem horM_bit : ∀ j ∈ horC, horM.testBit j = true := by decide +kernel

/-- The horizontal labels outside `u`. -/
def rst (u : ℕ) : ℕ := Nat.xor horM (Nat.land horM u)
theorem rst_spec {u j : ℕ} (hj : j ∈ horC) : (rst u).testBit j = true ↔ u.testBit j = false := by
  change (horM ^^^ (horM &&& u)).testBit j = true ↔ _
  rw [Nat.testBit_xor, Nat.testBit_and, horM_bit j hj]; cases u.testBit j <;> simp

/-- At most one bit. -/
def le1 (n : ℕ) : Bool := Nat.beq n 0 || Nat.beq n (Nat.pow 2 (Nat.log2 n))
theorem le1_spec {n i j : ℕ} (h : le1 n = true) (hi : n.testBit i = true) (hj : n.testBit j = true) : i = j := by
  rw [le1, Bool.or_eq_true] at h
  rcases h with h | h
  · rw [Nat.eq_of_beq_eq_true h] at hi; simp at hi
  · have h : n = 2 ^ Nat.log2 n := Nat.eq_of_beq_eq_true h
    rw [h, Nat.testBit_two_pow] at hi hj
    exact (of_decide_eq_true hi).symm.trans (of_decide_eq_true hj)

def dj (s n : ℕ) : Bool := Nat.beq (Nat.land s n) 0
theorem dj_spec {s n : ℕ} (h : dj s n = true) : s &&& n = 0 := Nat.eq_of_beq_eq_true h

/-! ### Pairs of labels in the closure -/

/-- Two different horizontal labels, not at a right angle, are 1 together in some colouring. -/
theorem both_one : ∀ j ∈ horC, ∀ k ∈ horC, bit rowsC j k = false → ∃ s ∈ fam27, s.testBit j = true ∧ s.testBit k = true := by
  decide +kernel
/-- A horizontal label is 1 in some colouring that gives a chosen active label a 0. -/
theorem zero_one : ∀ i ∈ actC, ∀ k ∈ horC, ∃ s ∈ fam27, s.testBit i = false ∧ s.testBit k = true := by decide +kernel
theorem one27 : ∀ i ∈ actC ∪ horC, ∃ s ∈ fam27, s.testBit i = true := by decide +kernel

/-! ### One listed ray -/

/-- Colourings with `i` at 1, or that avoid the neighbours `n` of a listed ray. -/
def via (i n s : ℕ) : Bool := s.testBit i || dj s n

def oneT (b : Out) : Bool := (List.range 53).all fun i => bif b.nb.testBit i then le1 (rst (uni (via i b.nb))) else true

theorem oneT_0 : out0.all oneT = true := by decide +kernel
theorem oneT_1 : out1.all oneT = true := by decide +kernel
theorem oneT_2 : out2.all oneT = true := by decide +kernel
theorem oneT_3 : out3.all oneT = true := by decide +kernel
theorem oneT_4 : out4.all oneT = true := by decide +kernel
theorem oneT_5 : out5.all oneT = true := by decide +kernel
theorem oneT_6 : out6.all oneT = true := by decide +kernel

/-- A listed ray `b` and an old neighbour `i`: at most one horizontal label is never 1 together with `i`, nor in a colouring
that avoids the neighbours of `b`. -/
theorem oneT_spec {b : Out} (hb : b ∈ outs) {i : ℕ} (hi : i < 53) (bi : b.nb.testBit i = true) {j k : ℕ} (hj : j ∈ horC)
    (hk : k ∈ horC) (nj : ¬∃ s ∈ fam27, via i b.nb s = true ∧ s.testBit j = true)
    (nk : ¬∃ s ∈ fam27, via i b.nb s = true ∧ s.testBit k = true) : j = k := by
  have h : oneT b = true := by
    rcases mem_outs hb with h | h | h | h | h | h | h
    exacts [List.all_eq_true.1 oneT_0 b h, List.all_eq_true.1 oneT_1 b h, List.all_eq_true.1 oneT_2 b h,
      List.all_eq_true.1 oneT_3 b h, List.all_eq_true.1 oneT_4 b h, List.all_eq_true.1 oneT_5 b h, List.all_eq_true.1 oneT_6 b h]
  have h := List.all_eq_true.1 h i (List.mem_range.2 hi)
  rw [bi, Bool.cond_true] at h
  refine le1_spec h ((rst_spec hj).2 ?_) ((rst_spec hk).2 ?_) <;> rw [← Bool.not_eq_true]
  exacts [fun g => nj (uni_spec g), fun g => nk (uni_spec g)]

/-! ### Two listed rays at a right angle -/

def via2 (i n n' s : ℕ) : Bool := s.testBit i || (dj s n || dj s n')
/-- The labels not at a right angle to `j`, and other than `j`, that are never 1 together with `j`. -/
def gone (i n n' j : ℕ) : ℕ :=
  rst (Nat.lor (Nat.lor (rowsC.getD j 0) (Nat.pow 2 j)) (uni fun s => s.testBit j && via2 i n n' s))
def horL : List ℕ := (List.range 53).filter fun i => i ∈ horC
def wit (i n n' : ℕ) : ℕ × ℕ :=
  horL.foldr (fun j a => bif Nat.beq (gone i n n' j) 0 then a else (j, Nat.log2 (gone i n n' j))) (0, 0)
def pairT (i n n' : ℕ) : Bool :=
  (Nat.beq (rst (uni (via i n))) 0 && Nat.beq (rst (uni (via i n'))) 0) &&
  (fun w : ℕ × ℕ => horL.all fun j => Nat.beq (gone i n n' j) 0 ||
    ((Nat.beq j w.1 && Nat.beq (gone i n n' j) (Nat.pow 2 w.2)) || (Nat.beq j w.2 && Nat.beq (gone i n n' j) (Nat.pow 2 w.1))))
    (wit i n n')
def newT (n n' : ℕ) : Bool := le1 (rst (uni fun s => dj s n || dj s n'))
def tst (b b' : Out) : Bool :=
  off b.r0 b.r1 b.r2 b'.r0 b'.r1 b'.r2 || bif dj b.nb b'.nb then newT b.nb b'.nb else
    Nat.beq (Nat.land b.nb b'.nb) (Nat.pow 2 (Nat.log2 (Nat.land b.nb b'.nb))) &&
      pairT (Nat.log2 (Nat.land b.nb b'.nb)) b.nb b'.nb

def tsts (l l' : List Out) : Bool := l.all fun b => l'.all (tst b)

/-- What the table says of two listed rays. -/
structure Fact (b b' : Out) : Prop where
  /-- A common neighbour `i`: every horizontal label is 1 with `i` or avoiding `b`, or `b'`. -/
  mixed : ∀ i, b.nb.testBit i = true → b'.nb.testBit i = true → ∀ j ∈ horC,
    (∃ s ∈ fam27, via i b.nb s = true ∧ s.testBit j = true) ∧ ∃ s ∈ fam27, via i b'.nb s = true ∧ s.testBit j = true
  /-- A common neighbour `i`: at most one pair of labels is left out. -/
  old : ∀ i, b.nb.testBit i = true → b'.nb.testBit i = true → ∃ q r, ∀ j ∈ horC, ∀ k ∈ horC, j ≠ k → bit rowsC j k = false →
    (∃ s ∈ fam27, via2 i b.nb b'.nb s = true ∧ s.testBit j = true ∧ s.testBit k = true) ∨ j = q ∧ k = r ∨ j = r ∧ k = q
  /-- No common neighbour: at most one horizontal label is left out. -/
  new : (∀ i, b.nb.testBit i = true → b'.nb.testBit i = true → False) → ∀ j ∈ horC, ∀ k ∈ horC,
    (¬∃ s ∈ fam27, (dj s b.nb || dj s b'.nb) = true ∧ s.testBit j = true) →
    (¬∃ s ∈ fam27, (dj s b.nb || dj s b'.nb) = true ∧ s.testBit k = true) → j = k

theorem Fact.symm {b b' : Out} (h : Fact b b') : Fact b' b := by
  refine ⟨fun i h1 h2 j hj => (h.mixed i h2 h1 j hj).symm, fun i h1 h2 => ?_, fun h1 j hj k hk nj nk => ?_⟩
  · obtain ⟨q, r, H⟩ := h.old i h2 h1
    refine ⟨q, r, fun j hj k hk h3 h4 => (H j hj k hk h3 h4).imp_left fun ⟨s, a1, a2, a3⟩ => ⟨s, a1, ?_, a3⟩⟩
    rw [via2, Bool.or_comm (dj _ _)]; exact a2
  · simp only [Bool.or_comm (dj _ b'.nb)] at nj nk
    exact h.new (fun i a b => h1 i b a) j hj k hk nj nk

theorem tst_spec {b b' : Out} (h : tst b b' = true) (h0 : off b.r0 b.r1 b.r2 b'.r0 b'.r1 b'.r2 = false) : Fact b b' := by
  rw [tst, h0, Bool.false_or] at h
  have rs0 : ∀ {u j}, j ∈ horC → Nat.beq (rst u) 0 = true → u.testBit j = true := by
    intro u j hj h
    rw [← Bool.not_eq_false, ← rst_spec hj, Nat.eq_of_beq_eq_true h]; simp
  cases hd : dj b.nb b'.nb
  · rw [hd, Bool.cond_false] at h
    simp only [pairT, Bool.and_eq_true] at h
    obtain ⟨h0, ⟨h1, h2⟩, h3⟩ := h
    have hi : ∀ i, b.nb.testBit i = true → b'.nb.testBit i = true → i = Nat.log2 (Nat.land b.nb b'.nb) := by
      intro i a1 a2
      have g : (b.nb &&& b'.nb).testBit i = true := by rw [Nat.testBit_and, a1, a2]; rfl
      rw [show b.nb &&& b'.nb = 2 ^ Nat.log2 (Nat.land b.nb b'.nb) from Nat.eq_of_beq_eq_true h0, Nat.testBit_two_pow] at g
      exact (of_decide_eq_true g).symm
    refine ⟨?_, ?_, ?_⟩
    · intro i a1 a2 j hj
      rw [hi i a1 a2]
      exact ⟨uni_spec (rs0 hj h1), uni_spec (rs0 hj h2)⟩
    · intro i a1 a2
      rw [hi i a1 a2]
      generalize Nat.log2 (Nat.land b.nb b'.nb) = i at h3
      refine ⟨(wit i b.nb b'.nb).1, (wit i b.nb b'.nb).2, fun j hj k hk hjk ho => ?_⟩
      have h3 := List.all_eq_true.1 h3 j (List.mem_filter.2 ⟨List.mem_range.2 (lab_lt (Finset.mem_union_right _ hj)), by simpa using hj⟩)
      by_cases hg : (gone i b.nb b'.nb j).testBit k = true
      · right
        rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h3
        rcases h3 with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rw [Nat.eq_of_beq_eq_true h3] at hg; simp at hg
        · rw [Nat.eq_of_beq_eq_true h4, show Nat.pow 2 _ = 2 ^ _ from rfl, Nat.testBit_two_pow] at hg
          exact Or.inl ⟨Nat.eq_of_beq_eq_true h3, (of_decide_eq_true hg).symm⟩
        · rw [Nat.eq_of_beq_eq_true h4, show Nat.pow 2 _ = 2 ^ _ from rfl, Nat.testBit_two_pow] at hg
          exact Or.inr ⟨Nat.eq_of_beq_eq_true h3, (of_decide_eq_true hg).symm⟩
      · left
        rw [gone, rst_spec hk, Bool.not_eq_false] at hg
        change ((_ ||| 2 ^ j) ||| _).testBit k = true at hg
        rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, Nat.testBit_two_pow] at hg
        rcases hg with (hg | hg) | hg
        · rw [show (rowsC.getD j 0).testBit k = bit rowsC j k from rfl, ho] at hg; exact absurd hg (by decide)
        · exact absurd (of_decide_eq_true hg) hjk
        · obtain ⟨s, hs, g1, g2⟩ := uni_spec hg
          rw [Bool.and_eq_true] at g1
          exact ⟨s, hs, g1.2, g1.1, g2⟩
    · intro hno
      have hz : b.nb &&& b'.nb = 0 := Nat.eq_of_testBit_eq fun i => by
        rw [Nat.testBit_and, Nat.zero_testBit, ← Bool.not_eq_true, Bool.and_eq_true]; exact fun g => hno i g.1 g.2
      rw [dj, show Nat.land b.nb b'.nb = 0 from hz] at hd; exact absurd hd (by decide)
  · rw [hd, Bool.cond_true] at h
    have no : ∀ i, b.nb.testBit i = true → b'.nb.testBit i = true → False := fun i a1 a2 => by
      have : (b.nb &&& b'.nb).testBit i = true := by rw [Nat.testBit_and, a1, a2]; rfl
      rw [dj_spec hd] at this; simp at this
    refine ⟨fun i a1 a2 => (no i a1 a2).elim, fun i a1 a2 => (no i a1 a2).elim, fun _ j hj k hk nj nk => ?_⟩
    refine le1_spec h ((rst_spec hj).2 ?_) ((rst_spec hk).2 ?_) <;> rw [← Bool.not_eq_true]
    exacts [fun g => nj (uni_spec g), fun g => nk (uni_spec g)]

end OnePair
