import Mathlib

/-! # Choices from short lists: the check

The rows of the table of math-model 041f, section 1, that need no geometry.  A *shape* has points `0, …, n-1`, edges `B` that are always
there (code `a + 32 b`), intervals `L` of points from each of which one point is to be chosen, and intervals `X` such that a point outside
is joined to at most two points of the interval.  A lemma `j` is a list of further edges, stored in `db j`; it says: every graph without a
four-cycle of this shape which contains these edges has a choice of pairwise not joined points.  `nodeOk` checks that lemma `j` follows
from lemmas with smaller numbers, used up to a symmetry.  Nothing outside this file is trusted: the certificates come from
`search/memo2.cpp`.  The method and parts of the proofs are those of `ForcedOne/Pairs.lean` (M40). -/

set_option linter.deprecated false

namespace ThreeExtraEnds.Rows

structure Shape where
  n : ℕ
  B : List ℕ
  L : List (ℕ × ℕ)
  X : List (ℕ × ℕ)

/-- `a` lies in the interval. -/
def isIn (m : ℕ × ℕ) (a : ℕ) : Bool := Nat.ble m.1 a && Nat.blt a m.2
def pts (m : ℕ × ℕ) : List ℕ := List.range' m.1 (Nat.sub m.2 m.1)
def ca (c : ℕ) : ℕ := Nat.land c 31
def cb (c : ℕ) : ℕ := Nat.shiftRight c 5

/-- The graphs considered. -/
structure Gr (sh : Shape) (g : ℕ → ℕ → Prop) : Prop where
  symm : ∀ a b, g a b → g b a
  irr : ∀ a, ¬g a a
  lt : ∀ a b, g a b → a < sh.n
  sq : ∀ a b c d, a ≠ c → b ≠ d → g a b → g b c → g c d → ¬g d a
  base : ∀ c ∈ sh.B, g (ca c) (cb c)
  cap : ∀ m ∈ sh.X, ∀ a, isIn m a = false → ∀ x y z, isIn m x = true → isIn m y = true → isIn m z = true → x ≠ y → x ≠ z → y ≠ z →
    g a x → g a y → ¬g a z

/-- A choice. -/
def Sol (sh : Shape) (g : ℕ → ℕ → Prop) : Prop :=
  ∃ s : ℕ → Prop, (∀ a b, s a → s b → ¬g a b) ∧ ∀ l ∈ sh.L, ∃ a, isIn l a = true ∧ s a

/-! ### The program -/

/-- The digits to base 1024, up to the first 0. -/
def digits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => bif Nat.beq n 0 then [] else Nat.land n 1023 :: digits f (Nat.shiftRight n 10)
def pos (i j : ℕ) : ℕ := Nat.add (Nat.mul 32 i) j
def bit (P i j : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight P (pos i j)) 1) 1
def dot (i j : ℕ) : ℕ := Nat.shiftLeft 1 (pos i j)
def put (P i j : ℕ) : ℕ := Nat.lor P (Nat.lor (dot i j) (dot j i))
def mat (E : List ℕ) : ℕ := E.foldl (fun P c => put P (ca c) (cb c)) 0
def row (Q a : ℕ) : ℕ := Nat.land (Nat.shiftRight Q (Nat.mul 32 a)) 4294967295
/-- The product of the matrix of `E` and `Q`. -/
def mul (E : List ℕ) (Q : ℕ) : ℕ :=
  E.foldl (fun A c => Nat.lor A (Nat.lor (Nat.shiftLeft (row Q (cb c)) (Nat.mul 32 (ca c)))
    (Nat.shiftLeft (row Q (ca c)) (Nat.mul 32 (cb c))))) 0

/-- `W`: walks of length three.  The edge would close a four-cycle. -/
def refused (P W : ℕ) (e : ℕ × ℕ) : Bool := bit W e.1 e.2 && !bit P e.1 e.2
/-- `a` is already joined to two points of the interval of `x`. -/
def full (sh : Shape) (P a x : ℕ) : Bool :=
  sh.X.any fun m => isIn m x && !isIn m a && !bit P a x && Nat.blt 1 ((pts m).filter (bit P a)).length
def no (sh : Shape) (P W : ℕ) (e : ℕ × ℕ) : Bool := refused P W e || full sh P e.1 e.2 || full sh P e.2 e.1

def img (r i : ℕ) : ℕ := Nat.land (Nat.shiftRight r (Nat.mul 5 i)) 31
def same (p q : Bool) : Bool := bif p then q else !q
def isPerm (n r : ℕ) : Bool :=
  Nat.beq ((List.range n).foldl (fun m i => Nat.lor m (Nat.shiftLeft 1 (img r i))) 0) (Nat.sub (Nat.pow 2 n) 1)
/-- `r` is a symmetry of the shape. -/
def isSym (sh : Shape) (r : ℕ) : Bool :=
  isPerm sh.n r && sh.B.all (fun c => Nat.blt (ca c) sh.n && Nat.blt (cb c) sh.n && bit (mat sh.B) (img r (ca c)) (img r (cb c))) &&
    sh.L.all (fun l => sh.L.any fun l' => Nat.ble l'.2 sh.n && (pts l').all fun a => isIn l (img r a)) &&
    sh.X.all fun m => sh.X.any fun m' => (List.range sh.n).all fun a => same (isIn m a) (isIn m' (img r a))
def digOk (n C r : ℕ) (l : List ℕ) : Bool := l.all fun c => Nat.blt (ca c) n && Nat.blt (cb c) n && bit C (img r (ca c)) (img r (cb c))
/-- `r = 8192 i + k`: lemma `i`, symmetry `k`. -/
def refOk (sh : Shape) (db pt : ℕ → ℕ) (N j C r : ℕ) : Bool :=
  Nat.blt (Nat.shiftRight r 13) j && Nat.blt (Nat.land r 8191) N &&
    digOk sh.n C (pt (Nat.land r 8191)) (digits 24 (db (Nat.shiftRight r 13)))
def go (sh : Shape) (db pt : ℕ → ℕ) (N j P W : ℕ) : List (ℕ × ℕ) → List ℕ → Bool
  | [], _ => true
  | e :: os, rs => bif no sh P W e then go sh db pt N j P W os rs else
      match rs with
      | [] => false
      | r :: rs => refOk sh db pt N j (put P e.1 e.2) r && go sh db pt N j P W os rs

def pairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: l => l.map (fun b => (a, b)) ++ pairs l
def fits : List ℕ → List (ℕ × ℕ) → Bool
  | [], [] => true
  | a :: s, l :: L => isIn l a && fits s L
  | _, _ => false

def nodeOk (sh : Shape) (db pt : ℕ → ℕ) (N j : ℕ) (n : List ℕ × List ℕ) : Bool :=
  let E := sh.B ++ digits 24 (db j)
  let P := mat E
  let W := mul E (mul E P)
  fits n.1 sh.L && go sh db pt N j P W (pairs n.1) n.2

def chunkOk (sh : Shape) (db pt : ℕ → ℕ) (N : ℕ) : ℕ → List (List ℕ × List ℕ) → Bool
  | _, [] => true
  | j, n :: l => nodeOk sh db pt N j n && chunkOk sh db pt N (Nat.succ j) l

/-! ### Soundness -/

def Inside (g : ℕ → ℕ → Prop) (P : ℕ) : Prop := ∀ i < 32, ∀ j < 32, bit P i j = true → g i j
def Holds (sh : Shape) (db : ℕ → ℕ) (j : ℕ) : Prop :=
  ∀ g, Gr sh g → (∀ c ∈ digits 24 (db j), g (ca c) (cb c)) → Sol sh g

variable {sh : Shape} {g : ℕ → ℕ → Prop} {db pt : ℕ → ℕ} {N : ℕ}

lemma bit_iff {P i j : ℕ} : bit P i j = P.testBit (32 * i + j) := by
  rw [Bool.eq_iff_iff, Nat.testBit_eq_decide_div_mod_eq]
  simp only [bit, pos, Nat.beq_eq, decide_eq_true_eq, Nat.add_eq, Nat.mul_eq]
  rw [show ∀ a b, Nat.land a b = a &&& b from fun _ _ => rfl, Nat.and_one_is_mod,
    show ∀ a b, Nat.shiftRight a b = a >>> b from fun _ _ => rfl, Nat.shiftRight_eq_div_pow]

lemma bit_lor {P Q i j : ℕ} : bit (Nat.lor P Q) i j = (bit P i j || bit Q i j) := by
  simp only [bit_iff]; exact Nat.testBit_or ..

lemma bit_dot {i j a b : ℕ} (hj : j < 32) (hb : b < 32) : bit (dot a b) i j = true ↔ i = a ∧ j = b := by
  rw [bit_iff, show dot a b = 1 <<< (32 * a + b) from rfl, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq]
  omega

lemma bit_put {P a b i j : ℕ} (hj : j < 32) (ha : a < 32) (hb : b < 32) :
    bit (put P a b) i j = true ↔ bit P i j = true ∨ (i = a ∧ j = b) ∨ i = b ∧ j = a := by
  rw [put, bit_lor, bit_lor, Bool.or_eq_true, Bool.or_eq_true, bit_dot hj hb, bit_dot hj ha]

lemma bit_zero {i j : ℕ} : bit 0 i j = false := by rw [bit_iff, Nat.zero_testBit]

lemma mat_iff {i j : ℕ} (hj : j < 32) : ∀ {E : List ℕ} {P : ℕ}, (∀ c ∈ E, ca c < 32 ∧ cb c < 32) →
    (bit (E.foldl (fun P c => put P (ca c) (cb c)) P) i j = true ↔
      bit P i j = true ∨ ∃ c ∈ E, (i = ca c ∧ j = cb c) ∨ i = cb c ∧ j = ca c)
  | [], P, _ => by simp
  | c :: E, P, h => by
    rw [List.foldl_cons, mat_iff hj fun c hc => h c (List.mem_cons_of_mem _ hc),
      bit_put hj (h c List.mem_cons_self).1 (h c List.mem_cons_self).2]
    simp only [List.mem_cons, exists_eq_or_imp]; exact or_assoc

lemma bit_row {Q a b i j : ℕ} (hj : j < 32) (h : bit (Nat.shiftLeft (row Q a) (Nat.mul 32 b)) i j = true) :
    i = b ∧ bit Q a j = true := by
  rw [bit_iff] at h ⊢
  rw [show Nat.shiftLeft (row Q a) (Nat.mul 32 b) = ((Q >>> (32 * a)) &&& 4294967295) <<< (32 * b) from rfl,
    Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_and, Bool.and_eq_true,
    Nat.testBit_shiftRight, show 4294967295 = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have : i = b := by omega
  subst this
  exact ⟨rfl, by rwa [show 32 * i + j - 32 * i = j by omega] at h2⟩

lemma mul_imp {Q i j : ℕ} (hj : j < 32) : ∀ {E : List ℕ} {A : ℕ},
    bit (E.foldl (fun A c => Nat.lor A (Nat.lor (Nat.shiftLeft (row Q (cb c)) (Nat.mul 32 (ca c)))
      (Nat.shiftLeft (row Q (ca c)) (Nat.mul 32 (cb c))))) A) i j = true → bit A i j = true ∨
      ∃ c ∈ E, (i = ca c ∧ bit Q (cb c) j = true) ∨ i = cb c ∧ bit Q (ca c) j = true
  | [], A, h => Or.inl h
  | c :: E, A, h => by
    rw [List.foldl_cons] at h
    rcases mul_imp hj h with h | ⟨c', hc', h⟩
    · rw [bit_lor, bit_lor, Bool.or_eq_true, Bool.or_eq_true] at h
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr ⟨c, List.mem_cons_self, Or.inl (bit_row hj h)⟩
      · exact Or.inr ⟨c, List.mem_cons_self, Or.inr (bit_row hj h)⟩
    · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', h⟩

section
variable (hn : sh.n ≤ 32) (hg : Gr sh g) {E : List ℕ} (hE : ∀ c ∈ E, g (ca c) (cb c))
include hn hg hE

lemma codes_lt : ∀ c ∈ E, ca c < 32 ∧ cb c < 32 := fun c hc => ⟨(hg.lt _ _ (hE c hc)).trans_le hn, (hg.lt _ _ (hg.symm _ _ (hE c hc))).trans_le hn⟩

lemma mat_inside : Inside g (mat E) := by
  intro i _ j hj h
  rcases (mat_iff hj (codes_lt hn hg hE)).1 h with h | ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [bit_zero] at h; cases h
  · exact hE c hc
  · exact hg.symm _ _ (hE c hc)

/-- A refused edge would close a four-cycle. -/
lemma refused_sound {i j : ℕ} (hj : j < 32) (h : refused (mat E) (mul E (mul E (mat E))) (i, j) = true) :
    ¬g i j := by
  intro gij
  simp only [refused, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2⟩ := h
  have nb : ∀ {i Q}, bit (mul E Q) i j = true → ∃ a, a < 32 ∧ g i a ∧ bit Q a j = true ∧
      ∀ k < 32, a = k → bit (mat E) i k = true := by
    intro i Q h
    rcases mul_imp hj h with h' | ⟨c, hc, ⟨rfl, h'⟩ | ⟨rfl, h'⟩⟩
    · rw [bit_zero] at h'; cases h'
    · refine ⟨_, (codes_lt hn hg hE c hc).2, hE c hc, h', ?_⟩
      rintro k hk rfl
      exact (mat_iff hk (codes_lt hn hg hE)).2 (Or.inr ⟨c, hc, Or.inl ⟨rfl, rfl⟩⟩)
    · refine ⟨_, (codes_lt hn hg hE c hc).1, hg.symm _ _ (hE c hc), h', ?_⟩
      rintro k hk rfl
      exact (mat_iff hk (codes_lt hn hg hE)).2 (Or.inr ⟨c, hc, Or.inr ⟨rfl, rfl⟩⟩)
  obtain ⟨a, ha, ia, h1, k1⟩ := nb h1
  obtain ⟨b, hb, ab, h1, -⟩ := nb h1
  have bj := mat_inside hn hg hE b hb j hj h1
  refine hg.sq i a b j ?_ ?_ ia ab bj (hg.symm _ _ gij)
  · rintro rfl; rw [h1] at h2; cases h2
  · intro e; rw [k1 j hj e] at h2; cases h2
end

lemma put_inside (hn : sh.n ≤ 32) (hg : Gr sh g) {P a b : ℕ} (h : Inside g P) (hab : g a b) : Inside g (put P a b) := by
  intro i hi j hj h'
  rcases (bit_put hj ((hg.lt _ _ hab).trans_le hn) ((hg.lt _ _ (hg.symm _ _ hab)).trans_le hn)).1 h' with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h i hi j hj h', hab, hg.symm _ _ hab]


lemma fold_mem {r x : ℕ} : ∀ {l : List ℕ} {m : ℕ},
    (l.foldl (fun m i => Nat.lor m (Nat.shiftLeft 1 (img r i))) m).testBit x = true →
      m.testBit x = true ∨ ∃ i ∈ l, img r i = x
  | [], _, h => Or.inl h
  | i :: l, m, h => by
    rw [List.foldl_cons] at h
    rcases fold_mem h with h | ⟨k, hk, h⟩
    · rw [show Nat.lor m (Nat.shiftLeft 1 (img r i)) = m ||| 1 <<< img r i from rfl, Nat.testBit_or,
        Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at h
      exact h.imp id fun h => ⟨i, List.mem_cons_self, h⟩
    · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, h⟩

/-- What `isPerm` gives. -/
lemma isPerm_sound {n r : ℕ} (h : isPerm n r = true) : (∀ x < n, ∃ i < n, img r i = x) ∧
    (∀ i < n, img r i < n) ∧ ∀ i < n, ∀ j < n, img r i = img r j → i = j := by
  simp only [isPerm, Nat.beq_eq] at h
  have sur : ∀ x < n, ∃ i < n, img r i = x := by
    intro x hx
    have : (2 ^ n - 1 : ℕ).testBit x = true := by rw [Nat.testBit_two_pow_sub_one]; simpa using hx
    rw [show 2 ^ n - 1 = Nat.sub (Nat.pow 2 n) 1 from rfl, ← h] at this
    rcases fold_mem this with h | ⟨i, hi, h⟩
    · simp at h
    · exact ⟨i, List.mem_range.1 hi, h⟩
  have hs : Finset.range n ⊆ (Finset.range n).image (img r) := by
    intro x hx
    obtain ⟨i, hi, e⟩ := sur x (Finset.mem_range.1 hx)
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, e⟩
  have hc : ((Finset.range n).image (img r)).card = (Finset.range n).card :=
    le_antisymm Finset.card_image_le (Finset.card_le_card hs)
  have he := Finset.eq_of_subset_of_card_le hs hc.le
  have hi := Finset.card_image_iff.1 hc
  refine ⟨sur, fun i hi => ?_, fun i hi' j hj e => hi (by simpa using hi') (by simpa using hj) e⟩
  rw [← Finset.mem_range, he]; exact Finset.mem_image_of_mem _ (Finset.mem_range.2 hi)

lemma isIn_iff {m : ℕ × ℕ} {a : ℕ} : isIn m a = true ↔ m.1 ≤ a ∧ a < m.2 := by
  simp only [isIn, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]

lemma mem_pts {m : ℕ × ℕ} {a : ℕ} : a ∈ pts m ↔ isIn m a = true := by
  rw [isIn_iff, pts, List.mem_range'_1, show Nat.sub m.2 m.1 = m.2 - m.1 from rfl]
  omega

/-- Pulling back along a symmetry. -/
lemma refOk_sound (hn : sh.n ≤ 32) (hS : ∀ k < N, isSym sh (pt k) = true) (hg : Gr sh g) {j C r : ℕ} (hC : Inside g C) (ih : ∀ i < j, Holds sh db i)
    (h : refOk sh db pt N j C r = true) : Sol sh g := by
  simp only [refOk, digOk, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at h
  obtain ⟨⟨h1, hk⟩, h3⟩ := h
  have h := hS _ hk
  generalize pt (Nat.land r 8191) = u at h h3
  simp only [isSym, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, List.any_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨h2, hB⟩, hL⟩, hX⟩ := h
  obtain ⟨sur, lt, inj⟩ := isPerm_sound h2
  let g' : ℕ → ℕ → Prop := fun a b => a < sh.n ∧ b < sh.n ∧ g (img u a) (img u b)
  have tr : ∀ {c}, ((ca c < sh.n ∧ cb c < sh.n) ∧ bit C (img u (ca c)) (img u (cb c)) = true) → g' (ca c) (cb c) := fun h =>
    ⟨h.1.1, h.1.2, hC _ ((lt _ h.1.1).trans_le hn) _ ((lt _ h.1.2).trans_le hn) h.2⟩
  have hg' : Gr sh g' := by
    refine ⟨fun a b h => ⟨h.2.1, h.1, hg.symm _ _ h.2.2⟩, fun a h => hg.irr _ h.2.2, fun a b h => h.1, ?_, fun c hc => ⟨(hB c hc).1.1, (hB c hc).1.2, mat_inside hn hg hg.base _ ((lt _ (hB c hc).1.1).trans_le hn) _
        ((lt _ (hB c hc).1.2).trans_le hn) (hB c hc).2⟩, ?_⟩
    · intro a b c d hac hbd h1 h2 h3 h4
      exact hg.sq _ _ _ _ (fun e => hac (inj _ h1.1 _ h2.2.1 e)) (fun e => hbd (inj _ h1.2.1 _ h3.2.1 e))
        h1.2.2 h2.2.2 h3.2.2 h4.2.2
    · intro m hm a ha x y z hx hy hz n1 n2 n3 g1 g2 g3
      obtain ⟨m', hm', hall⟩ := hX m hm
      have key : ∀ a < sh.n, isIn m a = isIn m' (img u a) := fun a ha => by
        have := hall a (List.mem_range.2 ha)
        revert this
        cases isIn m a <;> cases isIn m' (img u a) <;> simp [same]
      exact hg.cap m' hm' (img u a) (by rw [← key a g1.1]; exact ha) (img u x) (img u y) (img u z) (by rw [← key x g1.2.1]; exact hx)
        (by rw [← key y g2.2.1]; exact hy) (by rw [← key z g3.2.1]; exact hz) (fun e => n1 (inj _ g1.2.1 _ g2.2.1 e))
        (fun e => n2 (inj _ g1.2.1 _ g3.2.1 e)) (fun e => n3 (inj _ g2.2.1 _ g3.2.1 e)) g1.2.2 g2.2.2 g3.2.2
  obtain ⟨s, s1, s2⟩ := ih _ h1 g' hg' fun c hc => tr (h3 c hc)
  refine ⟨fun x => ∃ i < sh.n, img u i = x ∧ s i, ?_, ?_⟩
  · rintro _ _ ⟨i, hi, rfl, si⟩ ⟨i', hi', rfl, si'⟩ h
    exact s1 i i' si si' ⟨hi, hi', h⟩
  · intro l hl
    obtain ⟨l', hl', hle, hall⟩ := hL l hl
    obtain ⟨a, ha, sa⟩ := s2 l' hl'
    exact ⟨img u a, hall a (mem_pts.2 ha), a, (isIn_iff.1 ha).2.trans_le hle, rfl, sa⟩

lemma full_sound (hg : Gr sh g) {P a x : ℕ} (hn : sh.n ≤ 32) (hX : ∀ m ∈ sh.X, m.2 ≤ sh.n) (hP : Inside g P) (h : full sh P a x = true) :
    ¬g a x := fun gax => by
  simp only [full, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at h
  obtain ⟨m, hm, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have nd : ((pts m).filter (bit P a)).Nodup := (List.nodup_range').filter _
  obtain ⟨y, z, l, e⟩ : ∃ y z l, (pts m).filter (bit P a) = y :: z :: l := by
    match hl : (pts m).filter (bit P a) with
    | [] => rw [hl] at h4; simp at h4
    | [y] => rw [hl] at h4; simp at h4
    | y :: z :: l => exact ⟨y, z, l, rfl⟩
  have hy : y ∈ (pts m).filter (bit P a) := by rw [e]; simp
  have hz : z ∈ (pts m).filter (bit P a) := by rw [e]; simp
  have hyz : y ≠ z := by rw [e] at nd; intro h; subst h; simp at nd
  obtain ⟨y1, y2⟩ := List.mem_filter.1 hy
  obtain ⟨z1, z2⟩ := List.mem_filter.1 hz
  have lt : ∀ {y}, y ∈ pts m → y < 32 := fun hy => ((isIn_iff.1 (mem_pts.1 hy)).2.trans_le (hX m hm)).trans_le hn
  have ha := (hg.lt _ _ gax).trans_le hn
  exact hg.cap m hm a h2 x y z h1 (mem_pts.1 y1) (mem_pts.1 z1) (fun e => by rw [e, y2] at h3; cases h3)
    (fun e => by rw [e, z2] at h3; cases h3) hyz gax (hP a ha y (lt y1) y2) (hP a ha z (lt z1) z2)

lemma go_sound (hn : sh.n ≤ 32) (hS : ∀ k < N, isSym sh (pt k) = true) (hX : ∀ m ∈ sh.X, m.2 ≤ sh.n) (hg : Gr sh g) {j : ℕ} {E : List ℕ} (hE : ∀ c ∈ E, g (ca c) (cb c))
    (ih : ∀ i < j, Holds sh db i) :
    ∀ {os : List (ℕ × ℕ)} {rs : List ℕ}, go sh db pt N j (mat E) (mul E (mul E (mat E))) os rs = true → ∀ e ∈ os, g e.1 e.2 → Sol sh g
  | [], _, _, o, ho, _ => by cases ho
  | o' :: os, rs, h, o, ho, hgo => by
    unfold go at h; rw [cond_eq_ite] at h
    split_ifs at h with hr
    · rcases List.mem_cons.1 ho with rfl | ho
      · simp only [no, Bool.or_eq_true] at hr
        rcases hr with (hr | hr) | hr
        · exact absurd hgo (refused_sound hn hg hE ((hg.lt _ _ (hg.symm _ _ hgo)).trans_le hn) hr)
        · exact absurd hgo (full_sound hg hn hX (mat_inside hn hg hE) hr)
        · exact absurd (hg.symm _ _ hgo) (full_sound hg hn hX (mat_inside hn hg hE) hr)
      · exact go_sound hn hS hX hg hE ih h o ho hgo
    · cases rs with
      | nil => cases h
      | cons r rs =>
        simp only [Bool.and_eq_true] at h
        rcases List.mem_cons.1 ho with rfl | ho
        · exact refOk_sound hn hS hg (put_inside hn hg (mat_inside hn hg hE) hgo) ih h.1
        · exact go_sound hn hS hX hg hE ih h.2 o ho hgo

lemma mem_pairs : ∀ {l : List ℕ} {a b : ℕ}, a ∈ l → b ∈ l → a ≠ b → (a, b) ∈ pairs l ∨ (b, a) ∈ pairs l
  | [], _, _, h, _, _ => by cases h
  | c :: l, a, b, ha, hb, hab => by
    simp only [pairs, List.mem_append, List.mem_map]
    rcases List.mem_cons.1 ha with rfl | ha'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact absurd rfl hab
      · exact Or.inl (Or.inl ⟨b, hb', rfl⟩)
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact Or.inr (Or.inl ⟨a, ha', rfl⟩)
      · exact (mem_pairs ha' hb' hab).imp Or.inr Or.inr

lemma fits_sound : ∀ {s : List ℕ} {L : List (ℕ × ℕ)}, fits s L = true → ∀ l ∈ L, ∃ a, isIn l a = true ∧ a ∈ s
  | [], [], _, l, hl => by cases hl
  | a :: s, l' :: L, h, l, hl => by
    simp only [fits, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hl with rfl | hl
    · exact ⟨a, h.1, List.mem_cons_self⟩
    · obtain ⟨b, h1, h2⟩ := fits_sound h.2 l hl
      exact ⟨b, h1, List.mem_cons_of_mem _ h2⟩
  | [], _ :: _, h, _, _ => by simp [fits] at h
  | _ :: _, [], h, _, _ => by simp [fits] at h

/-- **One lemma from the earlier ones.** -/
theorem nodeOk_sound (hn : sh.n ≤ 32) (hS : ∀ k < N, isSym sh (pt k) = true) (hX : ∀ m ∈ sh.X, m.2 ≤ sh.n) {j : ℕ} {n : List ℕ × List ℕ} (h : nodeOk sh db pt N j n = true)
    (ih : ∀ i < j, Holds sh db i) : Holds sh db j := by
  intro g hg hE
  simp only [nodeOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hE' : ∀ c ∈ sh.B ++ digits 24 (db j), g (ca c) (cb c) := fun c hc => (List.mem_append.1 hc).elim (hg.base c) (hE c)
  by_cases e : ∃ a ∈ n.1, ∃ b ∈ n.1, g a b
  · obtain ⟨a, ha, b, hb, gab⟩ := e
    have hab : a ≠ b := by rintro rfl; exact hg.irr _ gab
    rcases mem_pairs ha hb hab with h | h
    · exact go_sound hn hS hX hg hE' ih h2 _ h gab
    · exact go_sound hn hS hX hg hE' ih h2 _ h (hg.symm _ _ gab)
  · push Not at e
    exact ⟨fun a => a ∈ n.1, fun a b ha hb => e a ha b hb, fun l hl => fits_sound h1 l hl⟩

theorem chunk_sound (hn : sh.n ≤ 32) (hS : ∀ k < N, isSym sh (pt k) = true) (hX : ∀ m ∈ sh.X, m.2 ≤ sh.n) : ∀ {l : List (List ℕ × List ℕ)} {a : ℕ}, chunkOk sh db pt N a l = true →
    (∀ i < a, Holds sh db i) → ∀ i < a + l.length, Holds sh db i
  | [], _, _, ih, i, hi => ih i (by simpa using hi)
  | n :: l, a, h, ih, i, hi => by
    simp only [chunkOk, Bool.and_eq_true] at h
    refine chunk_sound hn hS hX h.2 (fun i hi => ?_) i (by rw [List.length_cons] at hi; simp only [Nat.succ_eq_add_one]; omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    exacts [ih i hi, nodeOk_sound hn hS hX h.1 ih]

end ThreeExtraEnds.Rows
