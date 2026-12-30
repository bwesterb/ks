import Mathlib

/-! # The check of the graph statement at five mistakes

Points `0, …, 10`, pairs `2k, 2k+1` for `k < 5`.  A lemma `j` is a list of edges (code `a + 16 b`), stored in `db j`; it says:
every graph without a four-cycle in which each of the points `0, …, 9` lies in a triangle and which contains these edges has a
good set.  `nodeOk` checks that lemma `j` follows from lemmas with smaller numbers, used up to a symmetry of the pairs.
Nothing outside this file is trusted: the certificates come from `num/five3.cpp`. -/

namespace ForcedOne.Pairs

/-- The graphs considered. -/
structure Gr (g : ℕ → ℕ → Prop) : Prop where
  symm : ∀ a b, g a b → g b a
  irr : ∀ a, ¬g a a
  lt : ∀ a b, g a b → a < 11
  sq : ∀ a b c d, a ≠ c → b ≠ d → g a b → g b c → g c d → ¬g d a
  cov : ∀ a < 10, ∃ b c, g a b ∧ g b c ∧ g a c

/-- A set without an edge that meets every triangle and contains none of the five pairs. -/
def Sol (g : ℕ → ℕ → Prop) : Prop :=
  ∃ s : ℕ → Prop, (∀ a b, s a → s b → ¬g a b) ∧ (∀ a b c, g a b → g b c → g a c → s a ∨ s b ∨ s c) ∧
    ∀ k < 5, ¬(s (2 * k) ∧ s (2 * k + 1))

/-! ### The program -/

def ca (c : ℕ) : ℕ := Nat.land c 15
def cb (c : ℕ) : ℕ := Nat.shiftRight c 4
/-- The digits to base 256, up to the first 0. -/
def digits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => bif Nat.beq n 0 then [] else Nat.land n 255 :: digits f (Nat.shiftRight n 8)
def pos (i j : ℕ) : ℕ := Nat.add (Nat.mul 11 i) j
def bit (P i j : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight P (pos i j)) 1) 1
def dot (i j : ℕ) : ℕ := Nat.shiftLeft 1 (pos i j)
def put (P i j : ℕ) : ℕ := Nat.lor P (Nat.lor (dot i j) (dot j i))
def mat (E : List ℕ) : ℕ := E.foldl (fun P c => put P (ca c) (cb c)) 0
def row (Q a : ℕ) : ℕ := Nat.land (Nat.shiftRight Q (Nat.mul 11 a)) 2047
/-- The product of the matrix of `E` and `Q`. -/
def mul (E : List ℕ) (Q : ℕ) : ℕ :=
  E.foldl (fun A c => Nat.lor A (Nat.lor (Nat.shiftLeft (row Q (cb c)) (Nat.mul 11 (ca c)))
    (Nat.shiftLeft (row Q (ca c)) (Nat.mul 11 (cb c))))) 0

/-- `W`: walks of length three.  The edge would close a four-cycle. -/
def refused (P W : ℕ) (e : ℕ × ℕ) : Bool := bit W e.1 e.2 && !bit P e.1 e.2

def img (r i : ℕ) : ℕ := Nat.land (Nat.shiftRight r (Nat.mul 4 i)) 15
def ten : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
def isPerm (r : ℕ) : Bool :=
  Nat.beq (ten.foldl (fun m i => Nat.lor m (Nat.shiftLeft 1 (img r i))) 0) 2047 && Nat.beq (img r 10) 10 &&
    [0, 1, 2, 3, 4].all fun k => Nat.beq (img r (2 * k + 1)) (Nat.xor (img r (2 * k)) 1)
def refOk (db : ℕ → ℕ) (j C r : ℕ) : Bool :=
  Nat.blt (Nat.shiftRight r 44) j && isPerm r &&
    (digits 18 (db (Nat.shiftRight r 44))).all fun c =>
      Nat.blt (ca c) 11 && Nat.blt (cb c) 11 && bit C (img r (ca c)) (img r (cb c))
def go (db : ℕ → ℕ) (j P W : ℕ) : List (List (ℕ × ℕ)) → List ℕ → Bool
  | [], _ => true
  | o :: os, rs => bif o.any (refused P W) then go db j P W os rs else
      match rs with
      | [] => false
      | r :: rs => refOk db j (o.foldl (fun C e => put C e.1 e.2) P) r && go db j P W os rs

def pairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: l => l.map (fun b => (a, b)) ++ pairs l
def triples : List ℕ → List (List (ℕ × ℕ))
  | [] => []
  | a :: l => (pairs l).map (fun q => [(a, q.1), (a, q.2), (q.1, q.2)]) ++ triples l
def memb (s i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight s i) 1) 1

def isSquare : List ℕ → Bool
  | [x, y, z, w] => Nat.beq (cb x) (ca y) && Nat.beq (cb y) (ca z) && Nat.beq (cb z) (ca w) && Nat.beq (cb w) (ca x) &&
      !Nat.beq (ca x) (ca z) && !Nat.beq (ca y) (ca w)
  | _ => false

def nodeOk (db : ℕ → ℕ) (j : ℕ) (n : ℕ × List ℕ) : Bool :=
  let E := digits 18 (db j)
  bif Nat.beq n.1 10 then isSquare E else
    let P := mat E
    let W := mul E (mul E P)
    bif Nat.blt n.1 10 then
      go db j P W ((pairs (ten.filter fun b => !Nat.beq b n.1)).map
        fun q => [(n.1, q.1), (n.1, q.2), (q.1, q.2)]) n.2
    else
      let s := Nat.sub n.1 11
      ([0, 1, 2, 3, 4].all fun k => !(memb s (2 * k) && memb s (2 * k + 1))) && Nat.blt s 2048 &&
      go db j P W ((pairs (ten.filter (memb s))).map (fun q => [q]) ++ triples (ten.filter fun i => !memb s i)) n.2

def chunkOk (db : ℕ → ℕ) : ℕ → List (ℕ × List ℕ) → Bool
  | _, [] => true
  | j, n :: l => nodeOk db j n && chunkOk db (Nat.succ j) l

/-! ### Soundness -/

def Inside (g : ℕ → ℕ → Prop) (P : ℕ) : Prop := ∀ i < 11, ∀ j < 11, bit P i j = true → g i j
def Holds (db : ℕ → ℕ) (j : ℕ) : Prop :=
  ∀ g, Gr g → (∀ c ∈ digits 18 (db j), g (ca c) (cb c)) → Sol g

variable {g : ℕ → ℕ → Prop} {db : ℕ → ℕ}

lemma bit_iff {P i j : ℕ} : bit P i j = P.testBit (11 * i + j) := by
  rw [Bool.eq_iff_iff, Nat.testBit_eq_decide_div_mod_eq]
  simp only [bit, pos, Nat.beq_eq, decide_eq_true_eq, Nat.add_eq, Nat.mul_eq]
  rw [show ∀ a b, Nat.land a b = a &&& b from fun _ _ => rfl, Nat.and_one_is_mod,
    show ∀ a b, Nat.shiftRight a b = a >>> b from fun _ _ => rfl, Nat.shiftRight_eq_div_pow]

lemma bit_lor {P Q i j : ℕ} : bit (Nat.lor P Q) i j = (bit P i j || bit Q i j) := by
  simp only [bit_iff]; exact Nat.testBit_or ..

lemma bit_dot {i j a b : ℕ} (hj : j < 11) (hb : b < 11) : bit (dot a b) i j = true ↔ i = a ∧ j = b := by
  rw [bit_iff, show dot a b = 1 <<< (11 * a + b) from rfl, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq]
  omega

lemma bit_put {P a b i j : ℕ} (hj : j < 11) (ha : a < 11) (hb : b < 11) :
    bit (put P a b) i j = true ↔ bit P i j = true ∨ (i = a ∧ j = b) ∨ i = b ∧ j = a := by
  rw [put, bit_lor, bit_lor, Bool.or_eq_true, Bool.or_eq_true, bit_dot hj hb, bit_dot hj ha]

lemma bit_zero {i j : ℕ} : bit 0 i j = false := by rw [bit_iff, Nat.zero_testBit]

lemma mat_iff {i j : ℕ} (hj : j < 11) : ∀ {E : List ℕ} {P : ℕ}, (∀ c ∈ E, ca c < 11 ∧ cb c < 11) →
    (bit (E.foldl (fun P c => put P (ca c) (cb c)) P) i j = true ↔
      bit P i j = true ∨ ∃ c ∈ E, (i = ca c ∧ j = cb c) ∨ i = cb c ∧ j = ca c)
  | [], P, _ => by simp
  | c :: E, P, h => by
    rw [List.foldl_cons, mat_iff hj fun c hc => h c (List.mem_cons_of_mem _ hc),
      bit_put hj (h c List.mem_cons_self).1 (h c List.mem_cons_self).2]
    simp only [List.mem_cons, exists_eq_or_imp]; exact or_assoc

lemma bit_row {Q a b i j : ℕ} (hj : j < 11) (h : bit (Nat.shiftLeft (row Q a) (Nat.mul 11 b)) i j = true) :
    i = b ∧ bit Q a j = true := by
  rw [bit_iff] at h ⊢
  rw [show Nat.shiftLeft (row Q a) (Nat.mul 11 b) = ((Q >>> (11 * a)) &&& 2047) <<< (11 * b) from rfl,
    Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_and, Bool.and_eq_true,
    Nat.testBit_shiftRight, show 2047 = 2 ^ 11 - 1 from rfl, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have : i = b := by omega
  subst this
  exact ⟨rfl, by rwa [show 11 * i + j - 11 * i = j by omega] at h2⟩

lemma mul_imp {Q i j : ℕ} (hj : j < 11) : ∀ {E : List ℕ} {A : ℕ},
    bit (E.foldl (fun A c => Nat.lor A (Nat.lor (Nat.shiftLeft (row Q (cb c)) (Nat.mul 11 (ca c)))
      (Nat.shiftLeft (row Q (ca c)) (Nat.mul 11 (cb c))))) A) i j = true → bit A i j = true ∨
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
variable (hg : Gr g) {E : List ℕ} (hE : ∀ c ∈ E, g (ca c) (cb c))
include hg hE

lemma codes_lt : ∀ c ∈ E, ca c < 11 ∧ cb c < 11 := fun c hc => ⟨hg.lt _ _ (hE c hc), hg.lt _ _ (hg.symm _ _ (hE c hc))⟩

lemma mat_inside : Inside g (mat E) := by
  intro i _ j hj h
  rcases (mat_iff hj (codes_lt hg hE)).1 h with h | ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [bit_zero] at h; cases h
  · exact hE c hc
  · exact hg.symm _ _ (hE c hc)

/-- A refused edge would close a four-cycle. -/
lemma refused_sound {i j : ℕ} (hj : j < 11) (h : refused (mat E) (mul E (mul E (mat E))) (i, j) = true) :
    ¬g i j := by
  intro gij
  simp only [refused, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2⟩ := h
  have nb : ∀ {i Q}, bit (mul E Q) i j = true → ∃ a, a < 11 ∧ g i a ∧ bit Q a j = true ∧
      ∀ k < 11, a = k → bit (mat E) i k = true := by
    intro i Q h
    rcases mul_imp hj h with h' | ⟨c, hc, ⟨rfl, h'⟩ | ⟨rfl, h'⟩⟩
    · rw [bit_zero] at h'; cases h'
    · refine ⟨_, (codes_lt hg hE c hc).2, hE c hc, h', ?_⟩
      rintro k hk rfl
      exact (mat_iff hk (codes_lt hg hE)).2 (Or.inr ⟨c, hc, Or.inl ⟨rfl, rfl⟩⟩)
    · refine ⟨_, (codes_lt hg hE c hc).1, hg.symm _ _ (hE c hc), h', ?_⟩
      rintro k hk rfl
      exact (mat_iff hk (codes_lt hg hE)).2 (Or.inr ⟨c, hc, Or.inr ⟨rfl, rfl⟩⟩)
  obtain ⟨a, ha, ia, h1, k1⟩ := nb h1
  obtain ⟨b, hb, ab, h1, -⟩ := nb h1
  have bj := mat_inside hg hE b hb j hj h1
  refine hg.sq i a b j ?_ ?_ ia ab bj (hg.symm _ _ gij)
  · rintro rfl; rw [h1] at h2; cases h2
  · intro e; rw [k1 j hj e] at h2; cases h2
end

lemma put_inside (hg : Gr g) {P a b : ℕ} (h : Inside g P) (hab : g a b) : Inside g (put P a b) := by
  intro i hi j hj h'
  rcases (bit_put hj (hg.lt _ _ hab) (hg.lt _ _ (hg.symm _ _ hab))).1 h' with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h i hi j hj h', hab, hg.symm _ _ hab]

lemma puts_inside (hg : Gr g) : ∀ {o : List (ℕ × ℕ)} {P : ℕ}, Inside g P → (∀ e ∈ o, g e.1 e.2) →
    Inside g (o.foldl (fun C e => put C e.1 e.2) P)
  | [], _, h, _ => h
  | e :: o, P, h, ho => by
    rw [List.foldl_cons]
    exact puts_inside hg (put_inside hg h (ho e List.mem_cons_self)) fun e' he => ho e' (List.mem_cons_of_mem _ he)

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

lemma mem_ten {i : ℕ} : i ∈ ten ↔ i < 11 := by
  simp only [ten, List.mem_cons, List.not_mem_nil, or_false]; omega

/-- What `isPerm` gives. -/
lemma isPerm_sound {r : ℕ} (h : isPerm r = true) : (∀ x < 11, ∃ i < 11, img r i = x) ∧
    (∀ i < 11, img r i < 11) ∧ (∀ i < 11, ∀ j < 11, img r i = img r j → i = j) ∧ img r 10 = 10 ∧
    ∀ k < 5, img r (2 * k + 1) = Nat.xor (img r (2 * k)) 1 := by
  simp only [isPerm, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have sur : ∀ x < 11, ∃ i < 11, img r i = x := by
    intro x hx
    have : (2047 : ℕ).testBit x = true := by
      rw [show 2047 = 2 ^ 11 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simpa using hx
    rw [← h1] at this
    rcases fold_mem this with h | ⟨i, hi, h⟩
    · simp at h
    · exact ⟨i, mem_ten.1 hi, h⟩
  have hs : Finset.range 11 ⊆ (Finset.range 11).image (img r) := by
    intro x hx
    obtain ⟨i, hi, e⟩ := sur x (Finset.mem_range.1 hx)
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, e⟩
  have hc : ((Finset.range 11).image (img r)).card = (Finset.range 11).card :=
    le_antisymm Finset.card_image_le (Finset.card_le_card hs)
  have he := Finset.eq_of_subset_of_card_le hs hc.le
  have hi := Finset.card_image_iff.1 hc
  refine ⟨sur, fun i hi => ?_, fun i hi' j hj e => hi (by simpa using hi') (by simpa using hj) e, h2, fun k hk =>
    h3 k ?_⟩
  · rw [← Finset.mem_range, he]; exact Finset.mem_image_of_mem _ (Finset.mem_range.2 hi)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

lemma xor_one (n : ℕ) : Nat.xor n 1 = if n % 2 = 0 then n + 1 else n - 1 := by
  change n ^^^ 1 = _
  split_ifs with h
  · exact Nat.xor_one_of_even (Nat.even_iff.2 h)
  · exact Nat.xor_one_of_odd (Nat.odd_iff.2 (by omega))

/-- Pulling back along a symmetry. -/
lemma refOk_sound (hg : Gr g) {j C r : ℕ} (hC : Inside g C) (ih : ∀ i < j, Holds db i)
    (h : refOk db j C r = true) : Sol g := by
  simp only [refOk, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨sur, lt, inj, t10, pr⟩ := isPerm_sound h2
  have pr' : ∀ i < 11, ∀ i' < 11, ∀ k < 5, img r i = 2 * k → img r i' = 2 * k + 1 →
      ∃ l < 5, (i = 2 * l ∧ i' = 2 * l + 1) ∨ i' = 2 * l ∧ i = 2 * l + 1 := by
    intro i hi i' hi' k hk e e'
    have hi10 : i ≠ 10 := by rintro rfl; omega
    have hl : i / 2 < 5 := by omega
    have q := pr (i / 2) hl
    rw [xor_one] at q
    refine ⟨i / 2, hl, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one i with p | p
    · have p1 : 2 * (i / 2) = i := by omega
      rw [p1, e, ite_eq_left (by omega)] at q
      exact Or.inl ⟨p1.symm, by rw [p1]; exact inj _ hi' _ (by omega) (by rw [e', q])⟩
    · have p1 : 2 * (i / 2) + 1 = i := by omega
      rw [p1, e] at q
      have : img r (2 * (i / 2)) = 2 * k + 1 := by split_ifs at q <;> omega
      exact Or.inr ⟨inj _ hi' _ (by omega) (by rw [e', this]), p1.symm⟩
  let g' : ℕ → ℕ → Prop := fun a b => a < 11 ∧ b < 11 ∧ g (img r a) (img r b)
  have hg' : Gr g' := by
    refine ⟨fun a b h => ⟨h.2.1, h.1, hg.symm _ _ h.2.2⟩, fun a h => hg.irr _ h.2.2, fun a b h => h.1, ?_, ?_⟩
    · intro a b c d hac hbd h1 h2 h3 h4
      exact hg.sq _ _ _ _ (fun e => hac (inj _ h1.1 _ h2.2.1 e)) (fun e => hbd (inj _ h1.2.1 _ h3.2.1 e))
        h1.2.2 h2.2.2 h3.2.2 h4.2.2
    · intro a ha
      have : img r a < 10 := by
        have := lt a (by omega)
        by_contra hn
        have := inj a (by omega) 10 (by norm_num) (by omega)
        omega
      obtain ⟨b, c, h1, h2, h3⟩ := hg.cov _ this
      obtain ⟨b', hb', rfl⟩ := sur b (hg.lt _ _ h2)
      obtain ⟨c', hc', rfl⟩ := sur c (hg.lt _ _ (hg.symm _ _ h2))
      exact ⟨b', c', ⟨by omega, hb', h1⟩, ⟨hb', hc', h2⟩, ⟨by omega, hc', h3⟩⟩
  obtain ⟨s, s1, s2, s3⟩ := ih _ h1 g' hg' fun c hc =>
    ⟨(h3 c hc).1.1, (h3 c hc).1.2, hC _ (lt _ (h3 c hc).1.1) _ (lt _ (h3 c hc).1.2) (h3 c hc).2⟩
  refine ⟨fun x => ∃ i < 11, img r i = x ∧ s i, ?_, ?_, ?_⟩
  · rintro _ _ ⟨i, hi, rfl, si⟩ ⟨i', hi', rfl, si'⟩ h
    exact s1 i i' si si' ⟨hi, hi', h⟩
  · intro a b c h1 h2 h3
    obtain ⟨a', ha', rfl⟩ := sur a (hg.lt _ _ h1)
    obtain ⟨b', hb', rfl⟩ := sur b (hg.lt _ _ h2)
    obtain ⟨c', hc', rfl⟩ := sur c (hg.lt _ _ (hg.symm _ _ h2))
    rcases s2 a' b' c' ⟨ha', hb', h1⟩ ⟨hb', hc', h2⟩ ⟨ha', hc', h3⟩ with h | h | h
    exacts [Or.inl ⟨a', ha', rfl, h⟩, Or.inr (Or.inl ⟨b', hb', rfl, h⟩), Or.inr (Or.inr ⟨c', hc', rfl, h⟩)]
  · rintro k hk ⟨⟨i, hi, e, si⟩, ⟨i', hi', e', si'⟩⟩
    obtain ⟨l, hl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := pr' i hi i' hi' k hk e e'
    exacts [s3 l hl ⟨si, si'⟩, s3 l hl ⟨si', si⟩]

lemma go_sound (hg : Gr g) {j : ℕ} {E : List ℕ} (hE : ∀ c ∈ E, g (ca c) (cb c)) (ih : ∀ i < j, Holds db i) :
    ∀ {os : List (List (ℕ × ℕ))} {rs : List ℕ}, go db j (mat E) (mul E (mul E (mat E))) os rs = true →
      ∀ o ∈ os, (∀ e ∈ o, g e.1 e.2) → Sol g
  | [], _, _, o, ho, _ => by cases ho
  | o' :: os, rs, h, o, ho, hgo => by
    unfold go at h; rw [cond_eq_ite] at h
    split_ifs at h with hr
    · rcases List.mem_cons.1 ho with rfl | ho
      · obtain ⟨e, he, h'⟩ := List.any_eq_true.1 hr
        exact absurd (hgo e he) (refused_sound hg hE (hg.lt _ _ (hg.symm _ _ (hgo e he))) h')
      · exact go_sound hg hE ih h o ho hgo
    · cases rs with
      | nil => cases h
      | cons r rs =>
        simp only [Bool.and_eq_true] at h
        rcases List.mem_cons.1 ho with rfl | ho
        · exact refOk_sound hg (puts_inside hg (mat_inside hg hE) hgo) ih h.1
        · exact go_sound hg hE ih h.2 o ho hgo

lemma mem_pairs : ∀ {l : List ℕ}, l.Pairwise (· < ·) → ∀ {a b : ℕ}, a ∈ l → b ∈ l → a < b → (a, b) ∈ pairs l
  | [], _, _, _, h, _, _ => by cases h
  | c :: l, hl, a, b, ha, hb, hab => by
    have h1 := List.pairwise_cons.1 hl
    rw [pairs, List.mem_append, List.mem_map]
    rcases List.mem_cons.1 ha with rfl | ha'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · omega
      · exact Or.inl ⟨b, hb', rfl⟩
    · rcases List.mem_cons.1 hb with rfl | hb'
      · have := h1.1 a ha'; omega
      · exact Or.inr (mem_pairs h1.2 ha' hb' hab)

lemma mem_triples : ∀ {l : List ℕ}, l.Pairwise (· < ·) → ∀ {a b c : ℕ}, a ∈ l → b ∈ l → c ∈ l → a < b → b < c →
    [(a, b), (a, c), (b, c)] ∈ triples l
  | [], _, _, _, _, h, _, _, _, _ => by cases h
  | d :: l, hl, a, b, c, ha, hb, hc, hab, hbc => by
    have h1 := List.pairwise_cons.1 hl
    have hb' : b ∈ l := (List.mem_cons.1 hb).resolve_left (by
      rintro rfl
      rcases List.mem_cons.1 ha with rfl | ha
      · omega
      · have := h1.1 a ha; omega)
    have hc' : c ∈ l := (List.mem_cons.1 hc).resolve_left (by rintro rfl; have := h1.1 b hb'; omega)
    rw [triples, List.mem_append, List.mem_map]
    rcases List.mem_cons.1 ha with rfl | ha
    · exact Or.inl ⟨(b, c), mem_pairs h1.2 hb' hc' hbc, rfl⟩
    · exact Or.inr (mem_triples h1.2 ha hb' hc' hab hbc)

lemma ten_sorted : ten.Pairwise (· < ·) := by decide

/-- **One lemma from the earlier ones.** -/
theorem nodeOk_sound {j : ℕ} {n : ℕ × List ℕ} (h : nodeOk db j n = true) (ih : ∀ i < j, Holds db i) : Holds db j := by
  intro g hg hE
  unfold nodeOk at h
  dsimp only at h
  generalize digits 18 (db j) = E at h hE
  rw [cond_eq_ite] at h
  split_ifs at h with h10
  · -- a square
    unfold isSquare at h
    split at h
    · next x y z w =>
      simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', ← Bool.not_eq_true] at h
      obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := h
      have h1 := hE x (by simp); have h2 := hE y (by simp); have h3 := hE z (by simp); have h4 := hE w (by simp)
      rw [a] at h1; rw [b] at h2; rw [c] at h3; rw [d] at h4
      exact absurd h4 (hg.sq _ _ _ _ e f h1 h2 h3)
    · cases h
  rw [cond_eq_ite] at h
  split_ifs at h with hc
  · -- a point to be covered
    have hz : n.1 < 10 := by simpa only [Nat.blt_eq] using hc
    obtain ⟨b, c, h1, h2, h3⟩ := hg.cov _ hz
    wlog hbc : b < c generalizing b c
    · refine this c b h3 (hg.symm _ _ h2) h1 (lt_of_le_of_ne (not_lt.1 hbc) ?_)
      rintro rfl; exact hg.irr _ h2
    have m : ∀ {b}, g n.1 b → b ∈ ten.filter fun b => !Nat.beq b n.1 := by
      intro b hb
      refine List.mem_filter.2 ⟨mem_ten.2 (hg.lt _ _ (hg.symm _ _ hb)), ?_⟩
      rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]
      rintro rfl; exact hg.irr _ hb
    refine go_sound hg hE ih h _ (List.mem_map.2 ⟨(b, c), mem_pairs (ten_sorted.filter _) (m h1) (m h3) hbc, rfl⟩) ?_
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    exacts [h1, h3, h2]
  · -- a selection
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨h1, -⟩, h2⟩ := h
    set s := Nat.sub n.1 11
    by_cases e1 : ∃ a b, a < b ∧ memb s a = true ∧ memb s b = true ∧ g a b
    · obtain ⟨a, b, hab, sa, sb, gab⟩ := e1
      refine go_sound hg hE ih h2 [(a, b)] (List.mem_append_left _ (List.mem_map.2 ⟨(a, b), mem_pairs (ten_sorted.filter _)
        (List.mem_filter.2 ⟨mem_ten.2 (hg.lt _ _ gab), sa⟩)
        (List.mem_filter.2 ⟨mem_ten.2 (hg.lt _ _ (hg.symm _ _ gab)), sb⟩) hab, rfl⟩)) ?_
      intro e he
      rw [List.mem_singleton.1 he]; exact gab
    by_cases e2 : ∃ a b c, a < b ∧ b < c ∧ memb s a = false ∧ memb s b = false ∧ memb s c = false ∧
        g a b ∧ g b c ∧ g a c
    · obtain ⟨a, b, c, hab, hbc, sa, sb, sc, g1, g2, g3⟩ := e2
      refine go_sound hg hE ih h2 [(a, b), (a, c), (b, c)] (List.mem_append_right _ (mem_triples (ten_sorted.filter _)
        (List.mem_filter.2 ⟨mem_ten.2 (hg.lt _ _ g1), by rw [sa]; rfl⟩)
        (List.mem_filter.2 ⟨mem_ten.2 (hg.lt _ _ g2), by rw [sb]; rfl⟩)
        (List.mem_filter.2 ⟨mem_ten.2 (hg.lt _ _ (hg.symm _ _ g2)), by rw [sc]; rfl⟩) hab hbc)) ?_
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      exacts [g1, g3, g2]
    push Not at e1 e2
    refine ⟨fun a => memb s a = true, ?_, ?_, ?_⟩
    · intro a b sa sb gab
      rcases lt_trichotomy a b with l | l | l
      · exact e1 a b l sa sb gab
      · subst l; exact hg.irr _ gab
      · exact e1 b a l sb sa (hg.symm _ _ gab)
    · intro a b c g1 g2 g3
      by_contra hn
      simp only [not_or, Bool.not_eq_true] at hn
      obtain ⟨sa, sb, sc⟩ := hn
      have nab : a ≠ b := by rintro rfl; exact hg.irr _ g1
      have nbc : b ≠ c := by rintro rfl; exact hg.irr _ g2
      have nac : a ≠ c := by rintro rfl; exact hg.irr _ g3
      have g1' := hg.symm _ _ g1; have g2' := hg.symm _ _ g2; have g3' := hg.symm _ _ g3
      rcases lt_or_gt_of_ne nab with l | l <;> rcases lt_or_gt_of_ne nbc with l' | l' <;>
        rcases lt_or_gt_of_ne nac with l'' | l''
      · exact e2 a b c l l' sa sb sc g1 g2 g3
      · omega
      · exact e2 a c b l'' l' sa sc sb g3 g2' g1
      · exact e2 c a b l'' l sc sa sb g3' g1 g2'
      · exact e2 b a c l l'' sb sa sc g1' g3 g2
      · exact e2 b c a l' l'' sb sc sa g2 g3' g1'
      · omega
      · exact e2 c b a l' l sc sb sa g2' g1' g3'
    · rintro k hk ⟨h3, h4⟩
      have := h1 k (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      rw [h3, h4] at this; cases this

theorem chunk_sound : ∀ {l : List (ℕ × List ℕ)} {a : ℕ}, chunkOk db a l = true → (∀ i < a, Holds db i) →
    ∀ i < a + l.length, Holds db i
  | [], _, _, ih, i, hi => ih i (by simpa using hi)
  | n :: l, a, h, ih, i, hi => by
    simp only [chunkOk, Bool.and_eq_true] at h
    refine chunk_sound h.2 (fun i hi => ?_) i (by rw [List.length_cons] at hi; simp only [Nat.succ_eq_add_one]; omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    exacts [ih i hi, nodeOk_sound h.1 ih]

end ForcedOne.Pairs
