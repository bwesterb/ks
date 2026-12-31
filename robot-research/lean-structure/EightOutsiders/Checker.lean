import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-!
# A checker for case trees about graphs on eight numbers, and its soundness

A state is four numbers used as bit tables: `A` known edges, `N` known non-edges, `M` known matched edges (bit `8 i + j` for the pair `i, j`),
`U` the vertices whose partner (or lack of one) is known.  A certificate is a list of numbers, one for each way to choose the matched
edges, read from the low end.  `chk` returns 0 if it rejects, and otherwise 1 + the unread rest of the number.  The certificates are not trusted:
`root_sound` is proved for every list.
-/

namespace EightOutsiders

/-- `Nat.testBit`, in a form that the kernel evaluates faster. -/
def tb (A n : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight A n) 2) 1

lemma tb_eq (A n : ℕ) : tb A n = A.testBit n := by
  have h : tb A n = decide ((A >>> n) % 2 = 1) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact iff_of_eq Nat.beq_eq
  rw [h, Nat.testBit, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (A >>> n) with h | h <;> simp [h]

/-- `k n`, but the kernel first evaluates `n`. -/
def force (n : ℕ) (k : ℕ → ℕ) : ℕ :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

lemma force_eq (n : ℕ) (k : ℕ → ℕ) : force n k = k n := by cases n <;> rfl

/-- Bit of the pair `i, j`. -/
def bit (A i j : ℕ) : Bool := tb A (Nat.add (Nat.mul 8 i) j)

lemma bit_eq (A i j : ℕ) : bit A i j = A.testBit (8 * i + j) := tb_eq _ _

/-- The neighbours of `i` as a number below 256. -/
def row (A i : ℕ) : ℕ := Nat.land (Nat.shiftRight A (Nat.mul 8 i)) 255

/-- Add the pair `i, j`. -/
def add (A i j : ℕ) : ℕ := Nat.lor (Nat.lor A (Nat.shiftLeft 1 (Nat.add (Nat.mul 8 i) j))) (Nat.shiftLeft 1 (Nat.add (Nat.mul 8 j) i))

def eight : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7]

/-- The new edge `i j` is impossible: four-cycle, common neighbour of a matched edge, or a triangle with a vertex `st` or larger. -/
def contra (st : ℕ) (A M i j : ℕ) : Bool :=
  eight.any (fun x => bit A i x && !(Nat.land (row A x) (row A j)).beq 0) || !(Nat.land (row M i) (row A j)).beq 0 || !(Nat.land (row M j) (row A i)).beq 0 ||
    (Nat.ble st j && !(Nat.land (row A i) (row A j)).beq 0)

/-- `T` has no two members that might be joined. -/
def indep (N T : ℕ) : Bool := eight.all fun i => !tb T i || eight.all fun j => !tb T j || i.beq j || bit N i j

/-- `S` meets every triple of numbers below `st`, unless a pair of the triple is known not to be joined. -/
def hits (N S st : ℕ) : Bool :=
  eight.all fun i => Nat.ble st i || tb S i || eight.all fun j => Nat.ble j i || Nat.ble st j || tb S j || bit N i j ||
    eight.all fun k => Nat.ble k j || Nat.ble st k || tb S k || bit N i k || bit N j k

def size (S : ℕ) : ℕ := (eight.filter (tb S)).length

def leafOK (st s : ℕ) (N M T S : ℕ) : Bool :=
  Nat.ble (size S) s && (eight.all fun i => !tb S i || tb T i) && indep N T && hits N S st &&
    eight.all fun i => tb T i || eight.all fun j => !bit M i j || tb T j

def takeN : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, c => (c &&& 255) :: takeN n (c >>> 8)

def excOK (st s : ℕ) (N M S : ℕ) (Is : List ℕ) : Bool :=
  Nat.ble (size S) s && (Is.all fun I => indep N I && hits N I st) &&
    (List.range 256).all fun k => !(k &&& S).beq 0 || (eight.any fun i => tb k i && eight.any fun j => bit M i j && !tb k j) ||
      Is.any fun I => (k &&& I).beq 0 && eight.all fun i => tb I i || tb k i || eight.all fun j => !bit M i j || tb I j

/-- The tree over the pairs. -/
def chk (st : ℕ) (s : ℕ) (M : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | f + 1, A, N, c =>
    force (c &&& 7) fun i => force ((c >>> 3) &&& 7) fun j =>
    bif i.beq j then
      bif i.beq 0 then
        bif leafOK st s N M ((c >>> 6) &&& 255) ((c >>> 14) &&& 255) then (c >>> 22) + 1 else 0
      else
        bif excOK st s N M ((c >>> 6) &&& 255) (takeN ((c >>> 14) &&& 7) (c >>> 17)) then (c >>> (17 + 8 * ((c >>> 14) &&& 7))) + 1 else 0
    else bif bit A i j || bit A j i then 0
    else bif contra st A M i j then force (add N i j) fun N' => force (c >>> 6) fun c' => chk st s M f A N' c'
    else match force (add A i j) fun A' => force (c >>> 6) fun c' => chk st s M f A' N c' with
      | 0 => 0
      | r + 1 => force (add N i j) fun N' => force r fun r' => chk st s M f A N' r'

/-- `j` cannot be the partner of `i`. -/
def skip (st : ℕ) (A N M U i j : ℕ) : Bool :=
  i.beq j || (tb U j && !bit M j i) || bit N i j || !(Nat.land (row A i) (row A j)).beq 0 ||
    (!bit A i j && !bit A j i && contra st A M i j)

/-- All ways to choose the partners of `i, i+1, ...`: the resulting tables `(A, M)`. -/
def leaves (st N : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, A, M, _ => [(A, M)]
  | f + 1, i, A, M, U =>
    bif tb U i then leaves st N f (i + 1) A M U
    else leaves st N f (i + 1) A M (U ||| (1 <<< i)) ++ eight.flatMap fun j => bif skip st A N M U i j then [] else
        leaves st N f (i + 1) (add A i j) (add M i j) (U ||| (1 <<< i) ||| (1 <<< j))

/-- Checks the states of the list `l` with the certificates of the second list. -/
def checkAll (st s N : ℕ) : List (ℕ × ℕ) → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: l, c :: cs => !(chk st s x.2 30 x.1 N c).beq 0 && checkAll st s N l cs

/-! ### Meaning -/

/-- What is assumed of a graph `adj` on `0, ..., 7` with matched edges `mr`. -/
structure Sem (st : ℕ) (adj mr : ℕ → ℕ → Prop) : Prop where
  symm : ∀ i j, adj i j → adj j i
  irr : ∀ i, ¬adj i i
  lt : ∀ i j, adj i j → i < 8
  c4 : ∀ a b c d, a ≠ c → b ≠ d → adj a b → adj b c → adj c d → adj d a → False
  msymm : ∀ i j, mr i j → mr j i
  madj : ∀ i j, mr i j → adj i j
  mfun : ∀ i j k, mr i j → mr i k → j = k
  mno : ∀ i j k, mr i j → adj i k → adj j k → False
  str : ∀ a b c, adj a b → adj a c → adj b c → a < st

/-- **At most `s` omissions suffice**, for a graph on `0, ..., 7`: `S` is the set of the vertices whose support is omitted (a number used as a
set), `K` the set of the vertices whose support is selected, `I` the selection on the graph. -/
def Good (s : ℕ) (adj mr : ℕ → ℕ → Prop) : Prop :=
  ∃ S : ℕ, size S ≤ s ∧ ∀ K : ℕ → Prop, (∀ i j, mr i j → K i → K j) → (∀ v, v < 8 → S.testBit v = true → ¬K v) →
    ∃ I : ℕ → Prop, (∀ v, I v → ¬K v) ∧ (∀ v w, I v → I w → ¬adj v w) ∧
      (∀ a b c, adj a b → adj a c → adj b c → I a ∨ I b ∨ I c) ∧ (∀ i j, mr i j → ¬K i → I i ∨ I j)

/-- The bits of `A` are pairs with `r`. -/
def Tab (r : ℕ → ℕ → Prop) (A : ℕ) : Prop := ∀ i j, j < 8 → bit A i j = true → r i j

lemma mem_eight {i : ℕ} : i ∈ eight ↔ i < 8 := by
  simp only [eight, List.mem_cons, List.not_mem_nil, or_false]; omega

lemma bit_add {A i j a b : ℕ} (hi : i < 8) (hj : j < 8) (hb : b < 8) :
    bit (add A i j) a b = true ↔ bit A a b = true ∨ (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  change bit (A ||| (1 <<< (8 * i + j)) ||| (1 <<< (8 * j + i))) a b = true ↔ _
  simp only [bit_eq, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, or_assoc]
  constructor
  · rintro (h | h | h)
    · exact .inl h
    · right; left; omega
    · right; right; omega
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp_all

lemma Tab.add {r : ℕ → ℕ → Prop} (hs : ∀ i j, r i j → r j i) {A i j : ℕ} (h : Tab r A) (hi : i < 8) (hj : j < 8) (hr : r i j) :
    Tab r (add A i j) := by
  intro a b hb hab
  rcases (bit_add hi hj hb).1 hab with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h _ _ hb h1
  · exact hr
  · exact hs _ _ hr

lemma row_and {A B i j : ℕ} (h : (row A i &&& row B j).beq 0 = false) : ∃ y < 8, bit A i y = true ∧ bit B j y = true := by
  have h0 : row A i &&& row B j ≠ 0 := by
    intro e; rw [e] at h; exact absurd h (by decide)
  obtain ⟨y, hy⟩ := Nat.exists_testBit_of_ne_zero h0
  have e : (255 : ℕ) = 2 ^ 8 - 1 := rfl
  change ((A >>> (8 * i)) &&& 255 &&& ((B >>> (8 * j)) &&& 255)).testBit y = true at hy
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, e, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq] at hy
  exact ⟨y, hy.1.2, by rw [bit_eq]; exact hy.1.1, by rw [bit_eq]; exact hy.2.1⟩

section
variable {st : ℕ} {adj mr : ℕ → ℕ → Prop}

lemma contra_sound (H : Sem st adj mr) {A M i j : ℕ} (hA : Tab adj A) (hM : Tab mr M) (hi : i < 8) (hj : j < 8)
    (h1 : bit A i j = false) (h2 : bit A j i = false) (hc : contra st A M i j = true) : ¬adj i j := by
  intro hij
  simp only [contra, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', mem_eight, Nat.ble_eq] at hc
  rcases hc with ((⟨x, hx, hix, hc⟩ | hc) | hc) | ⟨h3, hc⟩
  · obtain ⟨y, hy, hxy, hjy⟩ := row_and hc
    refine H.c4 i x y j ?_ ?_ (hA _ _ hx hix) (hA _ _ hy hxy) (H.symm _ _ (hA _ _ hy hjy)) (H.symm _ _ hij)
    · rintro rfl; rw [h2] at hjy; cases hjy
    · rintro rfl; rw [h1] at hix; cases hix
  · obtain ⟨y, hy, hiy, hjy⟩ := row_and hc
    exact H.mno i y j (hM _ _ hy hiy) hij (H.symm _ _ (hA _ _ hy hjy))
  · obtain ⟨y, hy, hjy, hiy⟩ := row_and hc
    exact H.mno j y i (hM _ _ hy hjy) (H.symm _ _ hij) (H.symm _ _ (hA _ _ hy hiy))
  · obtain ⟨y, hy, hiy, hjy⟩ := row_and hc
    have := H.str j i y (H.symm _ _ hij) (hA _ _ hy hjy) (hA _ _ hy hiy)
    omega

lemma indep_sound {N T : ℕ} (H : Sem st adj mr) (hN : Tab (fun i j => ¬adj i j) N) (h : indep N T = true) {v w : ℕ} (hv : v < 8) (hw : w < 8)
    (h1 : T.testBit v = true) (h2 : T.testBit w = true) : ¬adj v w := by
  simp only [indep, tb_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', mem_eight] at h
  rcases h v hv with h | h
  · rw [h1] at h; cases h
  · rcases h w hw with (h | h) | h
    · rw [h2] at h; cases h
    · rw [Nat.eq_of_beq_eq_true h]; exact H.irr w
    · exact hN _ _ hw h

lemma hits_sound {N S : ℕ} (H : Sem st adj mr) (hN : Tab (fun i j => ¬adj i j) N) (h : hits N S st = true) {a b c : ℕ}
    (ab : adj a b) (ac : adj a c) (bc : adj b c) : S.testBit a = true ∨ S.testBit b = true ∨ S.testBit c = true := by
  have key : ∀ a b c, a < b → b < c → adj a b → adj a c → adj b c → S.testBit a = true ∨ S.testBit b = true ∨ S.testBit c = true := by
    intro a b c h1 h2 ab ac bc
    simp only [hits, tb_eq, List.all_eq_true, Bool.or_eq_true, mem_eight, Nat.ble_eq] at h
    have ha := H.lt _ _ ab
    have hb := H.lt _ _ bc
    have hc := H.lt _ _ (H.symm _ _ bc)
    have sa := H.str a b c ab ac bc
    have sb := H.str b a c (H.symm _ _ ab) bc ac
    have sc := H.str c a b (H.symm _ _ ac) (H.symm _ _ bc) ab
    rcases h a ha with (h | h) | h
    · omega
    · exact .inl h
    rcases h b hb with (((h | h) | h) | h) | h
    · omega
    · omega
    · exact .inr (.inl h)
    · exact absurd ab (hN _ _ hb h)
    rcases h c hc with (((h | h) | h) | h) | h
    · omega
    · omega
    · exact .inr (.inr h)
    · exact absurd ac (hN _ _ hc h)
    · exact absurd bc (hN _ _ hc h)
  have ba := H.symm _ _ ab
  have ca := H.symm _ _ ac
  have cb := H.symm _ _ bc
  have n1 : a ≠ b := by rintro rfl; exact H.irr _ ab
  have n2 : a ≠ c := by rintro rfl; exact H.irr _ ac
  have n3 : b ≠ c := by rintro rfl; exact H.irr _ bc
  rcases lt_or_gt_of_ne n1 with l1 | l1 <;> rcases lt_or_gt_of_ne n2 with l2 | l2 <;> rcases lt_or_gt_of_ne n3 with l3 | l3
  · exact key a b c l1 l3 ab ac bc
  · have := key a c b l2 l3 ac ab cb; tauto
  · omega
  · have := key c a b l2 l1 ca cb ab; tauto
  · have := key b a c l1 l2 ba bc ac; tauto
  · omega
  · have := key b c a l3 l2 bc ba ca; tauto
  · have := key c b a l3 l1 cb ca ba; tauto

lemma leaf_sound {s N M T S : ℕ} (H : Sem st adj mr) (hN : Tab (fun i j => ¬adj i j) N) (hU : ∀ i j, mr i j → bit M i j = true)
    (h : leafOK st s N M T S = true) : Good s adj mr := by
  simp only [leafOK, tb_eq, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', mem_eight] at h2 h5
  refine ⟨S, h1, fun K hK hS => ⟨fun v => v < 8 ∧ T.testBit v = true ∧ ¬K v, fun v h => h.2.2,
    fun v w hv hw => indep_sound H hN h3 hv.1 hw.1 hv.2.1 hw.2.1, ?_, ?_⟩⟩
  · intro a b c ab ac bc
    have k : ∀ v, v < 8 → S.testBit v = true → v < 8 ∧ T.testBit v = true ∧ ¬K v := by
      intro v hv hs
      refine ⟨hv, ?_, hS v hv hs⟩
      rcases h2 v hv with h | h
      · rw [hs] at h; cases h
      · exact h
    rcases hits_sound H hN h4 ab ac bc with h | h | h
    · exact .inl (k _ (H.lt _ _ ab) h)
    · exact .inr (.inl (k _ (H.lt _ _ bc) h))
    · exact .inr (.inr (k _ (H.lt _ _ (H.symm _ _ bc)) h))
  · intro i j hij hKi
    have hi := H.lt _ _ (H.madj _ _ hij)
    have hj := H.lt _ _ (H.madj _ _ (H.msymm _ _ hij))
    rcases h5 i hi with h | h
    · exact .inl ⟨hi, h, hKi⟩
    · rcases h j hj with h | h
      · rw [hU _ _ hij] at h; cases h
      · exact .inr ⟨hj, h, fun hk => hKi (hK _ _ (H.msymm _ _ hij) hk)⟩

lemma mask (K : ℕ → Prop) : ∃ k < 256, ∀ v < 8, (k.testBit v = true ↔ K v) := by
  classical
  refine ⟨Nat.ofBits (fun i : Fin 8 => decide (K i)), Nat.ofBits_lt_two_pow _, fun v hv => ?_⟩
  rw [Nat.testBit_ofBits_lt _ _ hv]; simp

lemma exc_sound {s N M S : ℕ} {Is : List ℕ} (H : Sem st adj mr) (hN : Tab (fun i j => ¬adj i j) N) (hM : Tab mr M)
    (hU : ∀ i j, mr i j → bit M i j = true) (h : excOK st s N M S Is = true) : Good s adj mr := by
  simp only [excOK, tb_eq, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨S, h1, fun K hK hS => ?_⟩
  obtain ⟨k, hk, hkK⟩ := mask K
  rw [List.all_eq_true] at h3
  have h3 := h3 k (List.mem_range.2 hk)
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', mem_eight] at h3
  rcases h3 with (h3 | ⟨i, hi, hki, j, hj, hij, hkj⟩) | ⟨I, hI, h4, h5⟩
  · exfalso
    have h0 : k &&& S ≠ 0 := by intro e; rw [e] at h3; exact absurd h3 (by decide)
    obtain ⟨y, hy⟩ := Nat.exists_testBit_of_ne_zero h0
    rw [Nat.testBit_and, Bool.and_eq_true] at hy
    have hy8 : y < 8 := by
      by_contra hc
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hk (by simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) (not_lt.1 hc)))] at hy
      exact absurd hy.1 (by decide)
    exact hS y hy8 hy.2 ((hkK y hy8).1 hy.1)
  · have := (hkK j hj).2 (hK _ _ (hM _ _ hj hij) ((hkK i hi).1 hki))
    rw [this] at hkj; cases hkj
  · have h2 := (List.all_eq_true.1 h2) I hI
    rw [Bool.and_eq_true] at h2
    have h4 : k &&& I = 0 := Nat.eq_of_beq_eq_true h4
    refine ⟨fun v => v < 8 ∧ I.testBit v = true, ?_, fun v w hv hw => indep_sound H hN h2.1 hv.1 hw.1 hv.2 hw.2, ?_, ?_⟩
    · intro v hv hKv
      have : (k &&& I).testBit v = true := by rw [Nat.testBit_and, (hkK v hv.1).2 hKv, hv.2]; rfl
      rw [h4] at this; simp at this
    · intro a b c ab ac bc
      rcases hits_sound H hN h2.2 ab ac bc with h | h | h
      · exact .inl ⟨H.lt _ _ ab, h⟩
      · exact .inr (.inl ⟨H.lt _ _ bc, h⟩)
      · exact .inr (.inr ⟨H.lt _ _ (H.symm _ _ bc), h⟩)
    · intro i j hij hKi
      have hi := H.lt _ _ (H.madj _ _ hij)
      have hj := H.lt _ _ (H.madj _ _ (H.msymm _ _ hij))
      simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', mem_eight] at h5
      rcases h5 i hi with (h | h) | h
      · exact .inl ⟨hi, h⟩
      · exact absurd ((hkK i hi).1 h) hKi
      · rcases h j hj with h | h
        · rw [hU _ _ hij] at h; cases h
        · exact .inr ⟨hj, h⟩

lemma and7 (c : ℕ) : c &&& 7 < 8 := lt_of_le_of_lt Nat.and_le_right (by norm_num)

theorem chk_sound (H : Sem st adj mr) {s M : ℕ} (hM : Tab mr M) (hU : ∀ i j, mr i j → bit M i j = true) :
    ∀ f A N c, Tab adj A → Tab (fun i j => ¬adj i j) N → chk st s M f A N c ≠ 0 → Good s adj mr := by
  have hs : ∀ i j, ¬adj i j → ¬adj j i := fun i j h h' => h (H.symm _ _ h')
  intro f
  induction f with
  | zero => intro A N c _ _ h; exact absurd rfl h
  | succ f ih =>
    intro A N c hA hN h
    rw [chk] at h
    simp only [force_eq] at h
    have hi := and7 c
    have hj := and7 (c >>> 3)
    generalize c &&& 7 = i at h hi
    generalize (c >>> 3) &&& 7 = j at h hj
    cases e1 : i.beq j
    · rw [e1, cond_false] at h
      cases e2 : (bit A i j || bit A j i)
      · rw [e2, cond_false] at h
        rw [Bool.or_eq_false_iff] at e2
        cases e3 : contra st A M i j
        · rw [e3, cond_false] at h
          by_cases hij : adj i j
          · apply ih (add A i j) N (c >>> 6) (hA.add H.symm hi hj hij) hN
            intro e; rw [e] at h; exact h rfl
          · split at h
            · exact absurd rfl h
            · exact ih _ _ _ hA (hN.add hs hi hj hij) h
        · rw [e3, cond_true] at h
          exact ih _ _ _ hA (hN.add hs hi hj (contra_sound H hA hM hi hj e2.1 e2.2 e3)) h
      · rw [e2, cond_true] at h; exact absurd rfl h
    · rw [e1, cond_true] at h
      cases e2 : i.beq 0
      · rw [e2, cond_false] at h
        cases e3 : excOK st s N M ((c >>> 6) &&& 255) (takeN ((c >>> 14) &&& 7) (c >>> 17))
        · rw [e3, cond_false] at h; exact absurd rfl h
        · exact exc_sound H hN hM hU e3
      · rw [e2, cond_true] at h
        cases e3 : leafOK st s N M ((c >>> 6) &&& 255) ((c >>> 14) &&& 255)
        · rw [e3, cond_false] at h; exact absurd rfl h
        · exact leaf_sound H hN hU e3

/-- Known partners. -/
def Known (mr : ℕ → ℕ → Prop) (M U : ℕ) : Prop := ∀ i j, U.testBit i = true → mr i j → bit M i j = true

/-- One of the states in `leaves` describes the graph. -/
theorem leaves_sound (H : Sem st adj mr) {N : ℕ} (hN : Tab (fun i j => ¬adj i j) N) : ∀ f i A M U, i + f = 8 → Tab adj A → Tab mr M →
    Known mr M U → (∀ a < i, U.testBit a = true) → ∃ x ∈ leaves st N f i A M U, Tab adj x.1 ∧ Tab mr x.2 ∧ ∀ i j, mr i j → bit x.2 i j = true := by
  intro f
  induction f with
  | zero =>
    intro i A M U h8 hA hM hU hi
    exact ⟨(A, M), by simp [leaves], hA, hM, fun a b hab => hU a b (hi a (by have := H.lt _ _ (H.madj _ _ hab); omega)) hab⟩
  | succ f ih =>
    intro i A M U hif hA hM hU hlt
    rw [leaves]
    simp only [tb_eq]
    cases e : U.testBit i
    · rw [cond_false]
      simp only [List.mem_append, List.mem_flatMap, mem_eight]
      by_cases hp : ∃ j, mr i j
      · obtain ⟨j, hij⟩ := hp
        have aij := H.madj _ _ hij
        have hi := H.lt _ _ aij
        have hj := H.lt _ _ (H.symm _ _ aij)
        have hsk : skip st A N M U i j = false := by
          rw [Bool.eq_false_iff]
          intro hs
          simp only [skip, tb_eq, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hs
          rcases hs with (((h | ⟨h, h'⟩) | h) | h) | ⟨⟨h, h'⟩, hc⟩
          · rw [Nat.eq_of_beq_eq_true h] at aij; exact H.irr _ aij
          · rw [hU j i h (H.msymm _ _ hij)] at h'; cases h'
          · exact hN _ _ hj h aij
          · obtain ⟨y, hy, hiy, hjy⟩ := row_and h
            exact H.mno i j y hij (hA _ _ hy hiy) (hA _ _ hy hjy)
          · exact contra_sound H hA hM hi hj h h' hc aij
        obtain ⟨x, hx, h⟩ := ih (i + 1) (add A i j) (add M i j) (U ||| (1 <<< i) ||| (1 <<< j)) (by omega) (hA.add H.symm hi hj aij)
          (hM.add H.msymm hi hj hij) (by
            intro a b ha hab
            have hb := H.lt _ _ (H.madj _ _ (H.msymm _ _ hab))
            rw [bit_add hi hj hb]
            simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at ha
            rcases ha with (ha | rfl) | rfl
            · exact .inl (hU _ _ ha hab)
            · exact .inr (.inl ⟨rfl, H.mfun _ _ _ hab hij⟩)
            · exact .inr (.inr ⟨rfl, H.mfun _ _ _ hab (H.msymm _ _ hij)⟩)) (by
            intro a ha
            simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
            rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h | rfl
            · exact .inl (.inl (hlt a h))
            · exact .inl (.inr rfl))
        exact ⟨x, .inr ⟨j, hj, by rw [hsk, cond_false]; exact hx⟩, h⟩
      · obtain ⟨x, hx, h⟩ := ih (i + 1) A M (U ||| (1 <<< i)) (by omega) hA hM (by
            intro a b ha hab
            simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at ha
            rcases ha with ha | rfl
            · exact hU _ _ ha hab
            · exact absurd ⟨b, hab⟩ hp) (by
            intro a ha
            simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
            rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h | rfl
            · exact .inl (hlt a h)
            · exact .inr rfl)
        exact ⟨x, .inl hx, h⟩
    · rw [cond_true]
      refine ih _ _ _ _ (by omega) hA hM hU fun a ha => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h | rfl
      · exact hlt a h
      · exact e

lemma checkAll_sound {s N : ℕ} : ∀ {l : List (ℕ × ℕ)} {cs : List ℕ}, checkAll st s N l cs = true → ∀ x ∈ l, ∃ c, chk st s x.2 30 x.1 N c ≠ 0
  | [], _, _, x, hx => absurd hx (by simp)
  | _ :: _, [], h, _, _ => absurd h (by simp [checkAll])
  | y :: l, c :: cs, h, x, hx => by
    rw [checkAll, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · refine ⟨c, fun e => ?_⟩
      have := h.1
      rw [e] at this; exact absurd this (by decide)
    · exact checkAll_sound h.2 x hx

/-- Every state is settled by some certificate. -/
def Settled (st s N : ℕ) (l : List (ℕ × ℕ)) : Prop := ∀ x ∈ l, ∃ c, chk st s x.2 30 x.1 N c ≠ 0

lemma settled_step {s N n : ℕ} {l : List (ℕ × ℕ)} (cs : List ℕ) (h1 : checkAll st s N (l.take n) cs = true) (h2 : Settled st s N (l.drop n)) :
    Settled st s N l := by
  intro x hx
  rw [← List.take_append_drop n l, List.mem_append] at hx
  exact hx.elim (checkAll_sound h1 x) (h2 x)

theorem root_sound (H : Sem st adj mr) {s A N M U : ℕ} (hA : Tab adj A) (hN : Tab (fun i j => ¬adj i j) N) (hM : Tab mr M)
    (hU : Known mr M U) (h : Settled st s N (leaves st N 8 0 A M U)) : Good s adj mr := by
  obtain ⟨x, hx, h1, h2, h3⟩ := leaves_sound H hN 8 0 A M U rfl hA hM hU (fun a ha => absurd ha (by omega))
  obtain ⟨c, hc⟩ := h x hx
  exact chk_sound H h2 h3 30 _ _ c h1 hN hc

end

end EightOutsiders
