import EightOutsiders.Checker

/-!
# A checker for case trees about graphs on at most nine numbers, and its soundness

As `EightOutsiders/Checker.lean`, with three changes: the bit of the pair `i, j` is `16 i + j`; a vertex with fewer than two neighbours, or an
unmatched vertex on no triangle, ends a branch; and every other end of the tree gives a list `SL` of **safe sets** (each with its certificate),
on which a test `goal A N M SL` is evaluated.  What the test means is proved in `Goals.lean`.

`A` known edges, `N` known non-edges, `M` the matched edges, `vs` the list of the vertices, `T0` a table of the pairs that may lie on triangles.
-/

namespace UnavoidablePairs

open EightOutsiders (tb tb_eq force force_eq)

def bit (A i j : ℕ) : Bool := tb A (Nat.add (Nat.mul 16 i) j)

lemma bit_eq (A i j : ℕ) : bit A i j = A.testBit (16 * i + j) := tb_eq _ _

def row (A i : ℕ) : ℕ := Nat.land (Nat.shiftRight A (Nat.mul 16 i)) 65535

def add (A i j : ℕ) : ℕ := Nat.lor (Nat.lor A (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 i) j))) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 j) i))

/-- The two sets (numbers) have a common member. -/
def meet (a b : ℕ) : Bool := !(Nat.land a b).beq 0

def contra (T0 : ℕ) (vs : List ℕ) (A M i j : ℕ) : Bool :=
  vs.any (fun x => bit A i x && meet (row A x) (row A j)) || meet (row M i) (row A j) || meet (row M j) (row A i) ||
    (!bit T0 i j && meet (row A i) (row A j))

def indep (vs : List ℕ) (N T : ℕ) : Bool := vs.all fun i => !tb T i || vs.all fun j => !tb T j || i.beq j || bit N i j

/-- `S` meets every triangle that is still possible. -/
def hits (T0 : ℕ) (vs : List ℕ) (N S : ℕ) : Bool :=
  vs.all fun i => tb S i || vs.all fun j => Nat.ble j i || tb S j || bit N i j || !bit T0 i j ||
    vs.all fun k => Nat.ble k j || tb S k || bit N i k || bit N j k || !bit T0 i k || !bit T0 j k

/-- Certificate of a safe set, first kind: one independent set `T`. -/
def safeT (T0 : ℕ) (vs : List ℕ) (N M S T : ℕ) : Bool :=
  (vs.all fun i => !tb S i || tb T i) && indep vs N T && hits T0 vs N S && vs.all fun i => tb T i || vs.all fun j => !bit M i j || tb T j

/-- `f` holds for `k` with any subset of the list, without members of `S`, added. -/
def subsets (S : ℕ) (f : ℕ → Bool) : List ℕ → ℕ → Bool
  | [], k => f k
  | i :: l, k => subsets S f l k && (tb S i || subsets S f l (Nat.lor k (Nat.shiftLeft 1 i)))

/-- Second kind: a list of independent sets, one of which fits for every set `k` of selected supports. -/
def safeX (T0 : ℕ) (vs : List ℕ) (N M S : ℕ) (Is : List ℕ) : Bool :=
  (Is.all fun I => indep vs N I && hits T0 vs N I) &&
    subsets S (fun k => (vs.any fun i => tb k i && vs.any fun j => bit M i j && !tb k j) ||
      Is.any fun I => !meet k I && vs.all fun i => tb I i || tb k i || vs.all fun j => !bit M i j || tb I j) vs 0

def takeN : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, c => (c &&& 511) :: takeN n (c >>> 9)

/-- Reads `n` certificates and hands the list of the safe sets and the rest of the number to `k`. -/
def certs (T0 : ℕ) (vs : List ℕ) (N M : ℕ) (k : List ℕ → ℕ → ℕ) : ℕ → ℕ → List ℕ → ℕ
  | 0, c, acc => k acc c
  | n + 1, c, acc =>
    force ((c >>> 1) &&& 511) fun S =>
      bif (c &&& 1).beq 0 then
        bif safeT T0 vs N M S ((c >>> 10) &&& 511) then force (c >>> 19) fun c' => certs T0 vs N M k n c' (S :: acc) else 0
      else
        bif safeX T0 vs N M S (takeN ((c >>> 10) &&& 15) (c >>> 14)) then
          force (c >>> (14 + 9 * ((c >>> 10) &&& 15))) fun c' => certs T0 vs N M k n c' (S :: acc) else 0

/-- `v` has at most one neighbour, or is unmatched and on no triangle. -/
def dead (T0 : ℕ) (vs : List ℕ) (N M v : ℕ) : Bool :=
  (vs.any fun a => vs.all fun j => j.beq v || j.beq a || bit N v j) ||
    (vs.all fun j => !bit M v j && (j.beq v || bit N v j || !bit T0 v j || vs.all fun k => Nat.ble k j || k.beq v || bit N v k || bit N j k || !bit T0 v k))

def chk (T0 : ℕ) (vs : List ℕ) (goal : ℕ → ℕ → ℕ → List ℕ → Bool) (M : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | f + 1, A, N, c =>
    force (c &&& 15) fun i => force ((c >>> 4) &&& 15) fun j =>
    bif i.beq j then
      bif i.beq 0 then
        certs T0 vs N M (fun SL r => bif goal A N M SL then r + 1 else 0) ((c >>> 8) &&& 15) (c >>> 12) []
      else
        bif vs.any (fun v => v.beq ((c >>> 8) &&& 15)) && dead T0 vs N M ((c >>> 8) &&& 15) then (c >>> 12) + 1 else 0
    else bif bit A i j || bit A j i then 0
    else bif contra T0 vs A M i j then force (add N i j) fun N' => force (c >>> 8) fun c' => chk T0 vs goal M f A N' c'
    else match force (add A i j) fun A' => force (c >>> 8) fun c' => chk T0 vs goal M f A' N c' with
      | 0 => 0
      | r + 1 => force (add N i j) fun N' => force r fun r' => chk T0 vs goal M f A N' r'

/-- `j` cannot be the partner of `i`. -/
def skip (T0 : ℕ) (vs : List ℕ) (A M U i j : ℕ) : Bool :=
  i.beq j || (tb U j && !bit M j i) || meet (row A i) (row A j) || (!bit A i j && !bit A j i && contra T0 vs A M i j)

/-- All ways to choose the partners of `i, i+1, ...`. -/
def leaves (T0 : ℕ) (vs : List ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, A, M, _ => [(A, M)]
  | f + 1, i, A, M, U =>
    bif tb U i then leaves T0 vs f (i + 1) A M U
    else leaves T0 vs f (i + 1) A M (U ||| (1 <<< i)) ++ vs.flatMap fun j => bif skip T0 vs A M U i j then [] else
        leaves T0 vs f (i + 1) (add A i j) (add M i j) (U ||| (1 <<< i) ||| (1 <<< j))

def checkAll (T0 N0 : ℕ) (vs : List ℕ) (goal : ℕ → ℕ → ℕ → List ℕ → Bool) : List (ℕ × ℕ) → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: l, c :: cs => (meet x.1 N0 || !(chk T0 vs goal x.2 50 x.1 N0 c).beq 0) && checkAll T0 N0 vs goal l cs

/-! ### Meaning -/

/-- What is assumed of a graph `adj` on `0, ..., h-1` with matched edges `mr`. -/
structure Sem (h T0 : ℕ) (adj mr : ℕ → ℕ → Prop) : Prop where
  h9 : h ≤ 9
  symm : ∀ i j, adj i j → adj j i
  irr : ∀ i, ¬adj i i
  lt : ∀ i j, adj i j → i < h
  c4 : ∀ a b c d, a ≠ c → b ≠ d → adj a b → adj b c → adj c d → adj d a → False
  msymm : ∀ i j, mr i j → mr j i
  madj : ∀ i j, mr i j → adj i j
  mfun : ∀ i j k, mr i j → mr i k → j = k
  mno : ∀ i j k, mr i j → adj i k → adj j k → False
  deg : ∀ v, v < h → ∃ j k, j ≠ k ∧ adj v j ∧ adj v k
  cov : ∀ v, v < h → (∃ j, mr v j) ∨ ∃ j k, adj v j ∧ adj v k ∧ adj j k
  str : ∀ a b c, adj a b → adj a c → adj b c → bit T0 a b = true

/-- `S` is **safe**: whatever the supports outside `S` do, a selection `I` exists that fits (`K` = vertices with a selected support). -/
def Safe (adj mr : ℕ → ℕ → Prop) (S : ℕ) : Prop :=
  ∀ K : ℕ → Prop, (∀ i j, mr i j → K i → K j) → (∀ v, v < 9 → S.testBit v = true → ¬K v) →
    ∃ I : ℕ → Prop, (∀ v, I v → ¬K v) ∧ (∀ v w, I v → I w → ¬adj v w) ∧
      (∀ a b c, adj a b → adj a c → adj b c → I a ∨ I b ∨ I c) ∧ (∀ i j, mr i j → ¬K i → I i ∨ I j)

def Tab (r : ℕ → ℕ → Prop) (A : ℕ) : Prop := ∀ i j, j < 16 → bit A i j = true → r i j

/-- An end of the tree. -/
structure State (adj mr : ℕ → ℕ → Prop) (A N M : ℕ) (SL : List ℕ) : Prop where
  edge : Tab adj A
  non : Tab (fun i j => ¬adj i j) N
  mat : Tab mr M
  all : ∀ i j, mr i j → bit M i j = true
  safe : ∀ S ∈ SL, Safe adj mr S

lemma bit_add {A i j a b : ℕ} (hi : i < 16) (hj : j < 16) (hb : b < 16) :
    bit (add A i j) a b = true ↔ bit A a b = true ∨ (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  change bit (A ||| (1 <<< (16 * i + j)) ||| (1 <<< (16 * j + i))) a b = true ↔ _
  simp only [bit_eq, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, or_assoc]
  constructor
  · rintro (h | h | h)
    · exact .inl h
    · right; left; omega
    · right; right; omega
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp_all

lemma Tab.add {r : ℕ → ℕ → Prop} (hs : ∀ i j, r i j → r j i) {A i j : ℕ} (h : Tab r A) (hi : i < 16) (hj : j < 16) (hr : r i j) :
    Tab r (add A i j) := by
  intro a b hb hab
  rcases (bit_add hi hj hb).1 hab with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h _ _ hb h1
  · exact hr
  · exact hs _ _ hr

lemma meet_iff {a b : ℕ} : meet a b = true ↔ ∃ y, a.testBit y = true ∧ b.testBit y = true := by
  have h1 : meet a b = true ↔ a &&& b ≠ 0 := by
    change (!(a &&& b).beq 0) = true ↔ _
    rw [Bool.not_eq_true', ← Bool.not_eq_true]
    exact not_congr (iff_of_eq Nat.beq_eq)
  rw [h1]
  constructor
  · intro h
    obtain ⟨y, hy⟩ := Nat.exists_testBit_of_ne_zero h
    rw [Nat.testBit_and, Bool.and_eq_true] at hy
    exact ⟨y, hy⟩
  · rintro ⟨y, h2, h3⟩ h
    have : (a &&& b).testBit y = true := by rw [Nat.testBit_and, h2, h3]; rfl
    rw [h] at this; simp at this

lemma row_bit {A i y : ℕ} : (row A i).testBit y = true ↔ y < 16 ∧ bit A i y = true := by
  change ((A >>> (16 * i)) &&& 65535).testBit y = true ↔ _
  have e : (65535 : ℕ) = 2 ^ 16 - 1 := rfl
  rw [e, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, bit_eq, Bool.and_eq_true, decide_eq_true_eq, and_comm]

lemma meet_row {A B i j : ℕ} : meet (row A i) (row B j) = true ↔ ∃ y < 16, bit A i y = true ∧ bit B j y = true := by
  simp only [meet_iff, row_bit]
  exact ⟨fun ⟨y, h1, h2⟩ => ⟨y, h1.1, h1.2, h2.2⟩, fun ⟨y, h, h1, h2⟩ => ⟨y, ⟨h, h1⟩, h, h2⟩⟩

section
variable {h T0 : ℕ} {vs : List ℕ} {adj mr : ℕ → ℕ → Prop} (H : Sem h T0 adj mr) (hv : ∀ i, i ∈ vs ↔ i < h)
include H

lemma Sem.lt16 {i : ℕ} (hi : i < h) : i < 16 := by have := H.h9; omega

lemma Sem.lt' {i j : ℕ} (hij : adj i j) : j < h := H.lt _ _ (H.symm _ _ hij)

lemma contra_sound {A M i j : ℕ} (hA : Tab adj A) (hM : Tab mr M)
    (h1 : bit A i j = false) (h2 : bit A j i = false) (hc : contra T0 vs A M i j = true) : ¬adj i j := by
  intro hij
  have hj := H.lt16 (H.lt' hij)
  have hi := H.lt16 (H.lt _ _ hij)
  simp only [contra, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', meet_row] at hc
  rcases hc with ((⟨x, _, hix, y, hy, hxy, hjy⟩ | ⟨y, hy, hiy, hjy⟩) | ⟨y, hy, hjy, hiy⟩) | ⟨h3, y, hy, hiy, hjy⟩
  · by_cases hx : x < 16
    · refine H.c4 i x y j ?_ ?_ (hA _ _ hx hix) (hA _ _ hy hxy) (H.symm _ _ (hA _ _ hy hjy)) (H.symm _ _ hij)
      · rintro rfl; rw [h2] at hjy; cases hjy
      · rintro rfl; rw [h1] at hix; cases hix
    · exact absurd (H.lt16 (H.lt _ _ (hA _ _ hy hxy))) hx
  · exact H.mno i y j (hM _ _ hy hiy) hij (H.symm _ _ (hA _ _ hy hjy))
  · exact H.mno j y i (hM _ _ hy hjy) (H.symm _ _ hij) (H.symm _ _ (hA _ _ hy hiy))
  · rw [H.str i j y hij (hA _ _ hy hiy) (hA _ _ hy hjy)] at h3; cases h3

include hv

lemma indep_sound {N T : ℕ} (hN : Tab (fun i j => ¬adj i j) N) (hT : indep vs N T = true) {v w : ℕ}
    (h1 : T.testBit v = true) (h2 : T.testBit w = true) : ¬adj v w := by
  intro ha
  simp only [indep, tb_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', hv] at hT
  rcases hT v (H.lt _ _ ha) with h | h
  · rw [h1] at h; cases h
  · rcases h w (H.lt' ha) with (h | h) | h
    · rw [h2] at h; cases h
    · rw [Nat.eq_of_beq_eq_true h] at ha; exact H.irr w ha
    · exact hN _ _ (H.lt16 (H.lt' ha)) h ha

lemma hits_sound {N S : ℕ} (hN : Tab (fun i j => ¬adj i j) N) (hS : hits T0 vs N S = true) {a b c : ℕ}
    (ab : adj a b) (ac : adj a c) (bc : adj b c) : S.testBit a = true ∨ S.testBit b = true ∨ S.testBit c = true := by
  have key : ∀ a b c, a < b → b < c → adj a b → adj a c → adj b c → S.testBit a = true ∨ S.testBit b = true ∨ S.testBit c = true := by
    intro a b c h1 h2 ab ac bc
    simp only [hits, tb_eq, List.all_eq_true, Bool.or_eq_true, hv, Nat.ble_eq, Bool.not_eq_true'] at hS
    have ha := H.lt _ _ ab
    have hb := H.lt _ _ bc
    have hc := H.lt' bc
    rcases hS a ha with h | h
    · exact .inl h
    rcases h b hb with (((h | h) | h) | h) | h
    · omega
    · exact .inr (.inl h)
    · exact absurd ab (hN _ _ (H.lt16 hb) h)
    · rw [H.str a b c ab ac bc] at h; cases h
    rcases h c hc with ((((h | h) | h) | h) | h) | h
    · omega
    · exact .inr (.inr h)
    · exact absurd ac (hN _ _ (H.lt16 hc) h)
    · exact absurd bc (hN _ _ (H.lt16 hc) h)
    · rw [H.str a c b ac ab (H.symm _ _ bc)] at h; cases h
    · rw [H.str b c a bc (H.symm _ _ ab) (H.symm _ _ ac)] at h; cases h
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

lemma safeT_sound {N M S T : ℕ} (hN : Tab (fun i j => ¬adj i j) N) (hU : ∀ i j, mr i j → bit M i j = true)
    (hs : safeT T0 vs N M S T = true) : Safe adj mr S := by
  simp only [safeT, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩ := hs
  simp only [tb_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', hv] at h2 h5
  refine fun K hK hS => ⟨fun v => T.testBit v = true ∧ ¬K v, fun v h => h.2, fun v w a b => indep_sound H hv hN h3 a.1 b.1, ?_, ?_⟩
  · intro a b c ab ac bc
    have k : ∀ v, v < h → S.testBit v = true → T.testBit v = true ∧ ¬K v := by
      intro v hv hs
      refine ⟨?_, hS v (by have := H.h9; omega) hs⟩
      rcases h2 v hv with h | h
      · rw [hs] at h; cases h
      · exact h
    rcases hits_sound H hv hN h4 ab ac bc with h | h | h
    · exact .inl (k _ (H.lt _ _ ab) h)
    · exact .inr (.inl (k _ (H.lt _ _ bc) h))
    · exact .inr (.inr (k _ (H.lt' bc) h))
  · intro i j hij hKi
    rcases h5 i (H.lt _ _ (H.madj _ _ hij)) with h | h
    · exact .inl ⟨h, hKi⟩
    · rcases h j (H.lt' (H.madj _ _ hij)) with h | h
      · rw [hU _ _ hij] at h; cases h
      · exact .inr ⟨h, fun hk => hKi (hK _ _ (H.msymm _ _ hij) hk)⟩

omit H hv in
lemma subsets_sound {S : ℕ} {f : ℕ → Bool} (K : ℕ → Prop) (hK : ∀ i, S.testBit i = true → ¬K i) : ∀ (l : List ℕ) (k : ℕ), subsets S f l k = true →
    ∃ k', f k' = true ∧ ∀ v, k'.testBit v = true ↔ k.testBit v = true ∨ (v ∈ l ∧ K v)
  | [], k, h => ⟨k, h, by simp⟩
  | i :: l, k, h => by
    rw [subsets, Bool.and_eq_true, Bool.or_eq_true, tb_eq] at h
    by_cases hi : K i
    · obtain ⟨k', h1, h2⟩ := subsets_sound K hK l _ (h.2.resolve_left fun e => hK i e hi)
      refine ⟨k', h1, fun v => ?_⟩
      rw [h2]
      change (k ||| (1 <<< i)).testBit v = true ∨ _ ↔ _
      simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro ((h | rfl) | h)
        · exact .inl h
        · exact .inr ⟨.inl rfl, hi⟩
        · exact .inr ⟨.inr h.1, h.2⟩
      · rintro (h | ⟨rfl | h, h'⟩)
        · exact .inl (.inl h)
        · exact .inl (.inr rfl)
        · exact .inr ⟨h, h'⟩
    · obtain ⟨k', h1, h2⟩ := subsets_sound K hK l _ h.1
      refine ⟨k', h1, fun v => ?_⟩
      rw [h2, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr ⟨.inr h.1, h.2⟩
      · rintro (h | ⟨rfl | h, h'⟩)
        · exact .inl h
        · exact absurd h' hi
        · exact .inr ⟨h, h'⟩

lemma safeX_sound {N M S : ℕ} {Is : List ℕ} (hN : Tab (fun i j => ¬adj i j) N) (hM : Tab mr M)
    (hU : ∀ i j, mr i j → bit M i j = true) (hs : safeX T0 vs N M S Is = true) : Safe adj mr S := by
  simp only [safeX, Bool.and_eq_true] at hs
  obtain ⟨h2, h3⟩ := hs
  intro K hK hS
  have h9 := H.h9
  obtain ⟨k, h3, hk⟩ := subsets_sound (S := S) (fun v => v < h ∧ K v) (fun i hi h => hS i (by omega) hi h.2) vs 0 h3
  have hkK : ∀ v, v < h → (k.testBit v = true ↔ K v) := fun v hlt => by
    rw [hk, hv]; simp [hlt]
  have hkl : ∀ v, k.testBit v = true → v < h := fun v h => by
    rcases (hk v).1 h with h | h
    · simp at h
    · exact h.2.1
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', hv, tb_eq] at h3
  rcases h3 with ⟨i, hi, hki, j, hj, hij, hkj⟩ | ⟨I, hI, h4, h5⟩
  · have := (hkK j hj).2 (hK _ _ (hM _ _ (H.lt16 hj) hij) ((hkK i hi).1 hki))
    rw [this] at hkj; cases hkj
  · have h2 := (List.all_eq_true.1 h2) I hI
    rw [Bool.and_eq_true] at h2
    refine ⟨fun v => v < h ∧ I.testBit v = true, ?_, fun v w hv' hw => indep_sound H hv hN h2.1 hv'.2 hw.2, ?_, ?_⟩
    · intro v hv' hKv
      have : meet k I = true := meet_iff.2 ⟨v, (hkK v hv'.1).2 hKv, hv'.2⟩
      rw [this] at h4; cases h4
    · intro a b c ab ac bc
      rcases hits_sound H hv hN h2.2 ab ac bc with h | h | h
      · exact .inl ⟨H.lt _ _ ab, h⟩
      · exact .inr (.inl ⟨H.lt _ _ bc, h⟩)
      · exact .inr (.inr ⟨H.lt' bc, h⟩)
    · intro i j hij hKi
      have hi := H.lt _ _ (H.madj _ _ hij)
      have hj := H.lt' (H.madj _ _ hij)
      simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', hv] at h5
      rcases h5 i hi with (h | h) | h
      · exact .inl ⟨hi, h⟩
      · exact absurd ((hkK i hi).1 h) hKi
      · rcases h j hj with h | h
        · rw [hU _ _ hij] at h; cases h
        · exact .inr ⟨hj, h⟩

lemma certs_sound {N M : ℕ} (hN : Tab (fun i j => ¬adj i j) N) (hM : Tab mr M) (hU : ∀ i j, mr i j → bit M i j = true) {k : List ℕ → ℕ → ℕ} :
    ∀ n c acc, (∀ S ∈ acc, Safe adj mr S) → certs T0 vs N M k n c acc ≠ 0 → ∃ SL c', (∀ S ∈ SL, Safe adj mr S) ∧ k SL c' ≠ 0 := by
  intro n
  induction n with
  | zero => intro c acc ha h; exact ⟨acc, c, ha, h⟩
  | succ n ih =>
    intro c acc ha h
    rw [certs] at h
    simp only [force_eq] at h
    cases e : (c &&& 1).beq 0
    · rw [e, Bool.cond_false] at h
      cases e2 : safeX T0 vs N M ((c >>> 1) &&& 511) (takeN ((c >>> 10) &&& 15) (c >>> 14))
      · rw [e2, Bool.cond_false] at h; exact absurd rfl h
      · rw [e2, Bool.cond_true] at h
        refine ih _ _ ?_ h
        intro S hS
        rcases List.mem_cons.1 hS with rfl | hS
        · exact safeX_sound H hv hN hM hU e2
        · exact ha S hS
    · rw [e, Bool.cond_true] at h
      cases e2 : safeT T0 vs N M ((c >>> 1) &&& 511) ((c >>> 10) &&& 511)
      · rw [e2, Bool.cond_false] at h; exact absurd rfl h
      · rw [e2, Bool.cond_true] at h
        refine ih _ _ ?_ h
        intro S hS
        rcases List.mem_cons.1 hS with rfl | hS
        · exact safeT_sound H hv hN hU e2
        · exact ha S hS

lemma dead_sound {N M v : ℕ} (hN : Tab (fun i j => ¬adj i j) N) (hU : ∀ i j, mr i j → bit M i j = true) (hlt : v < h)
    (hd : dead T0 vs N M v = true) : False := by
  simp only [dead, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', hv, Nat.ble_eq] at hd
  rcases hd with ⟨a, _, hd⟩ | hd
  · obtain ⟨j, k, jk, vj, vk⟩ := H.deg v hlt
    have key : ∀ j, adj v j → j = a := by
      intro j vj
      rcases hd j (H.lt' vj) with (h | h) | h
      · rw [Nat.eq_of_beq_eq_true h] at vj; exact absurd vj (H.irr v)
      · exact Nat.eq_of_beq_eq_true h
      · exact absurd vj (hN _ _ (H.lt16 (H.lt' vj)) h)
    exact jk ((key j vj).trans (key k vk).symm)
  · have key : ∀ j k, j < k → adj v j → adj v k → adj j k → False := by
      intro j k hjk vj vk jk
      rcases (hd j (H.lt' vj)).2 with ((h | h) | h) | h
      · rw [Nat.eq_of_beq_eq_true h] at vj; exact H.irr v vj
      · exact hN _ _ (H.lt16 (H.lt' vj)) h vj
      · rw [H.str v j k vj vk jk] at h; cases h
      · rcases h k (H.lt' vk) with (((h | h) | h) | h) | h
        · omega
        · rw [Nat.eq_of_beq_eq_true h] at vk; exact H.irr v vk
        · exact hN _ _ (H.lt16 (H.lt' vk)) h vk
        · exact hN _ _ (H.lt16 (H.lt' vk)) h jk
        · rw [H.str v k j vk vj (H.symm _ _ jk)] at h; cases h
    rcases H.cov v hlt with ⟨j, hj⟩ | ⟨j, k, vj, vk, jk⟩
    · have := (hd j (H.lt' (H.madj _ _ hj))).1
      rw [hU _ _ hj] at this; cases this
    · rcases lt_trichotomy j k with h | h | h
      · exact key j k h vj vk jk
      · subst h; exact H.irr _ jk
      · exact key k j h vk vj (H.symm _ _ jk)

omit H hv in
lemma and15 (c : ℕ) : c &&& 15 < 16 := lt_of_le_of_lt Nat.and_le_right (by norm_num)

theorem chk_sound {goal : ℕ → ℕ → ℕ → List ℕ → Bool} {M : ℕ} (hM : Tab mr M) (hU : ∀ i j, mr i j → bit M i j = true) :
    ∀ f A N c, Tab adj A → Tab (fun i j => ¬adj i j) N → chk T0 vs goal M f A N c ≠ 0 →
      ∃ A N SL, State adj mr A N M SL ∧ goal A N M SL = true := by
  have hs : ∀ i j, ¬adj i j → ¬adj j i := fun i j h h' => h (H.symm _ _ h')
  intro f
  induction f with
  | zero => intro A N c _ _ h; exact absurd rfl h
  | succ f ih =>
    intro A N c hA hN h
    rw [chk] at h
    simp only [force_eq] at h
    have hi := and15 c
    have hj := and15 (c >>> 4)
    generalize c &&& 15 = i at h hi
    generalize (c >>> 4) &&& 15 = j at h hj
    cases e1 : i.beq j
    · rw [e1, Bool.cond_false] at h
      cases e2 : (bit A i j || bit A j i)
      · rw [e2, Bool.cond_false] at h
        rw [Bool.or_eq_false_iff] at e2
        cases e3 : contra T0 vs A M i j
        · rw [e3, Bool.cond_false] at h
          by_cases hij : adj i j
          · apply ih (add A i j) N (c >>> 8) (hA.add H.symm hi hj hij) hN
            intro e; rw [e] at h; exact h rfl
          · split at h
            · exact absurd rfl h
            · exact ih _ _ _ hA (hN.add hs hi hj hij) h
        · rw [e3, Bool.cond_true] at h
          exact ih _ _ _ hA (hN.add hs hi hj (contra_sound H hA hM e2.1 e2.2 e3)) h
      · rw [e2, Bool.cond_true] at h; exact absurd rfl h
    · rw [e1, Bool.cond_true] at h
      cases e2 : i.beq 0
      · rw [e2, Bool.cond_false] at h
        cases e3 : (vs.any (fun v => v.beq ((c >>> 8) &&& 15)) && dead T0 vs N M ((c >>> 8) &&& 15))
        · rw [e3, Bool.cond_false] at h; exact absurd rfl h
        · rw [Bool.and_eq_true, List.any_eq_true] at e3
          obtain ⟨⟨v, hv', e⟩, hd⟩ := e3
          rw [← Nat.eq_of_beq_eq_true e] at hd
          exact (dead_sound H hv hN hU ((hv v).1 hv') hd).elim
      · rw [e2, Bool.cond_true] at h
        obtain ⟨SL, c', hSL, hk⟩ := certs_sound H hv hN hM hU _ _ _ (by simp) h
        refine ⟨A, N, SL, ⟨hA, hN, hM, hU, hSL⟩, ?_⟩
        cases e3 : goal A N M SL
        · rw [e3] at hk; exact absurd rfl hk
        · rfl

omit H hv in
/-- Known partners. -/
def Known (mr : ℕ → ℕ → Prop) (M U : ℕ) : Prop := ∀ i j, U.testBit i = true → mr i j → bit M i j = true

theorem leaves_sound : ∀ f i A M U, i + f = h → Tab adj A → Tab mr M →
    Known mr M U → (∀ a < i, U.testBit a = true) → ∃ x ∈ leaves T0 vs f i A M U, Tab adj x.1 ∧ Tab mr x.2 ∧ ∀ i j, mr i j → bit x.2 i j = true := by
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
    · rw [Bool.cond_false]
      simp only [List.mem_append, List.mem_flatMap, hv]
      by_cases hp : ∃ j, mr i j
      · obtain ⟨j, hij⟩ := hp
        have aij := H.madj _ _ hij
        have hj' := H.lt' aij
        have hi := H.lt16 (H.lt _ _ aij)
        have hj := H.lt16 hj'
        have hsk : skip T0 vs A M U i j = false := by
          rw [Bool.eq_false_iff]
          intro hs
          simp only [skip, tb_eq, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', meet_row] at hs
          rcases hs with ((h | ⟨h, h'⟩) | ⟨y, hy, hiy, hjy⟩) | ⟨⟨h, h'⟩, hc⟩
          · rw [Nat.eq_of_beq_eq_true h] at aij; exact H.irr _ aij
          · rw [hU j i h (H.msymm _ _ hij)] at h'; cases h'
          · exact H.mno i j y hij (hA _ _ hy hiy) (hA _ _ hy hjy)
          · exact contra_sound H hA hM h h' hc aij
        obtain ⟨x, hx, h⟩ := ih (i + 1) (add A i j) (add M i j) (U ||| (1 <<< i) ||| (1 <<< j)) (by omega) (hA.add H.symm hi hj aij)
          (hM.add H.msymm hi hj hij) (by
            intro a b ha hab
            have hb := H.lt16 (H.lt' (H.madj _ _ hab))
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
        exact ⟨x, .inr ⟨j, hj', by rw [hsk, Bool.cond_false]; exact hx⟩, h⟩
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
    · rw [Bool.cond_true]
      refine ih _ _ _ _ (by omega) hA hM hU fun a ha => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h | rfl
      · exact hlt a h
      · exact e

omit H hv in
/-- Every state of the list is settled by some certificate. -/
def Settled (T0 N0 : ℕ) (vs : List ℕ) (goal : ℕ → ℕ → ℕ → List ℕ → Bool) (l : List (ℕ × ℕ)) : Prop :=
  ∀ x ∈ l, meet x.1 N0 = true ∨ ∃ c, chk T0 vs goal x.2 50 x.1 N0 c ≠ 0

omit H hv in
lemma checkAll_sound {N0 : ℕ} {goal : ℕ → ℕ → ℕ → List ℕ → Bool} : ∀ {l : List (ℕ × ℕ)} {cs : List ℕ}, checkAll T0 N0 vs goal l cs = true → Settled T0 N0 vs goal l
  | [], _, _, x, hx => absurd hx (by simp)
  | _ :: _, [], h, _, _ => absurd h (by simp [checkAll])
  | y :: l, c :: cs, h, x, hx => by
    rw [checkAll, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · rcases Bool.or_eq_true _ _ |>.mp h.1 with h1 | h1
      · exact .inl h1
      · refine .inr ⟨c, fun e => ?_⟩
        rw [e] at h1; exact absurd h1 (by decide)
    · exact checkAll_sound h.2 x hx

omit H hv in
lemma settled_step {N0 : ℕ} {goal : ℕ → ℕ → ℕ → List ℕ → Bool} {n : ℕ} {l : List (ℕ × ℕ)} (cs : List ℕ) (h1 : checkAll T0 N0 vs goal (l.take n) cs = true)
    (h2 : Settled T0 N0 vs goal (l.drop n)) : Settled T0 N0 vs goal l := by
  intro x hx
  rw [← List.take_append_drop n l, List.mem_append] at hx
  exact hx.elim (checkAll_sound h1 x) (h2 x)

omit H hv in
lemma tab_zero {r : ℕ → ℕ → Prop} : Tab r 0 := by intro i j _ h; rw [bit_eq] at h; simp at h

theorem root_sound {goal : ℕ → ℕ → ℕ → List ℕ → Bool} {A N0 M U : ℕ} (hA : Tab adj A) (hN : Tab (fun i j => ¬adj i j) N0) (hM : Tab mr M) (hU : Known mr M U)
    (hs : Settled T0 N0 vs goal (leaves T0 vs h 0 A M U)) : ∃ A N M SL, State adj mr A N M SL ∧ goal A N M SL = true := by
  obtain ⟨x, hx, h1, h2, h3⟩ := leaves_sound H hv h 0 A M U (by omega) hA hM hU (fun a ha => absurd ha (by omega))
  rcases hs x hx with hm | ⟨c, hc⟩
  · obtain ⟨y, hy1, hy2⟩ := meet_iff.1 hm
    have e : y = 16 * (y / 16) + y % 16 := by omega
    rw [e, ← bit_eq] at hy1 hy2
    exact absurd (h1 _ _ (Nat.mod_lt _ (by norm_num)) hy1) (hN _ _ (Nat.mod_lt _ (by norm_num)) hy2)
  obtain ⟨A, N, SL, h⟩ := chk_sound H hv h2 h3 50 _ _ c h1 hN hc
  exact ⟨A, N, x.2, SL, h⟩

end

end UnavoidablePairs
