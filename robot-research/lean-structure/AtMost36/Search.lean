import AtMost36.Copy

/-!
# The seven lines, part 2: the kernel computations

Four shared rays, each in two of the 11 bases; two bases share at most one ray; no ring of four right angles.
The kernel goes through the 1024 choices of the sets of two or three shared rays that lie in a base.
-/

namespace AtMost36

/-- The shared rays of the seven lines. -/
def centres (i : ℕ) : Fin 4 → Fin 29 :=
  [![0, 1, 2, 3], ![0, 1, 2, 9], ![0, 1, 3, 5], ![0, 1, 3, 9], ![0, 1, 7, 8], ![0, 1, 5, 10], ![0, 5, 10, 15]].getD i ![0, 1, 2, 3]

/-- All orders of four things. -/
def orders : List (Fin 4 → Fin 4) :=
  [![0,1,2,3], ![0,1,3,2], ![0,2,1,3], ![0,2,3,1], ![0,3,1,2], ![0,3,2,1],
   ![1,0,2,3], ![1,0,3,2], ![1,2,0,3], ![1,2,3,0], ![1,3,0,2], ![1,3,2,0],
   ![2,0,1,3], ![2,0,3,1], ![2,1,0,3], ![2,1,3,0], ![2,3,0,1], ![2,3,1,0],
   ![3,0,1,2], ![3,0,2,1], ![3,1,0,2], ![3,1,2,0], ![3,2,0,1], ![3,2,1,0]]

def order (k : ℕ) : Fin 4 → Fin 4 := orders.getD k ![0, 1, 2, 3]

/-- The masks of the bases of a line. -/
def masks (i : ℕ) : List ℕ :=
  [[7, 9, 2, 4, 8, 0, 0, 0, 0, 0, 0], [7, 1, 2, 4, 8, 8, 0, 0, 0, 0, 0], [3, 5, 10, 4, 8, 0, 0, 0, 0, 0, 0],
   [3, 5, 2, 4, 8, 8, 0, 0, 0, 0, 0], [3, 1, 2, 12, 4, 8, 0, 0, 0, 0, 0], [3, 1, 4, 4, 8, 8, 2, 0, 0, 0, 0],
   [1, 1, 2, 2, 4, 4, 8, 8, 0, 0, 0]].getD i []

/-- The mask after a change of order. -/
def turn (p : Fin 4 → Fin 4) (m : ℕ) : ℕ :=
  (if m.testBit (p 0) then 1 else 0) + (if m.testBit (p 1) then 2 else 0) + (if m.testBit (p 2) then 4 else 0) +
    if m.testBit (p 3) then 8 else 0

/-- The number of bases with mask `m`, from the numbers for the sets of two and of three. -/
def value (a3 a5 a6 a7 a9 a10 a11 a12 a13 a14 : ℕ) (m : ℕ) : ℕ :=
  let s0 := a3 + a5 + a7 + a9 + a11 + a13
  let s1 := a3 + a6 + a7 + a10 + a11 + a14
  let s2 := a5 + a6 + a7 + a12 + a13 + a14
  let s3 := a9 + a10 + a11 + a12 + a13 + a14
  [11 - (a3 + a5 + a6 + a7 + a9 + a10 + a11 + a12 + a13 + a14 + (2 - s0) + (2 - s1) + (2 - s2) + (2 - s3)),
    2 - s0, 2 - s1, a3, 2 - s2, a5, a6, a7, 2 - s3, a9, a10, a11, a12, a13, a14, 0].getD m 0

/-- Each shared ray in at most two of the bases with two or three; two of them never in two common bases; three of
them, pairwise in common bases, all in one; no ring of four. -/
def Allowed (a3 a5 a6 a7 a9 a10 a11 a12 a13 a14 : ℕ) : Prop :=
  (a3 + a5 + a7 + a9 + a11 + a13 ≤ 2 ∧ a3 + a6 + a7 + a10 + a11 + a14 ≤ 2 ∧
    a5 + a6 + a7 + a12 + a13 + a14 ≤ 2 ∧ a9 + a10 + a11 + a12 + a13 + a14 ≤ 2) ∧
  (a3 + a7 + a11 ≤ 1 ∧ a5 + a7 + a13 ≤ 1 ∧ a9 + a11 + a13 ≤ 1 ∧ a6 + a7 + a14 ≤ 1 ∧ a10 + a11 + a14 ≤ 1 ∧
    a12 + a13 + a14 ≤ 1) ∧
  ((0 < a3 + a7 + a11 ∧ 0 < a5 + a7 + a13 ∧ 0 < a6 + a7 + a14 → a7 = 1) ∧
    (0 < a3 + a7 + a11 ∧ 0 < a9 + a11 + a13 ∧ 0 < a10 + a11 + a14 → a11 = 1) ∧
    (0 < a5 + a7 + a13 ∧ 0 < a9 + a11 + a13 ∧ 0 < a12 + a13 + a14 → a13 = 1) ∧
    (0 < a6 + a7 + a14 ∧ 0 < a10 + a11 + a14 ∧ 0 < a12 + a13 + a14 → a14 = 1)) ∧
  ¬(0 < a3 + a7 + a11 ∧ 0 < a6 + a7 + a14 ∧ 0 < a12 + a13 + a14 ∧ 0 < a9 + a11 + a13) ∧
  ¬(0 < a3 + a7 + a11 ∧ 0 < a10 + a11 + a14 ∧ 0 < a12 + a13 + a14 ∧ 0 < a5 + a7 + a13) ∧
  ¬(0 < a5 + a7 + a13 ∧ 0 < a6 + a7 + a14 ∧ 0 < a10 + a11 + a14 ∧ 0 < a9 + a11 + a13)

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 400000 in
instance (a3 a5 a6 a7 a9 a10 a11 a12 a13 a14 : ℕ) : Decidable (Allowed a3 a5 a6 a7 a9 a10 a11 a12 a13 a14) := by
  unfold Allowed; infer_instance

/-- Some line has these numbers, after a change of order of its shared rays. -/
def Found (a3 a5 a6 a7 a9 a10 a11 a12 a13 a14 : ℕ) : Prop :=
  ∃ i < 7, ∃ k < 24, ∀ m < 16, value a3 a5 a6 a7 a9 a10 a11 a12 a13 a14 m =
    ((masks i).filter fun s => turn (order k) s = m).length

instance (a3 a5 a6 a7 a9 a10 a11 a12 a13 a14 : ℕ) : Decidable (Found a3 a5 a6 a7 a9 a10 a11 a12 a13 a14) := by
  unfold Found; infer_instance

/-- **The search.** -/
theorem search_bits : ∀ x < 1024, Allowed (x % 2) (x / 2 % 2) (x / 4 % 2) (x / 8 % 2) (x / 16 % 2) (x / 32 % 2) (x / 64 % 2) (x / 128 % 2) (x / 256 % 2) (x / 512 % 2) →
    Found (x % 2) (x / 2 % 2) (x / 4 % 2) (x / 8 % 2) (x / 16 % 2) (x / 32 % 2) (x / 64 % 2) (x / 128 % 2) (x / 256 % 2) (x / 512 % 2) := by
  decide +kernel

theorem search {a3 a5 a6 a7 a9 a10 a11 a12 a13 a14 : ℕ} (h : a3 < 2 ∧ a5 < 2 ∧ a6 < 2 ∧ a7 < 2 ∧ a9 < 2 ∧ a10 < 2 ∧ a11 < 2 ∧ a12 < 2 ∧ a13 < 2 ∧ a14 < 2)
    (hA : Allowed a3 a5 a6 a7 a9 a10 a11 a12 a13 a14) : Found a3 a5 a6 a7 a9 a10 a11 a12 a13 a14 := by
  obtain ⟨h3, h5, h6, h7, h9, h10, h11, h12, h13, h14⟩ := h
  have k := search_bits (a3 + 2 * a5 + 4 * a6 + 8 * a7 + 16 * a9 + 32 * a10 + 64 * a11 + 128 * a12 + 256 * a13 + 512 * a14) (by omega)
  rw [show (a3 + 2 * a5 + 4 * a6 + 8 * a7 + 16 * a9 + 32 * a10 + 64 * a11 + 128 * a12 + 256 * a13 + 512 * a14) % 2 = a3 by omega] at k
  rw [show (a3 + 2 * a5 + 4 * a6 + 8 * a7 + 16 * a9 + 32 * a10 + 64 * a11 + 128 * a12 + 256 * a13 + 512 * a14) / 2 % 2 = a5 by omega] at k
  rw [show (a3 + 2 * a5 + 4 * a6 + 8 * a7 + 16 * a9 + 32 * a10 + 64 * a11 + 128 * a12 + 256 * a13 + 512 * a14) / 4 % 2 = a6 by omega] at k
  rw [show (a3 + 2 * a5 + 4 * a6 + 8 * a7 + 16 * a9 + 32 * a10 + 64 * a11 + 128 * a12 + 256 * a13 + 512 * a14) / 8 % 2 = a7 by omega] at k
  rw [show (a3 + 2 * a5 + 4 * a6 + 8 * a7 + 16 * a9 + 32 * a10 + 64 * a11 + 128 * a12 + 256 * a13 + 512 * a14) / 16 % 2 = a9 by omega] at k
  rw [show (a3 + 2 * a5 + 4 * a6 + 8 * a7 + 16 * a9 + 32 * a10 + 64 * a11 + 128 * a12 + 256 * a13 + 512 * a14) / 32 % 2 = a10 by omega] at k
  rw [show (a3 + 2 * a5 + 4 * a6 + 8 * a7 + 16 * a9 + 32 * a10 + 64 * a11 + 128 * a12 + 256 * a13 + 512 * a14) / 64 % 2 = a11 by omega] at k
  rw [show (a3 + 2 * a5 + 4 * a6 + 8 * a7 + 16 * a9 + 32 * a10 + 64 * a11 + 128 * a12 + 256 * a13 + 512 * a14) / 128 % 2 = a12 by omega] at k
  rw [show (a3 + 2 * a5 + 4 * a6 + 8 * a7 + 16 * a9 + 32 * a10 + 64 * a11 + 128 * a12 + 256 * a13 + 512 * a14) / 256 % 2 = a13 by omega] at k
  rw [show (a3 + 2 * a5 + 4 * a6 + 8 * a7 + 16 * a9 + 32 * a10 + 64 * a11 + 128 * a12 + 256 * a13 + 512 * a14) / 512 % 2 = a14 by omega] at k
  exact k hA

theorem line_masks : ∀ i < 7, (FlatFits.triples 29 (EndpointCaps.lines.getD i [])).val.map (mask (centres i)) =
    ((masks i : List ℕ) : Multiset ℕ) := by
  decide +kernel

theorem line_named : ∀ i < 7, (∀ a b, centres i a = centres i b → a = b) ∧
    ((FlatFits.triples 29 (EndpointCaps.lines.getD i [])).filter fun t => t.card ≠ 3).card = 0 ∧
    (∀ v, ∃ t ∈ FlatFits.triples 29 (EndpointCaps.lines.getD i []), v ∈ t) ∧
    ∀ v, (∀ a, centres i a ≠ v) → ((FlatFits.triples 29 (EndpointCaps.lines.getD i [])).filter fun t => v ∈ t).card ≤ 1 := by
  decide +kernel

theorem order_facts : ∀ k < 24, (∀ a b, order k a = order k b → a = b) ∧ ∀ a, ∃ b, order k b = a := by decide +kernel

theorem num_turn {i k m : ℕ} (hi : i < 7) :
    num (FlatFits.triples 29 (EndpointCaps.lines.getD i [])) (centres i ∘ order k) m =
      ((masks i).filter fun s => turn (order k) s = m).length := by
  have e : ∀ t, mask (centres i ∘ order k) t = turn (order k) (mask (centres i) t) := fun t => by
    unfold turn
    simp only [testBit_mask, decide_eq_true_eq]; rfl
  unfold num
  simp only [e]
  have h := congrArg (fun M : Multiset ℕ => (M.filter fun s => turn (order k) s = m).card) (line_masks i hi)
  simp only [Multiset.filter_map, Multiset.card_map, Multiset.filter_coe, Multiset.coe_card] at h
  exact h

/-! ### Numbers below 16 with given bits -/

theorem f0 : (Finset.range 16).filter (fun m => m.testBit (0 : Fin 4)) = ([1,3,5,7,9,11,13,15] : List ℕ).toFinset := by decide +kernel
theorem f1 : (Finset.range 16).filter (fun m => m.testBit (1 : Fin 4)) = ([2,3,6,7,10,11,14,15] : List ℕ).toFinset := by decide +kernel
theorem f2 : (Finset.range 16).filter (fun m => m.testBit (2 : Fin 4)) = ([4,5,6,7,12,13,14,15] : List ℕ).toFinset := by decide +kernel
theorem f3 : (Finset.range 16).filter (fun m => m.testBit (3 : Fin 4)) = ([8,9,10,11,12,13,14,15] : List ℕ).toFinset := by decide +kernel
theorem g01 : (Finset.range 16).filter (fun m => m.testBit (0 : Fin 4) ∧ m.testBit (1 : Fin 4)) = ([3,7,11,15] : List ℕ).toFinset := by
  decide +kernel
theorem g02 : (Finset.range 16).filter (fun m => m.testBit (0 : Fin 4) ∧ m.testBit (2 : Fin 4)) = ([5,7,13,15] : List ℕ).toFinset := by
  decide +kernel
theorem g03 : (Finset.range 16).filter (fun m => m.testBit (0 : Fin 4) ∧ m.testBit (3 : Fin 4)) = ([9,11,13,15] : List ℕ).toFinset := by
  decide +kernel
theorem g12 : (Finset.range 16).filter (fun m => m.testBit (1 : Fin 4) ∧ m.testBit (2 : Fin 4)) = ([6,7,14,15] : List ℕ).toFinset := by
  decide +kernel
theorem g13 : (Finset.range 16).filter (fun m => m.testBit (1 : Fin 4) ∧ m.testBit (3 : Fin 4)) = ([10,11,14,15] : List ℕ).toFinset := by
  decide +kernel
theorem g23 : (Finset.range 16).filter (fun m => m.testBit (2 : Fin 4) ∧ m.testBit (3 : Fin 4)) = ([12,13,14,15] : List ℕ).toFinset := by
  decide +kernel
theorem bits7 : (∀ l : Fin 4, (7 : ℕ).testBit l = true ↔ l = 0 ∨ l = 1 ∨ l = 2) ∧
    ∀ m < 16, (∀ l : Fin 4, m.testBit l = (7 : ℕ).testBit l) → m = 7 := by decide +kernel
theorem bits11 : (∀ l : Fin 4, (11 : ℕ).testBit l = true ↔ l = 0 ∨ l = 1 ∨ l = 3) ∧
    ∀ m < 16, (∀ l : Fin 4, m.testBit l = (11 : ℕ).testBit l) → m = 11 := by decide +kernel
theorem bits13 : (∀ l : Fin 4, (13 : ℕ).testBit l = true ↔ l = 0 ∨ l = 2 ∨ l = 3) ∧
    ∀ m < 16, (∀ l : Fin 4, m.testBit l = (13 : ℕ).testBit l) → m = 13 := by decide +kernel
theorem bits14 : (∀ l : Fin 4, (14 : ℕ).testBit l = true ↔ l = 1 ∨ l = 2 ∨ l = 3) ∧
    ∀ m < 16, (∀ l : Fin 4, m.testBit l = (14 : ℕ).testBit l) → m = 14 := by decide +kernel

theorem sum4 (n : ℕ → ℕ) {a b c d : ℕ} (h : [a, b, c, d].Nodup) :
    ∑ m ∈ ([a, b, c, d] : List ℕ).toFinset, n m = n a + (n b + (n c + n d)) := by
  rw [List.sum_toFinset _ h]; simp

theorem sum8 (n : ℕ → ℕ) {a b c d a' b' c' d' : ℕ} (h : [a, b, c, d, a', b', c', d'].Nodup) :
    ∑ m ∈ ([a, b, c, d, a', b', c', d'] : List ℕ).toFinset, n m =
      n a + (n b + (n c + (n d + (n a' + (n b' + (n c' + n d')))))) := by
  rw [List.sum_toFinset _ h]; simp

end AtMost36
