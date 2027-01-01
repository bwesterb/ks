import ForcedConway.Formula

/-!
# All lists of nine and of ten bases of Conway and Kochen, by the kernel

`lk a b`: the bases `a` and `b` have no common ray and a right angle between them; `rows`: the same as a table.  `go`: a search that adds one base at a time and counts the linked pairs; `go_sound`: what it
proves; `nine_with`, `nine_without`, `ten_with`, `ten_without`: the kernel runs it over all 24310 lists of nine and all 19448 lists of ten of the 17 bases.
-/

open scoped InnerProductSpace
open Classical TriangleRules SevenAndThree StrongLinks Finset

namespace ForcedConway

open Exchange.Examples

/-! ### The kernel computations -/

/-- The bases `a` and `b` have no common ray and a right angle between them. -/
def lk (a b : Fin 17) : Bool := decide ((∀ p q, base17 a p ≠ base17 b q) ∧ ∃ p q, dot (z (base17 a p)) (z (base17 b q)) = 0)

/-- The same as a table: the bases linked to the base `a`, as a binary number. -/
def rows : List ℕ := [24512, 110576, 128624, 129456, 29678, 121886, 91927, 47899, 92379, 46295, 129639, 128427, 61117, 122846, 81277, 16046, 28014]

theorem lk_rows : ∀ a b : Fin 17, lk a b = (rows.getD a 0).testBit b := by decide +kernel

theorem rows_symm : ∀ a < 17, ∀ b < 17, (rows.getD a 0).testBit b = (rows.getD b 0).testBit a := by decide +kernel
theorem rows_irrefl : ∀ a < 17, (rows.getD a 0).testBit a = false := by decide +kernel

/-- The number of `b` in the list that are linked to the base with the row `r`. -/
def lkc (r : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: t => (if r.testBit b = true then 1 else 0) + lkc r t

/-- The number of linked pairs in a list of bases. -/
def pc : List ℕ → ℕ
  | [] => 0
  | a :: t => pc t + lkc (rows.getD a 0) t

/-- All ways to choose `k` more of the bases in the list (with their rows) after the bases `ch` with `c` linked pairs: the number of linked pairs is at most `B`, and `B` only for the lists in `L`. -/
def go (B : ℕ) (L : List (List ℕ)) : List (ℕ × ℕ) → ℕ → List ℕ → ℕ → Bool
  | _, 0, ch, c => decide (c ≤ B) && (c != B || L.contains ch)
  | [], _ + 1, _, _ => true
  | (a, r) :: rest, k + 1, ch, c => go B L rest k (a :: ch) (c + lkc r ch) && go B L rest (k + 1) ch c

/-- The bases 1, ..., 16 with their rows. -/
def items : List (ℕ × ℕ) := [(1, 110576), (2, 128624), (3, 129456), (4, 29678), (5, 121886), (6, 91927), (7, 47899), (8, 92379), (9, 46295), (10, 129639), (11, 128427), (12, 61117), (13, 122846), (14, 81277),
  (15, 16046), (16, 28014)]

/-- The four lists of nine and the list of ten, downwards. -/
def L9 : List (List ℕ) := [[15, 14, 13, 12, 11, 10, 5, 3, 2], [16, 14, 13, 12, 11, 10, 5, 3, 2], [16, 15, 14, 13, 12, 11, 10, 5, 2], [16, 15, 14, 13, 12, 11, 10, 5, 3]]
def L10 : List (List ℕ) := [[16, 15, 14, 13, 12, 11, 10, 5, 3, 2]]

set_option maxRecDepth 1000000 in
/-- **All 24310 lists of nine**: those with the base 0, -/
theorem nine_with : go 31 L9 items 8 [0] 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
/-- and those without. -/
theorem nine_without : go 31 L9 items 9 [] 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
/-- **All 19448 lists of ten.** -/
theorem ten_with : go 38 L10 items 9 [0] 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem ten_without : go 38 L10 items 10 [] 0 = true := by decide +kernel

theorem items_rows : ∀ p ∈ (0, 24512) :: items, p.2 = rows.getD p.1 0 := by decide +kernel
theorem items_fst : ((0, 24512) :: items).map Prod.fst = List.range 17 := by decide +kernel

theorem go_all {B : ℕ} {L : List (List ℕ)} {k : ℕ} (h1 : go B L items k [0] 0 = true) (h2 : go B L items (k + 1) [] 0 = true) : go B L ((0, 24512) :: items) (k + 1) [] 0 = true := by
  rw [go, Bool.and_eq_true]; exact ⟨h1, h2⟩

/-- What `go` proves. -/
theorem go_sound {B : ℕ} {L : List (List ℕ)} : ∀ (it : List (ℕ × ℕ)) (k : ℕ) (ch : List ℕ), (∀ p ∈ it, p.2 = rows.getD p.1 0) → go B L it k ch (pc ch) = true →
    ∀ l ∈ List.sublistsLen k (it.map Prod.fst), pc (l.reverse ++ ch) ≤ B ∧ (pc (l.reverse ++ ch) = B → l.reverse ++ ch ∈ L) := by
  intro it
  induction it with
  | nil =>
    intro k ch _ h l hl
    cases k with
    | zero =>
      simp only [List.map_nil, List.sublistsLen_zero, List.mem_singleton] at hl
      subst hl
      rw [go, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at h
      exact ⟨h.1, fun e => h.2.resolve_left (not_not.2 e)⟩
    | succ k => simp at hl
  | cons p rest ih =>
    intro k ch hr h l hl
    obtain ⟨a, r⟩ := p
    cases k with
    | zero =>
      simp only [List.sublistsLen_zero, List.mem_singleton] at hl
      subst hl
      rw [go, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at h
      exact ⟨h.1, fun e => h.2.resolve_left (not_not.2 e)⟩
    | succ k =>
      rw [go, Bool.and_eq_true] at h
      have hr' : ∀ p ∈ rest, p.2 = rows.getD p.1 0 := fun p hp => hr p (List.mem_cons_of_mem _ hp)
      rw [List.map_cons, List.sublistsLen_succ_cons, List.mem_append, List.mem_map] at hl
      rcases hl with hl | ⟨l', hl', rfl⟩
      · exact ih (k + 1) ch hr' h.2 l hl
      · have e : r = rows.getD a 0 := hr (a, r) List.mem_cons_self
        have := ih k (a :: ch) hr' (by rw [pc, ← e]; exact h.1) l' hl'
        rwa [List.reverse_cons, List.append_assoc, List.singleton_append]

theorem lkc_eq (r : ℕ) (t : List ℕ) : lkc r t = (t.map fun b => if r.testBit b = true then 1 else 0).sum := by
  induction t with
  | nil => rfl
  | cons b t ih => rw [lkc, ih, List.map_cons, List.sum_cons]

/-- The sum over all ordered pairs of a list is twice the number of linked pairs. -/
theorem dbl_eq : ∀ l : List ℕ, (∀ a ∈ l, a < 17) → (l.map fun a => (l.map fun b => if (rows.getD a 0).testBit b = true then 1 else 0).sum).sum = 2 * pc l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a t ih =>
    intro h
    have ha : a < 17 := h a List.mem_cons_self
    have ht : ∀ b ∈ t, b < 17 := fun b hb => h b (List.mem_cons_of_mem _ hb)
    have sy : (t.map fun a' => if (rows.getD a' 0).testBit a = true then 1 else 0).sum = lkc (rows.getD a 0) t := by
      rw [lkc_eq]; congr 1
      exact List.map_congr_left fun b hb => by rw [rows_symm b (ht b hb) a ha]
    simp only [List.map_cons, List.sum_cons, List.sum_map_add, rows_irrefl a ha, Bool.false_eq_true, ite_false, zero_add]
    rw [sy, ih ht, pc, ← lkc_eq]
    ring

end ForcedConway
