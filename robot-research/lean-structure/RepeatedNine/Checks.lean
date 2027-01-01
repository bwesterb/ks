import RepeatedNine.Statement
import RepeatedNine.Orders

/-!
# Calculations with the list of 745 graphs

READ THIS.  Statements about the numbers of `Graphs.lean`, done by the kernel (this file does not open `Classical`): `good` (file `Bases.lean`): nine bases in every graph with `J = 31`, at most two missing pairs at a base, `E` as listed, and
every ray used; `order_all`: the graphs close under common normals from the six rays, but for the loose rays, with the exceptions named in `Statement.lean`; `seed_all`: the six rays are two linked bases;
`table_size`, `table_number`: the two tables of the text.
-/

open Finset

namespace RepeatedNine

abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ
def jn (r : Row) (i j : ℕ) : Bool := r.2.2.1.testBit (26 * i + j)
def nn (r : Row) (i : Fin 9) (a : Fin 3) : ℕ := r.2.2.2.1 / 32 ^ (3 * i.val + a.val) % 32
def sd (r : Row) (i : Fin 6) : ℕ := r.2.2.2.2 / 32 ^ i.val % 32

/-- The bases `i` and `k` have a common ray. -/
abbrev Sh (r : Row) (i k : Fin 9) : Prop := ∃ a b, nn r i a = nn r k b
/-- A missing pair. -/
abbrev Mk (r : Row) (i k : Fin 9) : Prop := Sh r i k ∨ ∀ a b, jn r (nn r i a) (nn r k b) = false

/-- All pairs of places `i < k`. -/
def pairList : List (Fin 9 × Fin 9) := ((List.finRange 9).flatMap fun i => (List.finRange 9).map fun k => (i, k)).filter fun p => decide (p.1 < p.2)
/-- The missing pairs of a row. -/
def missList (r : Row) : List (Fin 9 × Fin 9) := pairList.filter fun p => decide (Mk r p.1 p.2)
def places : List (Fin 3 × Fin 3) := [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]
/-- The contacts of a row, as pairs of numbers (possibly several times). -/
def contList (r : Row) : List (ℕ × ℕ) := (pairList.filter fun p => !decide (Sh r p.1 p.2)).flatMap fun p =>
  (places.filter fun c => jn r (nn r p.1 c.1) (nn r p.2 c.2)).map fun c => (min (nn r p.1 c.1) (nn r p.2 c.2), max (nn r p.1 c.1) (nn r p.2 c.2))

/-- The nine bases of a row: inside the graph; triangles; different; five missing pairs, at most two at a base; `E` contacts; every ray in a base. -/
abbrev Good (r : Row) : Prop := (∀ i a, nn r i a < r.1) ∧ (∀ i a b, a ≠ b → nn r i a ≠ nn r i b ∧ jn r (nn r i a) (nn r i b) = true) ∧ (∀ i k, i ≠ k → ∃ a, ∀ b, nn r k b ≠ nn r i a) ∧
  (let M := missList r; M.length = 5 ∧ ∀ k : Fin 9, (M.filter fun p => decide (p.1 = k ∨ p.2 = k)).length ≤ 2) ∧ (contList r).dedup.length = r.2.1 ∧ ∀ v : Fin 26, v.val < r.1 → ∃ i a, nn r i a = v.val

theorem pairs_nodup : pairList.Nodup := by decide +kernel
theorem mem_pairs : ∀ p : Fin 9 × Fin 9, p ∈ pairList ↔ p.1 < p.2 := by decide +kernel
theorem mem_places : ∀ c, c ∈ places := by decide +kernel
theorem mem_cont {r : Row} {c : ℕ × ℕ} : c ∈ contList r ↔ ∃ p : Fin 9 × Fin 9, p.1 < p.2 ∧ ¬Sh r p.1 p.2 ∧ ∃ a b, jn r (nn r p.1 a) (nn r p.2 b) = true ∧ (min (nn r p.1 a) (nn r p.2 b), max (nn r p.1 a) (nn r p.2 b)) = c := by
  unfold contList
  simp only [List.mem_flatMap, List.mem_filter, mem_pairs, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_map, mem_places, true_and, and_assoc, Prod.exists]

set_option maxRecDepth 100000

/-! ### Going through the list, some graphs at a time -/

def walk (f : ℕ → Row → ℕ × ℕ → Bool) : ℕ → List Row → List (ℕ × ℕ) → Bool
  | k, r :: rs, o :: os => f k r o && walk f (k + 1) rs os
  | _, [], [] => true
  | _, _, _ => false

theorem walk_sound {f : ℕ → Row → ℕ × ℕ → Bool} : ∀ (rs : List Row) (os : List (ℕ × ℕ)) (k : ℕ), walk f k rs os = true → ∀ i, i < rs.length → f (k + i) (rs.getD i (0, 0, 0, 0, 0)) (os.getD i (0, 0)) = true
  | [], _, _, _ => fun i hi => absurd hi (Nat.not_lt_zero i)
  | r :: rs, [], k, h => by simp [walk] at h
  | r :: rs, o :: os, k, h => fun i hi => by
    rw [walk, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i => have := walk_sound rs os (k + 1) h.2 i (by simpa using hi); rw [show k + (i + 1) = k + 1 + i by omega]; simpa using this

/-- The graphs `c k` to `c k + c - 1`. -/
def piece (c : ℕ) (f : ℕ → Row → ℕ × ℕ → Bool) (k : ℕ) : Bool := walk f (c * k) ((rows.drop (c * k)).take c) ((orders.drop (c * k)).take c)

theorem rows_length : rows.length = 745 := by decide +kernel

theorem parts {c N : ℕ} {f : ℕ → Row → ℕ × ℕ → Bool} (c0 : 0 < c) (cN : 745 ≤ c * N) (h : ∀ k < N, piece c f k = true) (m : Graph) : f m (rowOf m) (orders.getD m (0, 0)) = true := by
  have hm := m.2
  have l : m.val % c < c := Nat.mod_lt _ c0
  have d := Nat.div_add_mod m.val c
  have h := walk_sound _ _ _ (h (m / c) (Nat.div_lt_of_lt_mul (by omega))) (m % c) (by rw [List.length_take, List.length_drop, rows_length]; omega)
  rw [d] at h
  have g : ∀ {α : Type} (L : List α) (b : α), ((L.drop (c * (m.val / c))).take c).getD (m.val % c) b = L.getD m b := fun L b => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt l, List.getElem?_drop, d]
  rw [g, g] at h; exact h

/-! ### Closing under common normals -/

/-- The known rays (as a binary number) after `k` steps; zero if a step is not allowed. -/
def close (n g : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, kn => kn
  | k + 1, c, kn => if kn.testBit (c / 32 % 32) && kn.testBit (c / 1024 % 32) && (c / 32 % 32 != c / 1024 % 32) && g.testBit (26 * (c % 32) + c / 32 % 32) && g.testBit (26 * (c % 32) + c / 1024 % 32) && Nat.blt (c % 32) n
      then close n g k (c / 32768) (kn ||| 2 ^ (c % 32)) else 0

theorem close_sound {n g : ℕ} {S : Set (Fin n)} : ∀ (k c kn : ℕ), (∀ i, kn.testBit i = true → ∃ h : i < n, Closed (fun a b : Fin n => g.testBit (26 * a + b) = true) S ⟨i, h⟩) →
    ∀ i, (close n g k c kn).testBit i = true → ∃ h : i < n, Closed (fun a b : Fin n => g.testBit (26 * a + b) = true) S ⟨i, h⟩
  | 0, _, _, h => h
  | k + 1, c, kn, h => fun i hi => by
    unfold close at hi
    split_ifs at hi with t
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Nat.blt_eq] at t
      obtain ⟨⟨⟨⟨⟨ta, tb⟩, ab⟩, va⟩, vb⟩, vn⟩ := t
      refine close_sound k _ _ (fun i hi => ?_) i hi
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at hi
      rcases hi with hi | hi
      · exact h i hi
      · obtain rfl := of_decide_eq_true hi
        obtain ⟨a1, ha⟩ := h _ ta; obtain ⟨b1, hb⟩ := h _ tb
        exact ⟨vn, .step ha hb (fun k => ab (congrArg Fin.val k)) va vb⟩
    · simp at hi

/-- The six rays, as a binary number. -/
def start (r : Row) : ℕ := 2 ^ sd r 0 ||| 2 ^ sd r 1 ||| 2 ^ sd r 2 ||| 2 ^ sd r 3 ||| 2 ^ sd r 4 ||| 2 ^ sd r 5

/-- A loose ray, in numbers. -/
def lose (r : Row) (i : ℕ) : Bool := ((List.range r.1).filter fun j => jn r i j).length == 2 && (List.range r.1).any fun j => jn r i j && ((List.range r.1).filter fun k => jn r j k).length == 2

def closes (m : ℕ) (r : Row) (o : ℕ × ℕ) : Bool :=
  let k := close r.1 r.2.2.1 o.1 o.2 (start r)
  [86, 107, 130, 298, 553, 555].contains m || (List.range r.1).all fun i => k.testBit i || ([28, 75, 84, 133].contains m && lose r i)

theorem closes_all : ∀ k < 15, piece 50 closes k = true := by decide +kernel

/-- The six rays are different, rays of the graph, and two linked bases. -/
def seedOk (r : Row) : Bool :=
  (List.finRange 6).all (fun i => Nat.blt (sd r i) r.1 && (List.finRange 6).all fun j => i == j || sd r i != sd r j) &&
    [((0 : Fin 6), (1 : Fin 6)), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (0, 3)].all fun p => jn r (sd r p.1) (sd r p.2)

theorem seeds_all : ∀ k < 15, piece 50 (fun _ r _ => seedOk r) k = true := by decide +kernel

theorem seed_all (m : Graph) : (∀ i, seedAt m i < size m) ∧ (∀ i j, seedAt m i = seedAt m j → i = j) ∧
    ∀ p ∈ [((0 : Fin 6), (1 : Fin 6)), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (0, 3)], joined m (seedAt m p.1) (seedAt m p.2) = true := by
  have h := parts (by norm_num) (by norm_num) seeds_all m
  unfold seedOk at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  have h1 := fun i => Bool.and_eq_true_iff.1 (h.1 i (List.mem_finRange i))
  refine ⟨fun i => (Nat.blt_eq ▸ (h1 i).1 : _ < _), fun i j k => ?_, h.2⟩
  have := List.all_eq_true.1 (h1 i).2 j (List.mem_finRange j)
  rw [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at this
  exact this.resolve_right fun q => q k

theorem order_all (m : Graph) (h1 : m ∉ proper) (h2 : m ≠ exceptional) (i : Fin (size m)) :
    Closed (fun a b : Fin (size m) => joined m a b = true) (Set.range fun j : Fin 6 => (⟨seedAt m j, (seed_all m).1 j⟩ : Fin (size m))) i ∨ m ∈ free ∧ lose (rowOf m) i = true := by
  have h := parts (by norm_num) (by norm_num) closes_all m
  unfold closes at h
  have no : [86, 107, 130, 298, 553, 555].contains m.val = false := by
    have : ∀ m : Graph, m ∉ proper → m ≠ exceptional → [86, 107, 130, 298, 553, 555].contains m.val = false := by decide +kernel
    exact this m h1 h2
  simp only [no, Bool.false_or, List.all_eq_true] at h
  have h := h i.1 (List.mem_range.2 i.2)
  rw [Bool.or_eq_true, Bool.and_eq_true] at h
  refine h.imp (fun h => ?_) fun h => ⟨?_, h.2⟩
  · refine (close_sound _ _ _ (fun j hj => ?_) i.1 h).2
    have bits : ∃ k : Fin 6, seedAt m k = j := by
      unfold start at hj
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hj
      rcases hj with ((((hj | hj) | hj) | hj) | hj) | hj
      exacts [⟨0, hj⟩, ⟨1, hj⟩, ⟨2, hj⟩, ⟨3, hj⟩, ⟨4, hj⟩, ⟨5, hj⟩]
    obtain ⟨k, rfl⟩ := bits
    exact ⟨(seed_all m).1 k, .start ⟨k, rfl⟩⟩
  · have : ∀ m : Graph, [28, 75, 84, 133].contains m.val = true → m ∈ free := by decide +kernel
    exact this m h.1

/-! ### The tables and the four graphs with freedom -/

/-- The numbers of graphs with 22 to 26 rays. -/
theorem table_size : [22, 23, 24, 25, 26].map (fun n => (rows.filter fun r => r.1 == n).length) = [1, 17, 156, 325, 246] := by decide +kernel
/-- The numbers of graphs with `E = 14, 18, ..., 29`. -/
theorem table_number : [14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29].map (fun n => (rows.filter fun r => r.2.1 == n).length) = [1, 2, 26, 47, 45, 45, 61, 130, 84, 62, 106, 87, 49] := by decide +kernel

theorem numbers : (rows.all fun r => r.2.1 == 14 || (Nat.ble 18 r.2.1 && Nat.ble r.2.1 29)) = true := by decide +kernel
theorem number_range (m : Graph) : number m = 14 ∨ 18 ≤ number m ∧ number m ≤ 29 := by
  have h := List.all_eq_true.1 numbers (rowOf m) (by unfold rowOf; rw [List.getD_eq_getElem _ _ (by rw [rows_length]; exact m.2)]; exact List.getElem_mem _)
  rw [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Nat.ble_eq] at h; exact h

/-- **The loose rays of the four graphs**: each has one partner, and both have only the pole as another neighbour; a further ray `w` exists. -/
theorem free_data : ∀ m ∈ free, ∃ p : Fin (size m), ∀ a : Fin (size m), lose (rowOf m) a = true → ∃ b : Fin (size m), lose (rowOf m) b = true ∧ a ≠ b ∧ p ≠ a ∧ p ≠ b ∧ (∀ j : Fin (size m), joined m a j = true ↔ j = b ∨ j = p) ∧
    (∀ j : Fin (size m), joined m j a = true ↔ j = b ∨ j = p) ∧ (∀ j : Fin (size m), joined m j b = true ↔ j = a ∨ j = p) ∧ ∃ w : Fin (size m), w ≠ a ∧ w ≠ b ∧ w ≠ p := fun m hm => by
  rw [free, mem_insert, mem_insert, mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact ⟨⟨22, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨⟨23, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨⟨23, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨⟨23, by decide +kernel⟩, by decide +kernel⟩

theorem loose_iff : ∀ m ∈ free, ∀ i, Loose m i ↔ lose (rowOf m) i = true := fun m hm => by
  rw [free, mem_insert, mem_insert, mem_insert, mem_singleton] at hm
  unfold Loose
  rcases hm with rfl | rfl | rfl | rfl <;> decide +kernel

/-- There are 6, 2, 2 and 2 loose rays. -/
theorem loose_count : [28, 75, 84, 133].map (fun m => let r := rows.getD m (0, 0, 0, 0, 0); ((List.range r.1).filter fun i => lose r i).length) = [6, 2, 2, 2] := by decide +kernel

end RepeatedNine
