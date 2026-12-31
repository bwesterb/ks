import TwentySevenExtra.Main

/-!
# Controls

* `record_counts`: 844 records, 83 of them with the flag, all with `H ≤ 1` (the text's numbers).
* `#guard`: the rows of section 4 computed from these records with condition (2), as in `capacity_rows` (evaluated, not a theorem): 1864 with `U` from 7 to 11, and 71 with `U` from 8 to 12.
* `saving_needed`, `old_price_too_large`: the table of the tree is false without the saving `3 * 57000`, and false with the price of `BlockedCandidates` for the centre of code 10.
* `core_example`: the labelled pentagon with six loose bases exists as a list of bases.
-/

namespace TwentySevenExtra

open BlockedCandidates

set_option maxRecDepth 100000

/-! ### The records -/

def code (l : List ℕ) : ℕ := l.foldl (fun a b => 16 * a + b) 0
/-- Strictly increasing. -/
def incr : List ℕ → Bool
  | a :: b :: l => Nat.blt a b && incr (b :: l)
  | _ => true

def merge : ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _ => []
  | _ + 1, [], l => l
  | _ + 1, l, [] => l
  | n + 1, a :: l, b :: m => if Nat.blt a b then a :: merge n l (b :: m) else if Nat.blt b a then b :: merge n (a :: l) m else a :: merge n l m
def pass : List (List ℕ) → List (List ℕ)
  | a :: b :: l => merge (a.length + b.length + 1) a b :: pass l
  | l => l
/-- The different members, in order. -/
def sorted (l : List ℕ) : List ℕ := ((List.range 20).foldl (fun a _ => pass a) (l.map fun a => [a])).flatten

theorem record_counts : records.length = 844 ∧ tripleRecords.length = 83 ∧ (records.all fun r => Nat.ble (r.getD 0 0) 1 && Nat.beq r.length 15) = true := by decide +kernel
-- all different (evaluated by the compiler, not proved by the kernel)
#guard (sorted (records.map code)).length == 844 && incr (sorted (records.map code))

/-! ### The rows of section 4 -/

/-- The choices that avoid the internal pair of type `k`. -/
def choices (k : ℕ) : List (List ℕ) := (List.range 12).sublists.filter fun S =>
  ([[0, 1, 5], [1, 2, 6], [2, 3, 7], [3, 4, 8], [4, 0, 9], [5, 10, 11]].all fun A => Nat.beq (S.filter fun i => A.contains i).length 1) &&
    !(S.contains 10 && ((Nat.beq k 1 && S.contains 7) || (Nat.beq k 2 && S.contains 3)))

def inside (k i : ℕ) : ℕ := if (Nat.beq k 1 && (Nat.beq i 7 || Nat.beq i 10)) || (Nat.beq k 2 && (Nat.beq i 3 || Nat.beq i 10)) then 1 else 0

/-- The capacities of a record: `k` the type, `a` the part of `u` in `δ(u) + δ(v)`, `e` the place of the private core ray with three extra neighbours (`5`: none). -/
def caps (r : List ℕ) (k a e : ℕ) : Option (List ℕ) :=
  let g := fun i => r.getD i 0
  let tot := [g 1, g 2, g 3, g 4, g 5, g 6, 2 - g 7, 2 - g 8, 2 - g 9, 2 - g 10, 2 - a, 2 - (g 11 - a)]
  if Nat.blt (g 11) a || Nat.blt 1 (g 11 - a) || (Nat.blt 5 e && Nat.blt (tot.getD e 0) 2) then none else
  let up := (List.range 12).map fun i => tot.getD i 0 + if Nat.blt 5 e && Nat.beq e i then 1 else 0
  if (List.range 12).all fun i => Nat.ble (inside k i) (up.getD i 0) then some ((List.range 12).map fun i => up.getD i 0 - inside k i) else none

def good (Ss : List (List ℕ)) (c : List ℕ) : Bool := Ss.all fun S => Nat.ble 3 (S.map fun i => c.getD i 0).sum && Nat.ble 2 (S.filter fun i => Nat.blt 0 (c.getD i 0)).length

/-- The normal form under the reflection (types 0, 2) and the exchange of `u`, `v` (type 0). -/
def norm (k : ℕ) (c : List ℕ) : ℕ :=
  let t := fun c : List ℕ => if Nat.beq k 0 && Nat.blt (c.getD 11 0) (c.getD 10 0) then c.take 10 ++ [c.getD 11 0, c.getD 10 0] else c
  let d := [1, 0, 4, 3, 2, 5, 9, 8, 7, 6, 10, 11].map fun i => c.getD i 0
  if Nat.beq k 1 then code (t c) else min (code (t c)) (code (t d))

/-- The rows with loose excess `h`: `U`, type and capacities in one number. -/
def rowsAt (h : ℕ) : List ℕ := sorted ((List.range 3).flatMap fun k => let Ss := choices k
  records.flatMap fun r => (List.range 2).flatMap fun a => ((List.range 12).filter fun e => Nat.ble 5 e && Nat.beq (h + if Nat.blt 5 e then 1 else 0) (r.getD 0 0)).flatMap fun e =>
    match caps r k a e with
    | none => []
    | some c => if good Ss c then [(26 - (if Nat.beq k 0 then 0 else 1) - c.sum) * 16 ^ 13 + k * 16 ^ 12 + norm k c] else [])

def range (l : List ℕ) : ℕ × ℕ := (l.foldr (fun a b => min (a / 16 ^ 13) b) 100, l.foldr (fun a b => max (a / 16 ^ 13) b) 0)

-- evaluated by the compiler, not proved by the kernel (a control of the data only)
#guard ((rowsAt 0).length, range (rowsAt 0)) == (1864, 7, 11) && ((rowsAt 1).length, range (rowsAt 1)) == (71, 8, 12)
#guard (choices 0).length == 17

/-! ### The tree -/

/-- `last` without the saving of section 2. -/
def lastPlain (M s1 s2 t1 t2 u w r v : ℕ) (_ : Bool) : Bool := last M s1 s2 t1 t2 u w r v false
/-- `last` with the price of 056r in the library. -/
def lastOld (M s1 s2 t1 t2 u _ r v : ℕ) (z : Bool) : Bool := last M s1 s2 t1 t2 u u r v z

theorem saving_needed : ∀ M ∈ [4, 5, 6, 7], splitAll (lastPlain M (least false 3 (M - 4)) (least true 3 (M - 4)) (least false 2 (M - 4)) (least true 2 (M - 4))) eT M 0 0 0 0 false = false := by
  decide +kernel
theorem old_price_too_large : splitAll (lastOld 6 (least false 3 2) (least true 3 2) (least false 2 2) (least true 2 2)) eT 6 0 0 0 0 false = false := by decide +kernel

/-! ### A labelled pentagon -/

def exT : Finset (Finset (Fin 30)) := {{0, 1, 5}, {1, 2, 6}, {2, 3, 7}, {3, 4, 8}, {4, 0, 9}, {5, 10, 11}, {12, 13, 14}, {15, 16, 17}, {18, 19, 20}, {21, 22, 23}, {24, 25, 26}, {27, 28, 29}}

def exY : Fin 5 → Fin 30 := ![0, 1, 2, 3, 4]
def exF : Fin 5 → Fin 30 := ![5, 6, 7, 8, 9]
def exL : Fin 6 → Finset (Fin 30) := ![{12, 13, 14}, {15, 16, 17}, {18, 19, 20}, {21, 22, 23}, {24, 25, 26}, {27, 28, 29}]

/-- For any way to decide equality. -/
lemma ex_bases [inst : DecidableEq (Fin 30)] : (∀ i, ({exY i, exY (i + 1), exF i} : Finset (Fin 30)) ∈ exT) ∧ ({exF 0, 10, 11} : Finset (Fin 30)) ∈ exT ∧
    ∀ t ∈ exT, (∃ i, t = {exY i, exY (i + 1), exF i}) ∨ t = {exF 0, 10, 11} ∨ ∃ j, t = exL j := by
  obtain rfl : inst = instDecidableEqFin 30 := Subsingleton.elim _ _
  have e : exT = (Finset.univ.image fun i => ({exY i, exY (i + 1), exF i} : Finset (Fin 30))) ∪ {{exF 0, 10, 11}} ∪ Finset.univ.image exL := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, fun t ht => ?_⟩
  rw [e, Finset.mem_union, Finset.mem_union, Finset.mem_image, Finset.mem_image, Finset.mem_singleton] at ht
  rcases ht with (⟨i, -, h⟩ | h) | ⟨j, -, h⟩
  exacts [Or.inl ⟨i, h.symm⟩, Or.inr (Or.inl h), Or.inr (Or.inr ⟨j, h.symm⟩)]
lemma ex_apart : (∀ j, exL j ∈ exT) ∧ Function.Injective (ray exY exF 10 11) ∧ (∀ j k, ray exY exF 10 11 k ∉ exL j) ∧ ∀ i j, i ≠ j → Disjoint (exL i) (exL j) := by decide +kernel

theorem core_example : Core exT exY exF 10 11 exL ∧ exT.card = 12 ∧ (exT.biUnion id).card = 30 :=
  ⟨⟨(ex_bases (inst := fun a b => Classical.propDecidable (a = b))).1, (ex_bases (inst := fun a b => Classical.propDecidable (a = b))).2.1, ex_apart.1, (ex_bases (inst := fun a b => Classical.propDecidable (a = b))).2.2, ex_apart.2.1, ex_apart.2.2.1, ex_apart.2.2.2⟩, by decide +kernel, by decide +kernel⟩

end TwentySevenExtra
