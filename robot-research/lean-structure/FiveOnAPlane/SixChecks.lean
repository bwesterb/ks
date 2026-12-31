import FiveOnAPlane.Types
import FiveOnAPlane.StatementSix

/-! # The finite facts about the eight tables (math-model 053d), evaluated by the kernel

One theorem for each table, since one evaluation for all eight needs more than 4 GB. -/

open ThreeOnAPlane TriangleRules BowTies FifteenActive SeventeenActive

namespace FiveOnAPlane

/-- The marked labels 17 to 22 as a number. -/
def mark6 : ℕ := 8257536

/-- The number of ones of `O` below `n`. -/
def ones (n O : ℕ) : ℕ := ((List.range n).filter fun i => O.testBit i).length

theorem box6_0 : boxOk r6_0 24 z6_0 m6_0 = true := by decide +kernel
theorem box6_1 : boxOk r6_1 24 z6_1 m6_1 = true := by decide +kernel
theorem box6_2 : boxOk r6_2 24 z6_2 m6_2 = true := by decide +kernel
theorem box6_3 : boxOk r6_3 24 z6_3 m6_3 = true := by decide +kernel
theorem box6_4 : boxOk r6_4 24 z6_4 m6_4 = true := by decide +kernel
theorem box6_5 : boxOk r6_5 24 z6_5 m6_5 = true := by decide +kernel
theorem box6_6 : boxOk r6_6 24 z6_6 m6_6 = true := by decide +kernel
theorem box6_7 : boxOk r6_7 24 z6_7 m6_7 = true := by decide +kernel

theorem box6 : ∀ k : Fin 8, boxOk (rows6 k) 24 (approx6 k) (inv6 k) = true
  | 0 => box6_0
  | 1 => box6_1
  | 2 => box6_2
  | 3 => box6_3
  | 4 => box6_4
  | 5 => box6_5
  | 6 => box6_6
  | 7 => box6_7

theorem sep6a_0 : ∀ i ∈ Finset.range 24, bit r6_0 i i = false := by decide +kernel
theorem sep6a_1 : ∀ i ∈ Finset.range 24, bit r6_1 i i = false := by decide +kernel
theorem sep6a_2 : ∀ i ∈ Finset.range 24, bit r6_2 i i = false := by decide +kernel
theorem sep6a_3 : ∀ i ∈ Finset.range 24, bit r6_3 i i = false := by decide +kernel
theorem sep6a_4 : ∀ i ∈ Finset.range 24, bit r6_4 i i = false := by decide +kernel
theorem sep6a_5 : ∀ i ∈ Finset.range 24, bit r6_5 i i = false := by decide +kernel
theorem sep6a_6 : ∀ i ∈ Finset.range 24, bit r6_6 i i = false := by decide +kernel
theorem sep6a_7 : ∀ i ∈ Finset.range 24, bit r6_7 i i = false := by decide +kernel

theorem sep6a : ∀ k : Fin 8, ∀ i ∈ Finset.range 24, bit (rows6 k) i i = false
  | 0 => sep6a_0
  | 1 => sep6a_1
  | 2 => sep6a_2
  | 3 => sep6a_3
  | 4 => sep6a_4
  | 5 => sep6a_5
  | 6 => sep6a_6
  | 7 => sep6a_7

theorem sep6b_0 : ∀ i ∈ Finset.range 24, ∀ j ∈ Finset.range 24, i ≠ j → ∃ m ∈ Finset.range 24, bit r6_0 m i = true ∧ bit r6_0 m j = false := by decide +kernel
theorem sep6b_1 : ∀ i ∈ Finset.range 24, ∀ j ∈ Finset.range 24, i ≠ j → ∃ m ∈ Finset.range 24, bit r6_1 m i = true ∧ bit r6_1 m j = false := by decide +kernel
theorem sep6b_2 : ∀ i ∈ Finset.range 24, ∀ j ∈ Finset.range 24, i ≠ j → ∃ m ∈ Finset.range 24, bit r6_2 m i = true ∧ bit r6_2 m j = false := by decide +kernel
theorem sep6b_3 : ∀ i ∈ Finset.range 24, ∀ j ∈ Finset.range 24, i ≠ j → ∃ m ∈ Finset.range 24, bit r6_3 m i = true ∧ bit r6_3 m j = false := by decide +kernel
theorem sep6b_4 : ∀ i ∈ Finset.range 24, ∀ j ∈ Finset.range 24, i ≠ j → ∃ m ∈ Finset.range 24, bit r6_4 m i = true ∧ bit r6_4 m j = false := by decide +kernel
theorem sep6b_5 : ∀ i ∈ Finset.range 24, ∀ j ∈ Finset.range 24, i ≠ j → ∃ m ∈ Finset.range 24, bit r6_5 m i = true ∧ bit r6_5 m j = false := by decide +kernel
theorem sep6b_6 : ∀ i ∈ Finset.range 24, ∀ j ∈ Finset.range 24, i ≠ j → ∃ m ∈ Finset.range 24, bit r6_6 m i = true ∧ bit r6_6 m j = false := by decide +kernel
theorem sep6b_7 : ∀ i ∈ Finset.range 24, ∀ j ∈ Finset.range 24, i ≠ j → ∃ m ∈ Finset.range 24, bit r6_7 m i = true ∧ bit r6_7 m j = false := by decide +kernel

theorem sep6b : ∀ k : Fin 8, ∀ i ∈ Finset.range 24, ∀ j ∈ Finset.range 24, i ≠ j → ∃ m ∈ Finset.range 24, bit (rows6 k) m i = true ∧ bit (rows6 k) m j = false
  | 0 => sep6b_0
  | 1 => sep6b_1
  | 2 => sep6b_2
  | 3 => sep6b_3
  | 4 => sep6b_4
  | 5 => sep6b_5
  | 6 => sep6b_6
  | 7 => sep6b_7

theorem list6a_0 : ∀ O ∈ enum r6_0 23, okMask r6_0 23 O = true := by decide +kernel
theorem list6a_1 : ∀ O ∈ enum r6_1 23, okMask r6_1 23 O = true := by decide +kernel
theorem list6a_2 : ∀ O ∈ enum r6_2 23, okMask r6_2 23 O = true := by decide +kernel
theorem list6a_3 : ∀ O ∈ enum r6_3 23, okMask r6_3 23 O = true := by decide +kernel
theorem list6a_4 : ∀ O ∈ enum r6_4 23, okMask r6_4 23 O = true := by decide +kernel
theorem list6a_5 : ∀ O ∈ enum r6_5 23, okMask r6_5 23 O = true := by decide +kernel
theorem list6a_6 : ∀ O ∈ enum r6_6 23, okMask r6_6 23 O = true := by decide +kernel
theorem list6a_7 : ∀ O ∈ enum r6_7 23, okMask r6_7 23 O = true := by decide +kernel

theorem list6a : ∀ k : Fin 8, ∀ O ∈ enum (rows6 k) 23, okMask (rows6 k) 23 O = true
  | 0 => list6a_0
  | 1 => list6a_1
  | 2 => list6a_2
  | 3 => list6a_3
  | 4 => list6a_4
  | 5 => list6a_5
  | 6 => list6a_6
  | 7 => list6a_7

theorem list6b_0 : (enum r6_0 23).Nodup := by decide +kernel
theorem list6b_1 : (enum r6_1 23).Nodup := by decide +kernel
theorem list6b_2 : (enum r6_2 23).Nodup := by decide +kernel
theorem list6b_3 : (enum r6_3 23).Nodup := by decide +kernel
theorem list6b_4 : (enum r6_4 23).Nodup := by decide +kernel
theorem list6b_5 : (enum r6_5 23).Nodup := by decide +kernel
theorem list6b_6 : (enum r6_6 23).Nodup := by decide +kernel
theorem list6b_7 : (enum r6_7 23).Nodup := by decide +kernel

theorem list6b : ∀ k : Fin 8, (enum (rows6 k) 23).Nodup
  | 0 => list6b_0
  | 1 => list6b_1
  | 2 => list6b_2
  | 3 => list6b_3
  | 4 => list6b_4
  | 5 => list6b_5
  | 6 => list6b_6
  | 7 => list6b_7

theorem list6c_0 : ∀ O ∈ enum r6_0 23, O < 2 ^ 23 := by decide +kernel
theorem list6c_1 : ∀ O ∈ enum r6_1 23, O < 2 ^ 23 := by decide +kernel
theorem list6c_2 : ∀ O ∈ enum r6_2 23, O < 2 ^ 23 := by decide +kernel
theorem list6c_3 : ∀ O ∈ enum r6_3 23, O < 2 ^ 23 := by decide +kernel
theorem list6c_4 : ∀ O ∈ enum r6_4 23, O < 2 ^ 23 := by decide +kernel
theorem list6c_5 : ∀ O ∈ enum r6_5 23, O < 2 ^ 23 := by decide +kernel
theorem list6c_6 : ∀ O ∈ enum r6_6 23, O < 2 ^ 23 := by decide +kernel
theorem list6c_7 : ∀ O ∈ enum r6_7 23, O < 2 ^ 23 := by decide +kernel

theorem list6c : ∀ k : Fin 8, ∀ O ∈ enum (rows6 k) 23, O < 2 ^ 23
  | 0 => list6c_0
  | 1 => list6c_1
  | 2 => list6c_2
  | 3 => list6c_3
  | 4 => list6c_4
  | 5 => list6c_5
  | 6 => list6c_6
  | 7 => list6c_7

theorem plane6_0 : ∀ i ∈ Finset.range 23, bit r6_0 23 i = mark6.testBit i := by decide +kernel
theorem plane6_1 : ∀ i ∈ Finset.range 23, bit r6_1 23 i = mark6.testBit i := by decide +kernel
theorem plane6_2 : ∀ i ∈ Finset.range 23, bit r6_2 23 i = mark6.testBit i := by decide +kernel
theorem plane6_3 : ∀ i ∈ Finset.range 23, bit r6_3 23 i = mark6.testBit i := by decide +kernel
theorem plane6_4 : ∀ i ∈ Finset.range 23, bit r6_4 23 i = mark6.testBit i := by decide +kernel
theorem plane6_5 : ∀ i ∈ Finset.range 23, bit r6_5 23 i = mark6.testBit i := by decide +kernel
theorem plane6_6 : ∀ i ∈ Finset.range 23, bit r6_6 23 i = mark6.testBit i := by decide +kernel
theorem plane6_7 : ∀ i ∈ Finset.range 23, bit r6_7 23 i = mark6.testBit i := by decide +kernel

theorem plane6 : ∀ k : Fin 8, ∀ i ∈ Finset.range 23, bit (rows6 k) 23 i = mark6.testBit i
  | 0 => plane6_0
  | 1 => plane6_1
  | 2 => plane6_2
  | 3 => plane6_3
  | 4 => plane6_4
  | 5 => plane6_5
  | 6 => plane6_6
  | 7 => plane6_7

theorem zero6_0 : ∀ O ∈ enum r6_0 23, Nat.land O mark6 ≠ 0 := by decide +kernel
theorem zero6_1 : ∀ O ∈ enum r6_1 23, Nat.land O mark6 ≠ 0 := by decide +kernel
theorem zero6_2 : ∀ O ∈ enum r6_2 23, Nat.land O mark6 ≠ 0 := by decide +kernel
theorem zero6_3 : ∀ O ∈ enum r6_3 23, Nat.land O mark6 ≠ 0 := by decide +kernel
theorem zero6_4 : ∀ O ∈ enum r6_4 23, Nat.land O mark6 ≠ 0 := by decide +kernel
theorem zero6_5 : ∀ O ∈ enum r6_5 23, Nat.land O mark6 ≠ 0 := by decide +kernel
theorem zero6_6 : ∀ O ∈ enum r6_6 23, Nat.land O mark6 ≠ 0 := by decide +kernel
theorem zero6_7 : ∀ O ∈ enum r6_7 23, Nat.land O mark6 ≠ 0 := by decide +kernel

theorem zero6 : ∀ k : Fin 8, ∀ O ∈ enum (rows6 k) 23, Nat.land O mark6 ≠ 0
  | 0 => zero6_0
  | 1 => zero6_1
  | 2 => zero6_2
  | 3 => zero6_3
  | 4 => zero6_4
  | 5 => zero6_5
  | 6 => zero6_6
  | 7 => zero6_7

theorem single6_0 : ∀ i ∈ Finset.range 23, mark6.testBit i = true → ∃ O ∈ enum r6_0 23, Nat.land O mark6 = 2 ^ i := by decide +kernel
theorem single6_1 : ∀ i ∈ Finset.range 23, mark6.testBit i = true → ∃ O ∈ enum r6_1 23, Nat.land O mark6 = 2 ^ i := by decide +kernel
theorem single6_2 : ∀ i ∈ Finset.range 23, mark6.testBit i = true → ∃ O ∈ enum r6_2 23, Nat.land O mark6 = 2 ^ i := by decide +kernel
theorem single6_3 : ∀ i ∈ Finset.range 23, mark6.testBit i = true → ∃ O ∈ enum r6_3 23, Nat.land O mark6 = 2 ^ i := by decide +kernel
theorem single6_4 : ∀ i ∈ Finset.range 23, mark6.testBit i = true → ∃ O ∈ enum r6_4 23, Nat.land O mark6 = 2 ^ i := by decide +kernel
theorem single6_5 : ∀ i ∈ Finset.range 23, mark6.testBit i = true → ∃ O ∈ enum r6_5 23, Nat.land O mark6 = 2 ^ i := by decide +kernel
theorem single6_6 : ∀ i ∈ Finset.range 23, mark6.testBit i = true → ∃ O ∈ enum r6_6 23, Nat.land O mark6 = 2 ^ i := by decide +kernel
theorem single6_7 : ∀ i ∈ Finset.range 23, mark6.testBit i = true → ∃ O ∈ enum r6_7 23, Nat.land O mark6 = 2 ^ i := by decide +kernel

theorem single6 : ∀ k : Fin 8, ∀ i ∈ Finset.range 23, mark6.testBit i = true → ∃ O ∈ enum (rows6 k) 23, Nat.land O mark6 = 2 ^ i
  | 0 => single6_0
  | 1 => single6_1
  | 2 => single6_2
  | 3 => single6_3
  | 4 => single6_4
  | 5 => single6_5
  | 6 => single6_6
  | 7 => single6_7

theorem pairs6_0 : ∀ i ∈ Finset.range 23, ∀ j ∈ Finset.range 23, mark6.testBit i = true → mark6.testBit j = true → i ≠ j → ∀ a b : Bool,
    ∃ O ∈ enum r6_0 23, O.testBit i = a ∧ O.testBit j = b := by decide +kernel
theorem pairs6_1 : ∀ i ∈ Finset.range 23, ∀ j ∈ Finset.range 23, mark6.testBit i = true → mark6.testBit j = true → i ≠ j → ∀ a b : Bool,
    ∃ O ∈ enum r6_1 23, O.testBit i = a ∧ O.testBit j = b := by decide +kernel
theorem pairs6_2 : ∀ i ∈ Finset.range 23, ∀ j ∈ Finset.range 23, mark6.testBit i = true → mark6.testBit j = true → i ≠ j → ∀ a b : Bool,
    ∃ O ∈ enum r6_2 23, O.testBit i = a ∧ O.testBit j = b := by decide +kernel
theorem pairs6_3 : ∀ i ∈ Finset.range 23, ∀ j ∈ Finset.range 23, mark6.testBit i = true → mark6.testBit j = true → i ≠ j → ∀ a b : Bool,
    ∃ O ∈ enum r6_3 23, O.testBit i = a ∧ O.testBit j = b := by decide +kernel
theorem pairs6_4 : ∀ i ∈ Finset.range 23, ∀ j ∈ Finset.range 23, mark6.testBit i = true → mark6.testBit j = true → i ≠ j → ∀ a b : Bool,
    ∃ O ∈ enum r6_4 23, O.testBit i = a ∧ O.testBit j = b := by decide +kernel
theorem pairs6_5 : ∀ i ∈ Finset.range 23, ∀ j ∈ Finset.range 23, mark6.testBit i = true → mark6.testBit j = true → i ≠ j → ∀ a b : Bool,
    ∃ O ∈ enum r6_5 23, O.testBit i = a ∧ O.testBit j = b := by decide +kernel
theorem pairs6_6 : ∀ i ∈ Finset.range 23, ∀ j ∈ Finset.range 23, mark6.testBit i = true → mark6.testBit j = true → i ≠ j → ∀ a b : Bool,
    ∃ O ∈ enum r6_6 23, O.testBit i = a ∧ O.testBit j = b := by decide +kernel
theorem pairs6_7 : ∀ i ∈ Finset.range 23, ∀ j ∈ Finset.range 23, mark6.testBit i = true → mark6.testBit j = true → i ≠ j → ∀ a b : Bool,
    ∃ O ∈ enum r6_7 23, O.testBit i = a ∧ O.testBit j = b := by decide +kernel

theorem pairs6 : ∀ k : Fin 8, ∀ i ∈ Finset.range 23, ∀ j ∈ Finset.range 23, mark6.testBit i = true → mark6.testBit j = true → i ≠ j → ∀ a b : Bool,
    ∃ O ∈ enum (rows6 k) 23, O.testBit i = a ∧ O.testBit j = b
  | 0 => pairs6_0
  | 1 => pairs6_1
  | 2 => pairs6_2
  | 3 => pairs6_3
  | 4 => pairs6_4
  | 5 => pairs6_5
  | 6 => pairs6_6
  | 7 => pairs6_7

theorem weight6_0 : ∀ w ∈ Finset.range 7, ((((enum r6_0 23).map fun O => Nat.land O mark6).dedup).filter fun O => Nat.beq (ones 23 O) w).length =
    (weights6 (0 : Fin 8)).getD w 0 := by decide +kernel
theorem weight6_1 : ∀ w ∈ Finset.range 7, ((((enum r6_1 23).map fun O => Nat.land O mark6).dedup).filter fun O => Nat.beq (ones 23 O) w).length =
    (weights6 (1 : Fin 8)).getD w 0 := by decide +kernel
theorem weight6_2 : ∀ w ∈ Finset.range 7, ((((enum r6_2 23).map fun O => Nat.land O mark6).dedup).filter fun O => Nat.beq (ones 23 O) w).length =
    (weights6 (2 : Fin 8)).getD w 0 := by decide +kernel
theorem weight6_3 : ∀ w ∈ Finset.range 7, ((((enum r6_3 23).map fun O => Nat.land O mark6).dedup).filter fun O => Nat.beq (ones 23 O) w).length =
    (weights6 (3 : Fin 8)).getD w 0 := by decide +kernel
theorem weight6_4 : ∀ w ∈ Finset.range 7, ((((enum r6_4 23).map fun O => Nat.land O mark6).dedup).filter fun O => Nat.beq (ones 23 O) w).length =
    (weights6 (4 : Fin 8)).getD w 0 := by decide +kernel
theorem weight6_5 : ∀ w ∈ Finset.range 7, ((((enum r6_5 23).map fun O => Nat.land O mark6).dedup).filter fun O => Nat.beq (ones 23 O) w).length =
    (weights6 (5 : Fin 8)).getD w 0 := by decide +kernel
theorem weight6_6 : ∀ w ∈ Finset.range 7, ((((enum r6_6 23).map fun O => Nat.land O mark6).dedup).filter fun O => Nat.beq (ones 23 O) w).length =
    (weights6 (6 : Fin 8)).getD w 0 := by decide +kernel
theorem weight6_7 : ∀ w ∈ Finset.range 7, ((((enum r6_7 23).map fun O => Nat.land O mark6).dedup).filter fun O => Nat.beq (ones 23 O) w).length =
    (weights6 (7 : Fin 8)).getD w 0 := by decide +kernel

theorem weight6 : ∀ k : Fin 8, ∀ w ∈ Finset.range 7, ((((enum (rows6 k) 23).map fun O => Nat.land O mark6).dedup).filter fun O => Nat.beq (ones 23 O) w).length =
    (weights6 k).getD w 0
  | 0 => weight6_0
  | 1 => weight6_1
  | 2 => weight6_2
  | 3 => weight6_3
  | 4 => weight6_4
  | 5 => weight6_5
  | 6 => weight6_6
  | 7 => weight6_7

theorem strings6_0 : ((((enum r6_0 23).map fun O => Nat.land O mark6).dedup).filter fun _ => true).length = number6 (0 : Fin 8) := by decide +kernel
theorem strings6_1 : ((((enum r6_1 23).map fun O => Nat.land O mark6).dedup).filter fun _ => true).length = number6 (1 : Fin 8) := by decide +kernel
theorem strings6_2 : ((((enum r6_2 23).map fun O => Nat.land O mark6).dedup).filter fun _ => true).length = number6 (2 : Fin 8) := by decide +kernel
theorem strings6_3 : ((((enum r6_3 23).map fun O => Nat.land O mark6).dedup).filter fun _ => true).length = number6 (3 : Fin 8) := by decide +kernel
theorem strings6_4 : ((((enum r6_4 23).map fun O => Nat.land O mark6).dedup).filter fun _ => true).length = number6 (4 : Fin 8) := by decide +kernel
theorem strings6_5 : ((((enum r6_5 23).map fun O => Nat.land O mark6).dedup).filter fun _ => true).length = number6 (5 : Fin 8) := by decide +kernel
theorem strings6_6 : ((((enum r6_6 23).map fun O => Nat.land O mark6).dedup).filter fun _ => true).length = number6 (6 : Fin 8) := by decide +kernel
theorem strings6_7 : ((((enum r6_7 23).map fun O => Nat.land O mark6).dedup).filter fun _ => true).length = number6 (7 : Fin 8) := by decide +kernel

theorem strings6 : ∀ k : Fin 8, ((((enum (rows6 k) 23).map fun O => Nat.land O mark6).dedup).filter fun _ => true).length = number6 k
  | 0 => strings6_0
  | 1 => strings6_1
  | 2 => strings6_2
  | 3 => strings6_3
  | 4 => strings6_4
  | 5 => strings6_5
  | 6 => strings6_6
  | 7 => strings6_7

theorem colour6_0 : (enum r6_0 23).length = colourings6 (0 : Fin 8) := by decide +kernel
theorem colour6_1 : (enum r6_1 23).length = colourings6 (1 : Fin 8) := by decide +kernel
theorem colour6_2 : (enum r6_2 23).length = colourings6 (2 : Fin 8) := by decide +kernel
theorem colour6_3 : (enum r6_3 23).length = colourings6 (3 : Fin 8) := by decide +kernel
theorem colour6_4 : (enum r6_4 23).length = colourings6 (4 : Fin 8) := by decide +kernel
theorem colour6_5 : (enum r6_5 23).length = colourings6 (5 : Fin 8) := by decide +kernel
theorem colour6_6 : (enum r6_6 23).length = colourings6 (6 : Fin 8) := by decide +kernel
theorem colour6_7 : (enum r6_7 23).length = colourings6 (7 : Fin 8) := by decide +kernel

theorem colour6 : ∀ k : Fin 8, (enum (rows6 k) 23).length = colourings6 k
  | 0 => colour6_0
  | 1 => colour6_1
  | 2 => colour6_2
  | 3 => colour6_3
  | 4 => colour6_4
  | 5 => colour6_5
  | 6 => colour6_6
  | 7 => colour6_7

end FiveOnAPlane
