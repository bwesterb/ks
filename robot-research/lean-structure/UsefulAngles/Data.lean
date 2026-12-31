import UsefulAngles.Statement

/-!
# The numbers of the lines, by computation

READ THIS.  `number L i`, `ordinary L i`, `mate L i`: bases through the ray `i` of the list `L`, two of them?, ordinary mates.  `line_data`: for the nineteen lines of `table` and `further` these numbers are those of the text.
-/

open OrdinaryInteriors (line)

namespace UsefulAngles

abbrev Lst := List (Finset (Fin 29))

def number (L : Lst) (i : Fin 29) : ℕ := (L.filter fun t => decide (i ∈ t)).length
def ordinary (L : Lst) (i : Fin 29) : Bool := Nat.ble 2 (number L i)
def mate (L : Lst) (i : Fin 29) : ℕ := (Finset.univ.filter fun u => (!decide (u = i) && ordinary L u && L.any fun t => decide (i ∈ t) && decide (u ∈ t)) = true).card

/-- What is computed about a line. -/
structure Data (L : Lst) (l d c : ℕ) : Prop where
  nodup : L.Nodup
  length : L.length = 12
  flat : ∀ i, number L i = 1 ∨ number L i = 2
  loose : (L.filter fun t => (List.finRange 29).all fun i => !(decide (i ∈ t) && ordinary L i)).length = l
  delta : ∑ i, (if ordinary L i = true then mate L i - 2 else 0) = d
  one : (Finset.univ.filter fun i => (ordinary L i && Nat.beq (mate L i) 1) = true).card = c

theorem line_data : ∀ r ∈ table ++ further, Data (line r.i) r.l r.d r.c := by
  have h : ∀ r ∈ table ++ further, (line r.i).Nodup ∧ (line r.i).length = 12 ∧ (∀ i, number (line r.i) i = 1 ∨ number (line r.i) i = 2) ∧
      ((line r.i).filter fun t => (List.finRange 29).all fun i => !(decide (i ∈ t) && ordinary (line r.i) i)).length = r.l ∧
      ∑ i, (if ordinary (line r.i) i = true then mate (line r.i) i - 2 else 0) = r.d ∧ (Finset.univ.filter fun i => (ordinary (line r.i) i && Nat.beq (mate (line r.i) i) 1) = true).card = r.c := by decide +kernel
  exact fun r hr => ⟨(h r hr).1, (h r hr).2.1, (h r hr).2.2.1, (h r hr).2.2.2.1, (h r hr).2.2.2.2.1, (h r hr).2.2.2.2.2⟩

/-- **The columns `B` and "pairs at least"** of the text; `⌈B/2⌉ = (B + 1) / 2`. -/
theorem columns_eq : (table.map fun r : Entry => (r.B, (r.B + 1) / 2)) = columns := by decide +kernel

/-- With `c` added back: at least seven pairs on line 33, five on line 41; positive on 26 and 30. -/
theorem back : (table.map fun r : Entry => (r.i, (r.B + (r.c : ℤ) + 1) / 2)).lookup 33 = some 7 ∧ (table.map fun r : Entry => (r.i, (r.B + (r.c : ℤ) + 1) / 2)).lookup 41 = some 5 ∧ ∀ r ∈ further, r.B ≤ 0 ∧ 0 < r.B + (r.c : ℤ) := by decide +kernel

end UsefulAngles
