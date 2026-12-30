import SixCycles.Box

/-! # The kernel's check of the boxes: the sum of the six losses is at least 0.920

376 000 boxes; `BoxA`, …, `BoxD` have the parts around the smallest value, in different files because of the memory. -/

namespace SixCycles

/-- `920 · 4096²`. -/
abbrev lim : ℕ := 15435038720

/-- The box of width `w` at `(w i, w j, w k)`. -/
def cell (sg : Bool) (w i j k : ℕ) : Bool :=
  runN sg 15435038720 40 (w * i) (w * i + w) (w * j) (w * j + w) (w * k) (w * k + w)

theorem plus : runN true 15435038720 40 0 4096 0 4096 0 4096 = true := by decide +kernel
theorem rest : ((List.range 8).all fun i => (List.range (i + 1)).all fun j => (List.range 8).all fun k =>
    (Nat.beq i 6 && Nat.beq j 6 && (Nat.beq k 3 || Nat.beq k 4)) || cell false 512 i j k) = true := by decide +kernel

/-- The boxes of width 64 near the smallest value, numbered. -/
def small (m : ℕ) : Bool := cell false 64 (48 + m / 128) (48 + m / 16 % 8) (24 + m % 16)
/-- `n` of them from `a` on. -/
def part (a n : ℕ) : Bool := (List.range n).all fun t => small (a + t)

end SixCycles
