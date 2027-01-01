import PendantPairs.Table

/-! # The table of section 2: matchings of six in the 78 patterns -/

namespace FiveIndependent.Table
open PendantPairs.Table

/-- The number of sets of `k` pairwise disjoint edges among `l` that avoid the bases in `used`. -/
def num : List Edge → List (ℕ × ℕ) → ℕ → ℕ
  | [], _, k => if k = 0 then 1 else 0
  | e :: l, used, k => num l used k + if k = 0 ∨ used.contains e.1 ∨ used.contains e.2 then 0 else num l (e.1 :: e.2 :: used) (k - 1)

def six (s : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × ℕ) : ℕ := num (edges s) [] 6

/-- **The table**: patterns with six disjoint edges, and such sets, without and with a full base. -/
theorem table : (codes.filter fun s => full s = 0 ∧ 0 < six s).length = 14 ∧ ((codes.filter fun s => full s = 0).map six).sum = 42 ∧
    (codes.filter fun s => 1 ≤ full s ∧ 0 < six s).length = 4 ∧ ((codes.filter fun s => 1 ≤ full s).map six).sum = 8 := by decide +kernel

/-- Without a full base: six disjoint edges are possible exactly if just one component has odd order. -/
theorem odd : ∀ s ∈ codes, full s = 0 → (0 < six s ↔ s.1.1 % 2 + s.2.1.1 % 2 + s.2.2.1.1 % 2 + s.2.2.2 % 2 = 1) := by decide +kernel

end FiveIndependent.Table
