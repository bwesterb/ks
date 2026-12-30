import TenRequired.Data

/-! # The checks in the kernel, on whole numbers -/

namespace TenRequired

def dot : List ℤ → List ℤ → ℤ
  | a :: l, b :: m => a * b + dot l m
  | _, _ => 0

/-- The contact inequality at one pair of knots. -/
def pairOK (a b : Row) : Bool :=
  decide (dot a.2.1 b.1 * (32 * 10 ^ 20) +
    max 0 (2443 * ((a.2.2.1 * b.2.2.1 - 2 * 10 ^ 30) * (3 * 10 ^ 30 - a.2.2.1 * b.2.2.1))) ≤
      (pM + a.2.2.2 + b.2.2.2) * (32 * 10 ^ 55))

def pairsOK : List Row → Bool
  | [] => true
  | a :: l => (a :: l).all (pairOK a) && pairsOK l

/-- One start `i` of a gap: `q_i + g_i + ψ_d ≤ q_(i+d)`. -/
def gapsOK (s : ℤ) : List ℤ → List ℤ → List ℤ → Bool
  | f :: fs, p :: ps, q :: qs => decide (s + (f - p) ≤ q) && gapsOK s fs ps qs
  | _, _, [] => true
  | _, _, _ => false

theorem pairs_ok : pairsOK rows = true := by decide +kernel

end TenRequired
