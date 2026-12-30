import WeightedWinners.Statement
import Mathlib.Data.Int.Order.Basic

/-!
# The five profiles: arithmetic, with the kernel
-/

namespace ThreeBowTies

/-- Twice the allowance of a centre with the surcharges it causes. -/
def U2 (m q : ℕ) : ℕ :=
  if m = 1 then 469888 else if m = 2 then (if q = 0 then 907110 else if q = 1 then 923443 else 939776)
  else if m = 3 then (if q = 0 then 1079927 else 1099776) else if m = 4 then 1244192 else 0

/-- Number of pairs of centres with `m + q = 4`. -/
def n4 (a b c : ℕ) : ℕ :=
  (if a = 4 ∧ b = 4 then 1 else 0) + (if a = 4 ∧ c = 4 then 1 else 0) + (if b = 4 ∧ c = 4 then 1 else 0)

/-- Twice the number of centres with `m = 2`, `q = 0`. -/
def n2 (m₀ m₁ m₂ q₀ q₁ q₂ : ℕ) : ℕ :=
  (if m₀ = 2 ∧ q₀ = 0 then 2 else 0) + (if m₁ = 2 ∧ q₁ = 0 then 2 else 0) + (if m₂ = 2 ∧ q₂ = 0 then 2 else 0)

/-- An upper bound for twice the excess, with `h` for twice the ends above degree two. -/
def VV (m₀ m₁ m₂ b₀ b₁ b₂ : ℕ) : ℤ :=
  let q₀ := b₀ + b₁; let q₁ := b₀ + b₂; let q₂ := b₁ + b₂
  let M := m₀ + m₁ + m₂
  let l := max (n4 (m₀ + q₀) (m₁ + q₁) (m₂ + q₂)) (M - 10)
  2 * (54 * 258569 + 52480 * (64 - M) + (U2 m₀ q₀ + U2 m₁ q₁ + U2 m₂ q₂ : ℕ) - 258569 * l - 2 * 10 ^ 7)
    + 16333 * min (2 * n2 m₀ m₁ m₂ q₀ q₁ q₂ : ℤ) (10 - M + l)

/-- The bounds on the centres. -/
def Ok (m₀ m₁ m₂ b₀ b₁ b₂ : ℕ) : Prop :=
  let q₀ := b₀ + b₁; let q₁ := b₀ + b₂; let q₂ := b₁ + b₂
  m₀ + q₀ ≤ 4 ∧ m₁ + q₁ ≤ 4 ∧ m₂ + q₂ ≤ 4 ∧ q₀ ≤ m₀ ∧ q₁ ≤ m₁ ∧ q₂ ≤ m₂ ∧
    (b₀ = 1 → m₀ + q₀ + (m₁ + q₁) ≤ 7) ∧ (b₁ = 1 → m₀ + q₀ + (m₂ + q₂) ≤ 7) ∧ (b₂ = 1 → m₁ + q₁ + (m₂ + q₂) ≤ 7)

instance (m₀ m₁ m₂ b₀ b₁ b₂ : ℕ) : Decidable (Ok m₀ m₁ m₂ b₀ b₁ b₂) := by unfold Ok; dsimp only; infer_instance

/-- What is left: the profiles 233 (one CC), 234 and 333, 344, 334. -/
def Left (m₀ m₁ m₂ b₀ b₁ b₂ : ℕ) : Prop :=
  let q₀ := b₀ + b₁; let q₁ := b₀ + b₂; let q₂ := b₁ + b₂
  let M := m₀ + m₁ + m₂
  let l := max (n4 (m₀ + q₀) (m₁ + q₁) (m₂ + q₂)) (M - 10)
  (M = 8 ∧ b₀ + b₁ + b₂ = 1 ∧ l = 0 ∧ VV m₀ m₁ m₂ b₀ b₁ b₂ ≤ 9504) ∨
  (M = 9 ∧ b₀ + b₁ + b₂ = 0 ∧ l = 0 ∧ VV m₀ m₁ m₂ b₀ b₁ b₂ ≤ 177814) ∨
  (M = 11 ∧ b₀ + b₁ + b₂ = 0 ∧ l = 1 ∧ VV m₀ m₁ m₂ b₀ b₁ b₂ ≤ 107816) ∨
  (b₀ + b₁ + b₂ = 0 ∧ l = 0 ∧ VV m₀ m₁ m₂ b₀ b₁ b₂ ≤ 401384 ∧
    ((m₀ = 4 ∧ m₁ = 3 ∧ m₂ = 3) ∨ (m₀ = 3 ∧ m₁ = 4 ∧ m₂ = 3) ∨ (m₀ = 3 ∧ m₁ = 3 ∧ m₂ = 4)))

instance (m₀ m₁ m₂ b₀ b₁ b₂ : ℕ) : Decidable (Left m₀ m₁ m₂ b₀ b₁ b₂) := by unfold Left; dsimp only; infer_instance

/-- The check of one case. -/
def test (m₀ m₁ m₂ b₀ b₁ b₂ : ℕ) : Bool :=
  !decide (Ok m₀ m₁ m₂ b₀ b₁ b₂) || !decide (0 ≤ VV m₀ m₁ m₂ b₀ b₁ b₂) || decide (Left m₀ m₁ m₂ b₀ b₁ b₂)

theorem tested : ((List.range 5).all fun m₀ => (List.range 5).all fun m₁ => (List.range 5).all fun m₂ =>
    (List.range 2).all fun b₀ => (List.range 2).all fun b₁ => (List.range 2).all fun b₂ => test m₀ m₁ m₂ b₀ b₁ b₂) = true := by
  decide +kernel

theorem profiles {m₀ m₁ m₂ b₀ b₁ b₂ : ℕ} (h0 : m₀ < 5) (h1 : m₁ < 5) (h2 : m₂ < 5) (k0 : b₀ < 2) (k1 : b₁ < 2)
    (k2 : b₂ < 2) (ok : Ok m₀ m₁ m₂ b₀ b₁ b₂) (hV : 0 ≤ VV m₀ m₁ m₂ b₀ b₁ b₂) : Left m₀ m₁ m₂ b₀ b₁ b₂ := by
  have t := tested
  simp only [List.all_eq_true, List.mem_range] at t
  have t := t m₀ h0 m₁ h1 m₂ h2 b₀ k0 b₁ k1 b₂ k2
  unfold test at t
  simpa [ok, hV] using t

end ThreeBowTies
