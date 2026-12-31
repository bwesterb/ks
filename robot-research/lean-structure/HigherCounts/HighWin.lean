import HigherCounts.Prices
import AngleTables.Rows
import TwoMoreLines.High

/-!
# Windows for a private ray with two shared neighbours

The checker of `AngleTables` has no term `2625 cos² 2β`.  In a window for `β` this term is at most `red`, and `red` is subtracted from the bound.
Steps of `π/768`.  Label `a`: `high`; label `q` has the same factor and the same harmonic term and no transfer: the second `high` neighbour, in a window of its own.
-/

open Classical TriangleRules

namespace HigherCounts

open AngleTables WeightedWinners
open TurnsHarmonic (F2 jc)

/-- A finished window: `lo … hi` for the first, `lo' … hi'` for the second neighbour, with the bounds `red`, `red'` for the extra term (0 for the label `b`). -/
structure Win (o : Lab) (C lo hi red lo' hi' red' : ℕ) (t : Task) : Prop where
  row : PT C t
  sl : t.sl = [.a, o]
  wa : ∃ l, t.wof .a = (lo, hi, l)
  wo : ∃ l, t.wof o = (lo', hi', l)
  J : ∀ k ∈ List.range (hi + 2 - lo), 4 * tab 384 tJ ((lo + k : ℕ) : ℤ) ≤ 15 * red
  J' : o = .b ∨ ∀ k ∈ List.range (hi' + 2 - lo'), 4 * tab 384 tJ ((lo' + k : ℕ) : ℤ) ≤ 15 * red'

/-- In a window the new term is at most `red`. -/
theorem F2_window {lo hi red : ℕ} (J : ∀ k ∈ List.range (hi + 2 - lo), 4 * tab 384 tJ ((lo + k : ℕ) : ℤ) ≤ 15 * red) {y : ℝ} (h0 : (lo : ℝ) ≤ y) (h1 : y ≤ hi) :
    2625 * F2 (y * hh 768) ≤ red := by
  have h2 := u_J y
  have h4 : ∀ k : ℤ, lo ≤ k → k ≤ hi + 1 → 4 * (tab 384 tJ k : ℝ) ≤ 15 * red := fun k k0 k1 => by
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by omega)
    have := J (n - lo) (List.mem_range.2 (by omega))
    rw [show lo + (n - lo) = n by omega] at this
    exact_mod_cast this
  have f0 : (lo : ℤ) ≤ ⌊y⌋ := Int.le_floor.2 (by exact_mod_cast h0)
  have f1 : ⌊y⌋ ≤ hi := by have := (Int.floor_le y).trans h1; exact_mod_cast this
  have a0 := h4 ⌊y⌋ f0 (by omega)
  have a1 := h4 (⌊y⌋ + 1) (by omega) (by omega)
  have t0 := Int.fract_nonneg y
  have t1 := (Int.fract_lt_one y).le
  have h3 : 4 * lin (fun k => (tab 384 tJ k : ℝ)) y ≤ 15 * red := by
    unfold lin
    nlinarith [mul_le_mul_of_nonneg_left a0 (sub_nonneg.2 t1), mul_le_mul_of_nonneg_left a1 t0]
  have h5 : 0 ≤ F2 (y * hh 768) := by unfold F2; positivity
  unfold jc at h2
  nlinarith [sq_nonneg (F2 (y * hh 768))]

/-- The bound that is asked for, after both extra terms: 289060; the transfer 3100 of a second `high` neighbour is not in the label `q`. -/
def goal (o : Lab) : ℕ := if o = .b then 289060 else 285960

/-- Every position in the box lies in a finished window. -/
def Cov (o : Lab) (a b c d : ℕ) : Prop := ∀ y z : ℝ, (a : ℝ) ≤ y → y ≤ b → (c : ℝ) ≤ z → z ≤ d →
  ∃ C lo hi red lo' hi' red' t, Win o C lo hi red lo' hi' red' t ∧ C + red + (if o = .b then 0 else red') = goal o ∧ (lo : ℝ) ≤ y ∧ y ≤ hi ∧ (lo' : ℝ) ≤ z ∧ z ≤ hi'

theorem leaf {o : Lab} {C a b r c d r' : ℕ} {t : Task} (w : Win o C a b r c d r' t) (h : C + r + (if o = .b then 0 else r') = goal o) : Cov o a b c d :=
  fun _ _ h1 h2 h3 h4 => ⟨_, _, _, _, _, _, _, _, w, h, h1, h2, h3, h4⟩
theorem cutA {o : Lab} {a b c d : ℕ} (m : ℕ) (h1 : Cov o a m c d) (h2 : Cov o m b c d) : Cov o a b c d := fun y z a1 a2 a3 a4 =>
  (le_total y m).elim (fun h => h1 y z a1 h a3 a4) fun h => h2 y z h a2 a3 a4
theorem cutB {o : Lab} {a b c d : ℕ} (m : ℕ) (h1 : Cov o a b c m) (h2 : Cov o a b m d) : Cov o a b c d := fun y z a1 a2 a3 a4 =>
  (le_total z m).elim (fun h => h1 y z a1 a2 a3 h) fun h => h2 y z a1 a2 h a4

end HigherCounts
