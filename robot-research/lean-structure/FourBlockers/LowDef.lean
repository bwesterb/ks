import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import FourBlockers.LowData

/-!
# 057m, section 2: the slices of the winning region, and the sums

`zlo i j`, `zhi i j`: bounds for the signed height of the winning region of a base whose mates have an angle with tangent in `[i/96, (i+1)/96]`, at azimuth with
tangent in `[t_j, t_{j+1}]`, `t_j = (8422 + 30 j)/10000`.  `slice`: the bounds are right.  `two`: the integral of the least nonincreasing majorant of the
length of the union of two such intervals; `two_spec`: what it computes.
-/

namespace FourBlockers

open Finset

/-! ### The integral of the majorant -/

/-- `f n`, with `n` computed first. -/
def fc (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec (f 0) (fun k _ => f (k + 1)) n

theorem fc_eq (n : ℕ) (f : ℕ → ℕ) : fc n f = f n := by cases n <;> rfl

/-- The length of the union of `[a, b]` and `[c, d]`. -/
def lenU (a b c d : ℕ) : ℕ := (b - a) + (d - c) - ((b - (b - d)) - (a + (c - a)))

/-- The length in strip `j`; `s`: the second base on the other side. -/
def lenJ (s : Bool) (x y : ℕ) : ℕ :=
  cond s (lenU (x / 2 ^ 25) (x % 2 ^ 25) (20000000 - y % 2 ^ 25) (20000000 - y / 2 ^ 25)) (lenU (x / 2 ^ 25) (x % 2 ^ 25) (y / 2 ^ 25) (y % 2 ^ 25))

/-- Digit `j` of a row of `zRows`. -/
def dz (n j : ℕ) : ℕ := n / 2 ^ (50 * (190 - j)) % 2 ^ 50
def dw (w j : ℕ) : ℕ := w / 2 ^ (25 * (190 - j)) % 2 ^ 25

def two (s : Bool) (n₁ n₂ w : ℕ) (k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ t => t) (fun k ih m t =>
    fc (dz n₁ k) fun x => fc (dz n₂ k) fun y => fc (lenJ s x y) fun l => fc (m + (l - m)) fun m' => fc (t + m' * dw w k) fun t' => ih m' t') k

theorem two_succ (s : Bool) (n₁ n₂ w k m t : ℕ) : two s n₁ n₂ w (k + 1) m t =
    two s n₁ n₂ w k (m + (lenJ s (dz n₁ k) (dz n₂ k) - m)) (t + (m + (lenJ s (dz n₁ k) (dz n₂ k) - m)) * dw w k) := by
  have h : two s n₁ n₂ w (k + 1) m t = fc (dz n₁ k) fun x => fc (dz n₂ k) fun y => fc (lenJ s x y) fun l => fc (m + (l - m)) fun m' =>
    fc (t + m' * dw w k) fun t' => two s n₁ n₂ w k m' t' := rfl
  rw [h]; simp only [fc_eq]

theorem two_spec (s : Bool) (n₁ n₂ w : ℕ) : ∀ k m t : ℕ, ∃ g : ℕ → ℕ, (∀ j < k, lenJ s (dz n₁ j) (dz n₂ j) ≤ g j) ∧ (∀ j < k, m ≤ g j) ∧
    (∀ i j, i ≤ j → j < k → g j ≤ g i) ∧ two s n₁ n₂ w k m t = t + ∑ j ∈ range k, g j * dw w j := by
  intro k
  induction k with
  | zero => intro m t; exact ⟨fun _ => 0, by simp, by simp, by simp, by simp [two]⟩
  | succ k ih =>
    intro m t
    obtain ⟨g, h1, h2, h3, h4⟩ := ih (m + (lenJ s (dz n₁ k) (dz n₂ k) - m)) (t + (m + (lenJ s (dz n₁ k) (dz n₂ k) - m)) * dw w k)
    set m' := m + (lenJ s (dz n₁ k) (dz n₂ k) - m) with hm
    refine ⟨fun j => if j < k then g j else m', fun j hj => ?_, fun j hj => ?_, fun i j hij hj => ?_, ?_⟩
    · dsimp only; split_ifs with h
      · exact h1 j h
      · have : j = k := by omega
        subst this; omega
    · dsimp only; split_ifs with h
      · have := h2 j h; omega
      · omega
    · dsimp only
      split_ifs with a b b
      · exact h3 i j hij a
      · omega
      · exact h2 i b
      · exact le_rfl
    · rw [two_succ, ← hm, h4, sum_range_succ]
      dsimp only
      rw [if_neg (lt_irrefl k)]
      have : ∑ x ∈ range k, (if x < k then g x else m') * dw w x = ∑ x ∈ range k, g x * dw w x :=
        sum_congr rfl fun x hx => by rw [if_pos (mem_range.1 hx)]
      rw [this]; ring

/-! ### The slices -/

def zrow (i : ℕ) : ℕ := zRows.getD i 0
def zlo (i j : ℕ) : ℕ := dz (zrow i) j / 2 ^ 25
def zhi (i j : ℕ) : ℕ := dz (zrow i) j % 2 ^ 25
def dy (i j : ℕ) : ℕ := yRows.getD i 0 / 2 ^ (60 * (190 - j)) % 2 ^ 60
def ylo (i j : ℕ) : ℤ := ((dy i j / 2 ^ 30 : ℕ) : ℤ) - 200000000
def yhi (i j : ℕ) : ℤ := ((dy i j % 2 ^ 30 : ℕ) : ℤ) - 200000000
def tt (j : ℕ) : ℤ := 8422 + 30 * j
def cc (k : ℕ) : ℤ := (cTab.getD k 0 : ℕ)

/-- `y ≤ Y/10⁸` gives `y/√(1+t²+y²) ≤ Z/10⁷` for `10⁴ t` in `[T, T']`. -/
def OkUp (Y Z T T' : ℤ) : Prop :=
  (0 ≤ Y ∧ 0 ≤ Z ∧ (Y * 100000000000) ^ 2 ≤ Z ^ 2 * ((100000000 + T ^ 2) * 10000000000000000 + Y ^ 2 * 100000000)) ∨
  (Y < 0 ∧ Z ≤ 0 ∧ Z ^ 2 * ((100000000 + T' ^ 2) * 10000000000000000 + Y ^ 2 * 100000000) ≤ (Y * 100000000000) ^ 2)

def OkDisk (Y T : ℤ) : Prop := 0 ≤ Y ∧ (200000000 - T ^ 2) * 100000000 ≤ Y ^ 2

def OkLo (Y : ℤ) (i j : ℕ) : Prop := OkDisk (-Y) (tt j) ∨
  (Y * 960000 ≤ i * tt j * 100000000 - cc i * 960000 ∧ Y * 960000 ≤ (i + 1) * tt j * 100000000 - cc (i + 1) * 960000)

def OkHi (Y : ℤ) (i j : ℕ) : Prop := OkDisk Y (tt j) ∨ (i + 1) * tt (j + 1) * 100000000 + cc (i + 1) * 960000 ≤ Y * 960000 ∨
  (cc i * 960000 - tt j * 9600000000 ≤ i * Y * 10000 ∧ cc (i + 1) * 960000 - tt j * 9600000000 ≤ (i + 1) * Y * 10000)

def OkZ (i j : ℕ) : Prop := OkLo (ylo i j) i j ∧ OkHi (yhi i j) i j ∧ OkUp (-ylo i j) (10000000 - zlo i j) (tt j) (tt (j + 1)) ∧
  OkUp (yhi i j) (zhi i j - 10000000) (tt j) (tt (j + 1)) ∧ zlo i j ≤ zhi i j ∧ zhi i j ≤ 20000000

def OkC (k : ℕ) : Prop := 0 ≤ cc k ∧ 10000000000000000 * (9216 + (k : ℤ) ^ 2) < cc k ^ 2 * 9216

instance (Y Z T T' : ℤ) : Decidable (OkUp Y Z T T') := by unfold OkUp; infer_instance
instance (Y T : ℤ) : Decidable (OkDisk Y T) := by unfold OkDisk; infer_instance
instance (Y : ℤ) (i j : ℕ) : Decidable (OkLo Y i j) := by unfold OkLo; infer_instance
instance (Y : ℤ) (i j : ℕ) : Decidable (OkHi Y i j) := by unfold OkHi; infer_instance
instance (i j : ℕ) : Decidable (OkZ i j) := by unfold OkZ; infer_instance
instance (k : ℕ) : Decidable (OkC k) := by unfold OkC; infer_instance

/-- The weights: `10⁹` times the length of the azimuth interval, twice from strip 115 on. -/
def OkW (j : ℕ) : Prop := 300000000000000 * (if j < 115 then 1 else 2) ≤ dw wTab j * (100000000 + (8422 + 30 * j) ^ 2)
instance (j : ℕ) : Decidable (OkW j) := by unfold OkW; infer_instance

/-- The sums for the angles `i`, `k ≤ i`, on the same side or on different sides. -/
def okTwo (i : ℕ) : Bool := Nat.ble (two false (zrow i) (zrow i) wTab 191 0 0) 1217158780060000 && (List.range (i + 1)).all fun k =>
  Nat.ble (two false (zrow i) (zrow k) wTab 191 0 0) 1661583809410000 && Nat.ble (two true (zrow i) (zrow k) wTab 191 0 0) 1661583809410000

end FourBlockers
