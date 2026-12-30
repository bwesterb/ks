import EqualProducts.Check
import Mathlib.Tactic
/-! The finite problem on the 133 rays: tests, and what sections 1 to 4 prove about the rays of the system among them. -/
namespace EqualProducts

/-! ### Bits -/
theorem bit_iff {a i : Nat} : bit a i = true ↔ a.testBit i = true := by
  unfold bit Nat.testBit
  rw [Nat.beq_eq]
  show (a >>> i) &&& 1 = 1 ↔ _
  rw [Nat.and_comm]
  have : 1 &&& (a >>> i) = (a >>> i) % 2 := by rw [Nat.and_comm]; exact Nat.and_one_is_mod _
  rw [this]; rcases Nat.mod_two_eq_zero_or_one (a >>> i) with h | h <;> simp [h]

theorem bit_land {a b i : Nat} : bit (Nat.land a b) i = true ↔ bit a i = true ∧ bit b i = true := by
  simp only [bit_iff]; show (a &&& b).testBit i = true ↔ _; simp
theorem bit_lor {a b i : Nat} : bit (Nat.lor a b) i = true ↔ bit a i = true ∨ bit b i = true := by
  simp only [bit_iff]; show (a ||| b).testBit i = true ↔ _; simp
theorem bit_one {i j : Nat} : bit (Nat.shiftLeft 1 i) j = true ↔ i = j := by
  simp only [bit_iff]; show (1 <<< i).testBit j = true ↔ _
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; simp
theorem not_bit_zero {i : Nat} : ¬bit 0 i = true := by simp [bit_iff]
theorem sub_iff {a b : Nat} : sub a b = true ↔ ∀ i, bit a i = true → bit b i = true := by
  unfold sub; rw [Nat.beq_eq]
  constructor
  · intro h i hi; rw [← h] at hi; exact (bit_land.1 hi).2
  · intro h; show a &&& b = a
    apply Nat.eq_of_testBit_eq; intro i
    have := h i; simp only [bit_iff] at this
    rw [Nat.testBit_and]; cases h1 : a.testBit i <;> simp_all

theorem frc_eq {α : Type} (n : Nat) (k : Nat → α) : frc n k = k n := by unfold frc; cases n <;> rfl
theorem cnd {a b : Bool} : cond a b false = true ↔ a = true ∧ b = true := by cases a <;> simp

/-- Bounded quantifier for the kernel. -/
def all (n : Nat) (f : Nat → Bool) : Bool := Nat.rec true (fun i ih => cond (f i) ih false) n
theorem all_iff {n : Nat} {f : Nat → Bool} (h : all n f = true) : ∀ i, i < n → f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have h' : cond (f n) (all n f) false = true := h
    rw [cnd] at h'
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
    · exact ih h'.2 i h1
    · exact h'.1

/-! ### The finite problem -/

/-- All rays of block `b` belong to `S`. -/
def Full (b : Nat) (S : Finset ℕ) : Prop := ∀ i, bit (blk b) i = true → i ∈ S

/-- The assignment `a` is wrong at block `b`: two 1s at a right angle, or a base without a 1. -/
def viol (a b : Nat) : Bool := cond (Nat.ble 366 b) (Nat.beq (Nat.land (blk b) a) 0) (sub (blk b) a)

def M3 (A o : Nat) : Nat := ent M3T 133 m133 (2 * A + o)
def M4 (A e : Nat) : Nat := ent M4T 133 m133 (2 * A + e)
/-- The rule for a test on the 133 rays: the 1 on the axes is axis `A`, and the plane rays of levels 3 and 4 follow the
rule of section 3 with the parity bits `o`, `e`. -/
def valid (a A o e : Nat) : Bool :=
  cond (Nat.beq (Nat.land a 7) (Nat.shiftLeft 1 A)) (cond (Nat.beq (Nat.land a L3) (M3 A o)) (Nat.beq (Nat.land a L4) (M4 A e)) false) false

/-- What sections 1 to 4 prove about the set `S` of rays of `X` among the 133. -/
structure Good (S : Finset ℕ) : Prop where
  card : S.card ≤ 32
  test : ∀ a A o e, A < 3 → o < 2 → e < 2 → valid a A o e = true → ∃ b, b < 440 ∧ viol a b = true ∧ Full b S
  base : ∀ i, i ∈ S → 9 ≤ i → i < 133 ∧ ∃ b, 366 ≤ b ∧ b < 440 ∧ bit (blk b) i = true ∧ Full b S
  third : ∀ i b, 9 ≤ i → bit LV i = true → 366 ≤ b → b < 440 → bit (blk b) i = true → Full b S →
    ∃ e, e < 366 ∧ bit (blk e) i = true ∧ Full e S ∧ ¬sub (blk e) (blk b) = true

/-- The rays that ray `i` forces (section 4). -/
def imp (i : Nat) : Nat := ent impT 133 m133 i
/-- One step of the closure of section 4. -/
def grow (K : Nat) : Nat := Nat.rec K (fun i ih => cond (bit K i) (Nat.lor (imp i) ih) ih) 133

end EqualProducts
