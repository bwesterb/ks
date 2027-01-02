import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The numbers along an alternating path (math-model 107p, section 2)

The text solves the recurrence by hyperbolic cosines.  Here only `u_j u_{j+2} = 1 + u_{j+1}²` and its linear consequence `u_j + u_{j+2} = c u_{j+1}`, `c > 2`, are used. -/

namespace MissingSignPaths

noncomputable def U (p q : ℝ) : ℕ → ℝ
  | 0 => p
  | 1 => q
  | (n + 2) => (1 + U p q (n + 1) ^ 2) / U p q n

section
variable {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
include hp hq

theorem U_pos : ∀ n, 0 < U p q n ∧ 0 < U p q (n + 1)
  | 0 => ⟨hp, hq⟩
  | (n + 1) => ⟨(U_pos n).2, by have := U_pos n; rw [U]; exact div_pos (by positivity) this.1⟩

theorem U_rec (n : ℕ) : U p q n * U p q (n + 2) = 1 + U p q (n + 1) ^ 2 := by
  rw [U]; exact mul_div_cancel₀ _ (U_pos hp hq n).1.ne'

theorem U_lin : ∃ c, 2 < c ∧ ∀ n, U p q n + U p q (n + 2) = c * U p q (n + 1) := by
  have h1 := (U_pos hp hq 0).2
  refine ⟨(U p q 0 + U p q 2) / U p q 1, ?_, fun n => ?_⟩
  · rw [lt_div_iff₀ h1]
    have := U_rec hp hq 0; have := (U_pos hp hq 0).1; have := (U_pos hp hq 1).2
    nlinarith [sq_nonneg (U p q 0 - U p q 2)]
  · induction n with
    | zero => exact (div_mul_cancel₀ _ h1.ne').symm
    | succ n ih =>
      have a := U_rec hp hq n; have b := U_rec hp hq (n + 1)
      refine mul_left_cancel₀ (U_pos hp hq n).2.ne' ?_
      have : U p q (n + 1) * (U p q (n + 1) + U p q (n + 1 + 2)) = U p q (n + 2) * (U p q n + U p q (n + 2)) := by
        rw [show n + 1 + 1 = n + 2 from rfl] at b; linear_combination b - a
      rw [this, ih]; ring

/-- The differences `u_j u_{j+k+1} - u_{j+1} u_{j+k}`: 0, 1, then greater than one. -/
theorem U_dif (j : ℕ) : ∀ k, 0 ≤ U p q j * U p q (j + k + 1) - U p q (j + 1) * U p q (j + k) ∧
    U p q j * U p q (j + k + 1) - U p q (j + 1) * U p q (j + k) < U p q j * U p q (j + (k + 1) + 1) - U p q (j + 1) * U p q (j + (k + 1)) := by
  obtain ⟨c, c2, lin⟩ := U_lin hp hq
  intro k
  induction k with
  | zero =>
    have := U_rec hp hq j
    rw [show j + (0 + 1) + 1 = j + 2 from rfl, show j + (0 + 1) = j + 1 from rfl, show j + 0 + 1 = j + 1 from rfl, show j + 0 = j from rfl, this]
    constructor <;> nlinarith
  | succ k ih =>
    obtain ⟨i1, i2⟩ := ih
    have l1 := lin (j + k); have l2 := lin (j + k + 1)
    rw [show j + k + 1 + 2 = j + (k + 1 + 1) + 1 by ring, show j + k + 1 + 1 = j + (k + 1) + 1 by ring] at l2
    rw [show j + k + 2 = j + (k + 1) + 1 by ring, show j + k + 1 = j + (k + 1) by ring] at l1
    rw [show j + k + 1 = j + (k + 1) by ring] at l2 i1 i2
    have e : U p q j * U p q (j + (k + 1 + 1) + 1) - U p q (j + 1) * U p q (j + (k + 1 + 1)) =
        c * (U p q j * U p q (j + (k + 1) + 1) - U p q (j + 1) * U p q (j + (k + 1))) - (U p q j * U p q (j + (k + 1)) - U p q (j + 1) * U p q (j + k)) := by
      rw [show j + (k + 1 + 1) = j + (k + 1) + 1 by ring] at l2 ⊢
      linear_combination (U p q j) * l2 - (U p q (j + 1)) * l1
    refine ⟨by linarith, ?_⟩
    rw [e]; nlinarith

theorem U_far (j k : ℕ) : 1 < U p q j * U p q (j + (k + 2) + 1) - U p q (j + 1) * U p q (j + (k + 2)) := by
  have one : U p q j * U p q (j + 1 + 1) - U p q (j + 1) * U p q (j + 1) = 1 := by have := U_rec hp hq j; rw [show j + 1 + 1 = j + 2 from rfl]; linarith
  induction k with
  | zero => have := (U_dif hp hq j 1).2; rw [one] at this; exact this
  | succ k ih => exact ih.trans (U_dif hp hq j (k + 2)).2

/-- **Two numbers at a positive even distance have a product greater than one.** -/
theorem U_big (k : ℕ) : ∀ j, 1 < U p q j * U p q (j + 2 * k + 2) := by
  induction k with
  | zero => intro j; have := U_rec hp hq j; have := (U_pos hp hq j).2; rw [show j + 2 * 0 + 2 = j + 2 from rfl]; nlinarith
  | succ k ih =>
    intro j
    have := ih (j + 1)
    have d := (U_dif hp hq j (2 * k + 3)).1
    rw [show j + (2 * k + 3) + 1 = j + 2 * (k + 1) + 2 by ring, show j + (2 * k + 3) = j + 1 + 2 * k + 2 by ring] at d
    linarith

end

/-- The coordinates `(X i, Y i, 1)` along a path with the sides in turn: the first side changes `X`. -/
structure Alt (X Y : ℕ → ℝ) (L : ℕ) : Prop where
  x0 : ∀ i ≤ L, X i ≠ 0
  y0 : ∀ i ≤ L, Y i ≠ 0
  even : ∀ i < L, i % 2 = 0 → Y (i + 1) = Y i ∧ X i * X (i + 1) = -(1 + Y i ^ 2)
  odd : ∀ i < L, i % 2 = 1 → X (i + 1) = X i ∧ Y i * Y (i + 1) = -(1 + X i ^ 2)

/-- The number of the slot of `X i`, and of `Y i`. -/
def xs (i : ℕ) : ℕ := if i % 2 = 0 then i else i + 1
def ys (i : ℕ) : ℕ := if i % 2 = 0 then i + 1 else i

section
variable {X Y : ℕ → ℝ} {L : ℕ} (A : Alt X Y L)
include A

theorem Alt.pos : 0 < |X 0| ∧ 0 < |Y 0| := ⟨abs_pos.2 (A.x0 0 (Nat.zero_le _)), abs_pos.2 (A.y0 0 (Nat.zero_le _))⟩

theorem Alt.abs : ∀ i ≤ L, |X i| = U |X 0| |Y 0| (xs i) ∧ |Y i| = U |X 0| |Y 0| (ys i) := by
  intro i
  induction i with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ i ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih (by omega)
    have P := U_pos A.pos.1 A.pos.2
    have R := U_rec A.pos.1 A.pos.2 i
    rcases Nat.mod_two_eq_zero_or_one i with e | e
    · obtain ⟨y, x⟩ := A.even i (by omega) e
      have e' : (i + 1) % 2 = 1 := by omega
      simp only [xs, ys, e, e', if_true, one_ne_zero, if_false] at h1 h2 ⊢
      rw [y, h2]
      refine ⟨mul_left_cancel₀ (P i).1.ne' ?_, rfl⟩
      rw [← h1, ← abs_mul, x, abs_neg, abs_of_pos (by positivity), ← sq_abs (Y i), h2, h1, show i + 1 + 1 = i + 2 from rfl, R]
    · obtain ⟨x, y⟩ := A.odd i (by omega) e
      have e' : (i + 1) % 2 = 0 := by omega
      simp only [xs, ys, e, e', if_true, one_ne_zero, if_false] at h1 h2 ⊢
      rw [x, h1]
      refine ⟨rfl, mul_left_cancel₀ (P i).1.ne' ?_⟩
      rw [← h2, ← abs_mul, y, abs_neg, abs_of_pos (by positivity), ← sq_abs (X i), h1, h2, show i + 1 + 1 = i + 2 from rfl, R]

/-- **Different slots of one plane have a product greater than one.** -/
theorem Alt.slot {i i' : ℕ} (hi : i ≤ L) (hi' : i' ≤ L) : (xs i ≠ xs i' → 1 < |X i * X i'|) ∧ (ys i ≠ ys i' → 1 < |Y i * Y i'|) := by
  have key : ∀ s t : ℕ, s < t → s % 2 = t % 2 → 1 < U |X 0| |Y 0| s * U |X 0| |Y 0| t := fun s t st e => by
    have := U_big A.pos.1 A.pos.2 ((t - s) / 2 - 1) s
    rwa [show s + 2 * ((t - s) / 2 - 1) + 2 = t by omega] at this
  have key' : ∀ s t : ℕ, s ≠ t → s % 2 = t % 2 → 1 < U |X 0| |Y 0| s * U |X 0| |Y 0| t := fun s t st e => by
    rcases Nat.lt_or_gt_of_ne st with h | h
    · exact key s t h e
    · rw [mul_comm]; exact key t s h e.symm
  have mx : ∀ i, xs i % 2 = 0 := fun i => by unfold xs; split_ifs <;> omega
  have my : ∀ i, ys i % 2 = 1 := fun i => by unfold ys; split_ifs <;> omega
  constructor
  · intro n; rw [abs_mul, (A.abs i hi).1, (A.abs i' hi').1]; exact key' _ _ n (by rw [mx, mx])
  · intro n; rw [abs_mul, (A.abs i hi).2, (A.abs i' hi').2]; exact key' _ _ n (by rw [my, my])

/-- The sign of `x y` alternates. -/
theorem Alt.sign {i : ℕ} : ∀ d, i + d ≤ L → (d % 2 = 0 → 0 < X i * Y i * (X (i + d) * Y (i + d))) ∧ (d % 2 = 1 → X i * Y i * (X (i + d) * Y (i + d)) < 0) := by
  have step : ∀ i < L, X i * Y i * (X (i + 1) * Y (i + 1)) < 0 := fun i hi => by
    have hx := sq_pos_of_ne_zero (A.x0 i hi.le); have hy := sq_pos_of_ne_zero (A.y0 i hi.le)
    rcases Nat.mod_two_eq_zero_or_one i with e | e
    · obtain ⟨y, x⟩ := A.even i hi e
      rw [y, show X i * Y i * (X (i + 1) * Y i) = X i * X (i + 1) * Y i ^ 2 by ring, x]; nlinarith
    · obtain ⟨x, y⟩ := A.odd i hi e
      rw [x, show X i * Y i * (X i * Y (i + 1)) = Y i * Y (i + 1) * X i ^ 2 by ring, y]; nlinarith
  intro d
  induction d with
  | zero => intro h; exact ⟨fun _ => mul_self_pos.2 (mul_ne_zero (A.x0 i h) (A.y0 i h)), fun h => absurd h (by omega)⟩
  | succ d ih =>
    intro h
    obtain ⟨i1, i2⟩ := ih (by omega)
    have s := step (i + d) (by omega)
    have n := sq_pos_of_ne_zero (mul_ne_zero (A.x0 (i + d) (by omega)) (A.y0 (i + d) (by omega)))
    have e : X i * Y i * (X (i + d) * Y (i + d)) * (X (i + d) * Y (i + d) * (X (i + (d + 1)) * Y (i + (d + 1)))) = (X (i + d) * Y (i + d)) ^ 2 * (X i * Y i * (X (i + (d + 1)) * Y (i + (d + 1)))) := by ring
    constructor
    · intro h'
      have := mul_pos_of_neg_of_neg (i2 (by omega)) s
      rw [show i + d + 1 = i + (d + 1) from rfl, e] at this
      exact (mul_pos_iff_of_pos_left n).1 this
    · intro h'
      have := mul_neg_of_pos_of_neg (i1 (by omega)) s
      rw [show i + d + 1 = i + (d + 1) from rfl, e] at this
      by_contra k; push Not at k
      exact absurd this (not_lt.2 (mul_nonneg n.le k))

/-- **No chord**: rays at distance at least two on the path are not at a right angle. -/
theorem Alt.no_chord {i i' : ℕ} (h : i + 2 ≤ i') (hi' : i' ≤ L) : 1 + X i * X i' + Y i * Y i' ≠ 0 := by
  intro z
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have sg := A.sign (i := i) (2 + d) (by omega)
  rw [← add_assoc] at sg
  have e : X i * Y i * (X (i + 2 + d) * Y (i + 2 + d)) = X i * X (i + 2 + d) * (Y i * Y (i + 2 + d)) := by ring
  rw [e] at sg
  have sl := A.slot (i := i) (i' := i + 2 + d) (by omega) hi'
  have s1 := sl.1 (by unfold xs; split_ifs <;> omega); have s2 := sl.2 (by unfold ys; split_ifs <;> omega)
  rcases Nat.mod_two_eq_zero_or_one d with p | p
  · have := sg.1 (by omega)
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos this with ⟨a, b⟩ | ⟨a, b⟩
    · linarith
    · rw [abs_of_neg a] at s1; linarith
  · have neg := sg.2 (by omega)
    have P := U_pos A.pos.1 A.pos.2
    have h1 := A.abs i (by omega); have h2 := A.abs (i + 2 + d) hi'
    -- the difference of the absolute values is one
    have dif : (|X i * X (i + 2 + d)| - |Y i * Y (i + 2 + d)|) ^ 2 = 1 := by
      rcases mul_neg_iff.1 neg with ⟨a, b⟩ | ⟨a, b⟩
      · rw [abs_of_pos a, abs_of_neg b]
        have : X i * X (i + 2 + d) - -(Y i * Y (i + 2 + d)) = -1 := by linarith
        rw [this]; norm_num
      · rw [abs_of_neg a, abs_of_pos b]
        have : -(X i * X (i + 2 + d)) - Y i * Y (i + 2 + d) = 1 := by linarith
        rw [this]; norm_num
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    have F := U_far A.pos.1 A.pos.2 i (k + 1)
    rw [show i + (k + 1 + 2) + 1 = i + 2 + (k + 1) + 1 by ring, show i + (k + 1 + 2) = i + 2 + (k + 1) by ring] at F
    rw [abs_mul, abs_mul, h1.1, h1.2, h2.1, h2.2] at dif
    rcases Nat.mod_two_eq_zero_or_one i with e' | e'
    · have e2 : (i + 2 + (k + 1)) % 2 = 1 := by omega
      simp only [xs, ys, e', e2, if_true, one_ne_zero, if_false] at dif
      nlinarith
    · have e2 : (i + 2 + (k + 1)) % 2 = 0 := by omega
      simp only [xs, ys, e', e2, if_true, one_ne_zero, if_false] at dif
      nlinarith

end

end MissingSignPaths
