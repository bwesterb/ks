import ManyInOneCap.Middle1
import ManyInOneCap.Middle2
import ManyInOneCap.Large1
import ManyInOneCap.Large2

/-! # The second table: the two bounds for the variance contradict each other in every row -/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical TriangleRules OneMistake Islands OverlapIslands
open StarBases (sh c45 cap un norm_un)

namespace ManyInOneCap

variable {ι : Type} [Fintype ι]

theorem middle_good : middle.Good := good_of_mok (by norm_num) (by decide +kernel) middle_ok1 middle_ok2
theorem large_good : large.Good := good_of_mok (by norm_num) (by decide +kernel) large_ok1 large_ok2

lemma leg_sum : ∀ m ≤ 27, (leg m).sum = 4 ^ m := by simp only [← legf_eq]; decide +kernel

lemma P_one {m : ℕ} (hm : m ≤ 27) : P m 1 = 1 := by
  unfold P; rw [pe_one, leg_sum m hm]; push_cast; exact div_self (by positivity)

lemma Q_one {c : Minorant} (hc : c.Good) : c.Q 1 = (c.q0 + (c.L.map fun t => (t.2 : ℝ)).sum) / c.N := by
  unfold Minorant.Q
  congr 2
  exact congrArg List.sum (List.map_congr_left fun t ht => by rw [P_one (hc.deg t ht).1, mul_one])

/-- One row from the two certificates. -/
lemma row_of {q : Minorant} (hq : q.Good) {c : Kernel} (hc : c.Good) {W m k : ℕ} {lo up : ℝ}
    (h1 : ((k : ℝ) - 1) * (c.a - c.b) < W * c.a - c.D * (W - √2 * (W - m)))
    (h2 : 0 ≤ 1 - c45 - q.Q 1)
    (h3 : lo / 10 ^ 6 < (W : ℝ) ^ 2 * (q.q0 / q.N - (1 - c45) ^ 2) + W * (1 - c45 - q.Q 1))
    (h4 : (m - W * (1 - c45)) * (W * (1 - c45) - k) < up / 10 ^ 6) : Row W m k lo up := by
  intro ι _ x hx hW
  constructor
  · have a := varLower q hq x hx
    have b : (W:ℝ) ≤ (same x).card := by rw [← hW]; exact_mod_cast same_ge x
    rw [hW] at a
    nlinarith [mul_le_mul_of_nonneg_right b h2]
  · intro hm
    have a := floor_nat hc hx hW hm h1
    refine ⟨a, (varUpper x hx k m fun p hp => ⟨a p hp, hm p hp⟩).trans_lt ?_⟩
    rw [hW]; exact h4

/-- `(1 - c)` and its square to 12 places. -/
lemma rho_bounds : (0.29289321881345 : ℝ) < 1 - c45 ∧ 1 - c45 < 0.29289321881346 ∧ (1 - c45) ^ 2 = 3 / 2 - 2 * c45 := by
  obtain ⟨b1, b2⟩ := c45_bounds
  exact ⟨by linarith, by linarith, by linear_combination StarBases.c45_sq⟩

/-- **The second table.** -/
theorem rows : Rows := by
  obtain ⟨r1, r2⟩ := sqrt2_bounds
  obtain ⟨b1, b2⟩ := c45_bounds
  have sq := StarBases.c45_sq
  refine ⟨row_of small_good short_good ?_ ?_ ?_ ?_, row_of middle_good long_good ?_ ?_ ?_ ?_, row_of middle_good long_good ?_ ?_ ?_ ?_,
    row_of middle_good long_good ?_ ?_ ?_ ?_, row_of large_good long_good ?_ ?_ ?_ ?_, row_of large_good long_good ?_ ?_ ?_ ?_,
    row_of large_good long_good ?_ ?_ ?_ ?_⟩ <;>
  (first | rw [Q_one small_good] | rw [Q_one middle_good] | rw [Q_one large_good] | skip) <;>
  (try simp only [short, long, small, middle, large, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rho_bounds.2.2]) <;>
  push_cast <;> linarith

end ManyInOneCap
