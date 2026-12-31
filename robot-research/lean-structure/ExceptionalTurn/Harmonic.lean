import ExceptionalTurn.Normal
import TurnsHarmonic.Energy
import OverlapIslands.Legendre

/-! # Section 4, first part: nonnegative combinations of even Legendre polynomials, summed over pairs of bases -/

open scoped InnerProductSpace
open TriangleRules Classical

namespace ExceptionalTurn

open Turns

/-! ### The Legendre polynomials -/

/-- The coefficients of `leg n`. -/
noncomputable def lc (n i : ℕ) : ℝ := (-1) ^ (n - i) * ((2 * n + 2 * i).factorial : ℝ) /
    (4 ^ n * (n - i).factorial * (n + i).factorial * (2 * i).factorial)

theorem leg_eq (n : ℕ) (t : ℝ) : leg n t = ∑ i ∈ Finset.range (n + 1), lc n i * t ^ (2 * i) := rfl

theorem lc_rec (n : ℕ) : OverlapIslands.Rec n (lc n) := by
  intro i hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hi
  unfold lc
  rw [show i + k + 1 - (i + 1) = k by omega, show i + k + 1 - i = k + 1 by omega,
    show 2 * (i + k + 1) + 2 * (i + 1) = 2 * (i + k + 1) + 2 * i + 1 + 1 by ring,
    show i + k + 1 + (i + 1) = i + k + 1 + i + 1 by ring, show 2 * (i + 1) = 2 * i + 1 + 1 by ring]
  simp only [Nat.factorial_succ (2 * (i + k + 1) + 2 * i + 1), Nat.factorial_succ (2 * (i + k + 1) + 2 * i),
    Nat.factorial_succ (i + k + 1 + i), Nat.factorial_succ k, Nat.factorial_succ (2 * i + 1), Nat.factorial_succ (2 * i)]
  have a := Nat.cast_ne_zero (R := ℝ).2 (Nat.factorial_ne_zero k)
  have b := Nat.cast_ne_zero (R := ℝ).2 (Nat.factorial_ne_zero (i + k + 1 + i))
  have c := Nat.cast_ne_zero (R := ℝ).2 (Nat.factorial_ne_zero (2 * i))
  push_cast
  rw [pow_succ (-1 : ℝ) k]
  field_simp
  ring

theorem lc_pos (n : ℕ) : 0 < lc n n := by unfold lc; rw [Nat.sub_self, pow_zero]; positivity

/-- The degree 4 is `(35 t⁴ - 30 t² + 3)/8`. -/
theorem leg_two (t : ℝ) : leg 2 t = (35 * t ^ 4 - 30 * t ^ 2 + 3) / 8 := by
  unfold leg
  simp [Finset.sum_range_succ, Nat.factorial]
  ring

theorem leg_zero (t : ℝ) : leg 0 t = 1 := by unfold leg; simp

theorem leg_one (t : ℝ) : leg 1 t = (3 * t ^ 2 - 1) / 2 := by
  unfold leg
  simp [Finset.sum_range_succ, Nat.factorial]
  ring

theorem ker_neg (N : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) : ker N a (-t) = ker N a t := by
  unfold ker leg; simp only [pow_mul, neg_sq]

/-! ### Two forms of `J` -/

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {φ : ℝ → ℝ}

theorem JB_eq (B C : Finset V) : JB φ x B C = ∑ u ∈ B, ∑ v ∈ C, φ ⟪nx x u, nx x v⟫_ℝ := by
  unfold JB; simp only [nx_inner]

theorem JB_trans {B C : Finset V} {b d : Fin 3 → V} (hb : Lists x B b) (hd : Lists x C d) :
    JB φ x B C = JK φ (Turns.trans x b d) := by
  rw [JB_eq, TurnsHarmonic.sum_list hb]
  simp only [TurnsHarmonic.sum_list hd]
  rfl

theorem JB_comm (B C : Finset V) : JB φ x B C = JB φ x C B := by
  rw [JB_eq, JB_eq, Finset.sum_comm]; simp only [real_inner_comm]

theorem JK_perm (e f : Equiv.Perm (Fin 3)) (R : Mat) : JK φ (R.submatrix e f) = JK φ R := by
  unfold JK
  rw [← Equiv.sum_comp e (fun i => ∑ j, φ (R i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Equiv.sum_comp f (fun j => φ (R (e i) j))

theorem JK_transpose (R : Mat) : JK φ R.transpose = JK φ R := by unfold JK; rw [Finset.sum_comm]; rfl

theorem JK_sgn (h : ∀ t, φ (-t) = φ t) {α β : Fin 3 → ℝ} (hα : Sg α) (hβ : Sg β) (R : Mat) :
    JK φ (sgn α β R) = JK φ R := by
  unfold JK sgn
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases hα i with a | a <;> rcases hβ j with b | b <;> simp [a, b, h]

theorem trans_self (h0 : ∀ v, x v ≠ 0) {B : Finset V} {b : Fin 3 → V} (hb : Lists x B b) : Turns.trans x b b = 1 := by
  ext i j
  rw [Turns.trans]
  by_cases h : i = j
  · subst h; rw [real_inner_self_eq_norm_sq, nx_norm h0, Matrix.one_apply_eq]; norm_num
  · rw [nx_zero (hb.orth i j h), Matrix.one_apply_ne h]

theorem JB_self (h0 : ∀ v, x v ≠ 0) (hT : Bases x T) {B : Finset V} (hB : B ∈ T) : JB φ x B B = JK φ 1 := by
  obtain ⟨b, hb⟩ := exists_list (hT B hB)
  rw [JB_trans hb hb, trans_self h0 hb]

/-! ### Positivity -/

variable {N : Finset ℕ} {a : ℕ → ℝ}

/-- **The addition formula**, as used: the matrix `J(B, C)` is positive semidefinite. -/
theorem psd (ha : ∀ n ∈ N, 0 ≤ a n) (h0 : ∀ v, x v ≠ 0) (S : Finset (Finset V)) (c : Finset V → ℝ) :
    0 ≤ ∑ B ∈ S, ∑ C ∈ S, c B * c C * JB (ker N a) x B C := by
  have h : ∑ B ∈ S, ∑ C ∈ S, c B * c C * JB (ker N a) x B C =
      ∑ n ∈ N, a n * ∑ p ∈ S.sigma (fun B => B), ∑ q ∈ S.sigma (fun B => B), c p.1 * c q.1 * leg n ⟪nx x p.2, nx x q.2⟫_ℝ := by
    have e : ∀ n, ∑ p ∈ S.sigma (fun B => B), ∑ q ∈ S.sigma (fun B => B), c p.1 * c q.1 * leg n ⟪nx x p.2, nx x q.2⟫_ℝ =
        ∑ B ∈ S, ∑ C ∈ S, c B * c C * ∑ u ∈ B, ∑ v ∈ C, leg n ⟪nx x u, nx x v⟫_ℝ := by
      intro n
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun B _ => ?_
      simp only [Finset.sum_sigma, Finset.mul_sum]
      exact Finset.sum_comm
    have k : ∀ B C, JB (ker N a) x B C = ∑ n ∈ N, a n * ∑ u ∈ B, ∑ v ∈ C, leg n ⟪nx x u, nx x v⟫_ℝ := by
      intro B C
      rw [JB_eq]; unfold ker
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (s := N)]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
    simp only [e, k]
    simp only [Finset.mul_sum (s := S), Finset.mul_sum (s := N)]
    rw [Finset.sum_comm (s := N)]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.sum_comm (s := N)]
    exact Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun n _ => by ring
  rw [h]
  refine Finset.sum_nonneg fun n hn => mul_nonneg (ha n hn) ?_
  exact OverlapIslands.legendre_psd (lc_rec n) (lc_pos n) _ (fun p : (_ : Finset V) × V => c p.1)
    (fun p => nx x p.2) fun p _ => nx_norm h0 _

theorem ordered_nonneg (ha : ∀ n ∈ N, 0 ≤ a n) (h0 : ∀ v, x v ≠ 0) :
    0 ≤ ∑ B ∈ T, ∑ C ∈ T, JB (ker N a) x B C := by
  have := psd ha h0 T fun _ => 1
  simpa using this

/-- **`J ≤ D`.** -/
theorem JB_le (ha : ∀ n ∈ N, 0 ≤ a n) (h0 : ∀ v, x v ≠ 0) (hT : Bases x T) {B C : Finset V} (hB : B ∈ T) (hC : C ∈ T) :
    JB (ker N a) x B C ≤ JK (ker N a) 1 := by
  by_cases h : B = C
  · subst h; rw [JB_self h0 hT hB]
  · have := psd ha h0 {B, C} fun A => if A = B then 1 else -1
    simp only [Finset.sum_pair h, ite_true, ite_eq_right (Ne.symm h)] at this
    rw [JB_self h0 hT hB, JB_self h0 hT hC, JB_comm C B] at this
    linarith

/-- The value for a pair `S = {B, C}`. -/
noncomputable def JP (φ : ℝ → ℝ) (x : V → E) (S : Finset (Finset V)) : ℝ := (∑ p ∈ S.offDiag, JB φ x p.1 p.2) / 2

theorem JP_pair {B C : Finset V} (h : B ≠ C) : JP φ x {B, C} = JB φ x B C := by
  rw [JP, TurnsHarmonic.offDiag_pair h, JB_comm C B]; ring

/-- The missing pairs and the others. -/
theorem split (h0 : ∀ v, x v ≠ 0) (hT : Bases x T) : ∑ B ∈ T, ∑ C ∈ T, JB φ x B C =
    T.card * JK φ 1 + 2 * ∑ S ∈ pairsU x T, JP φ x S + 2 * otherJ φ x T := by
  have e : ∑ B ∈ T, ∑ C ∈ T, JB φ x B C = ∑ B ∈ T, JB φ x B B + ∑ p ∈ T.offDiag, JB φ x p.1 p.2 := by
    rw [← Finset.sum_product', ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _),
      Finset.sum_diag]
  rw [e, Finset.sum_congr rfl fun B hB => JB_self h0 hT hB, Finset.sum_const, nsmul_eq_mul,
    ← Finset.sum_filter_add_sum_filter_not T.offDiag (fun p => Disjoint p.1 p.2 ∧ ∀ b ∈ p.1, ∀ c ∈ p.2, ⟪x b, x c⟫_ℝ ≠ 0)]
  have e2 : ∑ p ∈ T.offDiag with (Disjoint p.1 p.2 ∧ ∀ b ∈ p.1, ∀ c ∈ p.2, ⟪x b, x c⟫_ℝ ≠ 0), JB φ x p.1 p.2 =
      2 * ∑ S ∈ pairsU x T, JP φ x S := by
    rw [Finset.sum_filter, TurnsHarmonic.sum_offDiag, pairsU, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    obtain ⟨B, C, hBC, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hS).2
    rw [TurnsHarmonic.offDiag_pair hBC, JP_pair hBC]
    have sy : (Disjoint C B ∧ ∀ b ∈ C, ∀ c ∈ B, ⟪x b, x c⟫_ℝ ≠ 0) ↔ (Disjoint B C ∧ ∀ b ∈ B, ∀ c ∈ C, ⟪x b, x c⟫_ℝ ≠ 0) := by
      rw [disjoint_comm]
      exact and_congr_right fun _ => ⟨fun h b hb c hc => by rw [real_inner_comm]; exact h c hc b hb,
        fun h b hb c hc => by rw [real_inner_comm]; exact h c hc b hb⟩
    have co : (∀ B' ∈ ({B, C} : Finset (Finset V)), ∀ C' ∈ ({B, C} : Finset (Finset V)), B' ≠ C' →
        Disjoint B' C' ∧ ∀ b ∈ B', ∀ c ∈ C', ⟪x b, x c⟫_ℝ ≠ 0) ↔ (Disjoint B C ∧ ∀ b ∈ B, ∀ c ∈ C, ⟪x b, x c⟫_ℝ ≠ 0) := by
      constructor
      · intro h; exact h B (by simp) C (by simp) hBC
      · intro h B' hB' C' hC' hne
        simp only [Finset.mem_insert, Finset.mem_singleton] at hB' hC'
        rcases hB' with rfl | rfl <;> rcases hC' with rfl | rfl
        · exact absurd rfl hne
        · exact h
        · exact sy.2 h
        · exact absurd rfl hne
    dsimp only
    simp only [sy, co]
    split_ifs
    · rw [JB_comm C B]; ring
    · ring
  rw [e2, otherJ]; ring

/-- The sum over the missing pairs from below. -/
theorem missing_ge (ha : ∀ n ∈ N, 0 ≤ a n) (h0 : ∀ v, x v ≠ 0) (hT : Bases x T) :
    -(T.card * JK (ker N a) 1 / 2 + otherJ (ker N a) x T) ≤ ∑ S ∈ pairsU x T, JP (ker N a) x S := by
  have h1 := ordered_nonneg (T := T) ha h0
  rw [split h0 hT] at h1
  linarith

end ExceptionalTurn
