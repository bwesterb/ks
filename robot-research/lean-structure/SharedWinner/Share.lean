import SharedWinner.Height
import SharedWinner.Statement

/-!
# The share of one ray

`loss_split`: the bound without geometry (math-model 011, "the simple bound"), split at any height.
`loss_three`: two bases, three neighbours.  `loss_le`: one line for all numbers of neighbours.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace SharedWinner

open TriangleRules (E)
open StarBases PatternRule Polygon Mates

variable {a b c : E}

lemma le_z2 {z : ℝ} (h0 : 0 < z) (h : 2 * z ^ 2 < 1) : z ≤ z2 := by
  have := z2_sq; have := z2_pos; nlinarith

lemma z1_le {z : ℝ} (h0 : 0 < z) (h : 1 < 3 * z ^ 2) : z1 ≤ z := by
  have := z1_sq; have := z1_pos; nlinarith

lemma loss_split {ι κ : Type*} [Fintype ι] [Fintype κ] (h : Frame a b c) (Φ : ι → ℝ) (Θ : κ → ℝ)
    {q : ℝ} (h1 : z1 ≤ q) (h2 : q ≤ z2) :
    Real.pi * dir.real (Loss a b c Φ Θ) ≤
      Fintype.card ι * (Real.pi * q - 4 * F q - 2 * Real.pi / 3) +
        Fintype.card κ * (-2 * F q) := by
  have hπ := Real.pi_pos
  have p1 := z1_pos
  have s1 := z1_sq
  have s2 := z2_sq
  have hq : 0 < q := p1.trans_le h1
  have q2 : 2 * q ^ 2 ≤ 1 := by nlinarith
  have := share_le h Φ Θ (n := 2) ![z1, q] ![q, z2]
    ![fun z => Fintype.card ι * Real.pi + (-4 * Fintype.card ι : ℝ) * eta z,
      fun z => 0 + (2 * Fintype.card κ : ℝ) * eta z] ?_ ?_ ?_ ?_
  · refine this.trans_eq ?_
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [integral_eta p1 h1 q2, integral_eta hq h2 (by linarith), F_z1, F_z2]; ring
  · intro i; fin_cases i <;> simpa
  · intro i
    fin_cases i
    · exact continuousOn_const.add (continuousOn_const.mul (continuousOn_eta p1))
    · exact continuousOn_const.add (continuousOn_const.mul (continuousOn_eta hq))
  · intro i
    fin_cases i
    · intro z (hz : z ∈ Icc z1 q)
      have := eta_le (p1.trans_le hz.1) (by nlinarith [hz.1])
      show (0:ℝ) ≤ Fintype.card ι * Real.pi + (-4 * Fintype.card ι : ℝ) * eta z
      have : (0:ℝ) ≤ Fintype.card ι * (Real.pi - 4 * eta z) :=
        mul_nonneg (Nat.cast_nonneg _) (by linarith)
      linarith
    · intro z (hz : z ∈ Icc q z2)
      have := eta_nonneg (hq.trans_le hz.1)
      show (0:ℝ) ≤ 0 + (2 * Fintype.card κ : ℝ) * eta z
      positivity
  · intro z z0 h3 h4
    obtain ⟨g1, g2⟩ := good_simple (eta_nonneg z0) (eta_le z0 h3.le) Φ Θ
    rcases le_total z q with h5 | h5
    · exact ⟨0, ⟨z1_le z0 h3, h5⟩, g2.trans_eq (by simp; ring)⟩
    · exact ⟨1, ⟨h5, le_z2 z0 h4⟩, g1.trans_eq (by simp; ring)⟩

/-- **Two bases, three neighbours**: math-model 011 has `0.05556`; the true maximum is `0.05555…`. -/
theorem loss_three (h : Frame a b c) (Φ : Fin 2 → ℝ) (Θ : Fin 3 → ℝ) :
    dir.real (Loss a b c Φ Θ) ≤ 0.05559416 := by
  have hπ := Real.pi_pos
  have p1 := z1_pos
  have s1 := z1_sq
  have s2 := z2_sq
  have p2 := z2_pos
  obtain ⟨φ, δ, d0, d1, hΦ⟩ := two_apart Φ
  have nh := num_h; have na := num_a; have nb := num_b; have nc := num_c
  have l1 : z1 ≤ 4692 / 7073 := by nlinarith
  have l2 : (15470 / 22731 : ℝ) ≤ z2 := by nlinarith
  have π1 := Real.pi_gt_d20
  have π2 := Real.pi_lt_d20
  set H : ℝ := 52970000 / 78058209 with hH
  have h8 : Real.pi / 8 ≤ eta H := by norm_num at nh; linarith
  have := share_le h Φ Θ (n := 5) ![z1, 4692 / 7073, 41406 / 61619, H, 15470 / 22731]
    ![4692 / 7073, 41406 / 61619, H, 15470 / 22731, z2]
    ![fun z => 2 * Real.pi + (-8) * eta z, fun z => (Real.pi - δ) + 0 * eta z,
      fun z => δ + 4 * eta z, fun z => (4 * eta H + δ) + 0 * eta z, fun z => 0 + 6 * eta z]
    ?_ ?_ ?_ ?_
  · simp only [Fin.sum_univ_five, Matrix.cons_val] at this
    rw [integral_eta p1 l1 (by norm_num), integral_eta (by norm_num) (by norm_num) (by norm_num),
      integral_eta (by norm_num) (by norm_num [hH]) (by norm_num [hH]),
      integral_eta (by norm_num [hH]) (by norm_num [hH]) (by norm_num),
      integral_eta (by norm_num) l2 (by linarith), F_z1, F_z2] at this
    norm_num [hH] at this nh na nb nc ⊢
    have fin : Real.pi * dir.real (Loss a b c Φ Θ) ≤ Real.pi * (694927 / 12500000) := by
      linarith
    exact le_of_mul_le_mul_left fin hπ
  · intro i; fin_cases i <;> norm_num [hH] <;> assumption
  · intro i
    fin_cases i
    · exact continuousOn_const.add (continuousOn_const.mul (continuousOn_eta p1))
    all_goals exact continuousOn_const.add (continuousOn_const.mul
      (continuousOn_eta (by norm_num [hH])))
  · have eH := eta_nonneg (show 0 < H by norm_num [hH])
    intro i z hz
    fin_cases i
    · have hz : z ∈ Icc z1 (4692 / 7073) := hz
      have := eta_le (p1.trans_le hz.1) (by nlinarith [hz.1])
      show 0 ≤ 2 * Real.pi + (-8) * eta z; linarith
    · show 0 ≤ (Real.pi - δ) + 0 * eta z; linarith
    · have hz : z ∈ Icc (41406 / 61619) H := hz
      have := eta_nonneg (z := z) (by linarith [hz.1])
      show 0 ≤ δ + 4 * eta z; linarith
    · show 0 ≤ (4 * eta H + δ) + 0 * eta z; linarith
    · have hz : z ∈ Icc (15470 / 22731) z2 := hz
      have := eta_nonneg (z := z) (by linarith [hz.1])
      show 0 ≤ 0 + 6 * eta z; linarith
  · intro z z0 h3 h4
    have e0 := eta_nonneg z0
    have e1 := eta_le z0 h3.le
    obtain ⟨g1, g2⟩ := good_simple e0 e1 Φ Θ
    obtain ⟨g3, g4⟩ := good_three e0 e1 d0 d1 Θ (S := Good (eta z) Φ Θ)
      (fun w hw => hΦ _ w hw.1) (fun w hw => hw.2)
    rcases le_total z (4692 / 7073) with h5 | h5
    · exact ⟨0, ⟨z1_le z0 h3, h5⟩, g2.trans_eq (by simp; ring)⟩
    rcases le_total z H with h6 | h6
    · obtain ⟨g5, g6⟩ := g4 (h8.trans (eta_anti z0 h6))
      rcases le_total z (41406 / 61619) with h7 | h7
      · exact ⟨1, ⟨h5, h7⟩, g6.trans_eq (by simp)⟩
      · exact ⟨2, ⟨h7, h6⟩, g5.trans_eq (by simp; ring)⟩
    rcases le_total z (15470 / 22731) with h7 | h7
    · refine ⟨3, ⟨h6, h7⟩, ?_⟩
      have := eta_anti (show 0 < H by norm_num [hH]) h6
      show _ ≤ (4 * eta H + δ) + 0 * eta z
      rcases le_total (eta z) (Real.pi / 8) with h9 | h9
      · linarith [g3 h9]
      · linarith [(g4 h9).1]
    · refine ⟨4, ⟨h7, le_z2 z0 h4⟩, g1.trans_eq ?_⟩
      show ((Fintype.card (Fin 3) : ℕ) : ℝ) * (2 * eta z) = 0 + 6 * eta z
      simp; ring

/-- **One line for all numbers of neighbours**: a ray in one or two bases, `m` rays orthogonal to
it: it wins a base and is beaten by one of the `m` rays for at most the share
`lam * m + mu * (number of bases)` of the directions. -/
theorem loss_le {k m : ℕ} (h : Frame a b c) (hk : k = 1 ∨ k = 2) (Φ : Fin k → ℝ) (Θ : Fin m → ℝ) :
    dir.real (Loss a b c Φ Θ) ≤ lam * m + mu * k := by
  have hπ := Real.pi_pos
  have p1 := z1_pos
  have s1 := z1_sq
  have s2 := z2_sq
  have p2 := z2_pos
  have π1 := Real.pi_gt_d20
  have π2 := Real.pi_lt_d20
  have nh := num_h; have nq := num_q
  have A := loss_split h Φ Θ (q := 2 / 3) (by nlinarith) (by nlinarith)
  have B := loss_split h Φ Θ (q := 52970000 / 78058209) (by nlinarith) (by nlinarith)
  rw [Fintype.card_fin, Fintype.card_fin] at A B
  norm_num at nh nq
  have key : ∀ q : ℝ, Real.pi * dir.real (Loss a b c Φ Θ) ≤
        k * (Real.pi * q - 4 * F q - 2 * Real.pi / 3) + m * (-2 * F q) →
      k * (Real.pi * q - 4 * F q - 2 * Real.pi / 3) + m * (-2 * F q) ≤
        Real.pi * (lam * m + mu * k) → dir.real (Loss a b c Φ Θ) ≤ lam * m + mu * k :=
    fun q h1 h2 => le_of_mul_le_mul_left (h1.trans h2) hπ
  have big : 2 * k ≤ m → dir.real (Loss a b c Φ Θ) ≤ lam * m + mu * k := by
    intro hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
    refine key _ B ?_
    have hr : (0:ℝ) ≤ r := Nat.cast_nonneg r
    have : (r:ℝ) * (-2 * F (52970000 / 78058209)) ≤ r * (Real.pi * lam) :=
      mul_le_mul_of_nonneg_left (by unfold lam; linarith) hr
    unfold lam mu at *
    push_cast
    rcases hk with rfl | rfl <;> push_cast <;> linarith
  have small : m ≤ k → dir.real (Loss a b c Φ Θ) ≤ lam * m + mu * k := by
    intro hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
    refine key _ A ?_
    unfold lam mu
    have e1 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have e2 : (0:ℝ) ≤ r := Nat.cast_nonneg r
    have f1 := mul_le_mul_of_nonneg_left (show Real.pi * (2/3) - 4 * F (2/3) - 2 * Real.pi / 3 ≤
      Real.pi * 0.01787368 by linarith) e2
    have f2 := mul_le_mul_of_nonneg_left (show Real.pi * (2/3) - 4 * F (2/3) - 2 * Real.pi / 3
      + -2 * F (2/3) ≤ Real.pi * (0.01787368 + 0.0066156) by linarith) e1
    push_cast; linarith
  rcases hk with rfl | rfl
  · rcases le_or_gt m 1 with hm | hm
    · exact small hm
    · exact big (by omega)
  · rcases le_or_gt m 2 with hm | hm
    · exact small hm
    · rcases le_or_gt 4 m with h4 | h4
      · exact big (by omega)
      · obtain rfl : m = 3 := by omega
        refine (loss_three h Φ Θ).trans ?_
        unfold lam mu; norm_num

end SharedWinner
