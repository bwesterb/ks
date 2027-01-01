import RestoredHoles.Sweep

/-!
# The four comparisons at a right angle
-/

open MeasureTheory Finset TriangleRules FrameCover SeventyTwo HoleLimits
open scoped InnerProductSpace ENNReal
namespace RestoredHoles

variable {V : Type} [Fintype V] {x : V → E}

/-- The gap before slot `j` has number `prv d j`. -/
def prv (d j : ℕ) : ℕ := if j = 0 then d - 1 else j - 1
/-- The number of the gap next to slot `j`, after it or before it. -/
def side (d j : ℕ) (σ : Bool) : ℕ := if σ then j else prv d j
def sgb (σ : Bool) : ℝ := if σ then 1 else -1

theorem sgb_not (σ : Bool) : sgb (!σ) = -sgb σ := by cases σ <;> simp [sgb]
theorem sgb_sq (σ : Bool) : sgb σ * sgb σ = 1 := by cases σ <;> simp [sgb]
theorem sgb_ne (σ : Bool) : sgb σ ≠ 0 := by cases σ <;> simp [sgb]

theorem pt_add (f g : E) (β t : ℝ) (σ : Bool) :
    pt f g (β + sgb σ * t) = Real.cos t • pt f g β + (sgb σ * Real.sin t) • pt f g (β + Real.pi / 2) := by
  unfold pt
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_add, Real.sin_add]
  cases σ
  · simp only [sgb, Bool.false_eq_true, if_false, neg_one_mul, Real.cos_neg, Real.sin_neg]
    simp only [smul_add, smul_smul, ← add_assoc]
    module
  · simp only [sgb, if_true, one_mul]
    module

namespace Seq
variable {v : V} {d κ : ℕ} {nb : ℕ → V} {τ : ℕ → ℝ} {f g h : E}

/-- The gap with number `i`. -/
def gap (τ : ℕ → ℝ) (i : ℕ) : ℝ := τ (i + 1) - τ i

theorem side_lt (S : Seq x v d κ nb τ f g h) {j : ℕ} (hj : j < d) (σ : Bool) : side d j σ < d := by
  unfold side prv; split_ifs <;> omega

theorem gap_pos (S : Seq x v d κ nb τ f g h) {j : ℕ} (hj : j < d) : 0 < gap τ j := by
  have := S.step j hj; unfold gap; linarith

/-- The ray at the far end of a gap. -/
theorem far (S : Seq x v d κ nb τ f g h) {j : ℕ} (hj : j < d) (σ : Bool) :
    ∃ i < d, ∃ k : ℝ, k ≠ 0 ∧ x (nb i) = k • pt f g (τ j + sgb σ * gap τ (side d j σ)) := by
  have p := S.pos
  cases σ
  · simp only [side, sgb, Bool.false_eq_true, if_false, gap, prv]
    by_cases h0 : j = 0
    · obtain ⟨k, k0, e⟩ := S.pos_at (d - 1) (by omega)
      obtain ⟨s, s0, e'⟩ := pt_pi f g (τ (d - 1)) (-1)
      refine ⟨d - 1, by omega, k * s⁻¹, mul_ne_zero k0 (inv_ne_zero s0), ?_⟩
      rw [if_pos h0, show d - 1 + 1 = d by omega, S.td, h0, S.t0, show (0 : ℝ) + -1 * (Real.pi - τ (d - 1)) = τ (d - 1) + ((-1 : ℤ) : ℝ) * Real.pi by push_cast; ring,
        e', smul_smul, mul_assoc, inv_mul_cancel₀ s0, mul_one]; exact e
    · obtain ⟨k, k0, e⟩ := S.pos_at (j - 1) (by omega)
      refine ⟨j - 1, by omega, k, k0, ?_⟩
      rw [if_neg h0, show j - 1 + 1 = j by omega, show τ j + -1 * (τ j - τ (j - 1)) = τ (j - 1) by ring]; exact e
  · simp only [side, sgb, if_true, gap]
    rw [show τ j + 1 * (τ (j + 1) - τ j) = τ (j + 1) by ring]
    by_cases h0 : j + 1 = d
    · obtain ⟨k, k0, e⟩ := S.pos_at 0 (by omega)
      obtain ⟨s, s0, e'⟩ := pt_pi f g (τ 0) 1
      refine ⟨0, by omega, k * s⁻¹, mul_ne_zero k0 (inv_ne_zero s0), ?_⟩
      rw [h0, S.td, show Real.pi = τ 0 + ((1 : ℤ) : ℝ) * Real.pi by rw [S.t0]; push_cast; ring, e', smul_smul, mul_assoc, inv_mul_cancel₀ s0, mul_one]; exact e
    · obtain ⟨k, k0, e⟩ := S.pos_at (j + 1) (by omega)
      exact ⟨j + 1, by omega, k, k0, e⟩

/-- The other neighbours are outside the two gaps at slot `j`. -/
theorem others (S : Seq x v d κ nb τ f g h) {i j : ℕ} (hi : i < d) (hj : j < d) (n : i ≠ j) (σ : Bool) :
    ∃ t ∈ Set.Icc (gap τ (side d j σ)) (Real.pi - gap τ (side d j (!σ))), ∃ k : ℝ, k ≠ 0 ∧ x (nb i) = k • pt f g (τ j + sgb σ * t) := by
  have p := S.pos
  have tr : ∃ t ∈ Set.Icc (gap τ (side d j true)) (Real.pi - gap τ (side d j false)), ∃ k : ℝ, k ≠ 0 ∧ x (nb i) = k • pt f g (τ j + t) := by
    obtain ⟨k, k0, e⟩ := S.pos_at i hi
    have z := fun i (hi : i ≤ d) => S.t0 ▸ S.mono' (Nat.zero_le i) hi
    simp only [side, if_true, Bool.false_eq_true, if_false, gap, prv]
    rcases lt_or_gt_of_ne n with c | c
    · obtain ⟨s, s0, e'⟩ := pt_pi f g (τ i) 1
      refine ⟨Real.pi + τ i - τ j, ⟨?_, ?_⟩, k * s⁻¹, mul_ne_zero k0 (inv_ne_zero s0), ?_⟩
      · have := S.mono' (show j + 1 ≤ d from hj) le_rfl; rw [S.td] at this
        linarith [z i hi.le]
      · rw [if_neg (by omega), show j - 1 + 1 = j by omega]
        have := S.mono' (show i ≤ j - 1 by omega) (by omega)
        linarith
      · rw [show τ j + (Real.pi + τ i - τ j) = τ i + ((1 : ℤ) : ℝ) * Real.pi by push_cast; ring, e', smul_smul, mul_assoc, inv_mul_cancel₀ s0, mul_one]
        exact e
    · refine ⟨τ i - τ j, ⟨by linarith [S.mono' (show j + 1 ≤ i from c) hi.le], ?_⟩, k, k0, by rw [add_sub_cancel]; exact e⟩
      split_ifs with h0
      · rw [show d - 1 + 1 = d by omega, S.td, h0, S.t0]
        have := S.mono' (show i ≤ d - 1 by omega) (by omega); linarith
      · rw [show j - 1 + 1 = j by omega]
        have a := S.mono hi le_rfl; rw [S.td] at a
        linarith [z (j - 1) (by omega)]
  cases σ
  · obtain ⟨t, ⟨t1, t2⟩, k, k0, e⟩ := tr
    obtain ⟨s, s0, e'⟩ := pt_pi f g (τ j + t) (-1)
    refine ⟨Real.pi - t, ⟨by simpa using (by linarith : gap τ (side d j false) ≤ Real.pi - t), by
      simpa using (by linarith : Real.pi - t ≤ Real.pi - gap τ (side d j true))⟩, k * s⁻¹, mul_ne_zero k0 (inv_ne_zero s0), ?_⟩
    rw [show τ j + sgb false * (Real.pi - t) = τ j + t + ((-1 : ℤ) : ℝ) * Real.pi by simp [sgb]; ring, e', smul_smul, mul_assoc,
      inv_mul_cancel₀ s0, mul_one]; exact e
  · obtain ⟨t, ht, k, k0, e⟩ := tr
    exact ⟨t, ht, k, k0, by rw [show sgb true = 1 from rfl, one_mul]; exact e⟩

end Seq

theorem axis_pt {u f g h : E} (A : Axis u f g h) (β : ℝ) : Axis u (pt f g β) (pt f g (β + Real.pi / 2)) h := by
  obtain ⟨ff, gg, hh, fg, fh, gh⟩ := A.facts
  refine ⟨?_, A.hx⟩
  have gf : ⟪g, f⟫_ℝ = 0 := by rw [real_inner_comm]; exact fg
  have hf : ⟪h, f⟫_ℝ = 0 := by rw [real_inner_comm]; exact fh
  have hg : ⟪h, g⟫_ℝ = 0 := by rw [real_inner_comm]; exact gh
  have cs := Real.cos_sq_add_sin_sq β
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [pt, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Fin.isValue,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, ff, gg, hh, fg, fh, gh, gf, hf, hg, mul_zero, mul_one, add_zero,
      zero_add, Fin.reduceEq, if_true, if_false] <;> nlinarith

open Classical in
/-- **The comparisons of an ordered right angle `v y`.**  One family of perpendicular unit vectors serves for all four; the sides `σ` at `v`
and `ρ` at `y` are signs. -/
theorem pair {v y : V} {d κ : ℕ} {nb : ℕ → V} {τ : ℕ → ℝ} {f g h : E} (S : Seq x v d κ nb τ f g h)
    {d' κ' : ℕ} {nb' : ℕ → V} {τ' : ℕ → ℝ} {f' g' h' : E} (S' : Seq x y d' κ' nb' τ' f' g' h') {j j' : ℕ} (hj : j < d) (hj' : j' < d')
    (e : nb j = y) (e' : nb' j' = v) : ∃ (X Y : Bool → E) (N : E), (∀ ρ, X (!ρ) = -X ρ) ∧ (∀ σ, Y (!σ) = -Y σ) ∧
      (∀ σ ρ, Orthonormal ℝ ![X ρ, Y σ, N]) ∧ ∀ σ ρ a, a ≤ Seq.gap τ (side d j σ) → Real.pi / 18 ≤ Seq.gap τ (side d j (!σ)) →
        ∀ u ∈ Evt (X ρ) (Y σ) N a (Seq.gap τ' (side d' j' ρ)), Res x u v ∧ ∀ w, Conf x u v w → w = y := by
  have vy : (orthGraph x).Adj v y := e ▸ S.adj j hj.le
  have A := axis_pt S.axis (τ j)
  have A' := axis_pt S'.axis (τ' j')
  set Y0 := pt f g (τ j)
  set N := pt f g (τ j + Real.pi / 2)
  set X0 := pt f' g' (τ' j')
  set N' := pt f' g' (τ' j' + Real.pi / 2)
  obtain ⟨ff, gg, hh, fg, fh, gh⟩ := A.facts
  obtain ⟨ff', gg', hh', fg', fh', gh'⟩ := A'.facts
  obtain ⟨s, s0, hY⟩ := S.pos_at j hj
  obtain ⟨r, r0, hX⟩ := S'.pos_at j' hj'
  rw [e] at hY; rw [e'] at hX
  -- the two normals are parallel
  have vy0 : ⟪x v, x y⟫_ℝ = 0 := vy.2
  have n1 : ⟪N', h⟫_ℝ = 0 := A.perp (by rw [hX, real_inner_smul_left, fg', mul_zero])
  have n2 : ⟪N', Y0⟫_ℝ = 0 := by
    obtain ⟨k, k0, hk⟩ := A'.hx
    have : ⟪x y, N'⟫_ℝ = 0 := by rw [hk, real_inner_smul_left, real_inner_comm, gh', mul_zero]
    rw [hY, real_inner_smul_left] at this
    rw [real_inner_comm]; exact (mul_eq_zero.1 this).resolve_left s0
  have n3 : N' = ⟪N', N⟫_ℝ • N := by
    refine ext_inner_right ℝ fun w => ?_
    rw [A.expand N' w, n1, n2, real_inner_smul_left, real_inner_comm w N]; ring
  have n4 : ⟪N', N⟫_ℝ = 1 ∨ ⟪N', N⟫_ℝ = -1 := by
    have := A.expand N' N'
    rw [gg', n1, n2] at this
    exact mul_self_eq_one_iff.1 (by linarith)
  have n5 : ⟪X0, N⟫_ℝ = 0 := by
    have : ⟪X0, N'⟫_ℝ = 0 := fg'
    rw [n3, real_inner_smul_right] at this
    exact (mul_eq_zero.1 this).resolve_left (by rcases n4 with k | k <;> rw [k] <;> norm_num)
  have n6 : ⟪X0, Y0⟫_ℝ = 0 := by
    rw [hX, hY, real_inner_smul_left, real_inner_smul_right] at vy0
    exact (mul_eq_zero.1 ((mul_eq_zero.1 vy0).resolve_left r0)).resolve_left s0
  set ε := ⟪N', N⟫_ℝ
  have ε2 : ε * ε = 1 := by rcases n4 with k | k <;> rw [k] <;> norm_num
  have ε0 : ε ≠ 0 := by rcases n4 with k | k <;> rw [k] <;> norm_num
  refine ⟨fun ρ => (sgb ρ * ε) • X0, fun σ => sgb σ • Y0, N, fun ρ => ?_, fun σ => ?_, fun σ ρ => ?_, fun σ ρ a ha h10 u hu => ?_⟩
  · simp only [sgb_not, neg_mul, neg_smul]
  · simp only [sgb_not, neg_smul]
  · have a1 : ⟪Y0, X0⟫_ℝ = 0 := by rw [real_inner_comm]; exact n6
    have a2 : ⟪N, X0⟫_ℝ = 0 := by rw [real_inner_comm]; exact n5
    have a3 : ⟪N, Y0⟫_ℝ = 0 := by rw [real_inner_comm]; exact fg
    have b1 := sgb_sq σ
    have b2 := sgb_sq ρ
    have b3 : sgb ρ * ε * (sgb ρ * ε) = 1 := by rw [mul_mul_mul_comm, b2, ε2, one_mul]
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Fin.isValue, real_inner_smul_left, real_inner_smul_right, ff, gg, fg, ff', n5,
        n6, a1, a2, a3, mul_zero, mul_one, Fin.reduceEq, if_true, if_false]
    · exact b3
    · exact b1
  · obtain ⟨i, hi, k, k0, hz⟩ := S'.far hj' ρ
    rw [pt_add] at hz
    have zne : nb' i ≠ v := by
      intro c
      have ij : i = j' := S'.inj' hi hj' (c.trans e'.symm)
      have g1 := S'.gap_pos (S'.side_lt hj' ρ)
      have g2 : Seq.gap τ' (side d' j' ρ) < Real.pi := by
        have l := S'.side_lt hj' ρ
        have p := S'.pos
        unfold Seq.gap
        have a1 := S'.mono' (Nat.succ_le_of_lt l) le_rfl
        have a0 := S'.mono' (Nat.zero_le (side d' j' ρ)) l.le
        rw [S'.td] at a1; rw [S'.t0] at a0
        rcases a0.eq_or_lt with h0 | h0
        · have z : side d' j' ρ = 0 := by
            by_contra n
            have := S'.mono (Nat.pos_of_ne_zero n) l.le
            rw [S'.t0] at this; linarith
          rw [z] at a1 ⊢
          have := S'.mono (show 0 + 1 < d' by omega) le_rfl
          rw [S'.td] at this; rw [S'.t0]; linarith
        · change τ' (side d' j' ρ + 1) ≤ _ at a1; linarith
      rw [c, hX] at hz
      have := congrArg (fun z => ⟪z, N'⟫_ℝ) hz
      beta_reduce at this
      change ⟪r • X0, N'⟫_ℝ = ⟪k • (Real.cos _ • X0 + (sgb ρ * Real.sin _) • N'), N'⟫_ℝ at this
      rw [real_inner_smul_left, real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, fg', gg', mul_zero, mul_zero, zero_add, mul_one] at this
      have s1 := (Real.sin_pos_of_pos_of_lt_pi g1 g2).ne'
      exact mul_ne_zero k0 (mul_ne_zero (sgb_ne ρ) s1) this.symm
    have c0 : sgb ρ * ε ≠ 0 := mul_ne_zero (sgb_ne ρ) ε0
    have c1 : sgb ρ * ε * (sgb ρ * ε) = 1 := by rw [mul_mul_mul_comm, sgb_sq, ε2, one_mul]
    refine res_of_Evt vy (r := r * (sgb ρ * ε)) (s := s * sgb σ) (mul_ne_zero r0 c0) (mul_ne_zero s0 (sgb_ne σ)) ?_ ?_ zne (S'.adj i hi.le)
      (k := k * (sgb ρ * ε)) (mul_ne_zero k0 c0) ?_ ?_ hu
    · rw [smul_smul, mul_assoc, c1, mul_one]; exact hX
    · rw [smul_smul, mul_assoc, sgb_sq, mul_one]; exact hY
    · rw [hz]
      change k • (Real.cos _ • X0 + (sgb ρ * Real.sin _) • N') = _
      rw [n3, mul_smul k]
      congr 1
      rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 2
      · linear_combination (-(Real.cos (Seq.gap τ' (side d' j' ρ)))) * c1
      · ring
    · intro w vw wy
      obtain ⟨i, hi, rfl⟩ := S.surj w vw
      obtain ⟨t, ⟨t1, t2⟩, k, k0, hk⟩ := S.others hi hj (fun c => wy (by rw [c]; exact e)) σ
      rw [pt_add] at hk
      refine ⟨t, ⟨ha.trans t1, by linarith⟩, k * sgb σ, mul_ne_zero k0 (sgb_ne σ), ?_⟩
      rw [hk]
      change k • (Real.cos t • Y0 + (sgb σ * Real.sin t) • N) = _
      rw [mul_smul k]
      congr 1
      rw [smul_add, smul_smul, smul_smul, smul_smul]
      congr 2
      linear_combination (-(Real.cos t)) * sgb_sq σ

end RestoredHoles
