import ExceptionalTurn.Entries
import Turns.Rays

/-! # Section 3: a turn is an entry of the transition matrix; its tangents are the two ratios -/

open scoped InnerProductSpace
open TriangleRules Classical

namespace ExceptionalTurn

open Turns

/-! ### The tangent of the angle to the nearer mate -/

theorem tan_near {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    Real.tan (min (Real.arccos c) (Real.pi / 2 - Real.arccos c)) = ratio c √(1 - c ^ 2) := by
  have hc := Real.cos_arccos (by linarith : -1 ≤ c) h1
  have hs := Real.sin_arccos c
  have a0 := Real.arccos_nonneg c
  have a1 := Real.arccos_le_pi_div_two.2 h0
  have s0 : 0 ≤ √(1 - c ^ 2) := Real.sqrt_nonneg _
  have pi := Real.pi_pos
  rcases le_total (Real.arccos c) (Real.pi / 2 - Real.arccos c) with h | h
  · have : √(1 - c ^ 2) ≤ c := by
      rw [← hs, ← Real.cos_pi_div_two_sub]
      calc _ ≤ Real.cos (Real.arccos c) := Real.cos_le_cos_of_nonneg_of_le_pi a0 (by linarith) h
        _ = c := hc
    rw [min_eq_left h, Real.tan_eq_sin_div_cos, hc, hs, ratio_of_le (by rwa [abs_of_nonneg s0, abs_of_nonneg h0]),
      abs_of_nonneg s0, abs_of_nonneg h0]
  · have : c ≤ √(1 - c ^ 2) := by
      rw [← hs, ← Real.cos_pi_div_two_sub]
      calc c = Real.cos (Real.arccos c) := hc.symm
        _ ≤ _ := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h
    rw [min_eq_right h, Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, hc, hs, inv_div, ratio_comm,
      ratio_of_le (by rwa [abs_of_nonneg s0, abs_of_nonneg h0]), abs_of_nonneg s0, abs_of_nonneg h0]

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

theorem tanNear_eq (h0 : ∀ v, x v ≠ 0) (m u : V) {X1 X2 : ℝ} (h1 : X1 ^ 2 = cosSq x m u) (h : X1 ^ 2 + X2 ^ 2 = 1) :
    tanNear x m u = ratio X1 X2 := by
  have e : √(cosSq x m u) = |X1| := by rw [← h1, Real.sqrt_sq_eq_abs]
  have b : |X1| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg X2]
  rw [tanNear, ang, e, tan_near (abs_nonneg _) b, sq_abs, show 1 - X1 ^ 2 = X2 ^ 2 by linarith, Real.sqrt_sq_eq_abs, ratio_abs]

theorem ratio_smul {c : ℝ} (hc : c ≠ 0) (a b : ℝ) : ratio (c * a) (c * b) = ratio a b := by
  have h := abs_pos.2 hc
  unfold ratio
  rw [abs_mul, abs_mul, ← mul_min_of_nonneg _ _ h.le, ← mul_max_of_nonneg _ _ h.le, mul_div_mul_left _ _ h.ne']

/-- "The projections of `x` and `z` on the mate plane at `y` are perpendicular, so they have identical ratios."  Here for
the base `C` of the end `d j`. -/
theorem side (hx : BowTies.IsRays x) {C : Finset V} {b d : Fin 3 → V} (hd : Lists x C d) {m : V} (hm : m ∉ C)
    {i j k : Fin 3} (hne : b i ≠ d j) (hi : ⟪x m, x (b i)⟫_ℝ = 0) (hj : ⟪x m, x (d j)⟫_ℝ = 0) (hk : k ≠ j) :
    tanNear x m (d k) = rowR (Turns.trans x b d) i j ∧ 0 < tanNear x m (d k) := by
  have h0 := hx.ne_zero
  obtain ⟨f, hf⟩ := frame h0 hd
  have s1 := f.sum_inner_mul_inner (nx x m) (nx x (b i))
  have s2 := f.sum_inner_mul_inner (nx x m) (nx x m)
  rw [real_inner_self_eq_norm_sq, nx_norm h0] at s2
  rw [nx_zero hi] at s1
  simp only [hf] at s1 s2
  have e : ∀ g : Fin 3 → ℝ, ∑ k, g k = g j + g (j + 1) + g (j + 2) := by
    intro g; rw [Fin.sum_univ_three]; fin_cases j <;> simp <;> ring
  rw [e] at s1 s2
  rw [nx_zero hj] at s1 s2
  -- no zero: a mate of the end orthogonal to the other end is the middle ray
  have nz : ∀ l, l ≠ j → Turns.trans x b d i l ≠ 0 := by
    intro l hl h
    have h1 : ⟪x (b i), x (d l)⟫_ℝ = 0 := by
      by_contra h2; exact nx_ne h0 h2 h
    obtain ⟨t, ht⟩ := BowTies.perp_unique (h0 (b i)) (h0 m) (hx.not_parallel _ _ hne) hi hj
      (by rw [real_inner_comm]; exact h1) (hd.orth l j hl)
    exact hx.not_parallel m (d l) (fun e => hm (e ▸ (hd.mem _).2 ⟨l, rfl⟩)) t ht
  have j1 : j + 1 ≠ j := (by decide : ∀ j : Fin 3, j + 1 ≠ j) j
  have j2 : j + 2 ≠ j := (by decide : ∀ j : Fin 3, j + 2 ≠ j) j
  have n1 := nz _ j1; have n2 := nz _ j2
  have c1 : ∀ l, ⟪nx x (d l), nx x (b i)⟫_ℝ = Turns.trans x b d i l := fun l => real_inner_comm _ _
  have c2 : ∀ l, ⟪nx x (d l), nx x m⟫_ℝ = ⟪nx x m, nx x (d l)⟫_ℝ := fun l => real_inner_comm _ _
  rw [c1, c1, c1] at s1
  rw [c2, c2, c2] at s2
  have t1 := nx_sq (x := x) m (d (j + 1))
  have t2 := nx_sq (x := x) m (d (j + 2))
  have rp : 0 < rowR (Turns.trans x b d) i j := ratio_pos_iff.2 ⟨n1, n2⟩
  unfold rowR at rp ⊢
  generalize Turns.trans x b d i (j + 1) = v1 at *
  generalize Turns.trans x b d i (j + 2) = v2 at *
  generalize ⟪nx x m, nx x (d (j + 1))⟫_ℝ = X1 at *
  generalize ⟪nx x m, nx x (d (j + 2))⟫_ℝ = X2 at *
  have k1 : X1 * v1 + X2 * v2 = 0 := by linarith
  have k2 : X1 ^ 2 + X2 ^ 2 = 1 := by linarith
  have r0 : 0 < v1 ^ 2 + v2 ^ 2 := by positivity
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (X1 * v2 - X2 * v1) / (v1 ^ 2 + v2 ^ 2) := ⟨_, rfl⟩
  have m1 : X1 = μ * v2 := by rw [hμ]; field_simp; linear_combination v1 * k1
  have m2 : X2 = -μ * v1 := by rw [hμ]; field_simp; linear_combination v2 * k1
  have mu : μ ≠ 0 := by rintro rfl; rw [m1, m2] at k2; norm_num at k2
  have q : ratio X1 X2 = ratio v1 v2 := by
    rw [m1, m2, ratio_congr (b' := μ * v1) rfl (by rw [neg_mul, abs_neg]), ratio_smul mu, ratio_comm]
  have hk' : k = j + 1 ∨ k = j + 2 := (by decide : ∀ k j : Fin 3, k ≠ j → k = j + 1 ∨ k = j + 2) k j hk
  have fin : tanNear x m (d k) = ratio v1 v2 := by
    rcases hk' with rfl | rfl
    · rw [tanNear_eq h0 _ _ t1 k2, q]
    · rw [tanNear_eq h0 _ _ t2 (by linarith : X2 ^ 2 + X1 ^ 2 = 1), ratio_comm, q]
  exact ⟨fin, fin ▸ rp⟩

/-- **A turn as an entry.** -/
theorem turn_entry (hx : BowTies.IsRays x) {p : Turn V} (h : IsTurn x T p) {b d : Fin 3 → V} (hb : Lists x p.B b)
    (hd : Lists x p.C d) {i j : Fin 3} (hi : b i = p.y) (hj : d j = p.z) :
    sT x p = |Turns.trans x b d i j| ∧ tT x p = rowR (Turns.trans x b d) i j ∧
      uT x p = colR (Turns.trans x b d) i j ∧ 0 < tT x p ∧ 0 < uT x p := by
  obtain ⟨k, hk⟩ := (hd.mem _).1 h.wC
  obtain ⟨l, hl⟩ := (hb.mem _).1 h.uB
  have h1 := side hx (b := b) (i := i) (j := j) (k := k) hd h.mC (by rw [hi, hj]; exact h.ne) (by rw [hi]; exact h.my)
    (by rw [hj]; exact h.mz) (by rintro rfl; exact h.wz (hk.symm.trans hj))
  have h2 := side hx (b := d) (i := j) (j := i) (k := l) hb h.mB (by rw [hi, hj]; exact h.ne.symm) (by rw [hj]; exact h.mz)
    (by rw [hi]; exact h.my) (by rintro rfl; exact h.uy (hl.symm.trans hi))
  rw [hk] at h1
  rw [hl, ← trans_transpose, rowR_transpose] at h2
  refine ⟨?_, h1.1, h2.1, h1.2, h2.2⟩
  rw [sT, ← Real.sqrt_sq_eq_abs, Turns.trans, nx_sq, hi, hj]

theorem turn_pos (hx : BowTies.IsRays x) (hT : Bases x T) {p : Turn V} (h : IsTurn x T p) :
    0 < sT x p ∧ 0 < tT x p ∧ tT x p ≤ 1 ∧ 0 < uT x p ∧ uT x p ≤ 1 := by
  obtain ⟨b, hb⟩ := exists_list (hT _ h.hB)
  obtain ⟨d, hd⟩ := exists_list (hT _ h.hC)
  obtain ⟨i, hi⟩ := (hb.mem _).1 h.yB
  obtain ⟨j, hj⟩ := (hd.mem _).1 h.zC
  obtain ⟨h1, h2, h3, h4, h5⟩ := turn_entry hx h hb hd hi hj
  refine ⟨?_, h4, h2 ▸ rowR_le _ _, h5, h3 ▸ colR_le _ _⟩
  rw [h1, abs_pos, Turns.trans, hi, hj]
  exact nx_ne hx.ne_zero h.not_orth

/-- A turn with `s < tu` is an active entry. -/
theorem turn_active (hx : BowTies.IsRays x) (hT : Bases x T) {p : Turn V} (h : IsTurn x T p)
    (hlt : sT x p < tT x p * uT x p) {b d : Fin 3 → V} (hb : Lists x p.B b)
    (hd : Lists x p.C d) {i j : Fin 3} (hi : b i = p.y) (hj : d j = p.z) : Active (Turns.trans x b d) i j := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := turn_entry hx h hb hd hi hj
  rw [active_iff, ← h1, ← h2, ← h3]
  exact ⟨(turn_pos hx hT h).1, hlt⟩

/-- The pair of bases of a turn with `s < tu` is missing. -/
theorem turn_missing (hx : BowTies.IsRays x) (hT : Bases x T) {p : Turn V} (h : IsTurn x T p)
    (hlt : sT x p < tT x p * uT x p) : p.pair ∈ pairsU x T := by
  have hd := h.disjoint hx hT
  have hne : p.B ≠ p.C := by
    intro e; rw [← e] at hd; exact Finset.disjoint_left.1 hd h.yB h.yB
  have key : ∀ b ∈ p.B, ∀ c ∈ p.C, ⟪x b, x c⟫_ℝ ≠ 0 := by
    intro r hr s hs h0
    obtain ⟨b, hb⟩ := exists_list (hT _ h.hB)
    obtain ⟨d, hd⟩ := exists_list (hT _ h.hC)
    obtain ⟨i, hi⟩ := (hb.mem _).1 h.yB
    obtain ⟨j, hj⟩ := (hd.mem _).1 h.zC
    obtain ⟨k, hk⟩ := (hb.mem _).1 hr
    obtain ⟨l, hl⟩ := (hd.mem _).1 hs
    refine (exc_of_active (trans_orth hx.ne_zero hb hd) (turn_active hx hT h hlt hb hd hi hj)).1 k l ?_
    rw [Turns.trans, hk, hl]; exact nx_zero h0
  rw [pairsU, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨?_, Finset.card_pair hne⟩, ?_⟩
  · intro A hA
    rw [Turn.pair, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    exacts [h.hB, h.hC]
  · intro A hA B hB hAB
    rw [Turn.pair, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact absurd rfl hAB
    · exact ⟨hd, key⟩
    · exact ⟨hd.symm, fun b hb c hc => by rw [real_inner_comm]; exact key c hc b hb⟩
    · exact absurd rfl hAB

end ExceptionalTurn
