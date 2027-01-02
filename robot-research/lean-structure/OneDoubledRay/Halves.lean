import OneDoubledRay.Nums

/-!
# The two halves of the circle of a covered ray (math-model 107zo, section 1, and 077, section 1)
-/

open scoped InnerProductSpace
open Classical

namespace OneDoubledRay

open TriangleRules (E)
open Independent Polygon WeightedCircle LayersOfWeight EdgeAdditions Mates

variable {V : Type} [Fintype V] {x : V → E} {v : V} {b c : E} {ψ : ℕ → ℝ} {σ : ℕ → V} {n k : ℕ}

/-- The ring of a covered ray, beginning at one mate, with the other mate after `k` gaps, a quarter turn. -/
structure Split (x : V → E) (v : V) (b c : E) (ψ : ℕ → ℝ) (σ : ℕ → V) (n k : ℕ) : Prop where
  ring : Ring x v b c ψ σ n
  k0 : 0 < k
  kn : k < n
  right : ψ k = ψ 0 + Real.pi / 2

theorem exists_split (hx : BowTies.IsRays x) {w : V → ℕ} (w1 : w v = 1) (wp : ∀ u, 1 ≤ w u) (C : CircleList x w v b c ψ σ) {y z : V}
    (hy : ⟪x v, x y⟫_ℝ = 0) (hz : ⟪x v, x z⟫_ℝ = 0) (yz : ⟪x y, x z⟫_ℝ = 0) :
    ∃ ψ' σ' k, Split x v b c ψ' σ' (len x w v) k ∧ σ' 0 = y ∧ σ' k = z ∧ ∑ i ∈ Finset.range (len x w v), ft (ψ' (i + 1) - ψ' i) = loss ψ (len x w v) (w v) := by
  have hπ := Real.pi_pos
  have n0 : len x w v ≠ 0 := by
    intro h
    have := Finset.single_le_sum (f := fun y => min (w v) (w y)) (fun _ _ => Nat.zero_le _) (show y ∈ nbrs x v from Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩)
    change _ ≤ len x w v at this
    rw [h, w1, min_eq_left (wp y)] at this; omega
  have R := ring_of_list hx w1 wp C n0
  obtain ⟨p, hp, ep⟩ := R.all y hy
  have R' := R.shift p
  set n := len x w v with hn
  obtain ⟨k, hk, ek⟩ := R'.all z hz
  have np := R.pos
  have zy : z ≠ y := by rintro rfl; exact hx.1 _ (inner_self_eq_zero.1 yz)
  have k0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h] at ek; exact absurd (ek.symm.trans ep) zy
    · exact h
  refine ⟨_, _, k, ⟨R', k0, hk, ?_⟩, ep, ek, ?_⟩
  · -- the two mates are at a right angle
    obtain ⟨s, s0, e1⟩ := R'.place 0
    obtain ⟨r, r0, e2⟩ := R'.place k
    change x (σ ((p + 0) % n)) = _ at e1
    change x (σ ((p + k) % n)) = _ at e2
    have ep' : σ ((p + 0) % n) = y := ep
    have ek' : σ ((p + k) % n) = z := ek
    rw [ep'] at e1
    rw [ek'] at e2
    have F := R.frame
    have o : Real.cos (ψ (p + k) - ψ (p + 0)) = 0 := by
      rw [e1, e2, real_inner_smul_left, real_inner_smul_right] at yz
      have yz := (mul_eq_zero.1 ((mul_eq_zero.1 yz).resolve_left s0)).resolve_left r0
      have cb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact F.bc
      unfold at' at yz
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, F.bc, cb, real_inner_self_eq_norm_sq, F.nb, F.nc] at yz
      rw [Real.cos_sub]; linarith
    have l1 : ψ (p + 0) < ψ (p + k) := R'.strict k0
    have l2 : ψ (p + k) < ψ (p + 0) + Real.pi := by
      have : ψ (p + k) < ψ (p + (0 + n)) := R'.strict (show k < 0 + n by omega)
      have t := R'.turn 0
      change ψ (p + (0 + n)) = _ at t
      rw [t] at this; exact this
    change ψ (p + k) = ψ (p + 0) + Real.pi / 2
    by_contra ne
    rcases lt_or_gt_of_ne ne with h | h
    · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne' o
    · exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)).ne o
  · unfold loss
    rw [w1, min_eq_left (by omega)]
    have h : ∀ j, (fun i => ft (ψ (i + 1) - ψ i)) (j + n) = (fun i => ft (ψ (i + 1) - ψ i)) j := fun j => by
      have a := R.turn j
      have b' := R.turn (j + 1)
      simp only
      rw [show j + n + 1 = j + 1 + n by ring, a, b']; congr 1; ring
    exact shift_sum (f := fun i => ft (ψ (i + 1) - ψ i)) (n := n) h p

/-- One half, `k` gaps with sum `π / 2`. -/
theorem half_ge {k : ℕ} (k0 : 0 < k) {t : ℕ → ℝ} (t0 : ∀ i ∈ Finset.range k, 0 ≤ t i) (sum : ∑ i ∈ Finset.range k, t i = Real.pi / 2) :
    pp ((2 * k : ℕ)) / 2 ≤ 1 / 2 - ∑ i ∈ Finset.range k, ft (t i) := by
  have hπ := Real.pi_pos
  have kp : (0:ℝ) < k := Nat.cast_pos.2 k0
  have J := ft_concave.le_map_sum (t := Finset.range k) (w := fun _ => 1 / (k:ℝ)) (p := t) (fun _ _ => by positivity) (by simp [kp.ne'])
    fun i hi => ⟨t0 i hi, by have := Finset.single_le_sum t0 hi; rw [sum] at this; linarith⟩
  simp only [smul_eq_mul] at J
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum, one_div, inv_mul_le_iff₀ kp] at J
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast k0
  unfold pp
  rw [ite_eq_left (by push_cast; linarith)]
  push_cast
  rw [show Real.pi / (2 * (k:ℝ)) = (k:ℝ)⁻¹ * (Real.pi / 2) by field_simp]
  linarith

/-- The target of a label. -/
noncomputable def target (l : Bool) : ℝ := if l then Real.pi / 4 else Real.pi / 6

/-- With two or three gaps the half loses exactly the charges less. -/
theorem half_eq {k : ℕ} (hk : k = 2 ∨ k = 3) {t : ℕ → ℝ} (sum : ∑ i ∈ Finset.range k, t i = Real.pi / 2) :
    1 / 2 - ∑ i ∈ Finset.range k, ft (t i) = pp ((2 * k : ℕ)) / 2 + ∑ i ∈ Finset.range k, charge (t i) (target (decide (k = 2))) := by
  have key : ∀ g : ℝ, ∑ i ∈ Finset.range k, charge (t i) g = k * ft g + (Real.pi / 2 - k * g) * (gg (g / 2) / Real.pi) - ∑ i ∈ Finset.range k, ft (t i) := by
    intro g
    unfold charge
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, sum]; simp
  rw [key]
  rcases hk with rfl | rfl
  · simp only [target, decide_true, ite_true]
    unfold pp; rw [ite_eq_left (by norm_num)]; push_cast
    ring
  · simp only [target, show decide (3 = 2) = false from rfl, Bool.false_eq_true, ite_false]
    unfold pp; rw [ite_eq_left (by norm_num)]; push_cast
    ring

/-- The labels: long in a half with two gaps, short otherwise. -/
def label (n k i : ℕ) : Bool := if i < k then decide (k = 2) else decide (n - k = 2)

theorem line_mid (k m : ℕ) : line ((k + m : ℕ)) = (line ((2 * k : ℕ)) + line ((2 * m : ℕ))) / 2 := by unfold line; push_cast; ring

theorem gain_part (k : ℕ) (k0 : 0 < k) : 0 ≤ gain ((2 * k : ℕ)) ∧ (gain ((2 * k : ℕ)) < 0.0018 → k = 2 ∨ k = 3) := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | h
  · have := gain_le_three (y := 2) (by norm_num) (by norm_num)
    rw [show ((2 * 1 : ℕ) : ℝ) = 2 by norm_num]
    exact ⟨by linarith, fun h => by linarith⟩
  · exact ⟨by rw [show ((2 * 2 : ℕ) : ℝ) = 4 by norm_num, gain_four], fun _ => Or.inl rfl⟩
  · exact ⟨by rw [show ((2 * 3 : ℕ) : ℝ) = 6 by norm_num, gain_six], fun _ => Or.inr rfl⟩
  · have h' : (8:ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 8 ≤ 2 * k)
    have := gain_right (y := ((2 * k : ℕ) : ℝ)) (a := 7) (by linarith) (by norm_num)
    have g := gain_seven
    have : 0.003 ≤ gain ((2 * k : ℕ)) := by nlinarith
    exact ⟨by linarith, fun h => by linarith⟩

/-- **A covered ray**: its score is at least `L (n)`; if it is less than 896 millionths above, both halves have two or three gaps, and the excess is the sum of the charges. -/
theorem Split.score (S : Split x v b c ψ σ n k) :
    line n ≤ 1 - ∑ i ∈ Finset.range n, ft (ψ (i + 1) - ψ i) ∧ (1 - ∑ i ∈ Finset.range n, ft (ψ (i + 1) - ψ i) - line n ≤ 0.000896 →
      (k = 2 ∨ k = 3) ∧ (n - k = 2 ∨ n - k = 3) ∧ ∑ i ∈ Finset.range n, charge (ψ (i + 1) - ψ i) (target (label n k i)) = 1 - ∑ i ∈ Finset.range n, ft (ψ (i + 1) - ψ i) - line n) := by
  have hπ := Real.pi_pos
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by have := S.kn; omega⟩
  have m0 : 0 < m := by have := S.kn; omega
  have mono := S.ring.strict.monotone
  have s1 : ∑ i ∈ Finset.range k, (ψ (i + 1) - ψ i) = Real.pi / 2 := by rw [Finset.sum_range_sub, S.right]; ring
  have s2 : ∑ i ∈ Finset.range m, (ψ (k + i + 1) - ψ (k + i)) = Real.pi / 2 := by
    have := Finset.sum_range_sub (fun i => ψ (k + i)) m
    simp only [← add_assoc] at this
    rw [this, add_zero, S.right, show k + m = 0 + (k + m) by ring, S.ring.turn]; ring
  have h1 := half_ge S.k0 (fun i _ => sub_nonneg.2 (mono (Nat.le_succ i))) s1
  have h2 := half_ge m0 (fun i _ => sub_nonneg.2 (mono (Nat.le_succ (k + i)))) s2
  have g1 := gain_part k S.k0
  have g2 := gain_part m m0
  have e1 : gain ((2 * k : ℕ)) = pp ((2 * k : ℕ)) - line ((2 * k : ℕ)) := rfl
  have e2 : gain ((2 * m : ℕ)) = pp ((2 * m : ℕ)) - line ((2 * m : ℕ)) := rfl
  rw [line_mid, Finset.sum_range_add]
  refine ⟨by linarith [g1.1, g2.1], fun small => ?_⟩
  have hk := g1.2 (by linarith [g2.1])
  have hm := g2.2 (by linarith [g1.1])
  refine ⟨hk, by rwa [Nat.add_sub_cancel_left], ?_⟩
  have q1 := half_eq hk s1
  have q2 := half_eq hm s2
  rw [Finset.sum_range_add]
  have l1 : ∑ i ∈ Finset.range k, charge (ψ (i + 1) - ψ i) (target (label (k + m) k i)) = ∑ i ∈ Finset.range k, charge (ψ (i + 1) - ψ i) (target (decide (k = 2))) :=
    Finset.sum_congr rfl fun i hi => by unfold label; rw [ite_eq_left (Finset.mem_range.1 hi)]
  have l2 : ∑ i ∈ Finset.range m, charge (ψ (k + i + 1) - ψ (k + i)) (target (label (k + m) k (k + i))) = ∑ i ∈ Finset.range m, charge (ψ (k + i + 1) - ψ (k + i)) (target (decide (m = 2))) :=
    Finset.sum_congr rfl fun i _ => by unfold label; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have z1 : gain ((2 * k : ℕ)) = 0 := by
    rcases hk with rfl | rfl
    · rw [show ((2 * 2 : ℕ) : ℝ) = 4 by norm_num, gain_four]
    · rw [show ((2 * 3 : ℕ) : ℝ) = 6 by norm_num, gain_six]
  have z2 : gain ((2 * m : ℕ)) = 0 := by
    rcases hm with rfl | rfl
    · rw [show ((2 * 2 : ℕ) : ℝ) = 4 by norm_num, gain_four]
    · rw [show ((2 * 3 : ℕ) : ℝ) = 6 by norm_num, gain_six]
  rw [l1, l2]; linarith

end OneDoubledRay
