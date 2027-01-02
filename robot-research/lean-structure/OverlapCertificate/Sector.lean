import FifteenOff.Statement
import RotatingSectors.Main

/-!
# A mixture of rotating sectors, and the chance of taking two rays at a right angle
-/

open scoped InnerProductSpace
open MeasureTheory Metric Finset TriangleRules RotatingSectors
open Real (exp log cos sin)

namespace OverlapCertificate

/-- The bound (3) for the overlap of two sectors. -/
noncomputable def loss (b q : ℝ) : ℝ := max 0 (max (b - q) (2 * b - 2)) / 2

theorem loss_nonneg (b q : ℝ) : 0 ≤ loss b q := div_nonneg (le_max_left _ _) (by norm_num)

theorem norm_le_iff {t r : ℝ} (h : ‖((t : ℝ) : UnitAddCircle)‖ ≤ r) : ∃ n : ℤ, |t - n| ≤ r := ⟨round t, by rwa [UnitAddCircle.norm_eq] at h⟩

/-- Overlap of a sector at zero and a sector at `d`. -/
theorem overlap_zero {d f f' : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2) (f1 : f ≤ 1) (g1 : f' ≤ 1) :
    volume.real (closedBall (0 : UnitAddCircle) (f / 2) ∩ closedBall ((d : ℝ) : UnitAddCircle) (f' / 2)) ≤ loss (f + f') (2 * d) := by
  have m : MeasurableSet (closedBall (0 : UnitAddCircle) (f / 2) ∩ closedBall ((d : ℝ) : UnitAddCircle) (f' / 2)) := measurableSet_closedBall.inter measurableSet_closedBall
  have e := (UnitAddCircle.measurePreserving_mk (-1 / 2)).measure_preimage m.nullMeasurableSet
  rw [measureReal_def, ← e, Measure.restrict_apply (AddCircle.measurable_mk' m)]
  have sub : ((fun t : ℝ => (t : UnitAddCircle)) ⁻¹' (closedBall (0 : UnitAddCircle) (f / 2) ∩ closedBall ((d : ℝ) : UnitAddCircle) (f' / 2))) ∩ Set.Ioc (-1 / 2) (-1 / 2 + 1) ⊆
      Set.Icc (d - f' / 2) (f / 2) ∪ Set.Icc (-(f / 2)) (d - 1 + f' / 2) := by
    rintro t ⟨⟨h1, h2⟩, h3, h4⟩
    rw [mem_closedBall, dist_zero_right] at h1
    rw [mem_closedBall, dist_eq_norm, ← AddCircle.coe_sub] at h2
    have h1 : |t| ≤ f / 2 := by
      have : |t| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      rwa [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by rw [abs_one]; exact this)] at h1
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨n, hn⟩ := norm_le_iff h2
    obtain ⟨b1, b2⟩ := abs_le.1 hn
    have n1 : (n : ℝ) ≤ 1 := by linarith
    have n2 : (-2 : ℝ) < n := by linarith
    have n1 : n ≤ 1 := by exact_mod_cast n1
    have n2 : -2 < n := by exact_mod_cast n2
    rcases (by omega : n = 1 ∨ n = 0 ∨ n = -1) with rfl | rfl | rfl
    · push_cast at b1 b2; left; constructor <;> linarith
    · push_cast at b1 b2; left; constructor <;> linarith
    · push_cast at b1 b2; right; constructor <;> linarith
  have le := (measure_mono (μ := volume) sub).trans (measure_union_le _ _)
  rw [Real.volume_Icc, Real.volume_Icc] at le
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) le).trans ?_
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  unfold loss
  have h0 := le_max_left 0 (max (f + f' - 2 * d) (2 * (f + f') - 2))
  have h1 := (le_max_left (f + f' - 2 * d) (2 * (f + f') - 2)).trans (le_max_right 0 _)
  have h2 := (le_max_right (f + f' - 2 * d) (2 * (f + f') - 2)).trans (le_max_right 0 _)
  rcases max_cases (f / 2 - (d - f' / 2)) 0 with ⟨e1, c1⟩ | ⟨e1, c1⟩ <;> rcases max_cases (d - 1 + f' / 2 - -(f / 2)) 0 with ⟨e2, c2⟩ | ⟨e2, c2⟩ <;> rw [e1, e2] <;> linarith

/-- **Overlap of two sectors** with fractions `f`, `f'` and centres at distance `δ` (in turns). -/
theorem overlap (c c' : UnitAddCircle) {f f' : ℝ} (f1 : f ≤ 1) (g1 : f' ≤ 1) :
    volume.real (closedBall c (f / 2) ∩ closedBall c' (f' / 2)) ≤ loss (f + f') (2 * ‖c - c'‖) := by
  have shift : ∀ (c c' : UnitAddCircle) (f f' : ℝ), volume.real (closedBall c (f / 2) ∩ closedBall c' (f' / 2)) = volume.real (closedBall 0 (f / 2) ∩ closedBall (c' - c) (f' / 2)) := by
    intro c c' f f'
    have := measure_preimage_add_right (volume : Measure UnitAddCircle) (-c) (closedBall 0 (f / 2) ∩ closedBall (c' - c) (f' / 2))
    rw [measureReal_def, measureReal_def, ← this]
    congr 2; ext t
    simp only [Set.mem_inter_iff, mem_closedBall, Set.mem_preimage, dist_eq_norm]
    rw [show t + -c - 0 = t - c by abel, show t + -c - (c' - c) = t - c' by abel]
  -- a representative of smallest absolute value
  obtain ⟨t, ht⟩ : ∃ t : ℝ, (t : UnitAddCircle) = c' - c := QuotientAddGroup.mk_surjective (c' - c)
  have hn : ‖c - c'‖ = |t - round t| := by rw [← norm_neg, neg_sub, ← ht, UnitAddCircle.norm_eq]
  have hd : ((t - round t : ℝ) : UnitAddCircle) = c' - c := by
    rw [AddCircle.coe_sub, ht, sub_eq_self]
    have := AddCircle.coe_zsmul (p := (1 : ℝ)) (n := round t) (x := 1)
    rw [zsmul_one, AddCircle.coe_period, smul_zero] at this; exact this
  have h2 := abs_sub_round t
  rw [hn]
  rcases le_total 0 (t - round t) with k | k
  · rw [shift, ← hd, abs_of_nonneg k]
    exact overlap_zero k (by rwa [abs_of_nonneg k] at h2) f1 g1
  · rw [Set.inter_comm, shift, abs_of_nonpos k, add_comm f f', show c - c' = ((-(t - round t) : ℝ) : UnitAddCircle) by rw [AddCircle.coe_neg, hd, neg_sub]]
    exact overlap_zero (by linarith) (by rwa [abs_of_nonpos k] at h2) g1 f1

/-! ### The random set -/

section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The part of the circle where exactly the rays of `S` are taken. -/
def atom (K : V → Set UnitAddCircle) (S : Finset V) : Set UnitAddCircle := {t | ∀ v, v ∈ S ↔ t ∈ K v}

theorem atom_meas {K : V → Set UnitAddCircle} (hK : ∀ v, MeasurableSet (K v)) (S : Finset V) : MeasurableSet (atom K S) := by
  have : atom K S = ⋂ v, (if v ∈ S then K v else (K v)ᶜ) := by
    ext t; simp only [atom, Set.mem_setOf_eq, Set.mem_iInter]
    refine forall_congr' fun v => ?_
    split_ifs with h <;> simp [h]
  rw [this]; exact MeasurableSet.iInter fun v => by split_ifs; exacts [hK v, (hK v).compl]

theorem atom_sum {K : V → Set UnitAddCircle} (hK : ∀ v, MeasurableSet (K v)) (P : Finset V → Prop) [DecidablePred P] (A : Set UnitAddCircle)
    (h : ∀ S t, t ∈ atom K S → (P S ↔ t ∈ A)) : ∑ S with P S, volume.real (atom K S) = volume.real A := by
  classical
  rw [← measureReal_biUnion_finset (fun S _ T _ ST => Set.disjoint_left.2 fun t h1 h2 => ST (Finset.ext fun v => (h1 v).trans (h2 v).symm)) fun S _ => atom_meas hK S]
  congr 1; ext t
  simp only [Set.mem_iUnion, mem_filter, mem_univ, true_and, exists_prop]
  constructor
  · rintro ⟨S, p, h1⟩; exact (h S t h1).1 p
  · intro tA
    have a : t ∈ atom K (univ.filter fun v => t ∈ K v) := fun v => by simp
    exact ⟨_, (h _ t a).2 tA, a⟩
end

/-- **The mixture.**  Rows `i` with weights `W i` of sum one and fractions `F i` (of the coordinate `log (h / r)`), all between zero and one. -/
theorem mixture {ι : Type} [Fintype ι] (W : ι → ℝ) (W0 : ∀ i, 0 ≤ W i) (W1 : ∑ i, W i = 1) (F : ι → ℝ → ℝ) (F0 : ∀ i r, 0 ≤ F i r) (F1 : ∀ i r, F i r ≤ 1)
    (κ η : ℝ) (k1 : κ ≤ 1) (η0 : 0 ≤ η) (marg : ∀ r, κ * (1 / (1 + exp (-2 * r))) ≤ ∑ i, W i * F i r)
    (pair : ∀ r s δ, r + s ≤ 0 → 0 ≤ δ → δ ≤ 1 / 2 → cos (2 * Real.pi * δ) = -exp (r + s) → ∑ i, W i * (if F i r = 0 ∨ F i s = 0 then 0 else loss (F i r + F i s) (2 * δ)) ≤ η)
    {V : Type} [Fintype V] [DecidableEq V] (x : V → E) (hx : BowTies.IsRays x) (u : E) (u0 : u ≠ 0) :
    ∃ μ : Finset V → ℝ, (∀ S, 0 ≤ μ S) ∧ ∑ S, μ S = 1 ∧ (∀ v, κ * proj u (x v) ≤ ∑ S with v ∈ S, μ S) ∧ ∀ a b, a ≠ b → ⟪x a, x b⟫_ℝ = 0 → ∑ S with a ∈ S ∧ b ∈ S, μ S ≤ η := by
  classical
  have un := norm_pos_iff.2 u0
  have nu : ‖‖u‖⁻¹ • u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ un.ne']
  obtain ⟨e, he, e0⟩ := frame nu
  -- coordinates of the rays that are not at a right angle to `u`
  have co : ∀ v, ∃ (c h r a : ℝ), ⟪u, x v⟫_ℝ ≠ 0 → c ≠ 0 ∧ Coord h r a ∧ h ^ 2 = proj u (x v) ∧ ⟪e 0, c • x v⟫_ℝ = h ∧ ⟪e 1, c • x v⟫_ℝ = r * cos a ∧ ⟪e 2, c • x v⟫_ℝ = r * sin a := fun v => by
    by_cases h : ⟪u, x v⟫_ℝ = 0
    · exact ⟨0, 0, 0, 0, fun k => absurd h k⟩
    · obtain ⟨c, h', r, a, h1⟩ := exists_coord he e0 (hx.1 v) (by rw [real_inner_smul_left]; exact mul_ne_zero (inv_ne_zero un.ne') h)
      exact ⟨c, h', r, a, fun _ => by rw [← proj_norm u _ u0]; exact h1⟩
  choose c h r a hc using co
  let f : ι → V → ℝ := fun i v => if ⟪u, x v⟫_ℝ = 0 then 0 else if r v = 0 then 1 else F i (log (h v / r v))
  have f0 : ∀ i v, 0 ≤ f i v := fun i v => by simp only [f]; split_ifs; exacts [le_rfl, zero_le_one, F0 _ _]
  have f1 : ∀ i v, f i v ≤ 1 := fun i v => by simp only [f]; split_ifs; exacts [zero_le_one, le_rfl, F1 _ _]
  let K : ι → V → Set UnitAddCircle := fun i v => if f i v = 0 then ∅ else closedBall ((a v / (2 * Real.pi) : ℝ) : UnitAddCircle) (f i v / 2)
  have Km : ∀ i v, MeasurableSet (K i v) := fun i v => by simp only [K]; split_ifs; exacts [MeasurableSet.empty, measurableSet_closedBall]
  have Kv : ∀ i v, volume.real (K i v) = f i v := fun i v => by
    simp only [K]; split_ifs with k
    · rw [k]; simp
    · rw [measureReal_def, AddCircle.volume_closedBall, show 2 * (f i v / 2) = f i v by ring, min_eq_right (f1 i v), ENNReal.toReal_ofReal (f0 i v)]
  have swap : ∀ (P : Finset V → Prop) [DecidablePred P], ∑ S with P S, ∑ i, W i * volume.real (atom (K i) S) = ∑ i, W i * ∑ S with P S, volume.real (atom (K i) S) := fun P _ => by
    rw [sum_comm]; exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
  refine ⟨fun S => ∑ i, W i * volume.real (atom (K i) S), fun S => sum_nonneg fun i _ => mul_nonneg (W0 i) measureReal_nonneg, ?_, fun v => ?_, fun v w vw o => ?_⟩
  · have := swap fun _ => True
    simp only [filter_true] at this
    rw [this]
    refine (sum_congr rfl fun i _ => ?_).trans W1
    have := atom_sum (Km i) (fun _ => True) Set.univ fun S t _ => iff_of_true trivial (Set.mem_univ t)
    rw [filter_true] at this
    rw [this, measureReal_def, UnitAddCircle.measure_univ]; simp
  · rw [swap]
    have e1 : ∀ i, ∑ S with v ∈ S, volume.real (atom (K i) S) = f i v := fun i => by rw [atom_sum (Km i) (fun S => v ∈ S) (K i v) fun S t ht => ht v, Kv]
    rw [sum_congr rfl fun i _ => by rw [e1 i]]
    by_cases k : ⟪u, x v⟫_ℝ = 0
    · have : proj u (x v) = 0 := by unfold proj; rw [k]; simp
      rw [this, mul_zero]; exact sum_nonneg fun i _ => mul_nonneg (W0 i) (f0 i v)
    obtain ⟨-, A, pr, -⟩ := hc v k
    by_cases r0 : r v = 0
    · have : ∀ i, f i v = 1 := fun i => by simp only [f]; rw [ite_eq_right k, ite_eq_left r0]
      rw [sum_congr rfl fun i _ => by rw [this i, mul_one], W1, ← pr]
      have := A.one; rw [r0] at this; nlinarith
    · have : ∀ i, f i v = F i (log (h v / r v)) := fun i => by simp only [f]; rw [ite_eq_right k, ite_eq_right r0]
      rw [sum_congr rfl fun i _ => by rw [this i]]
      refine le_trans (le_of_eq ?_) (marg _)
      have hp := A.h0
      have rp : 0 < r v := lt_of_le_of_ne A.r0 (Ne.symm r0)
      have : exp (-2 * log (h v / r v)) = (r v / h v) ^ 2 := by
        rw [show -2 * log (h v / r v) = ((2 : ℕ) : ℝ) * log (r v / h v) by rw [Real.log_div hp.ne' rp.ne', Real.log_div rp.ne' hp.ne']; push_cast; ring, Real.exp_nat_mul, Real.exp_log (div_pos rp hp)]
      rw [this, ← pr]
      congr 1
      have := A.one
      field_simp
      rw [this]
  · rw [swap]
    have e1 : ∀ i, ∑ S with v ∈ S ∧ w ∈ S, volume.real (atom (K i) S) = volume.real (K i v ∩ K i w) := fun i =>
      atom_sum (Km i) (fun S => v ∈ S ∧ w ∈ S) (K i v ∩ K i w) fun S t ht => and_congr (ht v) (ht w)
    rw [sum_congr rfl fun i _ => by rw [e1 i]]
    by_cases k : ⟪u, x v⟫_ℝ = 0
    · refine le_trans (le_of_eq (sum_eq_zero fun i _ => ?_)) η0
      have : K i v = ∅ := by simp only [K]; exact ite_eq_left (by simp only [f]; exact ite_eq_left k)
      rw [this]; simp
    by_cases k' : ⟪u, x w⟫_ℝ = 0
    · refine le_trans (le_of_eq (sum_eq_zero fun i _ => ?_)) η0
      have : K i w = ∅ := by simp only [K]; exact ite_eq_left (by simp only [f]; exact ite_eq_left k')
      rw [this]; simp
    obtain ⟨-, A, -, p0, p1, p2⟩ := hc v k
    obtain ⟨-, A', -, p0', p1', p2'⟩ := hc w k'
    have orth : h v * h w + r v * r w * cos (a v - a w) = 0 := by
      have := FourMarksNine.inner_expand he (c v • x v) (c w • x w)
      rw [Fin.sum_univ_three, p0, p1, p2, p0', p1', p2', real_inner_smul_left, real_inner_smul_right, o] at this
      rw [Real.cos_sub]; linarith
    have hh := mul_pos A.h0 A'.h0
    have r0 : r v ≠ 0 := fun q => by rw [q] at orth; simp at orth; rcases orth with q | q; exacts [A.h0.ne' q, A'.h0.ne' q]
    have r0' : r w ≠ 0 := fun q => by rw [q] at orth; simp at orth; rcases orth with q | q; exacts [A.h0.ne' q, A'.h0.ne' q]
    have rp : 0 < r v := lt_of_le_of_ne A.r0 (Ne.symm r0)
    have rp' : 0 < r w := lt_of_le_of_ne A'.r0 (Ne.symm r0')
    have fe : ∀ i, f i v = F i (log (h v / r v)) := fun i => by simp only [f]; rw [ite_eq_right k, ite_eq_right r0]
    have fe' : ∀ i, f i w = F i (log (h w / r w)) := fun i => by simp only [f]; rw [ite_eq_right k', ite_eq_right r0']
    obtain ⟨d1, d2⟩ := cos_dist (a v) (a w)
    have ex : exp (log (h v / r v) + log (h w / r w)) = -cos (a v - a w) := by
      rw [Real.exp_add, Real.exp_log (div_pos A.h0 rp), Real.exp_log (div_pos A'.h0 rp')]; field_simp; linarith
    have le0 : log (h v / r v) + log (h w / r w) ≤ 0 := by
      rw [← Real.exp_le_one_iff, ex]; linarith [Real.neg_one_le_cos (a v - a w)]
    refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (W0 i)) (pair _ _ _ le0 (norm_nonneg _) d1 (by rw [d2, ex, neg_neg]))
    rw [← fe, ← fe']
    split_ifs with z
    · rcases z with z | z
      · have : K i v = ∅ := by simp only [K]; exact ite_eq_left z
        rw [this]; simp
      · have : K i w = ∅ := by simp only [K]; exact ite_eq_left z
        rw [this]; simp
    · rw [not_or] at z
      simp only [K]; rw [ite_eq_right z.1, ite_eq_right z.2]
      exact overlap _ _ (f1 i v) (f1 i w)

end OverlapCertificate
