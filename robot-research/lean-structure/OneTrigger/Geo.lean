import OneTrigger.Statement
import IndividualDescents.Bound

/-!
# Selected rays have positive oriented products; the reflection across the projection line of a side
-/

open MeasureTheory Metric Set
open scoped InnerProductSpace NNReal
open TriangleRules Exchange Cutting ThreeSquares ActivePairs TwoSidedRepairs IndividualDescents
open NineRequired hiding arc arc_meas arc_vol arc_inter

namespace OneTrigger

variable {V : Type} {x : V → E} {v : V} {T : Finset (Finset V)} {dir pole : E → UnitAddCircle} {p θ : ℝ} {w : ℝ → ℝ}

theorem exists_perp (a b : E) : ∃ k : E, k ≠ 0 ∧ ⟪a, k⟫_ℝ = 0 ∧ ⟪k, b⟫_ℝ = 0 := by
  classical
  let K : Submodule ℝ E := Submodule.span ℝ ({a, b} : Finset E)
  have c : Module.finrank ℝ K ≤ 2 := (finrank_span_finset_le_card _).trans Finset.card_le_two
  have s := K.finrank_add_finrank_orthogonal
  have e : Module.finrank ℝ E = 3 := by simp
  have n : Kᗮ ≠ ⊥ := fun h => by rw [h, finrank_bot] at s; omega
  obtain ⟨k, hk, k0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  have m := (Submodule.mem_orthogonal K k).1 hk
  exact ⟨k, k0, m a (Submodule.subset_span (by simp)), by rw [real_inner_comm]; exact m b (Submodule.subset_span (by simp))⟩

/-- **Raising a ray towards `v`** keeps the direction and does not lower the height. -/
theorem lift (hx : IsRays x) (hd : Dirs x v dir pole) {b : V} (fb : ¬Flat x v b) (nb : b ≠ v) {r : ℝ} (r0 : 0 ≤ r)
    (l : cosSq (x v) (x b + (r * ⟪x v, x b⟫_ℝ) • x v) < 1) :
    dir (x b + (r * ⟪x v, x b⟫_ℝ) • x v) = dir (x b) ∧ cosSq (x v) (x b) ≤ cosSq (x v) (x b + (r * ⟪x v, x b⟫_ℝ) • x v) ∧
      x b + (r * ⟪x v, x b⟫_ℝ) • x v ≠ 0 := by
  have hv := norm_pos_iff.2 (hx.ne_zero v)
  have hb := norm_pos_iff.2 (hx.ne_zero b)
  have sv : ⟪x v, x v⟫_ℝ = ‖x v‖ ^ 2 := real_inner_self_eq_norm_sq _
  have lb := height_lt hx nb
  have β0 : ⟪x v, x b⟫_ℝ ≠ 0 := fb
  have hβ : 0 < ⟪x v, x b⟫_ℝ ^ 2 := by positivity
  have vb : ⟪x v, x b + (r * ⟪x v, x b⟫_ℝ) • x v⟫_ℝ = ⟪x v, x b⟫_ℝ * (1 + r * ‖x v‖ ^ 2) := by
    rw [inner_add_right, real_inner_smul_right, sv]; ring
  have g0 : 0 < 1 + r * ‖x v‖ ^ 2 := by positivity
  have n0 : x b + (r * ⟪x v, x b⟫_ℝ) • x v ≠ 0 := fun h => by
    rw [h, inner_zero_right] at vb; exact (mul_ne_zero β0 g0.ne') vb.symm
  have flat : ∀ k : E, ⟪x v, k⟫_ℝ = 0 → ⟪k, x b + (r * ⟪x v, x b⟫_ℝ) • x v⟫_ℝ = ⟪k, x b⟫_ℝ := fun k hk => by
    rw [inner_add_right, real_inner_smul_right, (real_inner_comm _ _).trans hk, mul_zero, add_zero]
  refine ⟨?_, ?_, n0⟩
  · obtain ⟨k, k0, vk, kb⟩ := exists_perp (x v) (x b)
    have q1 := quarter ((hd.side k (x b) k0 vk (hx.ne_zero b) lb).2.2 kb)
    have q2 := quarter ((hd.side k _ k0 vk n0 l).2.2 ((flat k vk).trans kb))
    let m : E := ⟪x v, x b⟫_ℝ • (‖x v‖ ^ 2 • x b - ⟪x v, x b⟫_ℝ • x v)
    have vm : ⟪x v, m⟫_ℝ = 0 := by
      simp only [m, real_inner_smul_right, inner_sub_right, sv]; ring
    have mb : 0 < ⟪m, x b⟫_ℝ * ⟪x v, x b⟫_ℝ := by
      have e : ⟪m, x b⟫_ℝ * ⟪x v, x b⟫_ℝ = ⟪x v, x b⟫_ℝ ^ 2 * (‖x v‖ ^ 2 * ‖x b‖ ^ 2 - ⟪x v, x b⟫_ℝ ^ 2) := by
        simp only [m, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq]; ring
      rw [e]
      unfold cosSq at lb
      rw [div_lt_one (by positivity)] at lb
      exact mul_pos hβ (by linarith)
    have m0 : m ≠ 0 := fun h => by rw [h, inner_zero_left, zero_mul] at mb; exact lt_irrefl _ mb
    have n1 := (hd.side m (x b) m0 vm (hx.ne_zero b) lb).1 mb
    have n2 := (hd.side m _ m0 vm n0 l).1 (by
      rw [flat m vm, vb, ← mul_assoc]; exact mul_pos mb g0)
    have far : ∀ c d : UnitAddCircle, c = pt (pole k) 1 (1 / 4) → d = pt (pole k) 1 (-(1 / 4)) → ‖c - pole m‖ < 1 / 4 → ‖d - pole m‖ < 1 / 4 → False := by
      intro c d hc hd' h1 h2
      have t := norm_sub_le (c - pole m) (d - pole m)
      rw [sub_sub_sub_cancel_right, hc, hd', pt_sub, nrm (by norm_num)] at t
      rw [hc] at h1; rw [hd'] at h2
      norm_num at t; linarith
    rcases q1 with q1 | q1 <;> rcases q2 with q2 | q2
    · exact q2.trans q1.symm
    · exact (far _ _ q1 q2 n1 n2).elim
    · exact (far _ _ q2 q1 n2 n1).elim
    · exact q2.trans q1.symm
  · have hn := norm_pos_iff.2 n0
    have cs : 0 < ‖x v‖ ^ 2 * ‖x b‖ ^ 2 - ⟪x v, x b⟫_ℝ ^ 2 := by
      unfold cosSq at lb; rw [div_lt_one (by positivity)] at lb; linarith
    have N : ‖x b + (r * ⟪x v, x b⟫_ℝ) • x v‖ ^ 2 = ‖x b‖ ^ 2 + 2 * r * ⟪x v, x b⟫_ℝ ^ 2 + r ^ 2 * ⟪x v, x b⟫_ℝ ^ 2 * ‖x v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (x v) (x b)]; ring
    unfold cosSq
    rw [vb, div_le_div_iff₀ (by positivity) (by positivity), N]
    have h1 : 0 ≤ ⟪x v, x b⟫_ℝ ^ 2 * ‖x v‖ ^ 2 * ((2 * r + r ^ 2 * ‖x v‖ ^ 2) * (‖x v‖ ^ 2 * ‖x b‖ ^ 2 - ⟪x v, x b⟫_ℝ ^ 2)) := by positivity
    nlinarith

/-- Two balls of an arc circle that at most touch. -/
theorem null_balls {a b : UnitAddCircle} {r s : ℝ} (h : r + s ≤ ‖a - b‖) : volume.real (closedBall a r ∩ closedBall b s) = 0 := by
  have sub : closedBall a r ∩ closedBall b s ⊆ closedBall a r \ ball a r := by
    rintro y ⟨h1, h2⟩
    refine ⟨h1, fun h3 => ?_⟩
    rw [mem_closedBall, dist_eq_norm] at h2
    rw [mem_ball, dist_eq_norm] at h3
    have t := norm_sub_le (y - b) (y - a)
    rw [sub_sub_sub_cancel_left] at t
    linarith
  have e : volume (closedBall a r \ ball a r) = 0 := ae_le_set.1 (AddCircle.closedBall_ae_eq_ball (x := a) (ε := r)).le
  rw [measureReal_def, measure_mono_null sub e]; rfl

/-- **Active rays with a nonpositive oriented product** are selected together on a null set only. -/
theorem null_neg (R : Row p θ w 0) (ap : ∀ c d, 0 < c → 0 < d → c + d ≤ 1 → 0 < w c → 0 < w d → w c + w d ≤ p * D c d) (hx : IsRays x)
    (hd : Dirs x v dir pole) {a b : V} (fa : ¬Flat x v a) (fb : ¬Flat x v b) (na : a ≠ v) (nb : b ≠ v) (h : ¬Pos x v a b) :
    volume.real (A1 x v dir p θ w a ∩ A1 x v dir p θ w b) = 0 := by
  have hp := R.p_pos
  have ca := height_pos hx fa
  have cb := height_pos hx fb
  have α0 : ⟪x v, x a⟫_ℝ ≠ 0 := fa
  have β0 : ⟪x v, x b⟫_ℝ ≠ 0 := fb
  -- the raised `b`, at a right angle to `a`
  obtain ⟨r, hr⟩ : ∃ r, r = -(⟪x v, x a⟫_ℝ * ⟪x v, x b⟫_ℝ * ⟪x a, x b⟫_ℝ) / (⟪x v, x a⟫_ℝ * ⟪x v, x b⟫_ℝ) ^ 2 := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by unfold Pos at h; linarith) (sq_nonneg _)
  have o : ⟪x a, x b + (r * ⟪x v, x b⟫_ℝ) • x v⟫_ℝ = 0 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_comm (x v) (x a), hr]; field_simp; ring
  have vb : ⟪x v, x b + (r * ⟪x v, x b⟫_ℝ) • x v⟫_ℝ ≠ 0 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have : ⟪x v, x b⟫_ℝ + r * ⟪x v, x b⟫_ℝ * ‖x v‖ ^ 2 = ⟪x v, x b⟫_ℝ * (1 + r * ‖x v‖ ^ 2) := by ring
    rw [this]; exact mul_ne_zero β0 (by positivity)
  have b0 : x b + (r * ⟪x v, x b⟫_ℝ) • x v ≠ 0 := fun e => by rw [e, inner_zero_right] at vb; exact vb rfl
  have s := cosSq_add_le (hx.ne_zero a) b0 (hx.ne_zero v) o
  obtain ⟨e1, e2, -⟩ := lift hx hd fb nb r0 (by linarith)
  have g := hd.good (x a) _ (hx.ne_zero a) b0 o ca (cb.trans_le e2) s
  rw [e1] at g
  have m := D_mono ca.le cb.le e2 s
  have cd : cosSq (x v) (x a) + cosSq (x v) (x b) ≤ 1 := by linarith
  unfold A1 ActivePairs.arc
  by_cases w1 : 0 < rw' x v p θ w a
  swap
  · rw [ite_eq_right w1, empty_inter, measureReal_empty]
  by_cases w2 : 0 < rw' x v p θ w b
  swap
  · rw [ite_eq_right w2, inter_empty, measureReal_empty]
  rw [ite_eq_left w1, ite_eq_left w2]
  have t1 : θ < cosSq (x v) (x a) := by
    by_contra k; unfold rw' wd at w1; rw [nw_low (not_lt.1 k)] at w1; exact lt_irrefl _ w1
  have t2 : θ < cosSq (x v) (x b) := by
    by_contra k; unfold rw' wd at w2; rw [nw_low (not_lt.1 k)] at w2; exact lt_irrefl _ w2
  have v1 : rw' x v p θ w a = w (cosSq (x v) (x a)) := (wd_mid t1 t2 cd).1
  have v2 : rw' x v p θ w b = w (cosSq (x v) (x b)) := (wd_mid t2 t1 (by linarith)).1
  rw [v1] at w1; rw [v2] at w2
  have := ap _ _ ca cb cd w1 w2
  refine null_balls ?_
  rw [v1, v2, norm_sub_rev, g, ← add_div, div_le_iff₀ (by positivity)]
  nlinarith

/-! ### The reflection -/

/-- `y ↦ m - y`, where `m` is twice the direction of an option; both options give the same `m`. -/
theorem twice (hx : IsRays x) (hd : Dirs x v dir pole) {h y : V} (fh : Flat x v h) (ny : y ≠ v) (hy : ⟪x h, x y⟫_ℝ = 0) :
    dir (x y) + dir (x y) = pole (x h) + pole (x h) + ((1 / 2 : ℝ) : UnitAddCircle) := by
  have q := quarter ((hd.side (x h) (x y) (hx.ne_zero h) fh (hx.ne_zero y) (height_lt hx ny)).2.2 hy)
  have e : ((1 / 4 : ℝ) : UnitAddCircle) + ((1 / 4 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by rw [← AddCircle.coe_add]; norm_num
  have e' : ((-(1 / 4) : ℝ) : UnitAddCircle) + ((-(1 / 4) : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
    have : ((1 / 2 : ℝ) : UnitAddCircle) = ((-(1 / 2) : ℝ) : UnitAddCircle) := by
      rw [show (1 / 2 : ℝ) = -(1 / 2) + 1 by norm_num, AddCircle.coe_add, coe_one, add_zero]; norm_num
    rw [this, ← AddCircle.coe_add]; norm_num
  rcases q with q | q <;> rw [q] <;> unfold TwoSidedRepairs.pt <;> rw [one_mul, add_add_add_comm]
  · rw [e]
  · rw [e']

/-- The reflection for the horizontal `h`. -/
noncomputable def refl (pole : E → UnitAddCircle) (k : E) (y : UnitAddCircle) : UnitAddCircle := pole k + pole k + ((1 / 2 : ℝ) : UnitAddCircle) - y

theorem refl_arc (hx : IsRays x) (hd : Dirs x v dir pole) {h a : V} (fh : Flat x v h) (na : a ≠ v) (ha : ⟪x h, x a⟫_ℝ = 0) (ω : ℝ)
    (y : UnitAddCircle) : refl pole (x h) y ∈ ActivePairs.arc x dir p ω a ↔ y ∈ ActivePairs.arc x dir p ω a := by
  unfold ActivePairs.arc
  split_ifs
  · rw [mem_closedBall, mem_closedBall, dist_eq_norm, dist_eq_norm]
    unfold refl
    rw [← twice hx hd fh na ha, show dir (x a) + dir (x a) - y - dir (x a) = dir (x a) - y by abel, norm_sub_rev]
  · exact Iff.rfl

theorem norm_half (z : UnitAddCircle) : ‖((1 / 2 : ℝ) : UnitAddCircle) - z‖ = 1 / 2 - ‖z‖ := by
  obtain ⟨r, hr, e, n⟩ := exists_pt (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) 0 z
  unfold TwoSidedRepairs.pt at e
  rw [zero_add, one_mul] at e
  rw [sub_zero] at n
  rw [n, e, ← AddCircle.coe_sub]
  have := abs_le.1 hr
  rcases abs_cases r with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, nrm (by rw [abs_of_nonneg (by linarith)]; linarith), abs_of_nonneg (by linarith)]
  · rw [a, nrm' (by rw [abs_of_nonneg (by linarith)]; linarith) (by rw [abs_of_nonneg (by linarith)]; linarith), abs_of_nonneg (by linarith)]; ring

theorem refl_half (k : E) (up : Bool) (y : UnitAddCircle) : refl pole k y ∈ half (pole k) up ↔ y ∈ half (pole k) (!up) := by
  have e : ‖refl pole k y - pole k‖ = 1 / 2 - ‖y - pole k‖ := by
    rw [← norm_half]; unfold refl; congr 1; abel
  cases up <;> simp only [half, Bool.false_eq_true, ite_true, ite_false, mem_ofPred_eq, Bool.not_true, Bool.not_false, e] <;> constructor <;> intro h <;> linarith

theorem refl_mp (k : E) : MeasurePreserving (refl pole k) volume volume := Measure.measurePreserving_sub_left volume _

/-- **Half of it is repaired.**  A set of missed points that the reflection keeps is covered by the gap on one side at least half. -/
theorem half_left {p : ℝ} {ω : V → ℝ} {t : Finset V} {h : V} {N : Set UnitAddCircle} (mN : MeasurableSet N) (sub : N ⊆ miss x dir p ω t)
    (inv : ∀ y, refl pole (x h) y ∈ N ↔ y ∈ N) (up : Bool) : volume.real (N \ gap x dir pole p ω t h up) ≤ volume.real N / 2 := by
  obtain ⟨Z, fZ, hZ⟩ := miss_sub (x := x) dir pole p ω t h up
  let P : Bool → Set UnitAddCircle := fun b => N ∩ half (pole (x h)) b
  have mP : ∀ b, MeasurableSet (P b) := fun b => mN.inter (half_meas _ _)
  have eq : volume.real (P up) = volume.real (P (!up)) := by
    have : refl pole (x h) ⁻¹' (P up) = P (!up) := by
      ext y; exact and_congr (inv y) (refl_half _ _ _)
    rw [measureReal_def, measureReal_def, ← this, (refl_mp (x h)).measure_preimage (mP up).nullMeasurableSet]
  have dj : Disjoint (P up) (P (!up)) := disjoint_left.2 fun y h1 h2 => by
    have := half_disj h1.2 h2.2; cases up <;> simp at this
  have s1 : volume.real (P up) + volume.real (P (!up)) ≤ volume.real N := by
    rw [← measureReal_union dj (mP _)]
    exact vol_mono (union_subset inter_subset_left inter_subset_left)
  have s2 : N \ gap x dir pole p ω t h up ⊆ P (!up) ∪ Z := by
    rintro y ⟨h1, h2⟩
    rcases hZ (sub h1) with (h3 | h3) | h3
    · exact absurd h3 h2
    · exact Or.inl ⟨h1, h3.2⟩
    · exact Or.inr h3
  have := vol_fin fZ s2
  linarith

end OneTrigger
