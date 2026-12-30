import SinksCandidates.Angle
import SixCycles.Data

/-!
# The reflection for a sink: `J₁ ≤ d + 105000` if `d < 71000`

`J₁` is the part of the raw event of a ray `x` in which the mate `v` is above its only extra neighbour `z` at neither of the two
mirror images.  From `θ = π/10` on this follows from (5) of 046b; for `151 π/1920 ≤ θ ≤ π/10` there are six new rows, and below that
`d ≥ 71000`.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace SixCycles

open SinksCandidates ReflectedRepairs WeightedWinners
open TriangleRules (E)
open PatternRule Polygon Mates TakeOver SharedWinner

/-- The part of the raw event with `v` blocked at both mirror images. -/
def Shadow (x v w z : E) : Set E :=
  {p | (share p v < share p x ∧ share p w < share p x) ∧ 2 * share p x ≤ ‖p‖ ^ 2} ∩ Blocked x v z

def rowS (r : ℕ × ℕ × List ℕ) : Bool :=
  cellsJ (fullB.getD r.1 (0, 0, 0, 0)).2.1 (fullB.getD r.1 (0, 0, 0, 0)).2.2.1 r.2.2 && Nat.beq r.2.2.length 121 && inside r.2.2 &&
  Nat.ble (8 * sumJ r.2.2 + lossAt r.2.1 (r.1 / 8)) (1920 * 260524) && Nat.ble r.2.1 (8 * (r.1 / 8) + 8) && Nat.ble (r.1 + 1) 480

theorem chainS_checked : chainJ 151 192 rowsS = true := by decide +kernel
theorem rowsS_checked : rowsS.all rowS = true := by decide +kernel

lemma row_use {x v w z a b : E} (h : Frame x v w) (nz : ‖z‖ = 1) (vz : ⟪v, z⟫_ℝ = 0) {θ : ℝ} (F : Frame v a b) (t0 : 0 ≤ θ)
    (t1 : θ ≤ Real.pi / 4) (hz : ∀ p, ⟪p, z⟫_ℝ = ⟪p, at' a b θ⟫_ℝ) (eL : Lost v x w z = Lost v a b z)
    (q1 : |⟪z, x⟫_ℝ| ≤ Real.cos θ) (q2 : |⟪z, w⟫_ℝ| ≤ Real.cos θ) (s1 : Real.sin θ ≤ |⟪z, x⟫_ℝ|) (s2 : Real.sin θ ≤ |⟪z, w⟫_ℝ|)
    {r : ℕ × ℕ × List ℕ} (l1 : r.1 * hh 1920 ≤ θ) (l2 : θ ≤ r.2.1 * hh 1920)
    (k1 : cellsJ (ReflectedRepairs.fullB.getD r.1 (0, 0, 0, 0)).2.1 (ReflectedRepairs.fullB.getD r.1 (0, 0, 0, 0)).2.2.1 r.2.2 = true)
    (k2 : r.2.2.length = 121) (k3 : inside r.2.2 = true) (k6 : r.2.1 ≤ 8 * (r.1 / 8) + 8) (k7 : r.1 + 1 ≤ 480) :
    240 * (10 ^ 7 * dir.real (Shadow x v w z)) ≤ (sumJ r.2.2 : ℕ) ∧
    1920 * (10 ^ 7 * dir.real (Lost v x w z)) ≤ lossAt r.2.1 (r.1 / 8) := by
  have η0 := hh_pos (n := 1920) (by norm_num)
  have hπ := Real.pi_pos
  have rl : r.1 < ReflectedRepairs.fullB.length := by unfold ReflectedRepairs.fullB; rw [List.length_cons, lenB]; omega
  rw [List.getD_eq_getElem _ _ rl] at k1
  have enc := okB r.1 rl
  set o := ReflectedRepairs.fullB[r.1]
  set A := r.2.2
  have R : RowJ o.2.1 o.2.2.1 A := ⟨fun i hi => by
    have := List.all_eq_true.1 k1 i (List.mem_range.2 hi)
    simpa only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] using this, k2, inside_sound k3⟩
  have x0 : (0:ℝ) ≤ r.1 * hh 1920 := by positivity
  have cm : Real.cos θ ≤ (o.2.1:ℝ) / 10 ^ 15 := by
    rw [le_div_iff₀ (by norm_num)]
    have := enc.ch
    have m := Real.cos_le_cos_of_nonneg_of_le_pi x0 (by linarith) l1
    push_cast at this; linarith
  have sm : (o.2.2.1:ℝ) / 10 ^ 15 ≤ Real.sin θ := by
    rw [div_le_iff₀ (by norm_num)]
    have := enc.sl
    have m := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) l1
    push_cast at this; linarith
  have c7 : 0.7 ≤ Real.cos θ := by
    have m := Real.cos_le_cos_of_nonneg_of_le_pi t0 (by linarith) t1
    rw [Real.cos_pi_div_four] at m
    have : (1.4:ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  refine ⟨?_, ?_⟩
  swap
  · rw [eL]
    have dm : 8 * (r.1 / 8) ≤ r.1 := Nat.mul_div_le _ _
    have le : r.1 ≤ r.2.1 := by
      have := le_of_mul_le_mul_right (l1.trans l2) η0
      exact_mod_cast this
    exact raw_le F hz nz (by omega) k6 (dm.trans le)
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast dm) η0.le).trans l1) l2
  have mWin : MeasurableSet {p : E | share p v < share p x ∧ share p w < share p x} :=
    (measurableSet_setOfPred.2 (m_lt' _ _)).inter (measurableSet_setOfPred.2 (m_lt' _ _))
  have sh : ∀ (y : E), ‖y‖ = 1 → ∀ p, share p y = ⟪p, y⟫_ℝ ^ 2 := fun y hy p => by unfold share; rw [hy]; simp
  have mHalf : MeasurableSet {p : E | 2 * share p x ≤ ‖p‖ ^ 2} := by
    have a : Measurable fun p : E => 2 * share p x := by unfold share; fun_prop
    have b : Measurable fun p : E => ‖p‖ ^ 2 := by fun_prop
    exact measurableSet_le a b
  refine mean_leJ h nz vz R (c7.trans cm) (q1.trans cm) (q2.trans cm) (sm.trans s1) (sm.trans s2)
    (T := fun _ => 7071068) (g := fun _ => 0.7071068) ⟨fun _ => rfl, fun k w _ _ => by push_cast; linarith⟩ continuous_const
    (fun _ => rfl) 0 (fun e => ?_) ((mWin.inter mHalf).inter (m_blocked x v z)) ?_
  · unfold sumJ
    rw [unfoldA_eq k2, ← vals_sum 240 (fun j => 7071068 - tab 240 A j)]
    unfold vals; rw [List.map_map]; exact le_rfl
  · rintro p ⟨⟨win, l⟩, bad⟩
    refine ⟨win, bad, fun p0 r u e1 e2 => ?_⟩
    have n := norm_pos_iff.2 p0
    rw [sh _ h.na] at l
    unfold ht
    rw [div_le_iff₀ n]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq_abs, mul_pow]
    have := mul_le_mul_of_nonneg_right (show (0.5:ℝ) ≤ 0.7071068 ^ 2 by norm_num) (sq_nonneg ‖p‖)
    linarith

lemma ss_low : ∀ i < 18, SS.getD (i + 1) 0 ≤ 20285760 := by decide +kernel
lemma loss_low : lossAt 151 18 ≤ 1920 * 84524 := by decide +kernel

/-- Below `151 π/1920` the raw loss is at least `71000`. -/
lemma raw_low {v a b z : E} (h : Frame v a b) {θ : ℝ} (hz : ∀ p, ⟪p, z⟫_ℝ = ⟪p, at' a b θ⟫_ℝ) (nz : ‖z‖ = 1) (t0 : 0 ≤ θ)
    (t1 : θ ≤ 151 * hh 1920) : 10 ^ 7 * dir.real (Lost v a b z) ≤ 84524 := by
  have η0 := hh_pos (n := 1920) (by norm_num)
  rcases le_or_gt (144 * hh 1920) θ with g | g
  · have r := raw_le h hz nz (i := 18) (y := 151) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    have : (lossAt 151 18 : ℝ) ≤ 1920 * 84524 := by exact_mod_cast loss_low
    linarith
  · have y0 : 0 ≤ θ / hh 1920 / 8 := by positivity
    have y1 : θ / hh 1920 / 8 < 18 := by
      rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ η0]; linarith
    have e : θ = 8 * (θ / hh 1920 / 8) * hh 1920 := by field_simp
    have hi : ⌊θ / hh 1920 / 8⌋₊ < 18 := (Nat.floor_lt y0).2 (by exact_mod_cast y1)
    set i := ⌊θ / hh 1920 / 8⌋₊ with hi'
    have r := raw_le h hz nz (i := i) (y := 8 * i + 8) (by omega) le_rfl (by omega)
      (by conv_rhs => rw [e]
          have := Nat.floor_le y0
          push_cast; gcongr)
      (by conv_lhs => rw [e]
          have := (Nat.lt_floor_add_one (θ / hh 1920 / 8)).le
          push_cast; refine mul_le_mul_of_nonneg_right ?_ η0.le; linarith)
    have s : (SS.getD (i + 1) 0 : ℝ) ≤ 20285760 := by exact_mod_cast ss_low i hi
    have l : (lossAt (8 * i + 8) i : ℝ) = 8 * SS.getD (i + 1) 0 := by
      unfold lossAt; rw [Nat.sub_self, Nat.add_sub_cancel_left]; push_cast; ring
    rw [l] at r
    linarith

/-- **The estimate.** -/
theorem shadow_estimate {x v w z : E} (h : Frame x v w) (nz : ‖z‖ = 1) (vz : ⟪v, z⟫_ℝ = 0) (hd : dd x v w z < 71000) :
    10 ^ 7 * dir.real (Shadow x v w z) ≤ dd x v w z + 105000 := by
  obtain ⟨a, b, θ, F, t0, t1, hz, eL, ⟨q1, q2, s1, s2⟩, -⟩ := reduce' h nz vz
  have η0 := hh_pos (n := 1920) (by norm_num)
  have e480 : (480:ℝ) * hh 1920 = Real.pi / 4 := by unfold hh; push_cast; ring
  rcases le_or_gt θ (151 * hh 1920) with small | big
  · have := raw_low F hz nz t0 small
    unfold dd at hd; rw [eL] at hd; linarith
  rcases le_total θ (192 * hh 1920) with m | m
  · obtain ⟨r, hr, l1, l2⟩ : ∃ r ∈ rowsS, r.1 * hh 1920 ≤ θ ∧ θ ≤ r.2.1 * hh 1920 := by
      rcases chainJ_find (θ := θ) η0.le rowsS 151 192 chainS_checked (by push_cast; exact big.le) (by push_cast; exact m) with h | h
      · exact h
      · push_cast at h; exact absurd h big.ne'
    have ok := List.all_eq_true.1 rowsS_checked r hr
    simp only [rowS, Bool.and_eq_true, Nat.ble_eq] at ok
    obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k6⟩, k7⟩ := ok
    obtain ⟨g1, g2⟩ := row_use h nz vz F t0 t1 hz eL q1 q2 s1 s2 l1 l2 k1 (Nat.eq_of_beq_eq_true k2) k3 k6 k7
    have k4 : (8:ℝ) * (sumJ r.2.2 : ℕ) + lossAt r.2.1 (r.1 / 8) ≤ 1920 * 260524 := by exact_mod_cast k4
    unfold dd; linarith
  · obtain ⟨r, hr, l1, l2⟩ : ∃ r ∈ rowsJ, r.1 * hh 1920 ≤ θ ∧ θ ≤ r.2.1 * hh 1920 := by
      rcases chainJ_find (θ := θ) η0.le rowsJ 192 480 chainJ_checked (by push_cast; exact m) (by push_cast; rw [e480]; exact t1) with h | h
      · exact h
      · push_cast at h
        obtain ⟨r, hr, e⟩ := firstJ
        have ok := List.all_eq_true.1 rowsJ_checked r hr
        refine ⟨r, hr, by rw [e, h]; push_cast; exact le_rfl, ?_⟩
        have : 192 ≤ r.2.1 := by
          have : (rowsJ.all fun r => Nat.ble r.1 r.2.1) = true := by decide +kernel
          have := List.all_eq_true.1 this r hr
          rw [e] at this; exact Nat.le_of_ble_eq_true this
        rw [h]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) η0.le
    have ok := List.all_eq_true.1 rowsJ_checked r hr
    simp only [rowJ, Bool.and_eq_true, Nat.ble_eq] at ok
    obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k6⟩, k7⟩ := ok
    obtain ⟨g1, g2⟩ := row_use h nz vz F t0 t1 hz eL q1 q2 s1 s2 l1 l2 k1 (Nat.eq_of_beq_eq_true k2) k3 k6 k7
    have k4 : (8:ℝ) * (sumJ r.2.2 : ℕ) + 2 * lossAt r.2.1 (r.1 / 8) ≤ 1920 * 328048 := by exact_mod_cast k4
    unfold dd at hd ⊢; linarith

end SixCycles
