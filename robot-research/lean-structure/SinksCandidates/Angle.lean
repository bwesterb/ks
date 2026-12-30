import SinksCandidates.Mirror
import TwoAverages.Local

/-!
# The estimate on the sphere, complete

`mirror_estimate : MirrorEstimate`.  For `θ ≤ π/10`: the raw event from the table of 046, the candidates from the convex function `K` of 045.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace SinksCandidates

open ReflectedRepairs WeightedWinners
open TriangleRules (E)
open PatternRule Polygon Mates TakeOver SharedWinner
open TwoAverages (Cand K)

lemma cand_neg (p a : E) : Cand p (-a) ↔ Cand p a := by unfold TwoAverages.Cand; rw [inner_neg_right, neg_sq]

/-- `ReflectedRepairs.reduce`, with the candidates added. -/
lemma reduce' {x v w z : E} (h : Frame x v w) (nz : ‖z‖ = 1) (vz : ⟪v, z⟫_ℝ = 0) :
    ∃ (a b : E) (θ : ℝ), Frame v a b ∧ 0 ≤ θ ∧ θ ≤ Real.pi / 4 ∧ (∀ p, ⟪p, z⟫_ℝ = ⟪p, at' a b θ⟫_ℝ) ∧
      Lost v x w z = Lost v a b z ∧ (|⟪z, x⟫_ℝ| ≤ Real.cos θ ∧ |⟪z, w⟫_ℝ| ≤ Real.cos θ ∧
      Real.sin θ ≤ |⟪z, x⟫_ℝ| ∧ Real.sin θ ≤ |⟪z, w⟫_ℝ|) ∧ ∀ p, (Cand p x ∨ Cand p w) ↔ (Cand p a ∨ Cand p b) := by
  have vx : ⟪v, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.ab
  have wx : ⟪w, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.ac
  have sh : ∀ {y y' : E}, (y' = y ∨ y' = -y) → ∀ p, share p y' = share p y := by
    rintro y y' (rfl | rfl) p
    exacts [rfl, share_neg' _ _]
  have ch : ∀ {y y' : E}, (y' = y ∨ y' = -y) → ∀ p, Cand p y' ↔ Cand p y := by
    rintro y y' (rfl | rfl) p
    exacts [Iff.rfl, cand_neg _ _]
  rcases le_total |⟪z, w⟫_ℝ| |⟪z, x⟫_ℝ| with le | le
  · obtain ⟨a, b, θ, ha, hb, F, t0, t1, c, s, e⟩ := reduce_aux (a := x) (b := w) ⟨h.nb, h.na, h.nc, vx, h.bc, h.ac⟩ nz vz le
    refine ⟨a, b, θ, F, t0, t1, e, ?_, ⟨c ▸ le_rfl, c ▸ le, s ▸ le, s ▸ le_rfl⟩, fun p => by rw [ch ha, ch hb]⟩
    unfold Lost; simp only [sh ha, sh hb]
  · obtain ⟨a, b, θ, ha, hb, F, t0, t1, c, s, e⟩ := reduce_aux (a := w) (b := x) ⟨h.nb, h.nc, h.na, h.bc, vx, wx⟩ nz vz le
    refine ⟨a, b, θ, F, t0, t1, e, ?_, ⟨c ▸ le, c ▸ le_rfl, s ▸ le_rfl, s ▸ le⟩, fun p => by rw [ch ha, ch hb, or_comm]⟩
    unfold Lost; simp only [sh ha, sh hb]; ext p; simp only [mem_ofPred_eq]; tauto

/-! ### `θ ≤ π/10` -/

lemma e192 : (192 : ℝ) * hh 1920 = Real.pi / 10 := by unfold hh; push_cast; ring

lemma ss_small : ∀ i < 24, SS.getD (i + 1) 0 ≤ 24264300 := by decide +kernel

lemma raw_small {v a b z : E} (h : Frame v a b) {θ : ℝ} (hz : ∀ p, ⟪p, z⟫_ℝ = ⟪p, at' a b θ⟫_ℝ) (nz : ‖z‖ = 1) (t0 : 0 ≤ θ)
    (t1 : θ ≤ Real.pi / 10) : 10 ^ 7 * dir.real (Lost v a b z) ≤ 101200 := by
  have η0 := hh_pos (n := 1920) (by norm_num)
  obtain ⟨i, hi, h1, h2⟩ : ∃ i : ℕ, i < 24 ∧ ((8 * i : ℕ) : ℝ) * hh 1920 ≤ θ ∧ θ ≤ ((8 * i + 8 : ℕ) : ℝ) * hh 1920 := by
    have y0 : 0 ≤ θ / hh 1920 / 8 := by positivity
    have y1 : θ / hh 1920 / 8 ≤ 24 := by
      rw [div_le_iff₀ (by norm_num), div_le_iff₀ η0]; have := e192; linarith
    have e : θ = 8 * (θ / hh 1920 / 8) * hh 1920 := by field_simp
    rcases y1.lt_or_eq with y1 | y1
    · refine ⟨⌊θ / hh 1920 / 8⌋₊, (Nat.floor_lt y0).2 (by exact_mod_cast y1), ?_, ?_⟩
      · conv_rhs => rw [e]
        have := Nat.floor_le y0
        push_cast; gcongr
      · conv_lhs => rw [e]
        have := (Nat.lt_floor_add_one (θ / hh 1920 / 8)).le
        push_cast; refine mul_le_mul_of_nonneg_right ?_ η0.le; linarith
    · refine ⟨23, by norm_num, ?_, ?_⟩ <;> rw [e, y1] <;> push_cast <;> nlinarith
  have r := raw_le h hz nz (i := i) (y := 8 * i + 8) (by omega) le_rfl (by omega) h1 h2
  have s : (SS.getD (i + 1) 0 : ℝ) ≤ 24264300 := by exact_mod_cast ss_small i hi
  have l : (lossAt (8 * i + 8) i : ℝ) = 8 * SS.getD (i + 1) 0 := by
    unfold lossAt; rw [Nat.sub_self, Nat.add_sub_cancel_left]; push_cast; ring
  rw [l] at r
  linarith

/-- The two pairs are symmetric about `π/8`; for a convex function the outer pair has the larger sum. -/
lemma K_outer {u α : ℝ} (u0 : 0 ≤ u) (h1 : u ≤ α) (h2 : α ≤ Real.pi / 8) :
    K α + K (Real.pi / 4 - α) ≤ K u + K (Real.pi / 4 - u) := by
  have hπ := Real.pi_pos
  rcases h1.eq_or_lt with rfl | h1
  · exact le_rfl
  have d : 0 < Real.pi / 4 - 2 * u := by linarith
  set l := (α - u) / (Real.pi / 4 - 2 * u) with hl
  have l0 : 0 ≤ l := div_nonneg (by linarith) d.le
  have l1 : l ≤ 1 := by rw [hl, div_le_one d]; linarith
  have e : l * (Real.pi / 4 - 2 * u) = α - u := by rw [hl]; exact div_mul_cancel₀ _ d.ne'
  have m1 : u ∈ Icc 0 (Real.pi / 2) := ⟨u0, by linarith⟩
  have m2 : Real.pi / 4 - u ∈ Icc 0 (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have c1 := TwoAverages.K_convex.2 m1 m2 (sub_nonneg.2 l1) l0 (by ring)
  have c2 := TwoAverages.K_convex.2 m1 m2 l0 (sub_nonneg.2 l1) (by ring)
  simp only [smul_eq_mul] at c1 c2
  rw [show (1 - l) * u + l * (Real.pi / 4 - u) = α by linear_combination e] at c1
  rw [show l * u + (1 - l) * (Real.pi / 4 - u) = Real.pi / 4 - α by linear_combination -e] at c2
  linarith

lemma both_small {v a b : E} (h : Frame v a b) {θ : ℝ} (t0 : 0 ≤ θ) (t1 : θ ≤ Real.pi / 10) :
    0.07252 ≤ dir.real (TwoAverages.BothA v a b {θ}) := by
  have hπ := Real.pi_pos
  have ne : ({θ} : Finset ℝ).Nonempty := ⟨θ, by simp⟩
  rw [TwoAverages.both_eq h ne, le_div_iff₀ hπ]
  have l := TwoAverages.LL_one ne (t := θ) (by simp) t0 (by linarith)
  have m := K_outer (u := θ / 2) (α := Real.pi / 20) (by linarith) (by linarith) (by linarith)
  rw [show (Real.pi / 2 - θ) / 2 = Real.pi / 4 - θ / 2 by ring] at l
  have k1 := (abs_le.1 (TwoAverages.K_table (show 48 ≤ 240 by norm_num))).1
  have k2 := (abs_le.1 (TwoAverages.K_table (show 192 ≤ 240 by norm_num))).1
  rw [show ((48 : ℕ) : ℝ) * (TenRequired.hD / 2) = Real.pi / 20 by unfold TenRequired.hD; push_cast; ring] at k1
  rw [show ((192 : ℕ) : ℝ) * (TenRequired.hD / 2) = Real.pi / 4 - Real.pi / 20 by unfold TenRequired.hD; push_cast; ring] at k2
  have v1 : (0.0327858 : ℝ) ≤ TwoAverages.kv 48 := by
    unfold TwoAverages.kv
    have : (32785800000 : ℤ) ≤ TwoAverages.kT.getD 48 0 := by decide +kernel
    have : (32785800000 : ℝ) ≤ (TwoAverages.kT.getD 48 0 : ℤ) := by exact_mod_cast this
    rw [le_div_iff₀ (by norm_num)]; linarith
  have v2 : (0.0034769 : ℝ) ≤ TwoAverages.kv 192 := by
    unfold TwoAverages.kv
    have : (3476900000 : ℤ) ≤ TwoAverages.kT.getD 192 0 := by decide +kernel
    have : (3476900000 : ℝ) ≤ (TwoAverages.kT.getD 192 0 : ℤ) := by exact_mod_cast this
    rw [le_div_iff₀ (by norm_num)]; linarith
  have k1 : 0.0327857 * Real.pi ≤ K (Real.pi / 20) := by rw [← le_div_iff₀ hπ]; linarith
  have k2 : 0.0034768 * Real.pi ≤ K (Real.pi / 4 - Real.pi / 20) := by rw [← le_div_iff₀ hπ]; linarith
  linarith

/-! ### `θ ≥ π/10` -/

lemma chainJ_find {η θ : ℝ} (η0 : 0 ≤ η) : ∀ (l : List (ℕ × ℕ × List ℕ)) (a b : ℕ), chainJ a b l = true → a * η ≤ θ → θ ≤ b * η →
    (∃ r ∈ l, r.1 * η ≤ θ ∧ θ ≤ r.2.1 * η) ∨ θ = a * η
  | [], a, b, h, h1, h2 => by
      simp only [chainJ, Nat.ble_eq] at h
      have : (b:ℝ) * η ≤ a * η := mul_le_mul_of_nonneg_right (by exact_mod_cast h) η0
      exact Or.inr (by linarith)
  | r :: l, a, b, h, h1, h2 => by
      simp only [chainJ, Bool.and_eq_true, Nat.ble_eq] at h
      have h3 : (r.1:ℝ) * η ≤ a * η := mul_le_mul_of_nonneg_right (by exact_mod_cast h.1) η0
      rcases le_total θ (r.2.1 * η) with g | g
      · exact Or.inl ⟨r, List.mem_cons_self, by linarith, g⟩
      · rcases chainJ_find η0 l _ b h.2 g h2 with ⟨r', m, h'⟩ | h'
        · exact Or.inl ⟨r', List.mem_cons_of_mem _ m, h'⟩
        · exact Or.inl ⟨r, List.mem_cons_self, by linarith, h'.le⟩

lemma m_blocked (x v z : E) : MeasurableSet (Blocked x v z) := by
  have m : MeasurableSet {p : E | share p z < share p v} := measurableSet_setOfPred.2 (m_lt' _ _)
  exact m.compl.inter ((StarBases.refl x).continuous.measurable m).compl

/-- **Estimate (5)**, and its replacement for `θ ≤ π/10`. -/
theorem mirror_estimate : MirrorEstimate := by
  intro x v w z h nz vz
  obtain ⟨a, b, θ, F, t0, t1, hz, eL, ⟨q1, q2, s1, s2⟩, cd⟩ := reduce' h nz vz
  have η0 := hh_pos (n := 1920) (by norm_num)
  have hπ := Real.pi_pos
  rcases le_or_gt θ (Real.pi / 10) with small | big
  · left
    constructor
    · have := raw_small F hz nz t0 small
      unfold dd; rw [eL]; linarith
    · refine (both_small F t0 small).trans (le_of_eq ?_)
      congr 1; ext p
      simp only [TwoAverages.BothA, mem_ofPred_eq, Finset.mem_singleton, exists_eq_left, cd]
      have : Cand p z ↔ Cand p (at' a b θ) := by unfold TwoAverages.Cand; rw [hz]
      rw [this]
  right
  have e480 : (480:ℝ) * hh 1920 = Real.pi / 4 := by unfold hh; push_cast; ring
  obtain ⟨r, hr, l1, l2⟩ : ∃ r ∈ rowsJ, r.1 * hh 1920 ≤ θ ∧ θ ≤ r.2.1 * hh 1920 := by
    rcases chainJ_find (θ := θ) η0.le rowsJ 192 480 chainJ_checked (by push_cast; rw [e192]; exact big.le) (by push_cast; rw [e480]; exact t1) with h | h
    · exact h
    · push_cast at h; rw [e192] at h; exact absurd h big.ne'
  have ok := List.all_eq_true.1 rowsJ_checked r hr
  simp only [rowJ, Bool.and_eq_true, Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k6⟩, k7⟩ := ok
  replace k2 := Nat.eq_of_beq_eq_true k2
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
  have L : 1920 * (10 ^ 7 * dir.real (Lost v x w z)) ≤ lossAt r.2.1 (r.1 / 8) := by
    rw [eL]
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
  have J0 : 240 * (10 ^ 7 * dir.real ({p | (share p v < share p x ∧ share p w < share p x) ∧ 2 * share p x ≤ ‖p‖ ^ 2} ∩ Blocked x v z)) ≤
      (sumJ A : ℕ) := by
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
  have k4 : (8:ℝ) * (sumJ A : ℕ) + 2 * lossAt r.2.1 (r.1 / 8) ≤ 1920 * 328048 := by exact_mod_cast k4
  unfold dd; linarith

end SinksCandidates
