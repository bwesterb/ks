import FourBlockers.Low
import FourBlockers.LowSums1
import FourBlockers.LowSums2
import FourBlockers.LowSums3
import FourBlockers.LowSums4
import FourBlockers.LowSums5
import FourBlockers.LowSums6

/-!
# 057m, section 2: two winners at small overlap

`low_pair`: formula (1) of the text, with its two prices.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace FourBlockers

open TriangleRules (E)
open StarBases Polygon Mates PatternRule
open Independent (ht an)
open OddCycleMean (pt_eq)
open ThreeForced (sh_box inner_frame frame_flip frame_rot)

theorem okTwo_all {i : ℕ} (hi : i < 96) : okTwo i = true := by
  interval_cases i
  exacts [okT0, okT1, okT2, okT3, okT4, okT5, okT6, okT7, okT8, okT9, okT10, okT11, okT12, okT13, okT14, okT15, okT16, okT17, okT18, okT19, okT20, okT21, okT22, okT23, okT24, okT25, okT26, okT27, okT28, okT29, okT30, okT31, okT32, okT33, okT34, okT35, okT36, okT37, okT38, okT39, okT40, okT41, okT42, okT43, okT44, okT45, okT46, okT47, okT48, okT49, okT50, okT51, okT52, okT53, okT54, okT55, okT56, okT57, okT58, okT59, okT60, okT61, okT62, okT63, okT64, okT65, okT66, okT67, okT68, okT69, okT70, okT71, okT72, okT73, okT74, okT75, okT76, okT77, okT78, okT79, okT80, okT81, okT82, okT83, okT84, okT85, okT86, okT87, okT88, okT89, okT90, okT91, okT92, okT93, okT94, okT95]

theorem bin {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : ∃ i : ℕ, i < 96 ∧ (i : ℝ) ≤ 96 * q ∧ 96 * q ≤ i + 1 := by
  rcases h1.eq_or_lt with rfl | h
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · have x0 : 0 ≤ 96 * q := by linarith
    have h96 : 96 * q < ((96 : ℕ) : ℝ) := by push_cast; linarith
    refine ⟨⌊96 * q⌋₊, (Nat.floor_lt x0).2 h96, Nat.floor_le x0, (Nat.lt_floor_add_one _).le⟩

theorem one_le {i : ℕ} (hi : i < 96) : (two false (zrow i) (zrow i) wTab 191 0 0 : ℝ) ≤ 387434 * 3141590000 := by
  have h := okTwo_all hi
  unfold okTwo at h
  rw [Bool.and_eq_true] at h
  have := Nat.le_of_ble_eq_true h.1
  exact (Nat.cast_le (α := ℝ)).2 this |>.trans (by norm_num)

theorem two_le {i k : ℕ} (hi : i < 96) (hk : k ≤ i) (s : Bool) : (two s (zrow i) (zrow k) wTab 191 0 0 : ℝ) ≤ 528899 * 3141590000 := by
  have h := okTwo_all hi
  unfold okTwo at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have h2 := h.2 k (List.mem_range.2 (by omega))
  rw [Bool.and_eq_true] at h2
  have : two s (zrow i) (zrow k) wTab 191 0 0 ≤ 1661583809410000 := by
    cases s
    · exact Nat.le_of_ble_eq_true h2.1
    · exact Nat.le_of_ble_eq_true h2.2
  exact (Nat.cast_le (α := ℝ)).2 this |>.trans (by norm_num)

/-- **One half of (1)**: `u` wins and is not nearer than `v`. -/
theorem far_half {u v : E} {r : ℕ} {B : Fin r → E × E} (hB : Bases12 u B) (hv : ‖v‖ = 1) (hc : |⟪u, v⟫_ℝ| ≤ 17 / 100) :
    10 ^ 7 * dir.real {p | p ∈ RayWins u B ∧ ⟪p, u⟫_ℝ ^ 2 ≤ ⟪p, v⟫_ℝ ^ 2} ≤ (if r = 1 then 387434 else 528899) / 2 := by
  have hr : 0 < r := by rcases hB.one_two with h | h <;> omega
  have nu := (hB.frame ⟨0, hr⟩).na
  set c := ⟪u, v⟫_ℝ with hcdef
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  have cp : 0 < 1 - c ^ 2 := by nlinarith
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = √(1 - c ^ 2) := ⟨_, rfl⟩
  have σ0 : 0 < σ := by rw [hσ]; exact Real.sqrt_pos.2 cp
  have σ2 : σ ^ 2 = 1 - c ^ 2 := by rw [hσ]; exact Real.sq_sqrt cp.le
  obtain ⟨w, hw⟩ : ∃ w, w = σ⁻¹ • (v - c • u) := ⟨_, rfl⟩
  have ev : v = c • u + σ • w := by rw [hw, smul_smul, mul_inv_cancel₀ σ0.ne', one_smul]; abel
  have uw : ⟪u, w⟫_ℝ = 0 := by
    rw [hw, inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, nu, ← hcdef]; ring
  have nw : ‖w‖ = 1 := by
    have h1 : ‖v‖ ^ 2 = c ^ 2 + σ ^ 2 * ‖w‖ ^ 2 := by
      rw [ev, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
      simp only [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, nu, uw, real_inner_comm u w, RCLike.conj_to_real]
      ring
    rw [hv] at h1
    have h2 : σ ^ 2 * (‖w‖ ^ 2 - 1) = 0 := by linarith
    have h3 : ‖w‖ ^ 2 = 1 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h (by positivity)
      · linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) (by norm_num)).1 h3
  obtain ⟨a, ha⟩ := exists_third nu nw uw
  have F : Frame a u w := ha
  have pv : ∀ p : E, ⟪p, v⟫_ℝ = c * ⟪p, u⟫_ℝ + σ * ⟪p, w⟫_ℝ := fun p => by
    conv_lhs => rw [ev]
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  -- each base has its angle
  have M := fun k => mates_q F (hB.frame k)
  choose q hq s hs using M
  have wins : ∀ p ∈ RayWins u B, ⟪p, u⟫_ℝ ≠ 0 ∧ ∃ k, Sl (cond (s k) (-a) a) u w (q k) p := by
    rintro p ⟨k, h1, h2⟩
    exact ⟨fun h0 => by rw [h0] at h1; nlinarith [sq_nonneg ⟪p, (B k).1⟫_ℝ], k, hs k p h1.le h2.le⟩
  have F' : Frame (-a) u w := by simpa using frame_flip F (r := -1) (s := 1) (t := 1) (by norm_num) (by norm_num) (by norm_num)
  have Fs : ∀ s : Bool, Frame (cond s (-a) a) u w := fun s => by cases s; exacts [F, F']
  have xr : ∀ s s' : Bool, cond s' (-a) a = cond (xor s s') (-(cond s (-a) a)) (cond s (-a) a) := fun s s' => by cases s <;> cases s' <;> simp
  choose i hi qi using fun k => bin (hq k).1 (hq k).2
  rcases hB.one_two with rfl | rfl
  · rw [if_pos rfl]
    have T := one_le (hi 0)
    refine far_core (Fs (s 0)) (hi 0) (hi 0) false (qi 0) (qi 0) σ0 (by linarith) hc (fun p hp => ?_) T
    obtain ⟨h0, k, hk⟩ := wins p hp.1
    refine ⟨h0, by rw [← pv]; exact hp.2, Or.inl ?_⟩
    rwa [Subsingleton.elim k 0] at hk
  · rw [if_neg (by norm_num)]
    have go : ∀ k k' : Fin 2, k ≠ k' → i k' ≤ i k →
        10 ^ 7 * dir.real {p | p ∈ RayWins u B ∧ ⟪p, u⟫_ℝ ^ 2 ≤ ⟪p, v⟫_ℝ ^ 2} ≤ 528899 / 2 := fun k k' hkk hle => by
      have T := two_le (hi k) hle (xor (s k) (s k'))
      refine far_core (Fs (s k)) (hi k) (hi k') (xor (s k) (s k')) (qi k) (qi k') σ0 (by linarith) hc (fun p hp => ?_) T
      obtain ⟨h0, l, hl⟩ := wins p hp.1
      refine ⟨h0, by rw [← pv]; exact hp.2, ?_⟩
      rcases (by omega : l = k ∨ l = k') with rfl | rfl
      · exact Or.inl hl
      · exact Or.inr (by rw [← xr]; exact hl)
    rcases le_total (i 1) (i 0) with h | h
    · exact go 0 1 (by decide) h
    · exact go 1 0 (by decide) h

/-- **(1) of 057m, section 2**: two winners at overlap at most 0.17, with the prices of the text. -/
theorem low_pair : LowOverlap 387434 528899 := by
  intro u v r s B D hB hD hc
  have nv : ∀ {y : E} {r : ℕ} {D : Fin r → E × E}, Bases12 y D → ‖y‖ = 1 := fun hD => (hD.frame ⟨0, by have := hD.one_two; omega⟩).na
  have h1 := far_half hB (nv hD) hc
  have h2 := far_half hD (nv hB) (by rwa [real_inner_comm])
  have cov : RayWins u B ∩ RayWins v D ⊆ {p | p ∈ RayWins u B ∧ ⟪p, u⟫_ℝ ^ 2 ≤ ⟪p, v⟫_ℝ ^ 2} ∪ {p | p ∈ RayWins v D ∧ ⟪p, v⟫_ℝ ^ 2 ≤ ⟪p, u⟫_ℝ ^ 2} := fun p hp =>
    (le_total (⟪p, u⟫_ℝ ^ 2) (⟪p, v⟫_ℝ ^ 2)).imp (fun h => ⟨hp.1, h⟩) (fun h => ⟨hp.2, h⟩)
  have := (measureReal_mono (μ := dir) cov (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  linarith

end FourBlockers
