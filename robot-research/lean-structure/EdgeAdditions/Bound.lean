import EdgeAdditions.Main
import CapCircles.Cosine
import TwoChoices.Table

/-!
# What one comparison gives (math-model 077, section 3, with the constant 46 in place of 57 millionths)

The charges are bounded by squares, the share by the area of the triangle and the smallest density in it; then a check of 54 x 66 cells of side a third of a degree.
-/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical

namespace EdgeAdditions

open TriangleRules (E)
open Independent Polygon StarBases WeightedCircle

/-! ### The charge -/

/-- **`P (t, g)`**: what the gap `t` loses less than the tangent at `g` allows. -/
noncomputable def charge (t g : ℝ) : ℝ := ft g + (t - g) * (gg (g / 2) / Real.pi) - ft t

theorem slope_le {s t : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ t) (h2 : t ≤ Real.pi) : ft t - ft s ≤ gg (s / 2) / Real.pi * (t - s) ∧ gg (t / 2) / Real.pi * (t - s) ≤ ft t - ft s := by
  have hπ := Real.pi_pos
  have i := fun u v => gg_cont.intervalIntegrable (μ := volume) u v
  have e : ft t - ft s = 2 / Real.pi * ∫ y in (s / 2)..(t / 2), gg y := by
    unfold ft th
    rw [← int_gg (by linarith) (by linarith), ← int_gg (by linarith) (by linarith), ← mul_sub, intervalIntegral.integral_interval_sub_left (i _ _) (i _ _)]
  have l := intervalIntegral.integral_mono_on (a := s / 2) (b := t / 2) (by linarith) intervalIntegrable_const (i _ _)
    fun y hy => gg_mono (s := t / 2) (t := y) (abs_cos_le (by linarith [hy.1]) hy.2 (by linarith [hy.2]))
  have u := intervalIntegral.integral_mono_on (a := s / 2) (b := t / 2) (by linarith) (i _ _) intervalIntegrable_const
    fun y hy => gg_mono (s := y) (t := s / 2) (abs_cos_le (by linarith) hy.1 (by linarith [hy.2]))
  rw [intervalIntegral.integral_const, smul_eq_mul] at l u
  rw [e]
  constructor
  · calc _ ≤ 2 / Real.pi * ((t / 2 - s / 2) * gg (s / 2)) := by gcongr
      _ = gg (s / 2) / Real.pi * (t - s) := by field_simp
  · calc gg (t / 2) / Real.pi * (t - s) = 2 / Real.pi * ((t / 2 - s / 2) * gg (t / 2)) := by field_simp
      _ ≤ _ := by gcongr

theorem gg_anti {u v : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ v) (h2 : v ≤ Real.pi / 2) : gg v ≤ gg u := gg_mono (abs_cos_le h0 h1 (by linarith))

theorem charge_nonneg {t g : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ Real.pi) (g0 : 0 ≤ g) (g1 : g ≤ Real.pi) : 0 ≤ charge t g := by
  unfold charge
  rcases le_total t g with h | h
  · linarith [(slope_le t0 h g1).2]
  · linarith [(slope_le g0 h t1).1]

/-- The charge decreases up to `g`. -/
theorem charge_anti {s t g : ℝ} (s0 : 0 ≤ s) (st : s ≤ t) (tg : t ≤ g) (g1 : g ≤ Real.pi) : charge t g ≤ charge s g := by
  have hπ := Real.pi_pos
  unfold charge
  have a := (slope_le s0 st (by linarith)).2
  have b : gg (g / 2) / Real.pi ≤ gg (t / 2) / Real.pi := by gcongr; exact gg_anti (by linarith) (by linarith) (by linarith)
  have c := mul_le_mul_of_nonneg_right b (sub_nonneg.2 st)
  linarith

/-- The size of the derivative of `gg` at `u`. -/
noncomputable def bend (u : ℝ) : ℝ := Real.sin u / ((1 + Real.cos u ^ 2) * √(1 + Real.cos u ^ 2))

theorem gg_drop {u₀ u v : ℝ} (h : 0 ≤ u₀) (h0 : u₀ ≤ u) (h1 : u ≤ v) (h2 : v ≤ Real.pi / 2) : bend u₀ * (v - u) ≤ gg u - gg v := by
  have hπ := Real.pi_pos
  let G : ℝ → ℝ := fun s => Real.cos s / √(1 + Real.cos s ^ 2)
  have e : ∀ s, 0 ≤ s → s ≤ Real.pi / 2 → gg s = G s := fun s a b => by
    unfold gg; rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, b⟩)]
  have d : ∀ s, HasDerivAt G (-bend s) s := by
    intro s
    have p : 0 < 1 + Real.cos s ^ 2 := by positivity
    have h1 := (((Real.hasDerivAt_cos s).pow 2).const_add 1).sqrt p.ne'
    have h2 := (Real.hasDerivAt_cos s).div h1 (Real.sqrt_pos.2 p).ne'
    refine h2.congr_deriv ?_
    have q := Real.sq_sqrt p.le
    have q0 := (Real.sqrt_pos.2 p).ne'
    unfold bend
    simp only [Pi.pow_apply]
    rw [q]
    field_simp
    rw [q]; push_cast; ring
  have b : ∀ s ∈ interior (Icc u₀ (Real.pi / 2)), deriv G s ≤ -bend u₀ := by
    intro s hs
    rw [interior_Icc] at hs
    rw [(d s).deriv, neg_le_neg_iff]
    have c0 : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1], hs.2.le⟩
    have c1 : Real.cos s ≤ Real.cos u₀ := Real.cos_le_cos_of_nonneg_of_le_pi h (by linarith [hs.2]) hs.1.le
    have s1 : Real.sin u₀ ≤ Real.sin s := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hs.2.le hs.1.le
    have s0 : 0 ≤ Real.sin u₀ := Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [hs.1, hs.2])
    unfold bend
    gcongr
    exact s0.trans s1
  have := (convex_Icc u₀ (Real.pi / 2)).image_sub_le_mul_sub_of_deriv_le (f := G) (fun s _ => (d s).continuousAt.continuousWithinAt)
    (fun s _ => (d s).differentiableAt.differentiableWithinAt) b u ⟨h0, h1.trans h2⟩ v ⟨h0.trans h1, h2⟩ h1
  rw [e u (by linarith) (by linarith), e v (by linarith) h2]; linarith

/-- **The charge is at least a square.** -/
theorem charge_sq {s₀ t g : ℝ} (h0 : 0 ≤ s₀) (ht : s₀ ≤ t) (hg : s₀ ≤ g) (t1 : t ≤ Real.pi) (g1 : g ≤ Real.pi) : bend (s₀ / 2) / (4 * Real.pi) * (t - g) ^ 2 ≤ charge t g := by
  have hπ := Real.pi_pos
  let I : ℝ → ℝ := fun t => 2 / Real.pi * ∫ s in (0:ℝ)..(t / 2), gg s
  have e : ∀ t, 0 ≤ t → t ≤ Real.pi → ft t = I t := fun t a b => by
    simp only [I]; rw [int_gg (by linarith) (by linarith)]; rfl
  have d : ∀ t : ℝ, HasDerivAt I (gg (t / 2) / Real.pi) t := by
    intro t
    have h := intervalIntegral.integral_hasDerivAt_right (gg_cont.intervalIntegrable 0 (t / 2)) (gg_cont.stronglyMeasurableAtFilter _ _) gg_cont.continuousAt
    exact ((h.comp t ((hasDerivAt_id t).div_const 2)).const_mul (2 / Real.pi)).congr_deriv (by ring)
  set C := bend (s₀ / 2) / (4 * Real.pi) with hC
  let H : ℝ → ℝ := fun t => I g + (t - g) * (gg (g / 2) / Real.pi) - I t - C * (t - g) ^ 2
  have dH : ∀ t, HasDerivAt H (gg (g / 2) / Real.pi - gg (t / 2) / Real.pi - 2 * C * (t - g)) t := by
    intro t
    have h1 := ((((hasDerivAt_id t).sub_const g).mul_const (gg (g / 2) / Real.pi)).const_add (I g)).sub (d t)
    have h2 := (((hasDerivAt_id t).sub_const g).pow 2).const_mul C
    exact (h1.sub h2).congr_deriv (by simp; ring)
  have C2 : ∀ a b, s₀ ≤ a → a ≤ b → b ≤ Real.pi → 2 * C * (b - a) ≤ gg (a / 2) / Real.pi - gg (b / 2) / Real.pi := by
    intro a b h1 h2 h3
    have := gg_drop (u₀ := s₀ / 2) (u := a / 2) (v := b / 2) (by linarith) (by linarith) (by linarith) (by linarith)
    rw [← sub_div, le_div_iff₀ hπ, hC]
    refine le_trans (le_of_eq ?_) this
    field_simp; ring
  have Hg : H g = 0 := by simp [H]
  have fin : 0 ≤ H t := by
    rcases le_total g t with h | h
    · have m : MonotoneOn H (Icc g Real.pi) := monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun s _ => (dH s).continuousAt.continuousWithinAt)
        (fun s _ => (dH s).differentiableAt.differentiableWithinAt) fun s hs => by
          rw [interior_Icc] at hs; rw [(dH s).deriv]; linarith [C2 g s hg hs.1.le hs.2.le]
      have := m ⟨le_rfl, g1⟩ ⟨h, t1⟩ h
      rwa [Hg] at this
    · have m : AntitoneOn H (Icc s₀ g) := antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun s _ => (dH s).continuousAt.continuousWithinAt)
        (fun s _ => (dH s).differentiableAt.differentiableWithinAt) fun s hs => by
          rw [interior_Icc] at hs; rw [(dH s).deriv]; linarith [C2 s g hs.1.le hs.2.le g1]
      have := m ⟨ht, h⟩ ⟨hg, le_rfl⟩ h
      rwa [Hg] at this
  simp only [H] at fin
  unfold charge
  rw [e g (by linarith) g1, e t (by linarith) t1]; linarith

/-! ### Numbers -/

theorem sin_lo {t : ℝ} (h : 0 ≤ t) : t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 ≤ Real.sin t := TwoChoices.sin_ge h

theorem sin_hi {t : ℝ} (h : 0 ≤ t) : Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  have hs := (CapCircles.taylor 2).2 t h
  simp only [CapCircles.sinSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
  norm_num at hs; linarith

theorem cos_hi {t : ℝ} (h : 0 ≤ t) : Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have hs := (CapCircles.taylor 2).1 t h
  simp only [CapCircles.cosSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
  norm_num at hs; linarith

theorem cos_lo' {t : ℝ} (h : 0 ≤ t) : 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t := by
  have hs := (CapCircles.taylor 3).1 t h
  simp only [CapCircles.cosSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
  norm_num at hs; linarith

/-- Lower and upper bounds for `10^6 tan (k π / 1080)`, `k = 96, …, 129`. -/
def loL : List ℕ := [286725, 289876, 293032, 296193, 299360, 302532, 305710, 308894, 312083, 315278, 318479, 321686, 324899, 328118, 331343, 334575, 337813, 341057, 344307, 347564, 350828, 354098, 357375, 360659, 363950, 367247, 370552, 373864, 377183, 380510, 383844, 387185, 390534, 393890]
def hiL : List ℕ := [286766, 289917, 293073, 296234, 299401, 302573, 305751, 308935, 312124, 315319, 318520, 321727, 324940, 328159, 331384, 334616, 337854, 341098, 344348, 347605, 350869, 354139, 357416, 360700, 363991, 367288, 370593, 373905, 377224, 380551, 383885, 387226, 390575, 393931]
def tl (k : ℕ) : ℚ := (loL.getD (k - 96) 0 : ℚ) / 10 ^ 6
def tu (k : ℕ) : ℚ := (hiL.getD (k - 96) 0 : ℚ) / 10 ^ 6

def tabCheck : Bool := (List.range 34).all fun i =>
  let k := i + 96
  let l : ℚ := k * 3.141592 / 1080
  let h : ℚ := k * 3.141593 / 1080
  decide (0 < tl k ∧ tl k * (1 - l ^ 2 / 2 + l ^ 4 / 24) ≤ l - l ^ 3 / 6 + l ^ 5 / 120 - l ^ 7 / 5040 ∧
    h - h ^ 3 / 6 + h ^ 5 / 120 ≤ tu k * (1 - h ^ 2 / 2 + h ^ 4 / 24 - h ^ 6 / 720) ∧ 0 < tu k)

theorem tabCheck_true : tabCheck = true := by decide +kernel

theorem tan_tab {k : ℕ} (h1 : 96 ≤ k) (h2 : k < 130) : 0 < (tl k : ℝ) ∧ (tl k : ℝ) ≤ Real.tan (k * Real.pi / 1080) ∧ Real.tan (k * Real.pi / 1080) ≤ tu k := by
  have c := List.all_eq_true.1 tabCheck_true (k - 96) (List.mem_range.2 (by omega))
  simp only [show k - 96 + 96 = k by omega] at c
  obtain ⟨c0, c1, c2, c3⟩ := of_decide_eq_true c
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have k0 : (96:ℝ) ≤ k := by exact_mod_cast h1
  have k1 : (k:ℝ) ≤ 129 := by exact_mod_cast (by omega : k ≤ 129)
  set y := (k:ℝ) * Real.pi / 1080 with hy
  set l : ℝ := k * 3.141592 / 1080 with hl
  set h : ℝ := k * 3.141593 / 1080 with hh
  have l0 : 0 ≤ l := by positivity
  have ly : l ≤ y := by rw [hl, hy]; gcongr
  have yh : y ≤ h := by rw [hh, hy]; gcongr
  have h3 : h ≤ 1 := by rw [hh]; linarith
  have cy : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have c0' : (0:ℝ) < tl k := by exact_mod_cast c0
  have c3' : (0:ℝ) < tu k := by exact_mod_cast c3
  have c1' : (tl k : ℝ) * (1 - l ^ 2 / 2 + l ^ 4 / 24) ≤ l - l ^ 3 / 6 + l ^ 5 / 120 - l ^ 7 / 5040 := by 
    have := (Rat.cast_le (K := ℝ)).2 c1; push_cast at this; rw [hl]; exact this
  have c2' : h - h ^ 3 / 6 + h ^ 5 / 120 ≤ (tu k : ℝ) * (1 - h ^ 2 / 2 + h ^ 4 / 24 - h ^ 6 / 720) := by 
    have := (Rat.cast_le (K := ℝ)).2 c2; push_cast at this; rw [hh]; exact this
  refine ⟨c0', ?_, ?_⟩
  · rw [Real.tan_eq_sin_div_cos, le_div_iff₀ cy]
    calc (tl k : ℝ) * Real.cos y ≤ tl k * Real.cos l := by gcongr; exact Real.cos_le_cos_of_nonneg_of_le_pi l0 (by linarith) ly
      _ ≤ tl k * (1 - l ^ 2 / 2 + l ^ 4 / 24) := by gcongr; exact cos_hi l0
      _ ≤ _ := c1'.trans (sin_lo l0)
      _ ≤ Real.sin y := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) ly
  · rw [Real.tan_eq_sin_div_cos, div_le_iff₀ cy]
    calc Real.sin y ≤ Real.sin h := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) yh
      _ ≤ _ := (sin_hi (by linarith)).trans c2'
      _ ≤ tu k * Real.cos h := by gcongr; exact cos_lo' (by linarith)
      _ ≤ tu k * Real.cos y := by gcongr; exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) yh

/-- The square in units of a third of a degree: `q / 9` a lower bound for the coefficient of a quarter of the charge. -/
theorem bend_num {u s c : ℝ} {k : ℕ} (hk : k ≤ 60) (hu : u = k * Real.pi / 360) (s0 : 0 ≤ s) (c0 : 0 ≤ c)
    (h1 : s ≤ (k * 3.141592 / 360) - (k * 3.141592 / 360) ^ 3 / 6) (h2 : 1 - (k * 3.141592 / 360) ^ 2 / 2 + (k * 3.141592 / 360) ^ 4 / 24 ≤ c) :
    s / ((1 + c ^ 2) * √(1 + c ^ 2)) ≤ bend u := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have k1 : (k:ℝ) ≤ 60 := by exact_mod_cast hk
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  set l : ℝ := k * 3.141592 / 360 with hl
  have l0 : 0 ≤ l := by positivity
  have ly : l ≤ u := by rw [hl, hu]; gcongr
  have yh : u ≤ 1 := by rw [hu]; nlinarith
  have a1 : s ≤ Real.sin u := by
    refine (h1.trans ?_).trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) ly)
    rcases l0.eq_or_lt with h | h
    · rw [← h]; simp
    · exact (Real.sin_gt_sub_cube h).le
  have a2 : Real.cos u ≤ c := ((Real.cos_le_cos_of_nonneg_of_le_pi l0 (by linarith) ly).trans (cos_hi l0)).trans h2
  have a3 : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  unfold bend
  gcongr
  exact s0.trans a1

end EdgeAdditions
