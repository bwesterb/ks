import TwoAverages.Statement
import TenRequired.Quarter
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The first experiment: the gaps between mates and marks

`TenRequired` has the integral over one gap (`one_gap`) and the gap function `gapf` (`f` in the text).  Here: the bounds for
a quarter with the marks `s` that 045 needs.  `lost_gen` is the proof of `TenRequired.lost` with a free bound for each quarter.
-/

namespace TwoAverages

open Real WeightedWinners MeasureTheory Set TenRequired

/-- `Q` bounds the integral over a quarter with the marks `s`. -/
def QB (s : Finset ℝ) (Q : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, Continuous g → (∀ u, 0 ≤ u → u ≤ π / 2 → ∃ c ∈ insert 0 (insert (π / 2) s), g u ≤ wave 1 (u - c)) →
    ∫ u in (0:ℝ)..(π / 2), g u ≤ π * Q

/-! ### The gap function -/

lemma hasDerivAt_gapf (x : ℝ) : HasDerivAt gapf (wave 1 (x / 2) / π) x := by
  have h1 : HasDerivAt (fun y => ∫ s in (0:ℝ)..y, wave 1 s) (wave 1 (x / 2)) (x / 2) :=
    intervalIntegral.integral_hasDerivAt_right ((continuous_wave 1).intervalIntegrable _ _)
      ((continuous_wave 1).stronglyMeasurableAtFilter _ _) (continuous_wave 1).continuousAt
  refine ((h1.comp x ((hasDerivAt_id x).div_const 2)).const_mul (2 / π)).congr_deriv ?_
  field_simp

lemma wave_anti {s t : ℝ} (h0 : 0 ≤ s) (h : s ≤ t) (ht : t ≤ π) : wave 1 t ≤ wave 1 s :=
  wave_mono (cos_le_cos_of_nonneg_of_le_pi h0 ht h)

/-- The tangent at `c` lies above. -/
lemma gapf_tangent {c g : ℝ} (hc : c ∈ Icc 0 (π / 2)) (hg : g ∈ Icc 0 (π / 2)) :
    gapf g ≤ wave 1 (c / 2) / π * g + (gapf c - c * (wave 1 (c / 2) / π)) := by
  have hπ := pi_pos
  have cont : Continuous gapf := continuous_iff_continuousAt.2 fun y => (hasDerivAt_gapf y).continuousAt
  rcases lt_trichotomy c g with h | rfl | h
  · obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope gapf _ h cont.continuousOn fun x _ => hasDerivAt_gapf x
    have p : 0 < g - c := by linarith
    rw [eq_div_iff p.ne'] at e
    have := div_le_div_of_nonneg_right (wave_anti (s := c / 2) (t := x / 2) (by linarith [hc.1]) (by linarith [hx.1])
      (by linarith [hx.2, hg.2])) hπ.le
    nlinarith
  · linarith
  · obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope gapf _ h cont.continuousOn fun x _ => hasDerivAt_gapf x
    have p : 0 < c - g := by linarith
    rw [eq_div_iff p.ne'] at e
    have := div_le_div_of_nonneg_right (wave_anti (s := x / 2) (t := c / 2) (by linarith [hg.1, hx.1]) (by linarith [hx.2])
      (by linarith [hc.2])) hπ.le
    nlinarith

lemma gapf_mid {x y : ℝ} (hx : x ∈ Icc 0 (π / 2)) (hy : y ∈ Icc 0 (π / 2)) : gapf x + gapf y ≤ 2 * gapf ((x + y) / 2) := by
  have hm : (x + y) / 2 ∈ Icc 0 (π / 2) := ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  have a := gapf_tangent hm hx
  have b := gapf_tangent hm hy
  linarith

/-! ### Bounds for a quarter -/

/-- A linear function above `gapf` bounds the sum over the gaps. -/
lemma lin_prefix {g : ℝ → ℝ} (cg : Continuous g) {A B : ℝ} (AB : ∀ x, 0 ≤ x → x ≤ π / 2 → gapf x ≤ A * x + B) (s : Finset ℝ) :
    ∀ m, (∀ x ∈ s, 0 < x ∧ x < m) → 0 < m → m ≤ π / 2 →
    (∀ u, 0 ≤ u → u ≤ m → ∃ c ∈ insert 0 (insert m s), g u ≤ wave 1 (u - c)) →
    ∫ u in (0:ℝ)..m, g u ≤ π * (A * m + B * (s.card + 1)) := by
  have hπ := pi_pos
  induction s using Finset.induction_on_max with
  | empty =>
    intro m _ m0 m1 H
    have h := one_gap cg m0.le (by linarith) (fun u u0 u1 => by
      obtain ⟨c, hc, h⟩ := H u u0 u1
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hc
      rcases hc with rfl | rfl
      · exact Or.inl h
      · right; rwa [← wave_neg, neg_sub] at h)
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hπ.le)
    have := AB (m - 0) (by linarith) (by linarith)
    simp only [Finset.card_empty, Nat.cast_zero]
    linarith
  | insert a s ha ih =>
    intro m hs m0 m1 H
    have a0 := (hs a (Finset.mem_insert_self a s)).1
    have a1 := (hs a (Finset.mem_insert_self a s)).2
    have s0 : ∀ x ∈ s, 0 < x := fun x hx => (hs x (Finset.mem_insert_of_mem hx)).1
    obtain ⟨p1, p2⟩ := parts a0.le ha s0 a1 m1 H
    have h1 := ih a (fun x hx => ⟨s0 x hx, ha x hx⟩) a0 (a1.le.trans m1) p1
    have h2 := one_gap cg a1.le (by linarith) p2
    rw [← intervalIntegral.integral_add_adjacent_intervals (cg.intervalIntegrable 0 a) (cg.intervalIntegrable a m)]
    have na : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [Finset.card_insert_of_notMem na]
    refine (add_le_add h1 h2).trans ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hπ.le
    have := AB (m - a) (by linarith) (by linarith)
    push_cast
    linarith

/-- One quarter, with the tangent at `c`. -/
theorem qb_tangent {s : Finset ℝ} (hs : ∀ x ∈ s, 0 < x ∧ x < π / 2) {c : ℝ} (hc : c ∈ Icc 0 (π / 2)) :
    QB s (wave 1 (c / 2) / π * (π / 2) + (gapf c - c * (wave 1 (c / 2) / π)) * (s.card + 1)) := fun _ cg H =>
  lin_prefix cg (fun _ h0 h1 => gapf_tangent hc ⟨h0, h1⟩) s _ hs (by linarith [pi_pos]) le_rfl H

theorem qb_empty : QB ∅ (1 / 3) := by
  intro g cg H
  have hπ := pi_pos
  have h := one_gap cg (show 0 ≤ π / 2 by linarith) (by linarith) (fun u u0 u1 => by
    obtain ⟨c, hc, h⟩ := H u u0 u1
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hc
    rcases hc with rfl | rfl
    · exact Or.inl h
    · right; rwa [← wave_neg, neg_sub] at h)
  rwa [sub_zero, gapf_half] at h

lemma wave_le (s : ℝ) : wave 1 s ≤ 1 / √2 := by
  have : wave 1 0 = 1 / √2 := by unfold wave; norm_num
  rw [← this]; exact wave_mono (by rw [cos_zero]; exact cos_le_one s)

/-- One quarter with the least mark `x` and the greatest mark `y`: the gaps between are bounded by their lengths. -/
theorem qb_ends {s : Finset ℝ} (hs : ∀ z ∈ s, 0 < z ∧ z < π / 2) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (mx : ∀ z ∈ s, x ≤ z) (my : ∀ z ∈ s, z ≤ y) :
    QB s (gapf x + gapf (π / 2 - y) + (y - x) / (π * √2)) := by
  intro g cg H
  have hπ := pi_pos
  have x0 := (hs x hx).1; have y1 := (hs y hy).2
  have xy := mx y hy
  have i := fun a b => cg.intervalIntegrable (μ := volume) a b
  have a := one_gap cg x0.le (by linarith) (fun u u0 u1 => by
    obtain ⟨c, hc, h⟩ := H u u0 (by linarith)
    simp only [Finset.mem_insert] at hc
    rcases hc with rfl | hc
    · exact Or.inl h
    · right
      have : x ≤ c ∧ c ≤ π / 2 := by
        rcases hc with rfl | hc
        · exact ⟨by linarith, le_rfl⟩
        · exact ⟨mx c hc, (hs c hc).2.le⟩
      rw [← wave_neg, neg_sub]
      exact h.trans (closer u1 this.1 (by linarith [this.2])))
  have b := one_gap cg (show y ≤ π / 2 by linarith) (by linarith) (fun u u0 u1 => by
    obtain ⟨c, hc, h⟩ := H u (by linarith) u1
    simp only [Finset.mem_insert] at hc
    rw [or_left_comm] at hc
    rcases hc with rfl | hc
    · right; rwa [← wave_neg, neg_sub] at h
    · left
      have : 0 ≤ c ∧ c ≤ y := by
        rcases hc with rfl | hc
        · exact ⟨le_rfl, by linarith⟩
        · exact ⟨(hs c hc).1.le, my c hc⟩
      exact h.trans (closer' this.2 u0 (by linarith [this.1])))
  have m : ∫ u in x..y, g u ≤ ∫ _ in x..y, 1 / √2 :=
    intervalIntegral.integral_mono_on xy (i _ _) intervalIntegrable_const fun u hu => by
      obtain ⟨c, -, h⟩ := H u (by linarith [hu.1]) (by linarith [hu.2])
      exact h.trans (wave_le _)
  rw [intervalIntegral.integral_const, smul_eq_mul] at m
  rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 y) (i y (π / 2)),
    ← intervalIntegral.integral_add_adjacent_intervals (i 0 x) (i x y)]
  rw [sub_zero] at a
  have : π * ((y - x) / (π * √2)) = (y - x) * (1 / √2) := by field_simp
  rw [mul_add, mul_add, this]
  linarith

/-! ### The circle -/

/-- **The share lost by a ray `a` in the base `a, b, c`**, with a bound for each quarter. -/
theorem lost_gen {κ : Type} [Fintype κ] {a b c : TriangleRules.E} (h : Polygon.Frame a b c) (Θ : κ → ℝ) (s₀ s₁ : Finset ℝ)
    {Q₀ Q₁ : ℝ} (H₀ : QB s₀ Q₀) (H₁ : QB s₁ Q₁)
    (h0 : ∀ x ∈ s₀, 0 < x ∧ x < π / 2) (h1 : ∀ x ∈ s₁, 0 < x ∧ x < π / 2)
    (hΘ : ∀ k, Θ k ∈ s₀ ∨ ∃ x ∈ s₁, Θ k = π / 2 + x) :
    PatternRule.dir.real (WLoss a b c (fun _ : Fin 1 => 0) Θ fun _ => 1) ≤ Q₀ + Q₁ - 2 / 3 := by
  have hπ := pi_pos
  let Θ' : Option κ → ℝ := fun o => o.elim 0 Θ
  let B : ℝ → ℝ := top (fun _ : Option κ => 1) Θ'
  have cB : Continuous B := continuous_top _ _
  have cl := continuous_low
  have sub : WLoss a b c (fun _ : Fin 1 => 0) Θ (fun _ => 1) ⊆ WLoss a b c (fun _ : Fin 1 => 0) Θ' fun _ => 1 :=
    fun p ⟨h1, k, hk⟩ => ⟨h1, some k, hk⟩
  have main := wloss_le h (fun _ : Fin 1 => 0) Θ' (fun _ => 1) cB cl (top_per _ _) low_per'
    (fun u i => by rw [sub_zero])
    (fun u k => Finset.le_sup' (fun k => |wave 1 (u - Θ' k)|) (Finset.mem_univ k))
  have mono := measureReal_mono (μ := PatternRule.dir) sub
  -- the two quarters
  let g : ℝ → ℝ := fun u => max (B u) (low u)
  have cg : Continuous g := cB.max cl
  have r : ∀ k, (Θ' k = 0 ∨ Θ' k ∈ s₀) ∨ ∃ x ∈ s₁, Θ' k = π / 2 + x := by
    intro k; cases k with
    | none => exact Or.inl (Or.inl rfl)
    | some k => exact (hΘ k).imp_left Or.inr
  have q0 : ∫ u in (0:ℝ)..(π / 2), g u ≤ _ := H₀ g cg fun u u0 u1 => by
    have cu : 0 ≤ cos u := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) u1
    have cu' : 0 ≤ cos (u - π / 2) := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    rcases max_choice (B u) (low u) with e | e
    · simp only [g, e]
      obtain ⟨k, hk⟩ := top_att (fun _ : Option κ => 1) Θ' u
      rcases r k with (h2 | h2) | ⟨x, hx, h2⟩
      · refine ⟨0, by simp, hk.trans (abs_wave_le ?_)⟩
        rw [h2, sub_zero, abs_of_nonneg cu]
      · refine ⟨Θ' k, by simp [h2], hk.trans (abs_wave_le (le_of_eq (abs_of_nonneg ?_)))⟩
        exact cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [(h0 _ h2).2]) (by linarith [(h0 _ h2).1])
      · have e2 : |cos (u - Θ' k)| = |cos (π / 2 - u + x)| := by rw [h2, ← cos_neg]; congr 2; ring
        rcases far (v := π / 2 - u) (δ := x) (by linarith) (by linarith) (h1 x hx).1.le (h1 x hx).2.le with f | f
        · refine ⟨π / 2, by simp, hk.trans (abs_wave_le ?_)⟩
          rw [e2, ← cos_neg (u - π / 2), neg_sub]; exact f
        · refine ⟨0, by simp, hk.trans (abs_wave_le ?_)⟩
          rw [e2, sub_zero]
          rw [show π / 2 - u - π / 2 = -u by ring, cos_neg] at f; exact f
    · simp only [g, e]
      rcases max_choice |wave 1 u| |wave 1 (u + π / 2)| with e' | e'
      · refine ⟨0, by simp, ?_⟩
        unfold low; rw [e']
        exact abs_wave_le (by rw [sub_zero, abs_of_nonneg cu])
      · refine ⟨π / 2, by simp, ?_⟩
        unfold low; rw [e']
        refine abs_wave_le ?_
        rw [cos_add_pi_div_two, abs_neg, ← cos_pi_div_two_sub, ← cos_neg (π / 2 - u), neg_sub, abs_of_nonneg cu']
  have q1 : ∫ v in (0:ℝ)..(π / 2), g (v + π / 2) ≤ _ := H₁ (fun v => g (v + π / 2)) (cg.comp (by fun_prop)) fun v v0 v1 => by
    have cv : 0 ≤ cos v := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) v1
    have cv' : 0 ≤ cos (v - π / 2) := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    have key : ∀ δ, 0 ≤ δ → δ ≤ π / 2 → |wave 1 (v + π / 2)| ≤ |wave 1 (v + π / 2)| := fun _ _ _ => le_rfl
    rcases max_choice (B (v + π / 2)) (low (v + π / 2)) with e | e
    · simp only [g, Function.comp, e]
      obtain ⟨k, hk⟩ := top_att (fun _ : Option κ => 1) Θ' (v + π / 2)
      have near : 0 ≤ Θ' k → Θ' k ≤ π / 2 → ∃ c ∈ insert 0 (insert (π / 2) s₁), B (v + π / 2) ≤ wave 1 (v - c) := by
        intro t0 t1
        have e2 : v + π / 2 - Θ' k = v + (π / 2 - Θ' k) := by ring
        rcases far v0 v1 (δ := π / 2 - Θ' k) (by linarith) (by linarith) with f | f
        · exact ⟨0, by simp, hk.trans (abs_wave_le (by rw [e2, sub_zero]; exact f))⟩
        · exact ⟨π / 2, by simp, hk.trans (abs_wave_le (by rw [e2]; exact f))⟩
      rcases r k with (h2 | h2) | ⟨x, hx, h2⟩
      · exact near h2.ge (by rw [h2]; linarith)
      · exact near (h0 _ h2).1.le (h0 _ h2).2.le
      · refine ⟨x, by simp [hx], hk.trans (abs_wave_le (le_of_eq ?_))⟩
        rw [h2, show v + π / 2 - (π / 2 + x) = v - x by ring]
        exact abs_of_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [(h1 x hx).2]) (by linarith [(h1 x hx).1]))
    · simp only [g, Function.comp, e]
      rw [low_per]
      rcases max_choice |wave 1 v| |wave 1 (v + π / 2)| with e' | e'
      · refine ⟨0, by simp, ?_⟩
        unfold low; rw [e']
        exact abs_wave_le (by rw [sub_zero, abs_of_nonneg cv])
      · refine ⟨π / 2, by simp, ?_⟩
        unfold low; rw [e']
        refine abs_wave_le ?_
        rw [cos_add_pi_div_two, abs_neg, ← cos_pi_div_two_sub, ← cos_neg (π / 2 - v), neg_sub, abs_of_nonneg cv']
  have sp : ∫ u in (0:ℝ)..π, max (B u - low u) 0 =
      (∫ u in (0:ℝ)..(π / 2), g u) + (∫ v in (0:ℝ)..(π / 2), g (v + π / 2)) - 2 * ∫ u in (0:ℝ)..(π / 2), low u := by
    have e : ∀ u, max (B u - low u) 0 = g u - low u := fun u => by
      simp only [g]; rw [← max_sub_sub_right, sub_self]
    simp only [e]
    rw [intervalIntegral.integral_sub (cg.intervalIntegrable _ _) (cl.intervalIntegrable _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (cg.intervalIntegrable 0 (π / 2)) (cg.intervalIntegrable _ π),
      ← intervalIntegral.integral_add_adjacent_intervals (cl.intervalIntegrable 0 (π / 2)) (cl.intervalIntegrable _ π),
      intervalIntegral.integral_comp_add_right (fun u => g u)]
    have : ∫ u in (π / 2)..π, low u = ∫ u in (0:ℝ)..(π / 2), low u := by
      have h := intervalIntegral.integral_comp_add_right (a := 0) (b := π / 2) (fun u => low u) (π / 2)
      simp only [low_per, zero_add, add_halves] at h
      exact h.symm
    rw [this, zero_add, add_halves]; ring
  have li := low_int
  have fin : π * PatternRule.dir.real (WLoss a b c (fun _ : Fin 1 => 0) Θ fun _ => 1) ≤ π * (Q₀ + Q₁ - 2 / 3) := by
    refine (mul_le_mul_of_nonneg_left mono hπ.le).trans (main.trans ?_)
    rw [sp]
    linarith
  exact le_of_mul_le_mul_left fin hπ


end TwoAverages
