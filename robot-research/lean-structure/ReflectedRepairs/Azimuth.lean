import WeightedWinners.Turn
import ReflectedRepairs.Statement

/-!
# The share of a set as a mean over the azimuth

`a, b, c` orthonormal, `ht a p = |⟪p, a⟫| / ‖p‖` the height of `p` over the plane of `b, c`, `u` its azimuth in this
plane.  If the heights of the points of `S` at the azimuth `u` lie between `M u` and `B u`, then `S` has at most the
share `K`, where `K` bounds the mean of `(B - M)₊` over any `n` equally spaced azimuths.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace ReflectedRepairs

open TriangleRules (E)
open StarBases PatternRule Polygon Mates SharedWinner WeightedWinners

variable {a b c : E}

lemma lint_mean {F : ℝ → ℝ≥0∞} (mF : Measurable F) {n : ℕ} (hn : 0 < n) {K : ℝ≥0∞}
    (hK : ∀ u, ∑ j ∈ Finset.range n, F (u + j * (Real.pi / n)) ≤ n * K) :
    ∫⁻ u in Ioc 0 Real.pi, F u ≤ ENNReal.ofReal Real.pi * K := by
  have hπ := Real.pi_pos
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  set h := Real.pi / n with hh
  have h0 : 0 < h := by positivity
  have split : ∀ m : ℕ, ∫⁻ u in Ioc 0 (m * h), F u = ∑ j ∈ Finset.range m, ∫⁻ u in Ioc 0 h, F (u + j * h) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      have e : Ioc 0 (((m + 1 : ℕ) : ℝ) * h) = Ioc 0 (m * h) ∪ Ioc (m * h) (m * h + h) := by
        rw [Ioc_union_Ioc_eq_Ioc (by positivity) (by linarith)]; congr 1; push_cast; ring
      rw [e, lintegral_union measurableSet_Ioc (disjoint_left.2 fun x h1 h2 => by linarith [h1.2, h2.1])]
      congr 1
      have mp := measurePreserving_add_right (volume : Measure ℝ) (m * h)
      rw [← mp.setLIntegral_comp_preimage measurableSet_Ioc mF]
      congr 2; ext x; simp only [mem_preimage, mem_Ioc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have e : Real.pi = n * h := by rw [hh]; field_simp
  conv_lhs => rw [e]
  rw [split, ← lintegral_finsetSum (Finset.range n) (f := fun (j : ℕ) u => F (u + j * h)) fun j _ =>
    mF.comp (measurable_id.add_const _)]
  refine (lintegral_mono fun u => hK u).trans ?_
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, e, ENNReal.ofReal_mul n0.le,
    ENNReal.ofReal_natCast]
  exact le_of_eq (by ring)

lemma refl_formula {e : E} (he : ‖e‖ = 1) (p : E) : StarBases.refl e p = p - (2 * ⟪p, e⟫_ℝ) • e := by
  have h1 : ⟪e, p - ⟪p, e⟫_ℝ • e⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he, real_inner_comm]; ring
  have h2 : p = (p - ⟪p, e⟫_ℝ • e) + ⟪p, e⟫_ℝ • e := by abel
  conv_lhs => rw [h2]
  rw [map_add, map_smul, refl_orth h1, refl_self]; module

theorem azimuth_le (h : Frame a b c) {S : Set E} (mS : MeasurableSet S) {B M : ℝ → ℝ} (mB : Measurable B)
    (mM : Measurable M) (pB : ∀ u, B (u + Real.pi) = B u) (pM : ∀ u, M (u + Real.pi) = M u)
    (hS : ∀ p ∈ S, p ≠ 0 → ∀ r u : ℝ, ⟪p, b⟫_ℝ = r * Real.cos u → ⟪p, c⟫_ℝ = r * Real.sin u →
      M u ≤ ht a p ∧ ht a p ≤ B u)
    {n : ℕ} (hn : 0 < n) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ u, ∑ j ∈ Finset.range n, max (B (u + j * (Real.pi / n)) - M (u + j * (Real.pi / n))) 0 ≤ n * K) :
    dir.real S ≤ K := by
  have hπ := Real.pi_pos
  let P : Set (E × ℝ) := {q | refl (at' b c (q.2 / 2)) q.1 ∈ S}
  have mP : MeasurableSet P := by
    have : Measurable fun q : E × ℝ => refl (at' b c (q.2 / 2)) q.1 := by
      have e : (fun q : E × ℝ => refl (at' b c (q.2 / 2)) q.1) =
          fun q => q.1 - (2 * ⟪q.1, at' b c (q.2 / 2)⟫_ℝ) • at' b c (q.2 / 2) := by
        funext q; exact refl_formula (h.turn _).nb _
      rw [e]; unfold at'; fun_prop
    exact this mS
  let D : Set (ℝ × ℝ) := {q | M q.2 ≤ q.1 ∧ q.1 ≤ B q.2}
  have mD : MeasurableSet D := by
    unfold D; rw [ofPred_and]
    exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop))
  let G : ℝ → ℝ≥0∞ := fun z => volume.restrict (Ioc 0 Real.pi) {u | (z, u) ∈ D}
  have mG : Measurable G := measurable_measure_prodMk_left mD
  have turn : ENNReal.ofReal Real.pi * dir S = ∫⁻ p, volume.restrict (Ioc 0 Real.pi) {τ | (p, τ) ∈ P} ∂dir := by
    have e : ∀ τ : ℝ, dir {p | (p, τ) ∈ P} = dir S := fun τ =>
      (dir_preserving (refl (at' b c (τ / 2)))).measure_preimage mS.nullMeasurableSet
    have h1 := Measure.prod_apply (μ := dir) (ν := volume.restrict (Ioc 0 Real.pi)) mP
    have h2 := Measure.prod_apply_symm (μ := dir) (ν := volume.restrict (Ioc 0 Real.pi)) mP
    rw [h1] at h2
    refine Eq.trans ?_ h2.symm
    have : ∀ τ : ℝ, dir ((fun p => (p, τ)) ⁻¹' P) = dir S := e
    simp only [this, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    exact mul_comm _ _
  have step : ENNReal.ofReal Real.pi * dir S ≤ ENNReal.ofReal Real.pi * ENNReal.ofReal K := by
    rw [turn]
    calc _ ≤ ∫⁻ p, G (ht a p) ∂dir := by
          refine lintegral_mono_ae ?_
          have hne : ∀ᵐ p ∂dir, p ≠ 0 := TakeOver.dir_ac.ae_le (Measure.ae_ne volume 0)
          filter_upwards [hne] with p hp
          set w : ℂ := ⟨⟪p, b⟫_ℝ, ⟪p, c⟫_ℝ⟩ with hw
          set α := Complex.arg w with hα
          have b1 : ⟪p, b⟫_ℝ = ‖w‖ * Real.cos α := (Complex.norm_mul_cos_arg w).symm
          have c1 : ⟪p, c⟫_ℝ = ‖w‖ * Real.sin α := (Complex.norm_mul_sin_arg w).symm
          have in1 : ∀ t : ℝ, ⟪p, at' b c t⟫_ℝ = ‖w‖ * Real.cos (t - α) := by
            intro t; rw [inner_at, b1, c1, Real.cos_sub]; ring
          refine (measure_mono (t := {τ | τ - α ∈ {u | (ht a p, u) ∈ D}}) ?_).trans_eq
            (vol_shift (measurable_prodMk_left mD) (fun u => ?_) α)
          · intro τ hτ
            have e0 : at' b c 0 = b := by simp [at']
            have e1 : at' b c (Real.pi / 2) = c := by simp [at']
            have i1 := inner_refl_at h p τ 0
            have i2 := inner_refl_at h p τ (Real.pi / 2)
            rw [e0, in1] at i1
            rw [e1, in1] at i2
            have hh : ht a (refl (at' b c (τ / 2)) p) = ht a p := by
              unfold ht; rw [inner_refl_pole h, (StarBases.refl (at' b c (τ / 2))).norm_map]
            have := hS _ hτ (fun h0 => hp (by simpa using h0)) (-‖w‖) (τ - α) (by rw [i1]; ring_nf)
              (by rw [i2, show τ - Real.pi / 2 - α = (τ - α) - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]; ring)
            rw [hh] at this
            exact this
          · show (M (u + Real.pi) ≤ _ ∧ _ ≤ B (u + Real.pi)) ↔ (M u ≤ _ ∧ _ ≤ B u)
            rw [pB, pM]
      _ = ∫⁻ z in Icc 0 1, G z := by rw [← map_ht h.na, lintegral_map mG (measurable_ht a)]
      _ ≤ ∫⁻ z, G z := setLIntegral_le_lintegral _ _
      _ = ∫⁻ u in Ioc 0 Real.pi, volume {z | (z, u) ∈ D} := by
          have h1 := Measure.prod_apply (μ := (volume : Measure ℝ))
            (ν := volume.restrict (Ioc 0 Real.pi)) mD
          have h2 := Measure.prod_apply_symm (μ := (volume : Measure ℝ))
            (ν := volume.restrict (Ioc 0 Real.pi)) mD
          exact h1.symm.trans h2
      _ ≤ ∫⁻ u in Ioc 0 Real.pi, ENNReal.ofReal (max (B u - M u) 0) := by
          refine lintegral_mono fun u => ?_
          refine (measure_mono (t := Icc (M u) (B u)) fun z hz => hz).trans ?_
          rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
      _ ≤ _ := by
          refine lint_mean (by fun_prop) hn fun u => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => le_max_right _ _, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hK u)
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) step
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hπ.le, ENNReal.toReal_ofReal hK0] at this
  exact le_of_mul_le_mul_left this hπ

end ReflectedRepairs
