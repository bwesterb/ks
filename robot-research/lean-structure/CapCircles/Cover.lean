import CapCircles.Checker
import Cutting.Proofs
import ThreeSquares.Space

/-!
# A cover of the cap, averaged over a law on circles

The covers here are weighted: every base `t` has a weight `w t ≥ 0`, and the bases with a given
direction in their gap have total weight at least 1.  An ordinary cover has all weights 1.
-/

open scoped InnerProductSpace Real
open TriangleRules Exchange ThreeSquares MeasureTheory

namespace CapCircles

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {p : E}

open Classical in
/-- The gaps, with the weights `w`, cover the open cap of 45 degrees around the line of `p`. -/
def CoversWeighted (x : V → E) (F : Finset (Finset V)) (w : Finset V → ℝ) (p : E) : Prop :=
  ∀ u : E, Near u p → 1 ≤ ∑ t ∈ F with InGap x t u, w t

theorem CoversCap.weighted (h : CoversCap x F p) : CoversWeighted x F (fun _ => 1) p := by
  classical
  intro u hu
  obtain ⟨t, ht, hg⟩ := h u hu
  exact Finset.single_le_sum (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    (Finset.mem_filter.2 ⟨ht, hg⟩)

open Classical in
/-- At most one ray of a base is less than 45 degrees from `u`; none if `u` is in the gap. -/
theorem gap_le {t : Finset V} (ht : IsBase x t) (u : E) :
    (if InGap x t u then (1 : ℝ) else 0) ≤ 1 - ∑ a ∈ t, if Near u (x a) then (1 : ℝ) else 0 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h1 : (Finset.card {a ∈ t | Near u (x a)}) ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    rw [Finset.mem_filter] at ha hb
    by_contra hne
    exact near_not_orth ha.2 hb.2 (Cutting.base_orth ht ha.1 hb.1 hne)
  split_ifs with h
  · rw [Finset.filter_eq_empty_iff.2 fun a ha => h a ha]; simp
  · have : ((Finset.card {a ∈ t | Near u (x a)} : ℕ) : ℝ) ≤ 1 := by exact_mod_cast h1
    linarith

/-- An orthonormal basis with a given first direction. -/
theorem exists_frame (hp : p ≠ 0) : ∃ e : OrthonormalBasis (Fin 3) ℝ E, e 0 = ‖p‖⁻¹ • p := by
  have ho : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict fun _ => ‖p‖⁻¹ • p) := by
    refine ⟨fun i => ?_, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
    change ‖‖p‖⁻¹ • p‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp)]
  obtain ⟨e, he⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨e, he 0 rfl⟩

theorem cosSq_unit (hp : p ≠ 0) (b : E) : cosSq (‖p‖⁻¹ • p) b = cosSq p b := by
  have : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
  unfold cosSq
  rw [norm_smul, real_inner_smul_left, norm_inv, norm_norm]
  field_simp

theorem integrable_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun θ => ∑ i ∈ s, f i θ) volume a b := by
  have : (fun θ => ∑ i ∈ s, f i θ) = ∑ i ∈ s, f i := by funext θ; simp
  rw [this]
  exact IntervalIntegrable.sum s h

/-- One circle. -/
theorem cover_circle (hx : ∀ v, x v ≠ 0) (hp : p ≠ 0) (hF : ∀ t ∈ F, IsBase x t)
    {w : Finset V → ℝ} (hw : ∀ t ∈ F, 0 ≤ w t) (hc : CoversWeighted x F w p) {C S : ℝ}
    (hCS : C ^ 2 + S ^ 2 = 1) (hC : (70710679 / 10 ^ 8 : ℝ) < C) :
    1 ≤ ∑ t ∈ F, w t * (1 - ∑ a ∈ t, share C S √(cosSq p (x a))) := by
  classical
  obtain ⟨e, he⟩ := exists_frame hp
  have hn : 0 < ‖p‖ := norm_pos_iff.2 hp
  have hpt : ∀ θ, 1 ≤ ∑ t ∈ F, w t * (1 - ∑ a ∈ t, nearC e C S (x a) θ) := by
    intro θ
    have hi : ⟪onCircle e C S θ, p⟫_ℝ = C * ‖p‖ := by
      have : p = ‖p‖ • e 0 := by rw [he, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      have ho : ∀ i j, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 :=
        orthonormal_iff_ite.1 e.orthonormal
      rw [this, real_inner_smul_right, onCircle_inner, ho, ho, ho, ← this]
      simp
      ring
    have h1 := hc (onCircle e C S θ) (by
      unfold Near
      rw [onCircle_norm e hCS, hi, mul_pow]
      nlinarith [mul_pos (show 0 < 2 * C ^ 2 - 1 by norm_num at hC ⊢; nlinarith)
        (show 0 < ‖p‖ ^ 2 by positivity)])
    refine h1.trans ?_
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun t ht => ?_
    have h2 := mul_le_mul_of_nonneg_left (gap_le (hF t ht) (onCircle e C S θ)) (hw t ht)
    refine le_trans (le_of_eq ?_) h2
    split_ifs <;> simp
  have hint : ∀ a, IntervalIntegrable (nearC e C S (x a)) volume (-π) π := fun a =>
    nearC_integrable e hCS (hx a) _ _
  have hint2 : ∀ t : Finset V,
      IntervalIntegrable (fun θ => ∑ a ∈ t, nearC e C S (x a) θ) volume (-π) π := fun t =>
    integrable_sum t fun a _ => hint a
  have hint3 : ∀ t : Finset V, IntervalIntegrable
      (fun θ => w t * (1 - ∑ a ∈ t, nearC e C S (x a) θ)) volume (-π) π := fun t =>
    (intervalIntegrable_const.sub (hint2 t)).const_mul _
  have hπ := Real.pi_pos
  have h1 : ∫ _ in (-π)..π, (1 : ℝ) ≤
      ∫ θ in (-π)..π, ∑ t ∈ F, w t * (1 - ∑ a ∈ t, nearC e C S (x a) θ) :=
    intervalIntegral.integral_mono (by linarith) intervalIntegrable_const
      (integrable_sum F fun t _ => hint3 t) hpt
  rw [intervalIntegral.integral_finsetSum fun t _ => hint3 t] at h1
  have h2 : ∀ t : Finset V, ∫ θ in (-π)..π, w t * (1 - ∑ a ∈ t, nearC e C S (x a) θ) =
      2 * π * (w t * (1 - ∑ a ∈ t, share C S √(cosSq p (x a)))) := by
    intro t
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const (hint2 t),
      intervalIntegral.integral_finsetSum fun a _ => hint a]
    have h3 : ∀ a, ∫ θ in (-π)..π, nearC e C S (x a) θ =
        2 * π * share C S √(cosSq p (x a)) := fun a => by
      have := integral_nearC e hCS (hx a)
      rw [he, cosSq_unit hp] at this
      rw [← this]
      field_simp
    simp only [h3]
    rw [← Finset.mul_sum, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun t _ => h2 t, ← Finset.mul_sum, intervalIntegral.integral_const,
    smul_eq_mul, mul_one, show π - -π = 2 * π * 1 by ring] at h1
  exact le_of_mul_le_mul_left h1 (by positivity)

/-- **Averaging a cover.**  For every law on circles inside the cap: `1 ≤ ∑ w(t) (1 - ∑ H(x_a))`. -/
theorem cover_law {L : Law} (hL : Good L) (hW : 0 < L.total) (hx : ∀ v, x v ≠ 0) (hp : p ≠ 0)
    (hF : ∀ t ∈ F, IsBase x t) {w : Finset V → ℝ} (hw : ∀ t ∈ F, 0 ≤ w t)
    (hc : CoversWeighted x F w p) :
    1 ≤ ∑ t ∈ F, w t * (1 - ∑ a ∈ t, L.near (cosSq p (x a))) := by
  have key : ∀ M : Law, Good M → (M.total : ℝ) ≤ ∑ t ∈ F, w t * (M.total - ∑ a ∈ t,
      (M.map fun r => (r.2 : ℝ) * share (latCos r.1) (latSin r.1) √(cosSq p (x a))).sum) := by
    intro M
    induction M with
    | nil => intro _; simp [Law.total]
    | cons r M ih =>
      intro hM
      have h1 := ih fun s hs => hM s (by simp [hs])
      have h2 := cover_circle hx hp hF hw hc (lat_sq r.1) (hM r (by simp)).2
      have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) r.2)
      have e : (Law.total (r :: M) : ℝ) = r.2 + Law.total M := by simp [Law.total]
      rw [e]
      rw [mul_one] at h3
      refine (add_le_add h3 h1).trans (le_of_eq ?_)
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
  have hW' : (0 : ℝ) < L.total := by exact_mod_cast hW
  have h := key L hL
  have e : ∑ t ∈ F, w t * (1 - ∑ a ∈ t, L.near (cosSq p (x a))) = (∑ t ∈ F, w t * (L.total -
      ∑ a ∈ t, (L.map fun r => (r.2 : ℝ) * share (latCos r.1) (latSin r.1)
        √(cosSq p (x a))).sum)) / L.total := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold Law.near
    rw [← Finset.sum_div]
    field_simp
  rw [e, le_div_iff₀ hW', one_mul]
  exact h

/-- The squared cosines of `p` with a base add up to 1. -/
theorem base_cosSq (hx : ∀ v, x v ≠ 0) (hp : p ≠ 0) {t : Finset V} (ht : IsBase x t) :
    ∑ a ∈ t, cosSq p (x a) = 1 := by
  classical
  obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
  rw [Finset.sum_insert (by simp [h1.1, h2.1]), Finset.sum_insert (by simp [h3.1]),
    Finset.sum_singleton, ← add_assoc]
  exact baseSum _ _ _ _ ⟨hx a, hx b, hx c, h1.2, h2.2, h3.2⟩ hp

theorem cosSq_nonneg' (u v : E) : 0 ≤ cosSq u v := by unfold cosSq; positivity

theorem cosSq_le {t : Finset V} (hx : ∀ v, x v ≠ 0) (hp : p ≠ 0) (ht : IsBase x t) {a : V}
    (ha : a ∈ t) : cosSq p (x a) ≤ 1 := by
  rw [← base_cosSq hx hp ht]
  exact Finset.single_le_sum (f := fun a => cosSq p (x a)) (fun _ _ => cosSq_nonneg' _ _) ha

end CapCircles
