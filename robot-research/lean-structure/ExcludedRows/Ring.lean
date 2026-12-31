import ExcludedRows.LabTools
import ExcludedRows.LeafSum

/-!
# The five rays of the ring

`ring5`: the five squared cosines.  `turn_sq`: the turn of a centre of the ring.  `chain_low`: a chain saves at least `chainLow`.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace ExcludedRows

open Classical TriangleRules
open NoFourfold (Covered Shared through)
open TakeOver PatternRule FlatBudget SharedOnce BlockedCandidates
open TwoAverages (Cand measurable_cand)
open Turns (nx nx_norm nx_zero)
open Real (cos sin)

noncomputable def tv (a : ℕ → E) (i : ℕ) : ℝ := ⟪a ((i + 4) % 5), a ((i + 1) % 5)⟫_ℝ ^ 2

lemma ring5 {a : ℕ → E} (n : ∀ i < 5, ‖a i‖ = 1) (h : ∀ i < 5, ⟪a i, a ((i + 1) % 5)⟫_ℝ = 0) : Ring5 (tv a) := by
  have h0 := h 0 (by norm_num); have h1 := h 1 (by norm_num); have h2 := h 2 (by norm_num); have h3 := h 3 (by norm_num); have h4 := h 4 (by norm_num)
  have n0 := n 0 (by norm_num); have n1 := n 1 (by norm_num); have n2 := n 2 (by norm_num); have n3 := n 3 (by norm_num); have n4 := n 4 (by norm_num)
  norm_num at h0 h1 h2 h3 h4
  have r3 := ring_rel n0 n1 n2 n4 h0 h1 h2 h3 h4
  have r4 := ring_rel n1 n2 n3 n0 h1 h2 h3 h4 h0
  have r2 := ring_rel n4 n0 n1 n3 h4 h0 h1 h2 h3
  have e3 : tv a 3 = (1 - tv a 0) * (1 - tv a 1) := by unfold tv; norm_num; exact r3
  have e4 : tv a 4 = (1 - tv a 1) * (1 - tv a 2) := by unfold tv; norm_num; exact r4
  have e2 : tv a 2 = (1 - tv a 4) * (1 - tv a 0) := by unfold tv; norm_num; exact r2
  refine ⟨fun i hi => ⟨sq_nonneg _, ?_⟩, ?_, e3, ?_⟩
  · have := abs_real_inner_le_norm (a ((i + 4) % 5)) (a ((i + 1) % 5))
    rw [n _ (Nat.mod_lt _ (by norm_num)), n _ (Nat.mod_lt _ (by norm_num)), one_mul] at this
    exact (sq_le_one_iff_abs_le_one _).2 this
  · linear_combination e2 - (1 - tv a 0) * e4
  · linear_combination e4 - (1 - tv a 1) * e2

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

lemma turn_sq (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) {v y z : V} (sv : Shared T v) {A D : Finset V} (hA : A ∈ T) (hE : D ∈ T) (n : A ≠ D)
    (vA : v ∈ A) (yA : y ∈ A) (yv : y ≠ v) (vD : v ∈ D) (zD : z ∈ D) (zv : z ≠ v) : SixCycles.turn T x v = (1 - 2 * ⟪nx x y, nx x z⟫_ℝ ^ 2) ^ 2 := by
  rw [SixCycles.turn_eq (pos_of hx) hT (le_antisymm (hF v) (shared_iff.1 sv)) (y := y) (z := z) ⟨A, mem_through.2 ⟨hA, vA⟩, D, mem_through.2 ⟨hE, vD⟩, n, yA, yv, zD, zv⟩]
  have c : WeightedWinners.cosq (x y) (x z) = ⟪nx x y, nx x z⟫_ℝ ^ 2 := by rw [Turns.nx_inner, div_pow, mul_pow]; rfl
  unfold WeightedWinners.Fd; rw [c]

/-- `z`, `w` in a base, `w`, `f`, `y` another base. -/
theorem chain_low (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) {z w f y : V} (sz : Shared T z) (wz : w ≠ z) {A : Finset V} (hA : A ∈ T) (zA : z ∈ A) (wA : w ∈ A)
    (wf : G.Adj w f) (wy : G.Adj w y) (fy : G.Adj f y) {tz tw : ℝ} (e1 : SixCycles.turn T x z = (1 - 2 * tz) ^ 2) (e2 : tw = ⟪nx x z, nx x y⟫_ℝ ^ 2)
    {p q : ℕ × ℕ} (hp : InB p tz) (hq : InB q tw) : (chainLow p q : ℝ) ≤ 4 * 10 ^ 7 * dir.real (Al T x z w ∩ {p | Cand p (nx x f)}) := by
  obtain ⟨g, s, ε, β, hf, g0, g1, hg, b0, b1, hβ, e⟩ := chain_geo hx hT hF hA wA zA wz sz wf
  rw [e]
  refine chainLow_le hp hq hf g0 g1 ?_ b0 b1 ?_
  · have p : 0 ≤ cos (2 * g) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
    rw [← abs_of_nonneg p]
    exact (sq_eq_sq_iff_abs_eq_abs _ _).1 (hg.trans e1)
  · have fr : Polygon.Frame (nx x w) (nx x f) (nx x y) := ReflectedRepairs.frame_of (pos_of hx) wf wy fy
    have o : G.Adj w z := (hT A hA).isClique wA zA wz
    have := (coords_of fr (nx_norm hx.ne_zero z) (nx_zero (hx.orth _ _ o))).2
    rw [Real.sin_sq, hβ, e2, real_inner_comm (nx x f), real_inner_comm (nx x y)]; linarith

/-- `z`, `w`, `y'` a base, `w`, `f`, `y` another base: the leaves `z`, `f` of `w`. -/
theorem leaf_low (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) {z w f y y' : V} (sz : Shared T z) (wz : w ≠ z) {A : Finset V} (hA : A ∈ T) (zA : z ∈ A) (wA : w ∈ A)
    (wf : G.Adj w f) (wy : G.Adj w y) (fy : G.Adj f y) (wy' : G.Adj w y') (zy' : G.Adj z y') {t : ℝ} (e : t = ⟪nx x y', nx x y⟫_ℝ ^ 2)
    {b : ℕ × ℕ} (hb : InB b t) : (leafLow b : ℝ) ≤ 2040000 * gF (SixCycles.turn T x z) + 4 * 10 ^ 7 * dir.real (Al T x z w ∩ {p | Cand p (nx x f)}) := by
  obtain ⟨g, s, ε, β, hf, g0, g1, hg, b0, b1, hβ, e'⟩ := chain_geo hx hT hF hA wA zA wz sz wf
  rw [e', ← hg]
  have o : G.Adj w z := (hT A hA).isClique wA zA wz
  have fr : Polygon.Frame (nx x w) (nx x f) (nx x y) := ReflectedRepairs.frame_of (pos_of hx) wf wy fy
  have fr' : Polygon.Frame (nx x w) (nx x z) (nx x y') := ReflectedRepairs.frame_of (pos_of hx) o wy' zy'
  have a1 := (coords_of fr (nx_norm hx.ne_zero z) (nx_zero (hx.orth _ _ o))).2
  have a2 := (coords_of fr' (nx_norm hx.ne_zero y) (nx_zero (hx.orth _ _ wy))).2
  have sb : sin β ^ 2 = 1 - t := by
    rw [Real.sin_sq, hβ, e, real_inner_comm (nx x f)]; rw [real_inner_comm (nx x z) (nx x y)] at a1; linarith
  have h0 : 0 ≤ 2040000 * gF (cos (2 * g) ^ 2) + H8 s β := add_nonneg (by unfold gF; positivity) (H8_nonneg s β)
  unfold leafLow
  simp only
  generalize cnt _ SB = j
  cases hc : (Nat.blt j 147 && decide (((Sc : ℤ) - b.1) * 10 ^ 30 ≤ SB.getD j 0 ^ 2 * Sc))
  · simpa using h0
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at hc
  rw [cond_true]
  exact leaf_ge hc.1 hf g0 g1 b0 (beta_step hc.1 (by have := hb.1; push_cast; linarith) b1 sb hc.2)

end ExcludedRows
