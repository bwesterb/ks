import WindingNumber.Winding
import WindingNumber.Switch.GenericMain

/-! Section 2: a pole perpendicular to no ray. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches
set_option linter.unusedSectionVars false

namespace WindingNumber

/-- **The azimuth** of the ray of `y`, in full turns: the angle of the horizontal projection of the vector on the side of the pole. -/
noncomputable def azimuth (p a b y : E) : ℝ := Complex.arg (proj p a b y) / (2 * Real.pi)

variable {V : Type} {x : V → E} {G : SimpleGraph V} {T : Finset (Finset V)} {m : Finset V → ℕ} {p a b : E} {L : List (List V)}

theorem turnFrac_azimuth (p a b : E) (x : V → E) (u w : V) :
    turnFrac (fun u => azimuth p a b (x u)) u w = turn p a b (x u) (x w) / (2 * Real.pi) := by
  have := Real.two_pi_pos
  unfold turnFrac turn azimuth
  rw [toIcoMod_eq_fract_mul, ← sub_div]; field_simp

/-- `(θ - 90°)/90°` is four times the turn, minus one. -/
theorem edgePrice_turnFrac (p a b : E) (x : V → E) (u w : V) :
    edgePrice p a b (x u) (x w) = 4 * turnFrac (fun u => azimuth p a b (x u)) u w - 1 := by
  have := Real.pi_pos
  rw [turnFrac_azimuth]; unfold edgePrice; field_simp; ring

/-- A step between perpendicular rays turns by more than a quarter and less than three quarters of a circle. -/
theorem quarter_turn (hp : p ≠ 0) (X : Axes p a b) {u w : V} (hu : ⟪p, x u⟫_ℝ ≠ 0) (hw : ⟪p, x w⟫_ℝ ≠ 0) (o : ⟪x u, x w⟫_ℝ = 0) :
    1 / 4 < turnFrac (fun u => azimuth p a b (x u)) u w ∧ turnFrac (fun u => azimuth p a b (x u)) u w < 3 / 4 := by
  obtain ⟨-, h1, h2, -⟩ := edgePrice_eq hp X hu hw o
  rw [edgePrice_turnFrac] at h1 h2
  constructor <;> linarith

theorem total_length [Fintype V] (L : List (List V)) : total (fun _ _ => (1 : ℝ)) L = ∑ u, (ringVisits L u : ℝ) := by
  rw [← sum_ringVisits (fun _ => (1 : ℝ)) L]; simp

/-- **Four times the winding = price + visits.** -/
theorem price_winding [Fintype V] (p a b : E) (x : V → E) (L : List (List V)) :
    (L.map (ringPrice x p a b)).sum + ∑ u, (ringVisits L u : ℝ) = 4 * (L.map (winding fun u => azimuth p a b (x u))).sum := by
  rw [← total_length]
  change total (fun u w => edgePrice p a b (x u) (x w)) L + _ = 4 * total (turnFrac fun u => azimuth p a b (x u)) L
  rw [← total_add]
  have : ∀ L : List (List V), total (fun u w => 4 * turnFrac (fun u => azimuth p a b (x u)) u w) L =
      4 * total (turnFrac fun u => azimuth p a b (x u)) L := by
    intro L; unfold total along
    simp only [List.sum_map_mul_left]
  rw [← this]
  congr 1; funext u w; rw [edgePrice_turnFrac]; ring

/-- **The winding from the quadrants**: number the quadrants 0 to 3; a ring crosses from a higher to a lower number as often as it winds. -/
theorem winding_quadrants (orth : ∀ u w, G.Adj u w → ⟪x u, x w⟫_ℝ = 0) (hp : p ≠ 0) (pole : ∀ u, ⟪p, x u⟫_ℝ ≠ 0) (X : Axes p a b)
    (hL : ∀ C ∈ L, IsRing G C) : (L.map (winding fun u => azimuth p a b (x u))).sum = (total (crossing fun u => (colour x p a b u).val) L : ℤ) := by
  change total (turnFrac fun u => azimuth p a b (x u)) L = _
  rw [total_cast, ← add_zero (total (fun u w => ((crossing (fun u => (colour x p a b u).val) u w : ℤ) : ℝ)) L),
    ← total_diff (fun u => (((colour x p a b u).val : ℝ) + phase p a b (x u)) / 4) L, ← total_add]
  refine total_congr hL fun u w h => ?_
  have e := (edgePrice_eq hp X (pole u) (pole w) (orth u w h)).1
  rw [edgePrice_turnFrac] at e
  have v : ∀ i j : ZMod 4, ((j - i).val : ℤ) = j.val - i.val + if j.val < i.val then 4 else 0 := by decide
  have v : ((colour x p a b w - colour x p a b u).val : ℝ) = (colour x p a b w).val - (colour x p a b u).val +
      if (colour x p a b w).val < (colour x p a b u).val then 4 else 0 := by
    have := v (colour x p a b u) (colour x p a b w)
    split_ifs at this ⊢ <;> exact_mod_cast this
  change _ = ((colour x p a b w - colour x p a b u).val : ℝ) - 1 + _ - _ at e
  rw [v] at e
  unfold crossing
  split_ifs at e ⊢ <;> push_cast <;> linarith

variable [Fintype V]

/-- **Section 2.**  `T` is a list of bases (triangles of `G`, and joined rays of `G` are perpendicular), `m` gives them multiplicities, the bases
with `m t ≠ 0` have no colouring; the pole `p` is perpendicular to no ray.  With `W = ∑ m t` and `r u` the number of bases through `u`:
there is a list of simple rings that visits every `u` at least `r u` times, with
(1) total winding at most `W - 1`, and (2) total price plus number of excess visits at most `W - 4`. -/
theorem pole_cover (orth : ∀ u w, G.Adj u w → ⟪x u, x w⟫_ℝ = 0) (bases : ∀ t ∈ T, G.IsNClique 3 t)
    (unc : GraphUncolourable G {t ∈ T | m t ≠ 0}) (hp : p ≠ 0) (pole : ∀ u, ⟪p, x u⟫_ℝ ≠ 0) (X : Axes p a b) :
    ∃ L : List (List V), RingCover G (weighted T m) L ∧
      (L.map (winding fun u => azimuth p a b (x u))).sum ≤ (∑ t ∈ T, m t : ℕ) - 1 ∧
      (L.map (ringPrice x p a b)).sum + ∑ u, ((ringVisits L u : ℝ) - weighted T m u) ≤ (∑ t ∈ T, m t : ℕ) - 4 := by
  have hα : ∀ u w, G.Adj u w → turnFrac (fun u => azimuth p a b (x u)) u w ≠ 0 := fun u w h => by
    have := (quarter_turn hp X (pole u) (pole w) (orth u w h)).1; linarith
  obtain ⟨L, h, s, h1, -, -, h2⟩ := list_bound (G := G) (T := T) (m := m) (fun t ht => ⟨(bases t ht).1, by rw [(bases t ht).2]; norm_num⟩)
    (fun u w _ => crossing_nonneg (fun u => Int.fract (azimuth p a b (x u))) u w) (fract_cost hα)
  have h2 := h2 unc
  have w1 : (L.map (winding fun u => azimuth p a b (x u))).sum ≤ (∑ t ∈ T, m t : ℕ) - 1 := by
    change total (turnFrac fun u => azimuth p a b (x u)) L ≤ _
    rw [total_winding]; exact_mod_cast h2
  refine ⟨L, h1, w1, ?_⟩
  have e := price_winding p a b x L
  have e2 : ∑ u, (weighted T m u : ℝ) = 3 * (∑ t ∈ T, m t : ℕ) := by
    have : ∑ u, weighted T m u = 3 * ∑ t ∈ T, m t := by
      rw [weighted_univ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t ht => by rw [(bases t ht).2, mul_comm]
    exact_mod_cast this
  rw [Finset.sum_sub_distrib, e2]; linarith

/-- **The explicit colouring.**  The list may have colourings.  If every cover winds more than `W - 1` times, there are integers `h`, `s ≥ 0`, with
`h w + s w ≤ h u` plus one if the step `u → w` crosses the cut at azimuth 0, such that the rays with `s > 0` are pairwise not joined and meet every base with
`m t ≠ 0`. -/
theorem pole_witness (orth : ∀ u w, G.Adj u w → ⟪x u, x w⟫_ℝ = 0) (bases : ∀ t ∈ T, G.IsNClique 3 t)
    (hp : p ≠ 0) (pole : ∀ u, ⟪p, x u⟫_ℝ ≠ 0) (X : Axes p a b)
    (big : ∀ L : List (List V), RingCover G (weighted T m) L →
      ((∑ t ∈ T, m t : ℕ) : ℝ) - 1 < (L.map (winding fun u => azimuth p a b (x u))).sum) :
    ∃ h s : V → ℤ, IsPotential G (crossing fun u => Int.fract (azimuth p a b (x u))) h s ∧
      G.IsIndepSet {u | 0 < s u} ∧ ∀ t ∈ T, m t ≠ 0 → ∃ u ∈ t, 0 < s u := by
  have hα : ∀ u w, G.Adj u w → turnFrac (fun u => azimuth p a b (x u)) u w ≠ 0 := fun u w h => by
    have := (quarter_turn hp X (pole u) (pole w) (orth u w h)).1; linarith
  have hT : ∀ t ∈ T, G.IsClique t ∧ 2 ≤ t.card := fun t ht => ⟨(bases t ht).1, by rw [(bases t ht).2]; norm_num⟩
  obtain ⟨L, h, s, h1, h2, h3, -⟩ := list_bound (G := G) (T := T) (m := m) hT
    (fun u w _ => crossing_nonneg (fun u => Int.fract (azimuth p a b (x u))) u w) (fract_cost hα)
  have b : ((∑ t ∈ T, m t : ℕ) : ℝ) - 1 < total (turnFrac fun u => azimuth p a b (x u)) L := big L h1
  rw [total_winding, h3] at b
  exact ⟨h, s, h2, dual_colours hT (fract_cost hα) h2 (by exact_mod_cast b)⟩

end WindingNumber
