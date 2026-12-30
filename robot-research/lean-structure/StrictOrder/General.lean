import StrictOrder.One

/-!
# More general forms

* `productRule`: in dimension `d`, a base of `d` rays of which all but `y`, `y'` are orthogonal to `v`:
  every `u ⟂ y` has `overlap u v = overlap y' v * overlap u y'`.  So an arrow is not only an inequality.
* `pairBound`: two rays that `k` bases touched by `v` do not allow to be both 1 have squared cosine at most
  `h / (1 + h)`, `h = cos (π / (k+1)) ^ (k+1)` (chain bound of math-model 006 for rays; every `k`).
* `oneUntouchedZero`: the theorem on one untouched base for a set of rays in which `v` is always 0.
* `three_roots'` (file `Cases.lean`) holds in every inner product space.
-/

open scoped InnerProductSpace
open TriangleRules Cutting Exchange

namespace StrictOrder

/-- Dimension `d`, real or complex. -/
theorem productRule {𝕜 : Type*} [RCLike 𝕜] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    {ι : Type*} [Fintype ι] {b : ι → F} (hd : Fintype.card ι = Module.finrank 𝕜 F) (b0 : ∀ i, b i ≠ 0)
    (bo : ∀ i j, i ≠ j → ⟪b i, b j⟫_𝕜 = 0) {v u : F} {i j : ι} (hij : i ≠ j)
    (hv : ∀ k, k ≠ i → k ≠ j → ⟪b k, v⟫_𝕜 = 0) (hu : ⟪u, b i⟫_𝕜 = 0) :
    overlap 𝕜 u v = overlap 𝕜 (b j) v * overlap 𝕜 u (b j) := by
  obtain ⟨α, β, e⟩ := in_plane hd b0 bo hij hv
  exact overlap_mul (b0 j) (bo i j hij) e hu

/-- The strict form in dimension `d`: no arrow leads down or back. -/
theorem stepUp {𝕜 : Type*} [RCLike 𝕜] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    {ι : Type*} [Fintype ι] {b : ι → F} (hd : Fintype.card ι = Module.finrank 𝕜 F) (b0 : ∀ i, b i ≠ 0)
    (bo : ∀ i j, i ≠ j → ⟪b i, b j⟫_𝕜 = 0) {v u : F} {i j : ι} (hij : i ≠ j)
    (hv : ∀ k, k ≠ i → k ≠ j → ⟪b k, v⟫_𝕜 = 0) (hu : ⟪u, b i⟫_𝕜 = 0) (hu0 : u ≠ 0)
    (hvi : ∀ r : 𝕜, v ≠ r • b i) (huj : ∀ r : 𝕜, b j ≠ r • u) : overlap 𝕜 u v < overlap 𝕜 (b j) v := by
  obtain ⟨α, β, e⟩ := in_plane hd b0 bo hij hv
  exact step_up (b0 j) hu0 (bo i j hij) e hu hvi huj

variable {V : Type} {x : V → E}

/-- **The chain bound for rays.**  `F` are bases that miss `v`, each with a ray orthogonal to `v`; `r` is not
orthogonal to `v`.  If no assignment with `v` and `r` both 1 has a 1 in all bases of `F`, and `F` has at most
`k` members, then `cos²(r, v) ≤ h / (1 + h)` with `h = cos (π / (k+1)) ^ (k+1)`. -/
theorem pairBound (hx : IsRays x) {v r : V} (F : Finset (Finset V))
    (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t ∧ Touched x v t) (hr : ⟪x r, x v⟫_ℝ ≠ 0) (h : ¬Both x F v r)
    {k : ℕ} (hk : F.card ≤ k) :
    ThreeSquares.cosSq (x r) (x v) ≤
      Real.cos (Real.pi / (k + 1)) ^ (k + 1) / (1 + Real.cos (Real.pi / (k + 1)) ^ (k + 1)) := by
  obtain ⟨L, hL, hL'⟩ := core_finset hx F hF
  have hf := (hL' r hr).resolve_right h
  have nv := norm_pos_iff.2 (hx.ne_zero v)
  have nz : ⟪x r, ‖x v‖⁻¹ • x v⟫_ℝ ≠ 0 := by
    rw [real_inner_smul_right]; exact mul_ne_zero (inv_ne_zero nv.ne') hr
  have h0 : pl (‖x v‖⁻¹ • x v) (x r) ≠ 0 := by
    intro e
    rw [e] at hf
    -- from the point 0 nothing is reached and nothing conflicts
    obtain ⟨p, q, hp, hq, hpq⟩ := hf
    have z : ∀ p, Closed L 0 p → p = 0 := by
      rintro p (h | ⟨j, hj, -⟩)
      · exact h
      · have h1 := hj.le hL
        have h2 := hL.one j
        rw [norm_zero] at h1; linarith
    rw [z p hp, inner_zero_left] at hpq; norm_num at hpq
  have hc : cnt L (pl (‖x v‖⁻¹ • x v) (x r)) F.card ≤ k := by
    refine le_trans ?_ hk
    exact (Finset.card_le_univ _).trans (Fintype.card_fin _).le
  have h1 := chain_bound hL h0 hf hc
  rw [← overlap_real, pl_overlap (hx.ne_zero v) rfl nz]
  set H := Real.cos (Real.pi / (k + 1)) ^ (k + 1)
  have n0 : 0 ≤ ‖pl (‖x v‖⁻¹ • x v) (x r)‖ ^ 2 := by positivity
  have hH : 0 < H := by by_contra hn; push Not at hn; nlinarith
  unfold wt
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

open Classical in
/-- **One untouched base, for sets of rays.**  `v` is 0 in every colouring of the finite set of rays `S`, and
at most one base inside `S` that misses `v` is untouched: then `S` contains at least ten bases that miss `v`. -/
theorem oneUntouchedZero (hx : IsRays x) (S : Finset V) {v : V} (hv : v ∈ S) (h : AlwaysZero x (S : Set V) v)
    (hU : {t ∈ S.powerset | IsBase x t ∧ v ∉ t ∧ ¬Touched x v t}.card ≤ 1) :
    10 ≤ {t ∈ S.powerset | IsBase x t ∧ v ∉ t}.card := by
  refine oneUntouched x v _ hx (fun t ht => (Finset.mem_filter.1 ht).2) (le_trans (Finset.card_le_card ?_) hU) ?_
  · intro t ht
    simp only [Finset.mem_filter] at ht ⊢
    exact ⟨ht.1.1, ht.1.2.1, ht.1.2.2, ht.2⟩
  · intro c hc hvc
    obtain ⟨t, ⟨ht, hS⟩, hm⟩ := (alwaysZero_iff_forces (Finset.mem_coe.2 hv)).1 h c hc hvc
    refine ⟨t, ?_, hm⟩
    have : t ∈ {t ∈ S.powerset | IsBase x t ∧ v ∉ t} :=
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun a ha => hS a ha, ht, fun hvt => hm v hvt hvc⟩
    exact this

end StrictOrder
