import TwoTerminals.Classes

/-!
# Two prescribed rays and at most four bases: the upper bounds (027f)
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)
open SevenApart (nn nn_norm nn_sq Uncolourable)

namespace TwoTerminals

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {a b : V}

theorem absCos_eq (u w : E) : absCos u w = |⟪nn u, nn w⟫_ℝ| := by rw [absCos, ← nn_sq, Real.sqrt_sq_eq_abs]

theorem inner_ne_of_pos (h : 0 < absCos (x a) (x b)) : ⟪x a, x b⟫_ℝ ≠ 0 := fun h0 => by
  unfold absCos cosSq at h; rw [h0] at h; norm_num at h

/-- Two different rays: `|cos| < 1`. -/
theorem absCos_lt_one (hx : IsRays x) (hab : a ≠ b) : absCos (x a) (x b) < 1 := by
  have h1 := nn_norm (hx.ne_zero a)
  have h2 := nn_norm (hx.ne_zero b)
  rw [absCos_eq]
  have := abs_real_inner_le_norm (nn (x a)) (nn (x b))
  rw [h1, h2, mul_one] at this
  refine lt_of_le_of_ne this fun h => ?_
  have par : ∃ r : ℝ, x b = r • x a := by
    have key : ∀ ε : ℝ, nn (x b) = ε • nn (x a) → ∃ r : ℝ, x b = r • x a := fun ε h => by
      refine ⟨‖x b‖ * (ε * ‖x a‖⁻¹), ?_⟩
      calc x b = ‖x b‖ • nn (x b) := by
            unfold nn; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hx.ne_zero b)), one_smul]
        _ = _ := by rw [h]; unfold nn; rw [smul_smul, smul_smul, mul_assoc]
    rcases abs_cases ⟪nn (x a), nn (x b)⟫_ℝ with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] at h
    · exact key 1 (by rw [one_smul]; exact ((inner_eq_one_iff_of_norm_eq_one h1 h2).1 h).symm)
    · refine key (-1) ?_
      have : ⟪nn (x a), -nn (x b)⟫_ℝ = 1 := by rw [inner_neg_right]; exact h
      have := (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) h1 (by rw [norm_neg]; exact h2)).1 this
      rw [this, smul_neg, neg_smul, one_smul, neg_neg]
  obtain ⟨r, hr⟩ := par
  exact hx.not_parallel a b hab r hr

/-- What a pair that does not extend over at most four bases implies: a blocked configuration. -/
theorem blk_of (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hab : ⟪x a, x b⟫_ℝ ≠ 0) (h4 : F.card ≤ 4) (hE : ¬Extends x a b F) :
    ∃ k C z u, k + 1 ≤ F.card ∧ Blk k C z u ∧ u 0 = nn (x a) ∧ u 1 = nn (x b) := by
  obtain ⟨k, σ, t, h0, h1, h, ⟨h2, C, z, hB⟩ | ⟨h5, -⟩⟩ := outcome hx hF hab hE
  · exact ⟨k, C, z, _, h2, hB, by rw [h0], by rw [h1]⟩
  · have := h.card; omega

/-- **At most one base**: two rays that are not at a right angle can both be 1. -/
theorem one_base (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h1 : F.card ≤ 1) (h : 0 < absCos (x a) (x b)) : Extends x a b F := by
  by_contra hE
  obtain ⟨k, C, z, u, hk, hB, -⟩ := blk_of hx hF (inner_ne_of_pos h) (by omega) hE
  obtain rfl : k = 0 := by omega
  exact hB.no_zero

/-- **At most two bases**: `|cos| > 1/3` is enough. -/
theorem two_bases (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h2 : F.card ≤ 2) (h : 1 / 3 < absCos (x a) (x b)) : Extends x a b F := by
  by_contra hE
  have h0 := inner_ne_of_pos (x := x) (a := a) (b := b) (by linarith)
  obtain ⟨k, C, z, u, hk, hB, e0, e1⟩ := blk_of hx hF h0 (by omega) hE
  rw [absCos_eq, ← e0, ← e1] at h
  have := (hB.bounds fun h' => by rw [h'] at h; norm_num at h).2.1 (by omega)
  linarith

/-- **At most three bases**: `|cos| > 1/√5` is enough. -/
theorem three_bases (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h3 : F.card ≤ 3) (h : 1 / √5 < absCos (x a) (x b)) : Extends x a b F := by
  by_contra hE
  have s5 : 0 < 1 / √5 := by positivity
  have h0 := inner_ne_of_pos (x := x) (a := a) (b := b) (by linarith)
  obtain ⟨k, C, z, u, hk, hB, e0, e1⟩ := blk_of hx hF h0 (by omega) hE
  rw [absCos_eq, ← e0, ← e1] at h
  have := (hB.bounds fun h' => by rw [h', abs_zero] at h; linarith).2.2.1 (by omega)
  have h' := pow_lt_pow_left₀ h s5.le (two_ne_zero)
  rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num)] at h'
  linarith

/-- **At most four bases**: `|cos| > p₄ = 0.55787…` is enough. -/
theorem four_bases (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h4 : F.card ≤ 4) (hab : a ≠ b) (h : p4 < absCos (x a) (x b)) :
    Extends x a b F := by
  by_contra hE
  have l := p4_low
  have h0 := inner_ne_of_pos (x := x) (a := a) (b := b) (by linarith)
  obtain ⟨k, C, z, u, hk, hB, e0, e1⟩ := blk_of hx hF h0 h4 hE
  have h1 := absCos_lt_one hx hab
  rw [absCos_eq, ← e0, ← e1] at h h1
  rcases (hB.bounds fun h' => by rw [h', abs_zero] at h; linarith).2.2.2 (by omega) with h2 | ⟨t, t0, t1, ht⟩
  · linarith
  · have := HH_lt (by linarith) h h1 t0 t1
    linarith [p4_root.1 t t0 t1]

open Classical in
/-- In a list without a colouring: a bound for `|cos|` that is enough for `m` bases holds for every pair missed together by at most `m`. -/
theorem pair_le (hF : ∀ t ∈ F, IsBase x t) (hU : Uncolourable x F) {m : ℕ} {p : ℝ}
    (hm : ∀ G : Finset (Finset V), (∀ t ∈ G, IsBase x t) → G.card ≤ m → p < absCos (x a) (x b) → Extends x a b G)
    (h : {t ∈ F | a ∉ t ∧ b ∉ t}.card ≤ m) : absCos (x a) (x b) ≤ p := by
  by_contra hcon
  obtain ⟨c, c1, ca, cb, c2⟩ := hm {t ∈ F | a ∉ t ∧ b ∉ t} (fun t ht => hF t (Finset.mem_filter.1 ht).1) h (not_le.1 hcon)
  obtain ⟨t, ht, h'⟩ := hU c c1
  by_cases h1 : a ∈ t
  · exact h' a h1 ca
  by_cases h2 : b ∈ t
  · exact h' b h2 cb
  obtain ⟨y, y1, y2⟩ := c2 t (Finset.mem_filter.2 ⟨ht, h1, h2⟩)
  exact h' y y1 y2

open Classical in
/-- **Uncolourable lists**: two rays missed together by at most one, two, three, four bases. -/
theorem uncolourable_pairs (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hU : Uncolourable x F) (hab : a ≠ b) :
    ({t ∈ F | a ∉ t ∧ b ∉ t}.card ≤ 1 → absCos (x a) (x b) = 0) ∧ ({t ∈ F | a ∉ t ∧ b ∉ t}.card ≤ 2 → absCos (x a) (x b) ≤ 1 / 3) ∧
      ({t ∈ F | a ∉ t ∧ b ∉ t}.card ≤ 3 → absCos (x a) (x b) ≤ 1 / √5) ∧ ({t ∈ F | a ∉ t ∧ b ∉ t}.card ≤ 4 → absCos (x a) (x b) ≤ p4) :=
  ⟨fun h => le_antisymm (pair_le hF hU (fun _ hG hc hp => one_base hx hG hc hp) h) (Real.sqrt_nonneg _),
    pair_le hF hU fun _ hG hc hp => two_bases hx hG hc hp, pair_le hF hU fun _ hG hc hp => three_bases hx hG hc hp,
    pair_le hF hU fun _ hG hc hp => four_bases hx hG hc hab hp⟩

end TwoTerminals
