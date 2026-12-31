import FiveBowties.Shape

/-! # Compatible choices in two planes (section 5)

Slopes: opposite mates have slopes `s` and `-1/s`, two mates in different planes are at a right angle when `s s' = -c`, `0 < c < 1`.  The text walks along the
paths of these conflicts.  Here the choice is made at once: a slope `s` with `1 ≤ |s|` in every wing, except where the walk from a prescribed slope `a`
(`a, a/c, a/c², …`, in the two planes in turn) decides. -/

open scoped InnerProductSpace
open TriangleRules LinkedWings

namespace FiveBowties

variable {c a b : ℝ}

/-- `s` is `a / cⁿ` or `b / cⁿ` with `n = e, e+2, e+4, …`. -/
def Walk (c a b : ℝ) (e : ℕ) (s : ℝ) : Prop := ∃ k : ℕ, s * c ^ (2 * k + e) = a ∨ s * c ^ (2 * k + e) = b

/-- The slopes that may be chosen in the plane `e` (`0`: the plane with the prescribed slopes, `1`: the other one). -/
def Pick (c a b : ℝ) (e : ℕ) (s : ℝ) : Prop := Walk c a b e s ∨ (1 ≤ |s| ∧ ¬Walk c a b e (-1 / s))

theorem opp_opp {s : ℝ} (hs : s ≠ 0) : -1 / (-1 / s) = s := by field_simp

/-- Every wing has a slope that may be chosen. -/
theorem pick_or (e : ℕ) {s : ℝ} (hs : s ≠ 0) : Pick c a b e s ∨ Pick c a b e (-1 / s) := by
  by_cases h1 : Walk c a b e s
  · exact Or.inl (Or.inl h1)
  by_cases h2 : Walk c a b e (-1 / s)
  · exact Or.inr (Or.inl h2)
  by_cases h : 1 ≤ |s|
  · exact Or.inl (Or.inr ⟨h, h2⟩)
  · refine Or.inr (Or.inr ⟨?_, by rwa [opp_opp hs]⟩)
    push Not at h
    rw [abs_div, abs_neg, abs_one, le_div_iff₀ (abs_pos.2 hs)]; linarith

/-- Two walks meet with a negative product only if `a b = -cⁿ`. -/
theorem walk_walk (c0 : 0 < c) (c1 : c < 1) (a0 : a ≠ 0) (b0 : b ≠ 0) (hab : ¬(-1 ≤ a * b ∧ a * b < 0)) {e f n : ℕ} {s s' : ℝ}
    (h : Walk c a b e s) (h' : Walk c a b f s') (k : s * s' = -c ^ n) : False := by
  obtain ⟨i, h⟩ := h
  obtain ⟨j, h'⟩ := h'
  have pr : (s * c ^ (2 * i + e)) * (s' * c ^ (2 * j + f)) = -c ^ (n + (2 * i + e) + (2 * j + f)) := by
    rw [pow_add, pow_add]; linear_combination (c ^ (2 * i + e) * c ^ (2 * j + f)) * k
  have pos : 0 < c ^ (n + (2 * i + e) + (2 * j + f)) := by positivity
  have le : c ^ (n + (2 * i + e) + (2 * j + f)) ≤ 1 := pow_le_one₀ c0.le c1.le
  rcases h with h | h <;> rcases h' with h' | h' <;> rw [h, h'] at pr
  · nlinarith [mul_self_pos.2 a0]
  · exact hab ⟨by linarith, by linarith⟩
  · exact hab ⟨by linarith, by linarith⟩
  · nlinarith [mul_self_pos.2 b0]

/-- Where the walk decides, the opposite slope may not be chosen. -/
theorem pick_unique (c0 : 0 < c) (c1 : c < 1) (a0 : a ≠ 0) (b0 : b ≠ 0) (hab : ¬(-1 ≤ a * b ∧ a * b < 0)) {e : ℕ} {s : ℝ} (hs : s ≠ 0)
    (h : Walk c a b e s) : ¬Pick c a b e (-1 / s) := by
  rintro (h' | ⟨-, h'⟩)
  · exact walk_walk c0 c1 a0 b0 hab (n := 0) h h' (by field_simp)
  · exact h' (by rwa [opp_opp hs])

/-- **No conflict** between slopes that may be chosen in the two planes. -/
theorem pick_compatible (c0 : 0 < c) (c1 : c < 1) (a0 : a ≠ 0) (b0 : b ≠ 0) (hab : ¬(-1 ≤ a * b ∧ a * b < 0)) {s s' : ℝ}
    (h : Pick c a b 0 s) (h' : Pick c a b 1 s') : s * s' ≠ -c := by
  intro k
  have s0 : s ≠ 0 := by rintro rfl; simp at k; linarith
  have s0' : s' ≠ 0 := by rintro rfl; simp at k; linarith
  rcases h with h | ⟨h1, h2⟩ <;> rcases h' with h' | ⟨h1', h2'⟩
  · exact walk_walk c0 c1 a0 b0 hab (n := 1) h h' (by simpa using k)
  · obtain ⟨i, h⟩ := h
    have e : -1 / s' * c = s := by field_simp; linarith
    refine h2' ⟨i, ?_⟩
    rw [show -1 / s' * c ^ (2 * i + 1) = (-1 / s' * c) * c ^ (2 * i + 0) by ring, e]; exact h
  · obtain ⟨i, h'⟩ := h'
    have e : -1 / s * c = s' := by field_simp; linarith
    refine h2 ⟨i + 1, ?_⟩
    rw [show -1 / s * c ^ (2 * (i + 1) + 0) = (-1 / s * c) * c ^ (2 * i + 1) by ring, e]; exact h'
  · have : 1 ≤ |s * s'| := by rw [abs_mul]; nlinarith
    rw [k, abs_neg, abs_of_pos c0] at this; linarith

/-- **Compatible choices in the planes at a right angle to `p` and to `q`.**  `g` is the intersection of the planes, `a i s` and `b j s` are the mates in the two
planes, none of them along `g`.  Two mates in the first plane may be prescribed, `a i₁ s₁` and `a i₂ s₂` (possibly the same), unless `q` is `Between` them. -/
theorem choose_two {A B : Type} {p q g : E} (pq : ⟪p, q⟫_ℝ ≠ 0) (dpq : Differ p q) (g0 : g ≠ 0) (gp : ⟪g, p⟫_ℝ = 0) (gq : ⟪g, q⟫_ℝ = 0)
    {a : A → Bool → E} {b : B → Bool → E} (ha : ∀ i s, ⟪p, a i s⟫_ℝ = 0) (hb : ∀ j s, ⟪q, b j s⟫_ℝ = 0) (ga : ∀ i s, Differ g (a i s))
    (gb : ∀ j s, Differ g (b j s)) (oa : ∀ i s, ⟪a i s, a i (!s)⟫_ℝ = 0) (ob : ∀ j s, ⟪b j s, b j (!s)⟫_ℝ = 0) {i₁ i₂ : A} {s₁ s₂ : Bool}
    (hne : ⟪a i₁ s₁, a i₂ s₂⟫_ℝ ≠ 0) (hn : ¬Between (a i₁ s₁) (a i₂ s₂) q g) :
    ∃ (f : A → Bool) (h : B → Bool), f i₁ = s₁ ∧ f i₂ = s₂ ∧ ∀ i j, ⟪a i (f i), b j (h j)⟫_ℝ ≠ 0 := by
  have p0 : p ≠ 0 := by rintro rfl; simp at pq
  obtain ⟨F, r, s, r0, s0, eg, ep⟩ := frame_two g0 p0 gp
  have o := orthonormal_iff_ite.1 F.orthonormal
  have g1 : ⟪F 0, g⟫_ℝ = r := by rw [eg, real_inner_smul_right, o]; simp
  have g2 : ⟪F 1, g⟫_ℝ = 0 := by rw [eg, real_inner_smul_right, o]; simp
  have g3 : ⟪F 2, g⟫_ℝ = 0 := by rw [eg, real_inner_smul_right, o]; simp
  have c1 : ⟪F 0, p⟫_ℝ = 0 := by rw [ep, real_inner_smul_right, o]; simp
  have c2 : ⟪F 1, p⟫_ℝ = s := by rw [ep, real_inner_smul_right, o]; simp
  have c3 : ⟪F 2, p⟫_ℝ = 0 := by rw [ep, real_inner_smul_right, o]; simp
  have q0 : ⟪F 0, q⟫_ℝ = 0 := by rw [inner3 F, g1, g2, g3] at gq; simpa [r0] using gq
  have q1 : ⟪F 1, q⟫_ℝ ≠ 0 := fun h => pq (by rw [inner3 F, c1, c2, c3, h]; simp)
  have q2 : ⟪F 2, q⟫_ℝ ≠ 0 := fun h => by
    refine dpq (⟪F 1, q⟫_ℝ / s) ?_
    rw [ep, smul_smul, div_mul_cancel₀ _ s0]
    exact on_axis (i := 1) (by intro j; fin_cases j <;> simp [h, q0])
  have off : ∀ {w : E}, Differ g w → ⟪F 1, w⟫_ℝ = 0 → ⟪F 2, w⟫_ℝ ≠ 0 := fun {w} hd h h' => by
    refine hd (⟪F 0, w⟫_ℝ / r) ?_
    rw [eg, smul_smul, div_mul_cancel₀ _ r0]
    exact on_axis (i := 0) (by intro j; fin_cases j <;> simp [h, h'])
  have a1 : ∀ i s, ⟪F 1, a i s⟫_ℝ = 0 := fun i t => by have := ha i t; rw [inner3 F, c1, c2, c3] at this; simpa [s0] using this
  have a2 : ∀ i s, ⟪F 2, a i s⟫_ℝ ≠ 0 := fun i t => off (ga i t) (a1 i t)
  have b1 : ∀ i s, ⟪F 1, b i s⟫_ℝ = -(⟪F 2, q⟫_ℝ * ⟪F 2, b i s⟫_ℝ) / ⟪F 1, q⟫_ℝ := fun i t => by
    have := hb i t; rw [inner3 F, q0] at this
    rw [eq_div_iff q1]; linear_combination this
  have b2 : ∀ i s, ⟪F 2, b i s⟫_ℝ ≠ 0 := fun i t h => off (gb i t) (by rw [b1, h]; simp) h
  -- the absolute overlap of `p` and `q`
  have npos : 0 < ⟪F 1, q⟫_ℝ ^ 2 + ⟪F 2, q⟫_ℝ ^ 2 := by positivity
  obtain ⟨c, c0, cc⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 2 * (⟪F 1, q⟫_ℝ ^ 2 + ⟪F 2, q⟫_ℝ ^ 2) = ⟪F 1, q⟫_ℝ ^ 2 :=
    ⟨√(⟪F 1, q⟫_ℝ ^ 2 / (⟪F 1, q⟫_ℝ ^ 2 + ⟪F 2, q⟫_ℝ ^ 2)), by positivity, by rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ npos.ne']⟩
  have c1' : c < 1 := by
    by_contra h; push Not at h
    have : 0 < ⟪F 2, q⟫_ℝ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ h : 1 ≤ c ^ 2) npos.le]
  -- slopes
  let σ : A → Bool → ℝ := fun i s => ⟪F 0, a i s⟫_ℝ / ⟪F 2, a i s⟫_ℝ
  let τ : B → Bool → ℝ := fun j s => c * ⟪F 0, b j s⟫_ℝ / ⟪F 2, b j s⟫_ℝ
  have ea : ∀ i s, ⟪F 0, a i s⟫_ℝ = σ i s * ⟪F 2, a i s⟫_ℝ := fun i s => (div_mul_cancel₀ _ (a2 i s)).symm
  have eb : ∀ i s, c * ⟪F 0, b i s⟫_ℝ = τ i s * ⟪F 2, b i s⟫_ℝ := fun i s => (div_mul_cancel₀ _ (b2 i s)).symm
  clear_value σ τ
  have σσ : ∀ i s, σ i s * σ i (!s) = -1 := fun i s => by
    have := oa i s; rw [inner3 F, a1, a1, ea, ea] at this
    refine mul_right_cancel₀ (mul_ne_zero (a2 i s) (a2 i (!s))) ?_; linear_combination this
  have ττ : ∀ i s, τ i s * τ i (!s) = -1 := fun i s => by
    have := ob i s; rw [inner3 F, b1, b1] at this
    have h1 := eb i s; have h2 := eb i (!s)
    refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 q1) (mul_ne_zero (b2 i s) (b2 i (!s)))) ?_
    field_simp at this
    linear_combination (-⟪F 1, q⟫_ℝ ^ 2 * τ i (!s) * ⟪F 2, b i (!s)⟫_ℝ) * h1 - (⟪F 1, q⟫_ℝ ^ 2 * c * ⟪F 0, b i s⟫_ℝ) * h2 +
      c ^ 2 * this - ⟪F 2, b i s⟫_ℝ * ⟪F 2, b i (!s)⟫_ℝ * cc
  have ne0 : ∀ {y z : ℝ}, y * z = -1 → y ≠ 0 := fun h h' => by rw [h', zero_mul] at h; norm_num at h
  have op : ∀ {y z : ℝ}, y * z = -1 → z = -1 / y := fun h => by rw [eq_div_iff (ne0 h)]; linarith
  have bad : ¬(-1 ≤ σ i₁ s₁ * σ i₂ s₂ ∧ σ i₁ s₁ * σ i₂ s₂ < 0) := by
    rintro ⟨h1, h2⟩
    have k : ⟪a i₁ s₁, a i₂ s₂⟫_ℝ = ⟪F 2, a i₁ s₁⟫_ℝ * ⟪F 2, a i₂ s₂⟫_ℝ * (1 + σ i₁ s₁ * σ i₂ s₂) := by rw [inner3 F, a1, a1, ea, ea]; ring
    have k1 : 0 < 1 + σ i₁ s₁ * σ i₂ s₂ := by
      rcases h1.lt_or_eq with h | h
      · linarith
      · exact absurd (by rw [k, ← h]; ring) hne
    have sq : 0 < (⟪F 2, a i₁ s₁⟫_ℝ * ⟪F 2, a i₂ s₂⟫_ℝ) ^ 2 := by have := a2 i₁ s₁; have := a2 i₂ s₂; positivity
    refine hn ⟨?_, ?_⟩
    · rw [k, inner3 F (a i₁ s₁) q, inner3 F (a i₂ s₂) q, a1, a1, q0]
      have : 0 < (⟪F 2, a i₁ s₁⟫_ℝ * ⟪F 2, a i₂ s₂⟫_ℝ) ^ 2 * ⟪F 2, q⟫_ℝ ^ 2 * (1 + σ i₁ s₁ * σ i₂ s₂) := by positivity
      linarith
    · rw [k, inner3 F (a i₁ s₁) g, inner3 F (a i₂ s₂) g, g1, g2, g3, ea, ea]
      have : 0 < (⟪F 2, a i₁ s₁⟫_ℝ * ⟪F 2, a i₂ s₂⟫_ℝ) ^ 2 * r ^ 2 * (1 + σ i₁ s₁ * σ i₂ s₂) * -(σ i₁ s₁ * σ i₂ s₂) :=
        mul_pos (by positivity) (by linarith)
      linarith
  have x0 := ne0 (σσ i₁ s₁); have y0 := ne0 (σσ i₂ s₂)
  have fa : ∀ i, ∃ s, Pick c (σ i₁ s₁) (σ i₂ s₂) 0 (σ i s) := fun i => by
    rcases pick_or (c := c) (a := σ i₁ s₁) (b := σ i₂ s₂) 0 (ne0 (σσ i false)) with h | h
    · exact ⟨_, h⟩
    · exact ⟨true, by rw [← op (σσ i false)] at h; exact h⟩
  have fb : ∀ i, ∃ s, Pick c (σ i₁ s₁) (σ i₂ s₂) 1 (τ i s) := fun i => by
    rcases pick_or (c := c) (a := σ i₁ s₁) (b := σ i₂ s₂) 1 (ne0 (ττ i false)) with h | h
    · exact ⟨_, h⟩
    · exact ⟨true, by rw [← op (ττ i false)] at h; exact h⟩
  choose f hf using fa
  choose h hh using fb
  have fixed : ∀ i s, Walk c (σ i₁ s₁) (σ i₂ s₂) 0 (σ i s) → f i = s := fun i s hw => by
    by_contra hne
    have e : f i = !s := by revert hne; cases f i <;> cases s <;> simp
    have := hf i; rw [e, op (σσ i s)] at this
    exact pick_unique c0 c1' x0 y0 bad (ne0 (σσ i s)) hw this
  refine ⟨f, h, fixed _ _ ⟨0, Or.inl (by simp)⟩, fixed _ _ ⟨0, Or.inr (by simp)⟩, fun i j k => ?_⟩
  refine pick_compatible c0 c1' x0 y0 bad (hf i) (hh j) ?_
  rw [inner3 F, a1, ea] at k
  refine mul_right_cancel₀ (mul_ne_zero (a2 i (f i)) (b2 j (h j))) ?_
  linear_combination c * k - (σ i (f i) * ⟪F 2, a i (f i)⟫_ℝ) * eb j (h j)

end FiveBowties
