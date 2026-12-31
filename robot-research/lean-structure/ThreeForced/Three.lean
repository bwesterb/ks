import ThreeForced.Octant

/-!
# 055d, section 2: three simultaneous winners

`three_winners`: inequality (2) of 055d.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace ThreeForced

open TriangleRules (E)
open StarBases Polygon CapRule Mates PatternRule

theorem frame_flip {a b c : E} (h : Frame a b c) {r s t : ℝ} (hr : r ^ 2 = 1) (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) :
    Frame (r • a) (s • b) (t • c) := by
  have n : ∀ {k : ℝ} {v : E}, k ^ 2 = 1 → ‖v‖ = 1 → ‖k • v‖ = 1 := fun {k v} hk hv => by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, hk, Real.sqrt_one]
  exact ⟨n hr h.na, n hs h.nb, n ht h.nc, by rw [inner_smul_left, inner_smul_right, h.ab]; simp,
    by rw [inner_smul_left, inner_smul_right, h.ac]; simp, by rw [inner_smul_left, inner_smul_right, h.bc]; simp⟩

theorem frame_rot {a b c : E} (h : Frame a b c) : Frame b c a :=
  ⟨h.nb, h.nc, h.na, h.bc, by rw [real_inner_comm]; exact h.ab, by rw [real_inner_comm]; exact h.ac⟩

/-- Inner products with a unit multiple. -/
theorem sq_flip {p v : E} {k : ℝ} (hk : k ^ 2 = 1) : ⟪p, k • v⟫_ℝ ^ 2 = ⟪p, v⟫_ℝ ^ 2 := by
  rw [inner_smul_right, mul_pow, hk, one_mul]

/-- What a win of `y` in a private base means: more than its two mates.  `P`: `y` is private; without it only `|cos| ≥ 1/√3` is used. -/
structure WinSet (y : E) (P : Prop) (W : Set E) : Prop where
  ne : ∀ p ∈ W, ⟪p, y⟫_ℝ ≠ 0
  third : ∀ p ∈ W, ‖p‖ ^ 2 ≤ 3 * ⟪p, y⟫_ℝ ^ 2
  mates : P → ∃ m n, Frame y m n ∧ ∀ p ∈ W, ⟪p, m⟫_ℝ ^ 2 ≤ ⟪p, y⟫_ℝ ^ 2 ∧ ⟪p, n⟫_ℝ ^ 2 ≤ ⟪p, y⟫_ℝ ^ 2

open Classical in
/-- The bound for one third: 180000 or 260000. -/
noncomputable def price (P : Prop) : ℝ := if P then 180000 else 260000

theorem WinSet.flip {y : E} {P : Prop} {W : Set E} (h : WinSet y P W) {k : ℝ} (hk : k ^ 2 = 1) : WinSet (k • y) P W := by
  have k0 : k ≠ 0 := by rintro rfl; norm_num at hk
  refine ⟨fun p hp => ?_, fun p hp => by rw [sq_flip hk]; exact h.third p hp, fun hP => ?_⟩
  · rw [inner_smul_right]; exact mul_ne_zero k0 (h.ne p hp)
  · obtain ⟨m, n, F, hF⟩ := h.mates hP
    have F' := frame_flip F hk (one_pow 2) (one_pow 2)
    rw [one_smul, one_smul] at F'
    exact ⟨m, n, F', fun p hp => by rw [sq_flip hk]; exact hF p hp⟩

/-- One third, for a private or a shared winner. -/
theorem sector_one {a b c y : E} (h : Frame a b c) (hy : ‖y‖ = 1) (ya : ⟪y, a⟫_ℝ = 0) (yb : 0 < ⟪y, b⟫_ℝ) (yc : 0 < ⟪y, c⟫_ℝ)
    {P : Prop} {W : Set E} (hW : WinSet y P W) : 2 * 10 ^ 7 * dir.real {p | p ∈ W ∧ Third a b c p ∧ Up y p} ≤ price P := by
  unfold price
  split_ifs with hP
  · obtain ⟨m, n, F, hF⟩ := hW.mates hP
    exact sector_private h hy ya yb yc F fun p hp => ⟨hp.2.1, hp.2.2, hF p hp.1⟩
  · exact sector_shared h hy ya yb yc fun p hp => hp.2

/-- **(2) of 055d**, all signs normalised. -/
theorem three_pos {e₁ e₂ e₃ y₁ y₂ y₃ : E} (h : Frame e₁ e₂ e₃) (n₁ : ‖y₁‖ = 1) (n₂ : ‖y₂‖ = 1) (n₃ : ‖y₃‖ = 1)
    (z₁ : ⟪y₁, e₁⟫_ℝ = 0) (z₂ : ⟪y₂, e₂⟫_ℝ = 0) (z₃ : ⟪y₃, e₃⟫_ℝ = 0)
    (p12 : 0 < ⟪y₁, e₂⟫_ℝ) (p13 : 0 < ⟪y₁, e₃⟫_ℝ) (p21 : 0 < ⟪y₂, e₁⟫_ℝ) (p23 : 0 < ⟪y₂, e₃⟫_ℝ) (p31 : 0 < ⟪y₃, e₁⟫_ℝ) (p32 : 0 < ⟪y₃, e₂⟫_ℝ)
    (g12 : 1 / 3 < ⟪y₁, y₂⟫_ℝ) (g13 : 1 / 3 < ⟪y₁, y₃⟫_ℝ) (g23 : 1 / 3 < ⟪y₂, y₃⟫_ℝ)
    {P₁ P₂ P₃ : Prop} {W₁ W₂ W₃ : Set E} (h₁ : WinSet y₁ P₁ W₁) (h₂ : WinSet y₂ P₂ W₂) (h₃ : WinSet y₃ P₃ W₃) :
    10 ^ 7 * dir.real (W₁ ∩ W₂ ∩ W₃) ≤ price P₁ + price P₂ + price P₃ := by
  let S₁ : Set E := {p | (p ∈ W₁ ∨ -p ∈ W₁) ∧ Third e₁ e₂ e₃ p ∧ Up y₁ p}
  let S₂ : Set E := {p | (p ∈ W₂ ∨ -p ∈ W₂) ∧ Third e₂ e₃ e₁ p ∧ Up y₂ p}
  let S₃ : Set E := {p | (p ∈ W₃ ∨ -p ∈ W₃) ∧ Third e₃ e₁ e₂ p ∧ Up y₃ p}
  -- both signs of a direction
  have sym : ∀ {y : E} {P : Prop} {W : Set E}, WinSet y P W → WinSet y P {p | p ∈ W ∨ -p ∈ W} := by
    intro y P W hW
    refine ⟨?_, ?_, fun hP => ?_⟩
    · rintro p (hp | hp)
      · exact hW.ne p hp
      · have := hW.ne _ hp; rw [inner_neg_left] at this; exact fun h => this (by rw [h, neg_zero])
    · rintro p (hp | hp)
      · exact hW.third p hp
      · have := hW.third _ hp; rwa [norm_neg, inner_neg_left, neg_sq] at this
    · obtain ⟨m, n, F, hF⟩ := hW.mates hP
      refine ⟨m, n, F, ?_⟩
      rintro p (hp | hp)
      · exact hF p hp
      · have := hF _ hp; simpa only [inner_neg_left, neg_sq] using this
  have b₁ : 2 * 10 ^ 7 * dir.real S₁ ≤ price P₁ := sector_one h n₁ z₁ p12 p13 (sym h₁)
  have b₂ : 2 * 10 ^ 7 * dir.real S₂ ≤ price P₂ := sector_one (frame_rot h) n₂ z₂ p23 p21 (sym h₂)
  have b₃ : 2 * 10 ^ 7 * dir.real S₃ ≤ price P₃ := sector_one (frame_rot (frame_rot h)) n₃ z₃ p31 p32 (sym h₃)
  -- a direction with all three on the positive side
  have pos : ∀ p, Up y₁ p → Up y₂ p → Up y₃ p → (p ∈ W₁ ∨ -p ∈ W₁) → (p ∈ W₂ ∨ -p ∈ W₂) → (p ∈ W₃ ∨ -p ∈ W₃) → p ∈ S₁ ∪ S₂ ∪ S₃ := by
    intro p u₁ u₂ u₃ w₁ w₂ w₃
    have c1 : 0 < ⟪p, e₁⟫_ℝ := coord_pos h n₂ n₃ z₂ z₃ p21 p23 p31 p32 g23 u₂ u₃
    have c2 : 0 < ⟪p, e₂⟫_ℝ := coord_pos (frame_rot h) n₃ n₁ z₃ z₁ p32 p31 p12 p13 (by rwa [real_inner_comm]) u₃ u₁
    have c3 : 0 < ⟪p, e₃⟫_ℝ := coord_pos (frame_rot (frame_rot h)) n₁ n₂ z₁ z₂ p13 p12 p23 p21 g12 u₁ u₂
    rcases le_total ⟪p, e₂⟫_ℝ ⟪p, e₁⟫_ℝ with q1 | q1
    · rcases le_total ⟪p, e₃⟫_ℝ ⟪p, e₁⟫_ℝ with q2 | q2
      · exact Or.inl (Or.inl ⟨w₁, ⟨c1, c2, c3, q1, q2⟩, u₁⟩)
      · exact Or.inr ⟨w₃, ⟨c3, c1, c2, q2, q1.trans q2⟩, u₃⟩
    · rcases le_total ⟪p, e₃⟫_ℝ ⟪p, e₂⟫_ℝ with q2 | q2
      · exact Or.inl (Or.inr ⟨w₂, ⟨c2, c3, c1, q2, q1⟩, u₂⟩)
      · exact Or.inr ⟨w₃, ⟨c3, c1, c2, q1.trans q2, q2⟩, u₃⟩
  have cover : W₁ ∩ W₂ ∩ W₃ ⊆ (S₁ ∪ S₂ ∪ S₃) ∪ {p | -p ∈ S₁ ∪ S₂ ∪ S₃} := by
    rintro p ⟨⟨w₁, w₂⟩, w₃⟩
    have up : ∀ {y : E} {P : Prop} {W : Set E}, WinSet y P W → p ∈ W → Up y p ∨ Up y (-p) := by
      intro y P W hW hp
      have t := hW.third p hp
      rcases (hW.ne p hp).lt_or_gt with h | h
      · exact Or.inr ⟨by rw [inner_neg_left]; linarith, by rwa [norm_neg, inner_neg_left, neg_sq]⟩
      · exact Or.inl ⟨h, t⟩
    -- two winners on different sides
    have mix : ∀ {u v q : E}, ‖u‖ = 1 → ‖v‖ = 1 → 1 / 3 < ⟪u, v⟫_ℝ → Up u q → Up v (-q) → False := by
      intro u v q hu hv huv uq vq
      have h1 : Up (-v) q := by have := Up.neg_iff (y := v) (p := -q) |>.2 vq; rwa [neg_neg] at this
      have := cross_ge hu (by rwa [norm_neg]) uq h1
      rw [inner_neg_right] at this; linarith
    have g21 : 1 / 3 < ⟪y₂, y₁⟫_ℝ := by rwa [real_inner_comm]
    have g31 : 1 / 3 < ⟪y₃, y₁⟫_ℝ := by rwa [real_inner_comm]
    rcases up h₁ w₁ with u₁ | u₁
    · have u₂ : Up y₂ p := (up h₂ w₂).resolve_right fun k => mix n₁ n₂ g12 u₁ k
      have u₃ : Up y₃ p := (up h₃ w₃).resolve_right fun k => mix n₁ n₃ g13 u₁ k
      exact Or.inl (pos p u₁ u₂ u₃ (Or.inl w₁) (Or.inl w₂) (Or.inl w₃))
    · have u₂ : Up y₂ (-p) := (up h₂ w₂).resolve_left fun k => mix n₂ n₁ g21 k u₁
      have u₃ : Up y₃ (-p) := (up h₃ w₃).resolve_left fun k => mix n₃ n₁ g31 k u₁
      exact Or.inr (pos (-p) u₁ u₂ u₃ (Or.inr (by rwa [neg_neg])) (Or.inr (by rwa [neg_neg])) (Or.inr (by rwa [neg_neg])))
  have m1 := (measureReal_mono (μ := dir) cover).trans (measureReal_union_le _ _)
  have m2 : dir.real {p | -p ∈ S₁ ∪ S₂ ∪ S₃} = dir.real (S₁ ∪ S₂ ∪ S₃) := by rw [dir_real, dir_real, sh_neg]
  have m3 := (measureReal_union_le (μ := dir) (S₁ ∪ S₂) S₃).trans (add_le_add_left (measureReal_union_le S₁ S₂) _)
  rw [m2] at m1
  linarith

/-- The sign of a number that is not 0. -/
theorem exists_sign {r : ℝ} (h : r ≠ 0) : ∃ k : ℝ, k ^ 2 = 1 ∧ 0 < k * r := by
  rcases h.lt_or_gt with h | h
  · exact ⟨-1, by norm_num, by linarith⟩
  · exact ⟨1, by norm_num, by linarith⟩

/-- **(2) of 055d.**  `e₁, e₂, e₃` an orthonormal base; `yᵢ` a unit vector at a right angle to `eᵢ`, any two of them with `|cos| > 1/3`; `Wᵢ` a set of
directions at which `yᵢ` wins a base.  All three win with probability at most the sum of the three prices: 0.018 for a private ray, 0.026 for
any other. -/
theorem three_winners {e₁ e₂ e₃ y₁ y₂ y₃ : E} (h : Frame e₁ e₂ e₃) (n₁ : ‖y₁‖ = 1) (n₂ : ‖y₂‖ = 1) (n₃ : ‖y₃‖ = 1)
    (z₁ : ⟪y₁, e₁⟫_ℝ = 0) (z₂ : ⟪y₂, e₂⟫_ℝ = 0) (z₃ : ⟪y₃, e₃⟫_ℝ = 0)
    (g12 : 1 / 3 < |⟪y₁, y₂⟫_ℝ|) (g13 : 1 / 3 < |⟪y₁, y₃⟫_ℝ|) (g23 : 1 / 3 < |⟪y₂, y₃⟫_ℝ|)
    {P₁ P₂ P₃ : Prop} {W₁ W₂ W₃ : Set E} (h₁ : WinSet y₁ P₁ W₁) (h₂ : WinSet y₂ P₂ W₂) (h₃ : WinSet y₃ P₃ W₃) :
    10 ^ 7 * dir.real (W₁ ∩ W₂ ∩ W₃) ≤ price P₁ + price P₂ + price P₃ := by
  have pr : ∀ P, 0 ≤ price P := fun P => by unfold price; split_ifs <;> norm_num
  -- no common direction: nothing to prove
  rcases (W₁ ∩ W₂ ∩ W₃).eq_empty_or_nonempty with he | ⟨p, ⟨hp1, hp2⟩, hp3⟩
  · rw [he, measureReal_empty, mul_zero]; linarith [pr P₁, pr P₂, pr P₃]
  -- the winners point to `p`
  obtain ⟨s₁, q₁, t₁⟩ := exists_sign (h₁.ne p hp1)
  obtain ⟨s₂, q₂, t₂⟩ := exists_sign (h₂.ne p hp2)
  obtain ⟨s₃, q₃, t₃⟩ := exists_sign (h₃.ne p hp3)
  have nn : ∀ {k : ℝ} {v : E}, k ^ 2 = 1 → ‖v‖ = 1 → ‖k • v‖ = 1 := fun {k v} hk hv => by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, hk, Real.sqrt_one]
  have ab : ∀ {k : ℝ}, k ^ 2 = 1 → |k| = 1 := fun {k} hk => by rw [← Real.sqrt_sq_eq_abs, hk, Real.sqrt_one]
  have up : ∀ {y : E} {P : Prop} {W : Set E} {k : ℝ}, WinSet y P W → p ∈ W → k ^ 2 = 1 → 0 < k * ⟪p, y⟫_ℝ → Up (k • y) p :=
    fun hW hp hk h0 => ⟨by rwa [inner_smul_right], by rw [sq_flip hk]; exact hW.third p hp⟩
  have u₁ := up h₁ hp1 q₁ t₁
  have u₂ := up h₂ hp2 q₂ t₂
  have u₃ := up h₃ hp3 q₃ t₃
  -- all three inner products are positive
  have big : ∀ {u v : E} {k l : ℝ}, ‖u‖ = 1 → ‖v‖ = 1 → k ^ 2 = 1 → l ^ 2 = 1 → 1 / 3 < |⟪u, v⟫_ℝ| → Up (k • u) p → Up (l • v) p →
      1 / 3 < ⟪k • u, l • v⟫_ℝ := by
    intro u v k l hu hv hk hl hg uk ul
    have h1 := cross_ge (nn hk hu) (nn hl hv) uk ul
    have h2 : 1 / 3 < |⟪k • u, l • v⟫_ℝ| := by
      rw [real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul, ab hk, ab hl, one_mul, one_mul]; exact hg
    rcases lt_abs.1 h2 with h3 | h3
    · exact h3
    · linarith
  have G12 := big n₁ n₂ q₁ q₂ g12 u₁ u₂
  have G13 := big n₁ n₃ q₁ q₃ g13 u₁ u₃
  have G23 := big n₂ n₃ q₂ q₃ g23 u₂ u₃
  have Z₁ : ⟪s₁ • y₁, e₁⟫_ℝ = 0 := by rw [real_inner_smul_left, z₁, mul_zero]
  have Z₂ : ⟪s₂ • y₂, e₂⟫_ℝ = 0 := by rw [real_inner_smul_left, z₂, mul_zero]
  have Z₃ : ⟪s₃ • y₃, e₃⟫_ℝ = 0 := by rw [real_inner_smul_left, z₃, mul_zero]
  have H₁ := h₁.flip q₁
  have H₂ := h₂.flip q₂
  have H₃ := h₃.flip q₃
  have N₁ := nn q₁ n₁
  have N₂ := nn q₂ n₂
  have N₃ := nn q₃ n₃
  generalize s₁ • y₁ = x₁ at *
  generalize s₂ • y₂ = x₂ at *
  generalize s₃ • y₃ = x₃ at *
  -- the signs of the axes: each pair has one common coordinate
  have E12 : 1 / 3 < ⟪x₁, e₃⟫_ℝ * ⟪x₂, e₃⟫_ℝ := by have := inner_frame h x₁ x₂; rw [Z₁, Z₂] at this; linarith
  have E13 : 1 / 3 < ⟪x₁, e₂⟫_ℝ * ⟪x₃, e₂⟫_ℝ := by have := inner_frame h x₁ x₃; rw [Z₁, Z₃] at this; linarith
  have E23 : 1 / 3 < ⟪x₂, e₁⟫_ℝ * ⟪x₃, e₁⟫_ℝ := by have := inner_frame h x₂ x₃; rw [Z₂, Z₃] at this; linarith
  have axis : ∀ {u v e : E}, 1 / 3 < ⟪u, e⟫_ℝ * ⟪v, e⟫_ℝ → ∃ k : ℝ, k ^ 2 = 1 ∧ 0 < ⟪u, k • e⟫_ℝ ∧ 0 < ⟪v, k • e⟫_ℝ := by
    intro u v e huv
    have h0 : ⟪u, e⟫_ℝ ≠ 0 := fun h => by rw [h] at huv; norm_num at huv
    obtain ⟨k, hk, hk0⟩ := exists_sign h0
    refine ⟨k, hk, by rwa [real_inner_smul_right], ?_⟩
    rw [real_inner_smul_right]
    have h1 : 0 < (k * ⟪u, e⟫_ℝ) * (k * ⟪v, e⟫_ℝ) := by
      rw [show k * ⟪u, e⟫_ℝ * (k * ⟪v, e⟫_ℝ) = k ^ 2 * (⟪u, e⟫_ℝ * ⟪v, e⟫_ℝ) by ring, hk]; linarith
    exact (mul_pos_iff_of_pos_left hk0).1 h1
  obtain ⟨k₃, r₃, a₁, a₂⟩ := axis E12
  obtain ⟨k₂, r₂, a₃, a₄⟩ := axis E13
  obtain ⟨k₁, r₁, a₅, a₆⟩ := axis E23
  exact three_pos (frame_flip h r₁ r₂ r₃) N₁ N₂ N₃ (by rw [real_inner_smul_right, Z₁, mul_zero]) (by rw [real_inner_smul_right, Z₂, mul_zero])
    (by rw [real_inner_smul_right, Z₃, mul_zero]) a₃ a₁ a₅ a₂ a₆ a₄ G12 G13 G23 H₁ H₂ H₃

end ThreeForced
