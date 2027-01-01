import StarFilling.Fill

/-! # Coordinates for three rays with a right angle after projection, and the two fillings of 064m, sections 3 and 4 -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SevenApart SharedRays

namespace StarFilling

variable {V : Type} {x : V → E} {F : Finset (Finset V)}

/-- **Coordinates for `R(A,B,C)`** (064m, section 3): `A = (1,0,0)`, `B = (1,b,0)`, `C = (1,0,c)` with `b, c > 0`; every other ray that is not
perpendicular to `A` has first coordinate 1, and one that is perpendicular to `A` but not to `C` has the form `(0,s,1)`. -/
theorem normal (hx : IsRays x) {A B C : V} (AB : ⟪x A, x B⟫_ℝ ≠ 0) (AC : ⟪x A, x C⟫_ℝ ≠ 0) (nB : A ≠ B) (nC : A ≠ C) (r : R x A B C) :
    ∃ (y : V → E) (l : V → ℝ) (b c : ℝ), Same x y l ∧ 0 < b ∧ 0 < c ∧ y A = !₂[1, 0, 0] ∧ y B = !₂[1, b, 0] ∧ y C = !₂[1, 0, c] ∧
      (∀ v, ⟪x A, x v⟫_ℝ ≠ 0 → y v 0 = 1) ∧ ∀ v, ⟪x A, x v⟫_ℝ = 0 → ⟪x v, x C⟫_ℝ ≠ 0 → y v 0 = 0 ∧ y v 2 = 1 := by
  have hA := hx.ne_zero A
  have AA := self_pos hx A
  -- the projections of `B` and `C`
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : E, b₀ = x B - (⟪x A, x B⟫_ℝ / ⟪x A, x A⟫_ℝ) • x A := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : E, c₀ = x C - (⟪x A, x C⟫_ℝ / ⟪x A, x A⟫_ℝ) • x A := ⟨_, rfl⟩
  have Ab : ⟪x A, b₀⟫_ℝ = 0 := by rw [hb₀, inner_sub_right, real_inner_smul_right]; field_simp; ring
  have Ac : ⟪x A, c₀⟫_ℝ = 0 := by rw [hc₀, inner_sub_right, real_inner_smul_right]; field_simp; ring
  have b0 : b₀ ≠ 0 := by rw [hb₀]; exact fun h => hx.not_parallel A B nB _ (sub_eq_zero.1 h)
  have c0 : c₀ ≠ 0 := by rw [hc₀]; exact fun h => hx.not_parallel A C nC _ (sub_eq_zero.1 h)
  have eB : x B = (⟪x A, x B⟫_ℝ / ⟪x A, x A⟫_ℝ) • x A + b₀ := by rw [hb₀]; abel
  have eC : x C = (⟪x A, x C⟫_ℝ / ⟪x A, x A⟫_ℝ) • x A + c₀ := by rw [hc₀]; abel
  have bc : ⟪b₀, c₀⟫_ℝ = 0 := by
    have h1 : ⟪x B, x C⟫_ℝ = ⟪x A, x B⟫_ℝ * ⟪x A, x C⟫_ℝ / ⟪x A, x A⟫_ℝ + ⟪b₀, c₀⟫_ℝ := by
      conv_lhs => rw [eB, eC]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [Ac, real_inner_comm (x A) b₀, Ab]; field_simp; ring
    unfold R at r
    rw [h1] at r
    have : ⟪x A, x A⟫_ℝ * ⟪b₀, c₀⟫_ℝ = 0 := by field_simp at r; linarith
    exact (mul_eq_zero.1 this).resolve_left AA.ne'
  -- signs
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ 0 < σ * ⟪x A, x B⟫_ℝ := by
    rcases lt_or_gt_of_ne AB with h | h
    exacts [⟨-1, by norm_num, by linarith⟩, ⟨1, by norm_num, by linarith⟩]
  obtain ⟨τ, hτ, hτ'⟩ : ∃ τ : ℝ, τ ^ 2 = 1 ∧ 0 < τ * ⟪x A, x C⟫_ℝ := by
    rcases lt_or_gt_of_ne AC with h | h
    exacts [⟨-1, by norm_num, by linarith⟩, ⟨1, by norm_num, by linarith⟩]
  have un : ∀ (s : ℝ) (v : E), s ^ 2 = 1 → ‖v‖ = 1 → ‖s • v‖ = 1 := by
    intro s v hs hv; rw [norm_smul, hv, mul_one, Real.norm_eq_abs, ← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, hs]; norm_num
  have fr : IsFrame (nn (x A)) (σ • nn b₀) (τ • nn c₀) :=
    ⟨nn_norm hA, un _ _ hσ (nn_norm b0), un _ _ hτ (nn_norm c0), by rw [real_inner_smul_right, nn_orth Ab, mul_zero],
      by rw [real_inner_smul_right, nn_orth Ac, mul_zero], by rw [real_inner_smul_right, real_inner_smul_left, nn_orth bc]; ring⟩
  have nA : 0 < ‖x A‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hA)
  have nb : 0 < ‖b₀‖⁻¹ := inv_pos.2 (norm_pos_iff.2 b0)
  have nc : 0 < ‖c₀‖⁻¹ := inv_pos.2 (norm_pos_iff.2 c0)
  have c1 : ∀ v, ⟪x v, nn (x A)⟫_ℝ = ‖x A‖⁻¹ * ⟪x A, x v⟫_ℝ := fun v => by unfold nn; rw [real_inner_smul_right, real_inner_comm]
  have c2 : ∀ v : E, ⟪v, σ • nn b₀⟫_ℝ = σ * (‖b₀‖⁻¹ * ⟪v, b₀⟫_ℝ) := fun v => by unfold nn; rw [real_inner_smul_right, real_inner_smul_right]
  have c3 : ∀ v : E, ⟪v, τ • nn c₀⟫_ℝ = τ * (‖c₀‖⁻¹ * ⟪v, c₀⟫_ℝ) := fun v => by unfold nn; rw [real_inner_smul_right, real_inner_smul_right]
  have Bb : ⟪x B, b₀⟫_ℝ = ⟪b₀, b₀⟫_ℝ := by conv_lhs => rw [eB, inner_add_left, real_inner_smul_left, Ab]; ring_nf
  have Bc : ⟪x B, c₀⟫_ℝ = 0 := by rw [eB, inner_add_left, real_inner_smul_left, Ac, bc]; ring
  have Cb : ⟪x C, b₀⟫_ℝ = 0 := by rw [eC, inner_add_left, real_inner_smul_left, Ab, real_inner_comm b₀ c₀, bc]; ring
  have Cc : ⟪x C, c₀⟫_ℝ = ⟪c₀, c₀⟫_ℝ := by conv_lhs => rw [eC, inner_add_left, real_inner_smul_left, Ac]; ring_nf
  have pb : 0 < ⟪b₀, b₀⟫_ℝ := real_inner_self_pos.2 b0
  have pc : 0 < ⟪c₀, c₀⟫_ℝ := real_inner_self_pos.2 c0
  classical
  let l : V → ℝ := fun v => if ⟪x A, x v⟫_ℝ ≠ 0 then (‖x A‖⁻¹ * ⟪x A, x v⟫_ℝ)⁻¹ else
    if ⟪x v, τ • nn c₀⟫_ℝ ≠ 0 then (⟪x v, τ • nn c₀⟫_ℝ)⁻¹ else 1
  have l1 : ∀ v, ⟪x A, x v⟫_ℝ ≠ 0 → l v = (‖x A‖⁻¹ * ⟪x A, x v⟫_ℝ)⁻¹ := fun v h => if_pos h
  have hl : ∀ v, l v ≠ 0 := by
    intro v
    simp only [l]
    split_ifs with h h'
    · exact inv_ne_zero (mul_ne_zero nA.ne' h)
    · exact inv_ne_zero h'
    · exact one_ne_zero
  refine ⟨_, l, l B * (σ * (‖b₀‖⁻¹ * ⟪b₀, b₀⟫_ℝ)), l C * (τ * (‖c₀‖⁻¹ * ⟪c₀, c₀⟫_ℝ)), same_of_frame fr x hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [l1 B AB, mul_inv, mul_assoc]
    have : (⟪x A, x B⟫_ℝ)⁻¹ * (σ * (‖b₀‖⁻¹ * ⟪b₀, b₀⟫_ℝ)) = (σ * ⟪x A, x B⟫_ℝ) * (‖b₀‖⁻¹ * ⟪b₀, b₀⟫_ℝ) / ⟪x A, x B⟫_ℝ ^ 2 := by field_simp
    rw [this]; positivity
  · rw [l1 C AC, mul_inv, mul_assoc]
    have : (⟪x A, x C⟫_ℝ)⁻¹ * (τ * (‖c₀‖⁻¹ * ⟪c₀, c₀⟫_ℝ)) = (τ * ⟪x A, x C⟫_ℝ) * (‖c₀‖⁻¹ * ⟪c₀, c₀⟫_ℝ) / ⟪x A, x C⟫_ℝ ^ 2 := by field_simp
    rw [this]; positivity
  · simp only [c1, c2, c3, Ab, Ac, mul_zero]
    rw [l1 A AA.ne', inv_mul_cancel₀ (mul_ne_zero nA.ne' AA.ne')]
  · simp only [c1, c2, c3, Bb, Bc, mul_zero]
    rw [l1 B AB, inv_mul_cancel₀ (mul_ne_zero nA.ne' AB)]
  · simp only [c1, c2, c3, Cb, Cc, mul_zero]
    rw [l1 C AC, inv_mul_cancel₀ (mul_ne_zero nA.ne' AC)]
  · intro v hv
    simp only [c1]
    rw [l1 v hv]
    simpa using inv_mul_cancel₀ (mul_ne_zero nA.ne' hv)
  · intro v hv hC
    have h1 : ⟪x v, c₀⟫_ℝ ≠ 0 := by
      intro h; apply hC; rw [eC, inner_add_right, real_inner_smul_right, real_inner_comm (x A) (x v), hv, h]; ring
    have h2 : ⟪x v, τ • nn c₀⟫_ℝ ≠ 0 := by
      rw [c3]; have : τ ≠ 0 := by rintro rfl; norm_num at hτ
      exact mul_ne_zero this (mul_ne_zero nc.ne' h1)
    have h3 : l v = (⟪x v, τ • nn c₀⟫_ℝ)⁻¹ := by simp only [l, hv, ne_eq, not_true_eq_false, ite_false]; rw [ite_eq_left h2]
    simp only [c1, h3, hv]
    refine ⟨by simp, ?_⟩
    simpa using inv_mul_cancel₀ h2

/-- The vector with given coordinates. -/
theorem eta (v : E) : v = !₂[v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl

/-- **The first filling** (064m, section 3, the tests (2)).  In the coordinates of `normal`: `D = (1,b,d)` with `d > 0` and `(1+b²)cd > b²`, and added
rays `(0,s,1)` with `1 + s² = bcs`.  The stars at `A` and `B` can be filled keeping `C`, `D` and the added rays. -/
theorem first_filling {y : V → E} (hy : IsRays y) {A B C D : V} {b c d : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (yA : y A = !₂[1, 0, 0])
    (yB : y B = !₂[1, b, 0]) (yC : y C = !₂[1, 0, c]) (yD : y D = !₂[1, b, d]) (four : b ^ 2 < (1 + b ^ 2) * (c * d)) {G : Set V}
    (hG : ∀ g ∈ G, y g 0 = 0 ∧ y g 2 = 1 ∧ 1 + y g 1 ^ 2 = b * c * y g 1) (one : ∀ g ∈ G, ∀ g' ∈ G, g = g') :
    ∃ s : Set V, {C, D} ∪ G ⊆ s ∧ NoRightAngle y s ∧ A ∉ s ∧ B ∉ s ∧ ∀ t, IsBase y t → A ∈ t ∨ B ∈ t → Hits s t := by
  have CD : 0 < ⟪y C, y D⟫_ℝ := by rw [yC, yD, inner_eq]; simp; positivity
  have sp : ∀ g ∈ G, 0 < y g 1 ∧ y g 1 < b * c := by
    intro g hg
    obtain ⟨-, -, h⟩ := hG g hg
    have : 0 < b * c * y g 1 := by nlinarith [sq_nonneg (y g 1)]
    have h1 : 0 < y g 1 := pos_of_mul_pos_right this (by positivity)
    exact ⟨h1, by by_contra hc'; push Not at hc'; nlinarith⟩
  have CG : ∀ g ∈ G, 0 < ⟪y C, y g⟫_ℝ := by
    intro g hg; obtain ⟨h1, h2, -⟩ := hG g hg
    rw [yC, inner_eq, h1, h2]; simp; positivity
  have DG : ∀ g ∈ G, 0 < ⟪y D, y g⟫_ℝ := by
    intro g hg; obtain ⟨h1, h2, -⟩ := hG g hg; have := (sp g hg).1
    rw [yD, inner_eq, h1, h2]; simp; positivity
  have free : NoRightAngle y ({C, D} ∪ G) := by
    rintro p (hp | hp) q (hq | hq) n
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact absurd rfl n
      · exact CD.ne'
      · rw [real_inner_comm]; exact CD.ne'
      · exact absurd rfl n
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      exacts [(CG q hq).ne', (DG q hq).ne']
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rw [real_inner_comm]
      rcases hq with rfl | rfl
      exacts [(CG p hp).ne', (DG p hp).ne']
    · exact absurd (one p hp q hq) n
  obtain ⟨s₀, hs₀, hs₁, hs₂⟩ : ∃ s₀ : ℝ, 0 ≤ s₀ ∧ s₀ < b * c ∧ ∀ g ∈ G, y g 1 ≤ s₀ := by
    by_cases h : ∃ g, g ∈ G
    · obtain ⟨g, hg⟩ := h
      exact ⟨y g 1, (sp g hg).1.le, (sp g hg).2, fun g' hg' => by rw [one g' hg' g hg]⟩
    · exact ⟨0, le_rfl, by positivity, fun g hg => absurd ⟨g, hg⟩ h⟩
  have key : b / c * max s₀ (b / d) < 1 + b ^ 2 := by
    rcases max_choice s₀ (b / d) with h | h <;> rw [h]
    · rw [div_mul_eq_mul_div, div_lt_iff₀ hc]; nlinarith
    · rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]; nlinarith
  refine fill_coord hy (c := 0) (d := b) (L₁ := max s₀ (b / d)) (N₁ := 0) (L₂ := max s₀ (b / d)) (N₂ := b / c) (by rw [yA]) yB (by simp) free
    (hs₀.trans (le_max_left _ _)) (hs₀.trans (le_max_left _ _)) ?_ (by simp) (by simp; positivity) key (by simpa using key)
  rintro a (ha | ha)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    have hbc : 0 < b / c := by positivity
    have hbd : 0 < b / d := by positivity
    have m0 : 0 ≤ max s₀ (b / d) := hs₀.trans (le_max_left _ _)
    rcases ha with rfl | rfl
    · rw [yC]; simp
      exact ⟨hc.ne', Or.inl hs₀, by rw [neg_div], Or.inl ((by rw [neg_div]; linarith : -b / c ≤ 0).trans hs₀)⟩
    · rw [yD]; simp
      exact ⟨hd.ne', hbd.le, hbc.le, Or.inl hs₀⟩
  · obtain ⟨h1, h2, -⟩ := hG a ha
    have h3 := (sp a ha).1
    have h4 := (hs₂ a ha).trans (le_max_left s₀ (b / d))
    have hbc : 0 < b / c := by positivity
    rw [h1, h2]
    simp only [mul_zero, sub_zero, div_one]
    exact ⟨one_ne_zero, by linarith, h4, by linarith, h4⟩

end StarFilling
