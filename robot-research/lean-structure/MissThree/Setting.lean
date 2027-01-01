import StarFilling.Main

/-!
# Two missed bases: the setting, and the two rules for changing two blockers (096, section 2)
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SevenApart SharedRays StarFilling

namespace MissThree

variable {V : Type} {x y : V → E} {F : Finset (Finset V)}

/-! ### The filling test with any three vectors -/

/-- **Filling the stars at two centres**, with any vectors along the common normal `h` and the two transverse directions. -/
theorem fill_gen (hx : IsRays x) {u v : V} {h w₁ w₂ : E} (nh : h ≠ 0) (n₁ : w₁ ≠ 0) (n₂ : w₂ ≠ 0)
    (h1 : ⟪h, w₁⟫_ℝ = 0) (h2 : ⟪h, w₂⟫_ℝ = 0) (uh : ⟪x u, h⟫_ℝ = 0) (vh : ⟪x v, h⟫_ℝ = 0) (uw : ⟪x u, w₁⟫_ℝ = 0) (vw : ⟪x v, w₂⟫_ℝ = 0)
    (hp : 0 ≤ ⟪w₁, w₂⟫_ℝ) {P : Set V} (hP : NoRightAngle x P) {L₁ N₁ L₂ N₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (b : ∀ a ∈ P, ⟪x a, h⟫_ℝ ≠ 0 ∧ -N₁ ≤ ⟪x a, w₁⟫_ℝ / ⟪x a, h⟫_ℝ ∧ ⟪x a, w₁⟫_ℝ / ⟪x a, h⟫_ℝ ≤ L₁ ∧
      -N₂ ≤ ⟪x a, w₂⟫_ℝ / ⟪x a, h⟫_ℝ ∧ ⟪x a, w₂⟫_ℝ / ⟪x a, h⟫_ℝ ≤ L₂)
    (c11 : N₁ * L₁ * ⟪h, h⟫_ℝ < ⟪w₁, w₁⟫_ℝ) (c12 : N₁ * L₂ * ⟪w₁, w₂⟫_ℝ * ⟪h, h⟫_ℝ < ⟪w₁, w₁⟫_ℝ * ⟪w₂, w₂⟫_ℝ)
    (c22 : N₂ * L₂ * ⟪h, h⟫_ℝ < ⟪w₂, w₂⟫_ℝ) (c21 : N₂ * L₁ * ⟪w₁, w₂⟫_ℝ * ⟪h, h⟫_ℝ < ⟪w₁, w₁⟫_ℝ * ⟪w₂, w₂⟫_ℝ) :
    ∃ c : Set V, P ⊆ c ∧ NoRightAngle x c ∧ u ∉ c ∧ v ∉ c ∧ ∀ t, IsBase x t → u ∈ t ∨ v ∈ t → Hits c t := by
  have ph := norm_pos_iff.2 nh; have p₁ := norm_pos_iff.2 n₁; have p₂ := norm_pos_iff.2 n₂
  have un : ∀ {w : E}, w ≠ 0 → ‖(‖w‖)⁻¹ • w‖ = 1 := fun {w} hw => by
    rw [norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)
  rw [real_inner_self_eq_norm_sq] at c11 c12 c22 c21
  rw [real_inner_self_eq_norm_sq] at c11 c12 c22 c21
  try rw [real_inner_self_eq_norm_sq] at c12
  try rw [real_inner_self_eq_norm_sq] at c21
  have sl : ∀ (a : V) (w : E), ⟪x a, (‖w‖)⁻¹ • w⟫_ℝ / ⟪x a, (‖h‖)⁻¹ • h⟫_ℝ = ⟪x a, w⟫_ℝ / ⟪x a, h⟫_ℝ * (‖h‖ / ‖w‖) := by
    intro a w
    rw [real_inner_smul_right, real_inner_smul_right, mul_div_mul_comm, inv_div_inv, mul_comm]
  have q₁ : 0 < ‖h‖ / ‖w₁‖ := div_pos ph p₁
  have q₂ : 0 < ‖h‖ / ‖w₂‖ := div_pos ph p₂
  have W : ⟪(‖w₁‖)⁻¹ • w₁, (‖w₂‖)⁻¹ • w₂⟫_ℝ = ⟪w₁, w₂⟫_ℝ / (‖w₁‖ * ‖w₂‖) := by
    rw [real_inner_smul_left, real_inner_smul_right]; field_simp
  refine fill hx (un nh) (un n₁) (un n₂) (by rw [real_inner_smul_left, real_inner_smul_right, h1]; simp)
    (by rw [real_inner_smul_left, real_inner_smul_right, h2]; simp) (by rw [real_inner_smul_right, uh, mul_zero]) (by rw [real_inner_smul_right, vh, mul_zero])
    (by rw [real_inner_smul_right, uw, mul_zero]) (by rw [real_inner_smul_right, vw, mul_zero]) (by rw [W]; positivity) hP
    (L₁ := L₁ * (‖h‖ / ‖w₁‖)) (N₁ := N₁ * (‖h‖ / ‖w₁‖)) (L₂ := L₂ * (‖h‖ / ‖w₂‖)) (N₂ := N₂ * (‖h‖ / ‖w₂‖)) (by positivity) (by positivity) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨b0, b1, b2, b3, b4⟩ := b a ha
    rw [sl, sl, ← neg_mul, ← neg_mul]
    exact ⟨by rw [real_inner_smul_right]; exact mul_ne_zero (inv_ne_zero ph.ne') b0, mul_le_mul_of_nonneg_right b1 q₁.le, mul_le_mul_of_nonneg_right b2 q₁.le,
      mul_le_mul_of_nonneg_right b3 q₂.le, mul_le_mul_of_nonneg_right b4 q₂.le⟩
  · have : N₁ * (‖h‖ / ‖w₁‖) * (L₁ * (‖h‖ / ‖w₁‖)) = N₁ * L₁ * ‖h‖ ^ 2 / ‖w₁‖ ^ 2 := by field_simp
    rw [this, div_lt_one (by positivity)]; exact c11
  · rw [W]
    have : N₁ * (‖h‖ / ‖w₁‖) * (⟪w₁, w₂⟫_ℝ / (‖w₁‖ * ‖w₂‖) * (L₂ * (‖h‖ / ‖w₂‖))) = N₁ * L₂ * ⟪w₁, w₂⟫_ℝ * ‖h‖ ^ 2 / (‖w₁‖ ^ 2 * ‖w₂‖ ^ 2) := by field_simp
    rw [this, div_lt_one (by positivity)]; exact c12
  · have : N₂ * (‖h‖ / ‖w₂‖) * (L₂ * (‖h‖ / ‖w₂‖)) = N₂ * L₂ * ‖h‖ ^ 2 / ‖w₂‖ ^ 2 := by field_simp
    rw [this, div_lt_one (by positivity)]; exact c22
  · rw [W]
    have : N₂ * (‖h‖ / ‖w₂‖) * (⟪w₁, w₂⟫_ℝ / (‖w₁‖ * ‖w₂‖) * (L₁ * (‖h‖ / ‖w₁‖))) = N₂ * L₁ * ⟪w₁, w₂⟫_ℝ * ‖h‖ ^ 2 / (‖w₁‖ ^ 2 * ‖w₂‖ ^ 2) := by field_simp
    rw [this, div_lt_one (by positivity)]; exact c21

theorem top_of (P : Finset V) (f : V → ℝ) : ∃ L, 0 ≤ L ∧ (∀ a ∈ P, f a ≤ L) ∧ (L = 0 ∨ ∃ a ∈ P, f a = L) := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp, Or.inl rfl⟩
  | insert a P _ ih =>
    obtain ⟨L, h0, h1, h2⟩ := ih
    rcases le_total (f a) L with h | h
    · refine ⟨L, h0, ?_, h2.imp id fun ⟨b, hb, e⟩ => ⟨b, Finset.mem_insert_of_mem hb, e⟩⟩
      intro b hb; rcases Finset.mem_insert.1 hb with rfl | hb
      exacts [h, h1 b hb]
    · refine ⟨f a, h0.trans h, ?_, Or.inr ⟨a, Finset.mem_insert_self _ _, rfl⟩⟩
      intro b hb; rcases Finset.mem_insert.1 hb with rfl | hb
      exacts [le_rfl, (h1 b hb).trans h]

/-- **The same test, slope by slope**: every product of two slopes is large enough. -/
theorem fill_pair (hx : IsRays x) {u v : V} {h w₁ w₂ : E} (nh : h ≠ 0) (n₁ : w₁ ≠ 0) (n₂ : w₂ ≠ 0)
    (h1 : ⟪h, w₁⟫_ℝ = 0) (h2 : ⟪h, w₂⟫_ℝ = 0) (uh : ⟪x u, h⟫_ℝ = 0) (vh : ⟪x v, h⟫_ℝ = 0) (uw : ⟪x u, w₁⟫_ℝ = 0) (vw : ⟪x v, w₂⟫_ℝ = 0)
    (hp : 0 ≤ ⟪w₁, w₂⟫_ℝ) {P : Finset V} (hP : NoRightAngle x (P : Set V)) (b : ∀ a ∈ P, ⟪x a, h⟫_ℝ ≠ 0)
    (c1 : ∀ a ∈ P, ∀ b ∈ P, -⟪w₁, w₁⟫_ℝ < ⟪x a, w₁⟫_ℝ / ⟪x a, h⟫_ℝ * (⟪x b, w₁⟫_ℝ / ⟪x b, h⟫_ℝ) * ⟪h, h⟫_ℝ)
    (c2 : ∀ a ∈ P, ∀ b ∈ P, -⟪w₂, w₂⟫_ℝ < ⟪x a, w₂⟫_ℝ / ⟪x a, h⟫_ℝ * (⟪x b, w₂⟫_ℝ / ⟪x b, h⟫_ℝ) * ⟪h, h⟫_ℝ)
    (c3 : ∀ a ∈ P, ∀ b ∈ P, -(⟪w₁, w₁⟫_ℝ * ⟪w₂, w₂⟫_ℝ) < ⟪x a, w₁⟫_ℝ / ⟪x a, h⟫_ℝ * (⟪x b, w₂⟫_ℝ / ⟪x b, h⟫_ℝ) * ⟪w₁, w₂⟫_ℝ * ⟪h, h⟫_ℝ) :
    ∃ c : Set V, (P : Set V) ⊆ c ∧ NoRightAngle x c ∧ u ∉ c ∧ v ∉ c ∧ ∀ t, IsBase x t → u ∈ t ∨ v ∈ t → Hits c t := by
  have W₁ := real_inner_self_pos.2 n₁; have W₂ := real_inner_self_pos.2 n₂
  obtain ⟨L₁, l1, l1', l1''⟩ := top_of P fun a => ⟪x a, w₁⟫_ℝ / ⟪x a, h⟫_ℝ
  obtain ⟨L₂, l2, l2', l2''⟩ := top_of P fun a => ⟪x a, w₂⟫_ℝ / ⟪x a, h⟫_ℝ
  obtain ⟨N₁, m1, m1', m1''⟩ := top_of P fun a => -(⟪x a, w₁⟫_ℝ / ⟪x a, h⟫_ℝ)
  obtain ⟨N₂, m2, m2', m2''⟩ := top_of P fun a => -(⟪x a, w₂⟫_ℝ / ⟪x a, h⟫_ℝ)
  refine fill_gen hx nh n₁ n₂ h1 h2 uh vh uw vw hp hP l1 l2 (N₁ := N₁) (N₂ := N₂)
    (fun a ha => ⟨b a ha, by linarith [m1' a ha], l1' a ha, by linarith [m2' a ha], l2' a ha⟩) ?_ ?_ ?_ ?_
  · rcases m1'' with rfl | ⟨a, ha, rfl⟩
    · simpa using W₁
    rcases l1'' with rfl | ⟨a', ha', rfl⟩
    · simpa using W₁
    linarith [c1 a ha a' ha']
  · rcases m1'' with rfl | ⟨a, ha, rfl⟩
    · simpa using mul_pos W₁ W₂
    rcases l2'' with rfl | ⟨a', ha', rfl⟩
    · simpa using mul_pos W₁ W₂
    linarith [c3 a ha a' ha']
  · rcases m2'' with rfl | ⟨a, ha, rfl⟩
    · simpa using W₂
    rcases l2'' with rfl | ⟨a', ha', rfl⟩
    · simpa using W₂
    linarith [c2 a ha a' ha']
  · rcases m2'' with rfl | ⟨a, ha, rfl⟩
    · simpa using mul_pos W₁ W₂
    rcases l1'' with rfl | ⟨a', ha', rfl⟩
    · simpa using mul_pos W₁ W₂
    have := c3 a' ha' a ha
    linarith

/-- A filling for other representatives is a filling. -/
theorem same_filling {l : V → ℝ} (sm : Same x y l) {P : Set V} {u v : V}
    (h : ∃ s : Set V, P ⊆ s ∧ NoRightAngle y s ∧ u ∉ s ∧ v ∉ s ∧ ∀ t, IsBase y t → u ∈ t ∨ v ∈ t → Hits s t) :
    ∃ s : Set V, P ⊆ s ∧ NoRightAngle x s ∧ u ∉ s ∧ v ∉ s ∧ ∀ t, IsBase x t → u ∈ t ∨ v ∈ t → Hits s t := by
  obtain ⟨s, h1, h2, h3, h4, h5⟩ := h
  exact ⟨s, h1, sm.noRight.1 h2, h3, h4, fun t ht => h5 t (sm.base.2 ht)⟩

/-- **Coordinates in a frame**, with third coordinate 1 where it is not zero, and a ray `B` with positive coordinates. -/
theorem frame_coords {e f g B : V} (ax : Axes x e f g) (Be : ⟪x B, x e⟫_ℝ ≠ 0) (Bf : ⟪x B, x f⟫_ℝ ≠ 0) (Bg : ⟪x B, x g⟫_ℝ ≠ 0) :
    ∃ (y : V → E) (l : V → ℝ) (p q : ℝ), Same x y l ∧ 0 < p ∧ 0 < q ∧ y B = !₂[p, q, 1] ∧ (∀ v, ⟪x v, x g⟫_ℝ ≠ 0 → y v 2 = 1) ∧
      (∃ k, k ≠ 0 ∧ y e = !₂[k, 0, 0]) ∧ (∃ k, k ≠ 0 ∧ y f = !₂[0, k, 0]) ∧ ∃ k, k ≠ 0 ∧ y g = !₂[0, 0, k] := by
  have hx := ax.rays
  have z : ∀ p q : V, ⟪x p, x q⟫_ℝ = 0 → ⟪x p, nn (x q)⟫_ℝ = 0 := by
    intro p q h; unfold nn; rw [real_inner_smul_right, h, mul_zero]
  have nz : ∀ p q : V, ⟪x p, x q⟫_ℝ ≠ 0 → ⟪x p, nn (x q)⟫_ℝ ≠ 0 := by
    intro p q h; unfold nn; rw [real_inner_smul_right]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (hx.ne_zero q))) h
  have sgn : ∀ r : ℝ, r ≠ 0 → ∃ σ : ℝ, σ ^ 2 = 1 ∧ 0 < σ * r := by
    intro r hr
    rcases lt_or_gt_of_ne hr with h | h
    exacts [⟨-1, by norm_num, by linarith⟩, ⟨1, by norm_num, by linarith⟩]
  obtain ⟨σ, hσ, hσ'⟩ := sgn ((⟪x B, nn (x g)⟫_ℝ)⁻¹ * ⟪x B, nn (x e)⟫_ℝ) (mul_ne_zero (inv_ne_zero (nz _ _ Bg)) (nz _ _ Be))
  obtain ⟨τ, hτ, hτ'⟩ := sgn ((⟪x B, nn (x g)⟫_ℝ)⁻¹ * ⟪x B, nn (x f)⟫_ℝ) (mul_ne_zero (inv_ne_zero (nz _ _ Bg)) (nz _ _ Bf))
  have f0 := frame_of hx ax.ef ax.eg ax.fg
  have n1 : ∀ σ : ℝ, σ ^ 2 = 1 → ‖σ‖ = 1 := fun σ h => by
    rw [Real.norm_eq_abs, ← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, h]; norm_num
  have n0 : ∀ σ : ℝ, σ ^ 2 = 1 → σ ≠ 0 := by rintro σ h rfl; norm_num at h
  have fr : IsFrame (σ • nn (x e)) (τ • nn (x f)) (nn (x g)) :=
    ⟨by rw [norm_smul, f0.1, n1 _ hσ, one_mul], by rw [norm_smul, f0.2.1, n1 _ hτ, one_mul], f0.2.2.1,
      by rw [real_inner_smul_left, real_inner_smul_right, f0.2.2.2.1]; simp,
      by rw [real_inner_smul_left, f0.2.2.2.2.1, mul_zero], by rw [real_inner_smul_left, f0.2.2.2.2.2, mul_zero]⟩
  classical
  let l : V → ℝ := fun v => if ⟪x v, nn (x g)⟫_ℝ = 0 then 1 else (⟪x v, nn (x g)⟫_ℝ)⁻¹
  have hl : ∀ v, l v ≠ 0 := by
    intro v; simp only [l]; split_ifs with h
    · exact one_ne_zero
    · exact inv_ne_zero h
  have l1 : ∀ v, ⟪x v, x g⟫_ℝ ≠ 0 → l v = (⟪x v, nn (x g)⟫_ℝ)⁻¹ := fun v h => by simp only [l]; rw [ite_eq_right (nz _ _ h)]
  have sm := same_of_frame fr x hl
  generalize hyy : (fun v => (!₂[l v * ⟪x v, σ • nn (x e)⟫_ℝ, l v * ⟪x v, τ • nn (x f)⟫_ℝ, l v * ⟪x v, nn (x g)⟫_ℝ] : E)) = y at sm
  have yy : ∀ v, y v = !₂[l v * (σ * ⟪x v, nn (x e)⟫_ℝ), l v * (τ * ⟪x v, nn (x f)⟫_ℝ), l v * ⟪x v, nn (x g)⟫_ℝ] := fun v => by
    rw [← hyy]; simp only [real_inner_smul_right]
  have y2 : ∀ v, ⟪x v, x g⟫_ℝ ≠ 0 → y v 2 = 1 := by
    intro v h; rw [yy v]; simpa using by rw [l1 v h]; exact inv_mul_cancel₀ (nz _ _ h)
  have pos := fun v => (self_pos hx v).ne'
  refine ⟨y, l, l B * (σ * ⟪x B, nn (x e)⟫_ℝ), l B * (τ * ⟪x B, nn (x f)⟫_ℝ), sm, ?_, ?_, ?_, y2, ?_, ?_, ?_⟩
  · rw [l1 B Bg]; convert hσ' using 1; ring
  · rw [l1 B Bg]; convert hτ' using 1; ring
  · have := y2 B Bg
    rw [yy B] at this ⊢
    ext i; fin_cases i
    · rfl
    · rfl
    · exact this
  · refine ⟨l e * (σ * ⟪x e, nn (x e)⟫_ℝ), mul_ne_zero (hl e) (mul_ne_zero (n0 _ hσ) (nz _ _ (pos e))), ?_⟩
    rw [yy e, z _ _ ax.ef, z _ _ ax.eg]; simp
  · refine ⟨l f * (τ * ⟪x f, nn (x f)⟫_ℝ), mul_ne_zero (hl f) (mul_ne_zero (n0 _ hτ) (nz _ _ (pos f))), ?_⟩
    rw [yy f, z _ _ (isym ax.ef), z _ _ ax.fg]; simp
  · refine ⟨l g * ⟪x g, nn (x g)⟫_ℝ, mul_ne_zero (hl g) (nz _ _ (pos g)), ?_⟩
    rw [yy g, z _ _ (isym ax.eg), z _ _ (isym ax.fg)]; simp

/-! ### The setting -/

/-- Four rays `A, B, C, D`, pairwise different and not at right angles, that hit every base of an uncolourable list but `t₀` and `t₁`. -/
structure Ctx (x : V → E) (F : Finset (Finset V)) (t₀ t₁ : Finset V) (A B C D : V) : Prop where
  hs : System x F
  q : Quad x A B C D
  b0 : IsBase x t₀
  b1 : IsBase x t₁
  disj : ∀ w ∈ t₀, w ∉ t₁
  hit : ∀ t ∈ F, t ≠ t₀ → t ≠ t₁ → A ∈ t ∨ B ∈ t ∨ C ∈ t ∨ D ∈ t
  out0 : A ∉ t₀ ∧ B ∉ t₀ ∧ C ∉ t₀ ∧ D ∉ t₀
  out1 : A ∉ t₁ ∧ B ∉ t₁ ∧ C ∉ t₁ ∧ D ∉ t₁

variable {t₀ t₁ : Finset V} {A B C D a b c a' b' c' d' : V}

theorem Ctx.swap (k : Ctx x F t₀ t₁ A B C D) : Ctx x F t₁ t₀ A B C D :=
  ⟨k.hs, k.q, k.b1, k.b0, fun w h h' => k.disj w h' h, fun t ht h h' => k.hit t ht h' h, k.out1, k.out0⟩
theorem Ctx.swapAB (k : Ctx x F t₀ t₁ A B C D) : Ctx x F t₀ t₁ B A C D :=
  ⟨k.hs, k.q.swapAB, k.b0, k.b1, k.disj, fun t ht h h' => by have := k.hit t ht h h'; tauto, by have := k.out0; tauto, by have := k.out1; tauto⟩
theorem Ctx.swapBC (k : Ctx x F t₀ t₁ A B C D) : Ctx x F t₀ t₁ A C B D :=
  ⟨k.hs, k.q.swapBC, k.b0, k.b1, k.disj, fun t ht h h' => by have := k.hit t ht h h'; tauto, by have := k.out0; tauto, by have := k.out1; tauto⟩
theorem Ctx.swapCD (k : Ctx x F t₀ t₁ A B C D) : Ctx x F t₀ t₁ A B D C :=
  ⟨k.hs, k.q.swapCD, k.b0, k.b1, k.disj, fun t ht h h' => by have := k.hit t ht h h'; tauto, by have := k.out0; tauto, by have := k.out1; tauto⟩

/-- `A, B, C` block the axes `a, b, c` of `t`, each just this one, and `D` is interior. -/
structure Bl (x : V → E) (t : Finset V) (A B C D a b c : V) : Prop where
  ax : Axes x a b c
  ha : a ∈ t
  hb : b ∈ t
  hc : c ∈ t
  Aa : ⟪x A, x a⟫_ℝ = 0
  Ab : ⟪x A, x b⟫_ℝ ≠ 0
  Ac : ⟪x A, x c⟫_ℝ ≠ 0
  Ba : ⟪x B, x a⟫_ℝ ≠ 0
  Bb : ⟪x B, x b⟫_ℝ = 0
  Bc : ⟪x B, x c⟫_ℝ ≠ 0
  Ca : ⟪x C, x a⟫_ℝ ≠ 0
  Cb : ⟪x C, x b⟫_ℝ ≠ 0
  Cc : ⟪x C, x c⟫_ℝ = 0
  Da : ⟪x D, x a⟫_ℝ ≠ 0
  Db : ⟪x D, x b⟫_ℝ ≠ 0
  Dc : ⟪x D, x c⟫_ℝ ≠ 0

variable {t : Finset V}

theorem Bl.swapAB (h : Bl x t A B C D a b c) : Bl x t B A C D b a c :=
  ⟨⟨h.ax.rays, isym h.ax.ef, h.ax.fg, h.ax.eg⟩, h.hb, h.ha, h.hc, h.Bb, h.Ba, h.Bc, h.Ab, h.Aa, h.Ac, h.Cb, h.Ca, h.Cc, h.Db, h.Da, h.Dc⟩
theorem Bl.swapBC (h : Bl x t A B C D a b c) : Bl x t A C B D a c b :=
  ⟨h.ax.swap, h.ha, h.hc, h.hb, h.Aa, h.Ac, h.Ab, h.Ca, h.Cc, h.Cb, h.Ba, h.Bc, h.Bb, h.Da, h.Dc, h.Db⟩

theorem Bl.ab (h : Bl x t A B C D a b c) : a ≠ b := by rintro rfl; exact h.Ab h.Aa
theorem Bl.ac (h : Bl x t A B C D a b c) : a ≠ c := h.swapBC.ab
theorem Bl.bc (h : Bl x t A B C D a b c) : b ≠ c := h.swapAB.ac
/-- At an axis the other two blockers project perpendicularly. -/
theorem Bl.r (h : Bl x t A B C D a b c) : R x a B C := R_of_blocked h.ax.rays h.ax.ef h.ax.eg h.ax.fg h.Bb h.Cc

/-- No ray of `t₀` is perpendicular to two rays of `t₁`. -/
theorem Ctx.one (k : Ctx x F t₀ t₁ A B C D) {f g g' : V} (hf : f ∈ t₀) (hg : g ∈ t₁) (hg' : g' ∈ t₁) (n : g ≠ g') (h : ⟪x f, x g⟫_ℝ = 0) : ⟪x f, x g'⟫_ℝ ≠ 0 :=
  fun h' => k.disj f hf (third_mem k.hs.rays k.b1 hg hg' n h h')

/-- **Two changes, one common blocker.**  `X` and `Y` block `t₀`; one axis `g` of `t₁` is kept. -/
theorem finish_one {X Y P Q : V} (k : Ctx x F t₀ t₁ X Y P Q) {f f' g : V} (hf : f ∈ t₀) (hf' : f' ∈ t₀) (n : f ≠ f') (hg : g ∈ t₁)
    (Xf : ⟪x X, x f⟫_ℝ = 0) (Yf : ⟪x Y, x f'⟫_ℝ = 0) (Pf : ⟪x P, x f⟫_ℝ ≠ 0) (Qf : ⟪x Q, x f⟫_ℝ ≠ 0) (Pf' : ⟪x P, x f'⟫_ℝ ≠ 0) (Qf' : ⟪x Q, x f'⟫_ℝ ≠ 0)
    (h : ∃ s : Set V, {P, Q, g} ⊆ s ∧ NoRightAngle x s ∧ X ∉ s ∧ Y ∉ s ∧ ∀ t, IsBase x t → X ∈ t ∨ Y ∈ t → Hits s t) : False := by
  obtain ⟨s, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨φ, hφ, φg, Pφ, Qφ⟩ : ∃ φ ∈ t₀, ⟪x φ, x g⟫_ℝ ≠ 0 ∧ ⟪x P, x φ⟫_ℝ ≠ 0 ∧ ⟪x Q, x φ⟫_ℝ ≠ 0 := by
    by_cases e : ⟪x f, x g⟫_ℝ = 0
    · exact ⟨f', hf', isym' (k.swap.one hg hf hf' n (isym e)), Pf', Qf'⟩
    · exact ⟨f, hf, e, Pf, Qf⟩
  obtain ⟨c, -, c2, -, c4, c5⟩ := insert_axis k.hs.rays k.hs.base k.b0 h2 h1 (Z := {X, Y}) (by rintro z (rfl | rfl); exacts [h3, h4]) (by
      intro t ht n0
      by_cases n1 : t = t₁
      · exact ⟨g, n1 ▸ hg, h1 (by simp)⟩
      rcases k.hit t ht n0 n1 with h | h | h | h
      · exact h5 t (k.hs.base t ht) (Or.inl h)
      · exact h5 t (k.hs.base t ht) (Or.inr h)
      · exact ⟨P, h, h1 (by simp)⟩
      · exact ⟨Q, h, h1 (by simp)⟩) (by
      intro t ht n0
      by_cases n1 : t = t₁
      · exact Or.inl ⟨g, n1 ▸ hg, by simp⟩
      rcases k.hit t ht n0 n1 with h | h | h | h
      · exact Or.inr ⟨X, by simp, h⟩
      · exact Or.inr ⟨Y, by simp, h⟩
      · exact Or.inl ⟨P, h, by simp⟩
      · exact Or.inl ⟨Q, h, by simp⟩) (by rintro z (rfl | rfl); exacts [k.out0.1, k.out0.2.1])
    (by rintro z (rfl | rfl); exacts [⟨f, hf, Xf⟩, ⟨f', hf', Yf⟩]) hφ (by
      rintro p (rfl | rfl | rfl); exacts [isym' Pφ, isym' Qφ, φg])
  obtain ⟨t, ht, hm⟩ := k.hs.uncol c c2
  have : Hits c t := by
    by_cases n0 : t = t₀
    · exact n0 ▸ c4
    · exact c5 t ht n0
  obtain ⟨v, v1, v2⟩ := this
  exact hm v v1 v2

/-- **Two changes, two common blockers.**  It suffices to fill the stars keeping the other two rays. -/
theorem finish_two {X Y P Q : V} (k : Ctx x F t₀ t₁ X Y P Q) {f f' g g' : V} (hf : f ∈ t₀) (hf' : f' ∈ t₀) (hg : g ∈ t₁) (hg' : g' ∈ t₁) (n : g ≠ g')
    (Xf : ⟪x X, x f⟫_ℝ = 0) (Yf : ⟪x Y, x f'⟫_ℝ = 0) (Pf : ⟪x P, x f⟫_ℝ ≠ 0) (Qf : ⟪x Q, x f⟫_ℝ ≠ 0)
    (Xg : ⟪x X, x g⟫_ℝ = 0) (Yg : ⟪x Y, x g'⟫_ℝ = 0) (Pg : ⟪x P, x g⟫_ℝ ≠ 0) (Qg : ⟪x Q, x g⟫_ℝ ≠ 0) (Pg' : ⟪x P, x g'⟫_ℝ ≠ 0) (Qg' : ⟪x Q, x g'⟫_ℝ ≠ 0)
    (h : ∃ s : Set V, {P, Q} ⊆ s ∧ NoRightAngle x s ∧ X ∉ s ∧ Y ∉ s ∧ ∀ t, IsBase x t → X ∈ t ∨ Y ∈ t → Hits s t) : False := by
  classical
  obtain ⟨s, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨c, c1, c2, c3, ⟨φ, hφ, φc⟩, c5⟩ := insert_axis (F := F.erase t₁) k.hs.rays (fun t ht => k.hs.base t (Finset.mem_of_mem_erase ht)) k.b0 h2 h1
    (Z := {X, Y}) (by rintro z (rfl | rfl); exacts [h3, h4]) (by
      intro t ht n0
      obtain ⟨n1, ht⟩ := Finset.mem_erase.1 ht
      rcases k.hit t ht n0 n1 with h | h | h | h
      · exact h5 t (k.hs.base t ht) (Or.inl h)
      · exact h5 t (k.hs.base t ht) (Or.inr h)
      · exact ⟨P, h, h1 (by simp)⟩
      · exact ⟨Q, h, h1 (by simp)⟩) (by
      intro t ht n0
      obtain ⟨n1, ht⟩ := Finset.mem_erase.1 ht
      rcases k.hit t ht n0 n1 with h | h | h | h
      · exact Or.inr ⟨X, by simp, h⟩
      · exact Or.inr ⟨Y, by simp, h⟩
      · exact Or.inl ⟨P, h, by simp⟩
      · exact Or.inl ⟨Q, h, by simp⟩) (by rintro z (rfl | rfl); exacts [k.out0.1, k.out0.2.1])
    (by rintro z (rfl | rfl); exacts [⟨f, hf, Xf⟩, ⟨f', hf', Yf⟩]) hf (by
      rintro p (rfl | rfl); exacts [isym' Pf, isym' Qf])
  obtain ⟨γ, hγ, γφ, Pγ, Qγ⟩ : ∃ γ ∈ t₁, ⟪x γ, x φ⟫_ℝ ≠ 0 ∧ ⟪x P, x γ⟫_ℝ ≠ 0 ∧ ⟪x Q, x γ⟫_ℝ ≠ 0 := by
    by_cases e : ⟪x φ, x g⟫_ℝ = 0
    · exact ⟨g', hg', isym' (k.one hφ hg hg' n e), Pg', Qg'⟩
    · exact ⟨g, hg, isym' e, Pg, Qg⟩
  have sub : ({P, Q, φ} : Set V) ⊆ c := by
    rintro p (rfl | rfl | rfl); exacts [c1 (by simp), c1 (by simp), φc]
  obtain ⟨d, -, d2, -, d4, d5⟩ := insert_axis k.hs.rays k.hs.base k.b1 c2 sub (Z := {X, Y}) c3 (by
      intro t ht n1
      by_cases n0 : t = t₀
      · exact ⟨φ, n0 ▸ hφ, φc⟩
      exact c5 t (Finset.mem_erase.2 ⟨n1, ht⟩) n0) (by
      intro t ht n1
      by_cases n0 : t = t₀
      · exact Or.inl ⟨φ, n0 ▸ hφ, by simp⟩
      rcases k.hit t ht n0 n1 with h | h | h | h
      · exact Or.inr ⟨X, by simp, h⟩
      · exact Or.inr ⟨Y, by simp, h⟩
      · exact Or.inl ⟨P, h, by simp⟩
      · exact Or.inl ⟨Q, h, by simp⟩) (by rintro z (rfl | rfl); exacts [k.out1.1, k.out1.2.1])
    (by rintro z (rfl | rfl); exacts [⟨g, hg, Xg⟩, ⟨g', hg', Yg⟩]) hγ (by
      rintro p (rfl | rfl | rfl); exacts [isym' Pγ, isym' Qγ, γφ])
  obtain ⟨t, ht, hm⟩ := k.hs.uncol d d2
  have : Hits d t := by
    by_cases n1 : t = t₁
    · exact n1 ▸ d4
    · exact d5 t ht n1
  obtain ⟨v, v1, v2⟩ := this
  exact hm v v1 v2

/-- Three rays, the last possibly an added axis, without a right angle. -/
theorem free3 {P Q g : V} (h1 : ⟪x P, x Q⟫_ℝ ≠ 0) (h2 : ⟪x P, x g⟫_ℝ ≠ 0) (h3 : ⟪x Q, x g⟫_ℝ ≠ 0) : NoRightAngle x {P, Q, g} := by
  rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl) n
  exacts [absurd rfl n, h1, h2, isym' h1, absurd rfl n, h3, isym' h2, isym' h3, absurd rfl n]

end MissThree
