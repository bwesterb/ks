import StrictOrder.Statement

/-!
# The order around a ray

`overlap_mul`: if `v` lies in the plane of the orthogonal vectors `y`, `y'`, and `u ⟂ y`, then
`overlap u v = overlap y' v * overlap u y'`.  So an arrow multiplies the overlap by `1 / cos²`.
-/

open scoped InnerProductSpace
open TriangleRules

namespace StrictOrder

section
variable {𝕜 : Type*} [RCLike 𝕜] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- `d` orthogonal nonzero vectors in dimension `d`, all but `b i`, `b j` orthogonal to `v`: then `v` lies
in the plane of `b i`, `b j`. -/
theorem in_plane {ι : Type*} [Fintype ι] {b : ι → F} (hd : Fintype.card ι = Module.finrank 𝕜 F)
    (b0 : ∀ i, b i ≠ 0) (bo : ∀ i j, i ≠ j → ⟪b i, b j⟫_𝕜 = 0) {v : F} {i j : ι} (hij : i ≠ j)
    (hv : ∀ k, k ≠ i → k ≠ j → ⟪b k, v⟫_𝕜 = 0) : ∃ α β : 𝕜, v = α • b i + β • b j := by
  classical
  have li : LinearIndependent 𝕜 b := linearIndependent_of_ne_zero_of_inner_eq_zero b0 (fun i j h => bo i j h)
  have : Nonempty ι := ⟨i⟩
  have hs := li.span_eq_top_of_card_eq_finrank hd
  have hm : v ∈ Submodule.span 𝕜 (Set.range b) := hs ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).1 hm
  have c0 : ∀ k, k ≠ i → k ≠ j → c k = 0 := by
    intro k hi hj
    have h := hv k hi hj
    rw [← hc, inner_sum, Finset.sum_eq_single k] at h
    · rw [inner_smul_right] at h
      exact (mul_eq_zero.1 h).resolve_right (inner_self_ne_zero.2 (b0 k))
    · intro l _ hl; rw [inner_smul_right, bo k l hl.symm, mul_zero]
    · simp
  refine ⟨c i, c j, ?_⟩
  rw [← hc]
  refine Finset.sum_eq_add i j hij (fun k _ h => by rw [c0 k h.1 h.2, zero_smul]) (by simp) (by simp)

theorem overlap_nonneg (x v : F) : 0 ≤ overlap 𝕜 x v := by unfold overlap; positivity

theorem overlap_lt_one {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (h : ∀ r : 𝕜, y ≠ r • x) :
    overlap 𝕜 x y < 1 := by
  have nx := norm_pos_iff.2 hx
  have ny := norm_pos_iff.2 hy
  unfold overlap
  rw [div_lt_one (by positivity), ← mul_pow]
  refine pow_lt_pow_left₀ (lt_of_le_of_ne (norm_inner_le_norm x y) fun e => ?_) (norm_nonneg _) two_ne_zero
  obtain ⟨r, -, hr⟩ := (norm_inner_eq_norm_iff hx hy).1 e
  exact h r hr

/-- `v` in the plane of `y ⟂ y'`: the two overlaps add up to 1. -/
theorem overlap_add {y y' v : F} (hy : y ≠ 0) (hy' : y' ≠ 0) (hv : v ≠ 0) (o : ⟪y, y'⟫_𝕜 = 0)
    {α β : 𝕜} (h : v = α • y + β • y') : overlap 𝕜 y v + overlap 𝕜 y' v = 1 := by
  have ny := norm_pos_iff.2 hy
  have ny' := norm_pos_iff.2 hy'
  have nv := norm_pos_iff.2 hv
  have o' : ⟪y', y⟫_𝕜 = 0 := inner_eq_zero_symm.1 o
  have e1 : ‖⟪y, v⟫_𝕜‖ = ‖α‖ * ‖y‖ ^ 2 := by
    rw [h, inner_add_right, inner_smul_right, inner_smul_right, o, mul_zero, add_zero, norm_mul,
      inner_self_eq_norm_sq_to_K]
    simp
  have e2 : ‖⟪y', v⟫_𝕜‖ = ‖β‖ * ‖y'‖ ^ 2 := by
    rw [h, inner_add_right, inner_smul_right, inner_smul_right, o', mul_zero, zero_add, norm_mul,
      inner_self_eq_norm_sq_to_K]
    simp
  have e3 : ‖v‖ ^ 2 = ‖α‖ ^ 2 * ‖y‖ ^ 2 + ‖β‖ ^ 2 * ‖y'‖ ^ 2 := by
    have := norm_add_sq (𝕜 := 𝕜) (α • y) (β • y')
    rw [← h, inner_smul_left, inner_smul_right, o, mul_zero, mul_zero, map_zero, mul_zero, add_zero,
      norm_smul, norm_smul] at this
    rw [this]; ring
  unfold overlap
  rw [e1, e2]
  field_simp
  rw [e3]

/-- The product rule: `u ⟂ y` and `v` in the plane of `y ⟂ y'`. -/
theorem overlap_mul {y y' v u : F} (hy' : y' ≠ 0) (o : ⟪y, y'⟫_𝕜 = 0)
    {α β : 𝕜} (h : v = α • y + β • y') (hu : ⟪u, y⟫_𝕜 = 0) :
    overlap 𝕜 u v = overlap 𝕜 y' v * overlap 𝕜 u y' := by
  have ny' := norm_pos_iff.2 hy'
  have o' : ⟪y', y⟫_𝕜 = 0 := inner_eq_zero_symm.1 o
  have e1 : ‖⟪u, v⟫_𝕜‖ = ‖β‖ * ‖⟪u, y'⟫_𝕜‖ := by
    rw [h, inner_add_right, inner_smul_right, inner_smul_right, hu, mul_zero, zero_add, norm_mul]
  have e2 : ‖⟪y', v⟫_𝕜‖ = ‖β‖ * ‖y'‖ ^ 2 := by
    rw [h, inner_add_right, inner_smul_right, inner_smul_right, o', mul_zero, zero_add, norm_mul,
      inner_self_eq_norm_sq_to_K]
    simp
  unfold overlap
  rw [e1, e2, div_mul_div_comm]
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have := norm_pos_iff.2 hu0
  have := norm_pos_iff.2 hv0
  field_simp

/-- The step up, for vectors in any inner product space. -/
theorem step_up {y y' v u : F} (hy' : y' ≠ 0) (hu0 : u ≠ 0) (o : ⟪y, y'⟫_𝕜 = 0)
    {α β : 𝕜} (h : v = α • y + β • y') (hu : ⟪u, y⟫_𝕜 = 0) (hvy : ∀ r : 𝕜, v ≠ r • y)
    (huy : ∀ r : 𝕜, y' ≠ r • u) : overlap 𝕜 u v < overlap 𝕜 y' v := by
  rw [overlap_mul hy' o h hu]
  have b0 : β ≠ 0 := by rintro rfl; exact hvy α (by rw [h, zero_smul, add_zero])
  have hv0 : v ≠ 0 := fun e => hvy 0 (by rw [e, zero_smul])
  have : 0 < overlap 𝕜 y' v := by
    have ny' := norm_pos_iff.2 hy'
    have := norm_pos_iff.2 hv0
    have e2 : ⟪y', v⟫_𝕜 ≠ 0 := by
      rw [h, inner_add_right, inner_smul_right, inner_smul_right, inner_eq_zero_symm.1 o, mul_zero,
        zero_add]
      exact mul_ne_zero b0 (inner_self_ne_zero.2 hy')
    have := norm_pos_iff.2 e2
    unfold overlap; positivity
  have h1 := overlap_lt_one hu0 hy' huy
  nlinarith

variable {V : Type*} {G : SimpleGraph V} {x : V → F}

theorem mates_plane (hd : Module.finrank 𝕜 F = 3) (hx : Embeds 𝕜 G x) {v y y' : V}
    (h : Mates G v y y') : ∃ α β : 𝕜, x v = α • x y + β • x y' := by
  obtain ⟨-, -, a, av, ay, ay', yy'⟩ := h
  have o := fun {p q : V} (h : G.Adj p q) => hx.orth p q h
  refine in_plane (𝕜 := 𝕜) (b := ![x a, x y, x y']) (i := 1) (j := 2) (by simp [hd]) ?_ ?_ (by decide) ?_
  · intro i; fin_cases i <;> simp [hx.ne_zero]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    · exact o ay
    · exact o ay'
    · exact o ay.symm
    · exact o yy'
    · exact o ay'.symm
    · exact o yy'.symm
  · intro k h1 h2
    fin_cases k
    · exact o av
    · exact absurd rfl h1
    · exact absurd rfl h2

theorem mates_symm {v y y' : V} (h : Mates G v y y') : Mates G v y' y := by
  obtain ⟨h1, h2, a, av, ay, ay', yy'⟩ := h
  exact ⟨h2, h1, a, av, ay', ay, yy'.symm⟩

theorem mates_sum (hd : Module.finrank 𝕜 F = 3) (hx : Embeds 𝕜 G x) {v y y' : V}
    (h : Mates G v y y') : overlap 𝕜 (x y) (x v) + overlap 𝕜 (x y') (x v) = 1 := by
  obtain ⟨α, β, e⟩ := mates_plane hd hx h
  obtain ⟨-, -, a, av, ay, ay', yy'⟩ := h
  exact overlap_add (hx.ne_zero _) (hx.ne_zero _) (hx.ne_zero _) (hx.orth _ _ yy') e

theorem arrow_lt' (hd : Module.finrank 𝕜 F = 3) (hx : Embeds 𝕜 G x) {v u y y' : V}
    (h : Mates G v y y') (hu : G.Adj u y) (hne : u ≠ y') :
    overlap 𝕜 (x u) (x v) < overlap 𝕜 (x y') (x v) := by
  obtain ⟨α, β, e⟩ := mates_plane hd hx h
  obtain ⟨h1, -, a, av, ay, ay', yy'⟩ := h
  exact step_up (hx.ne_zero _) (hx.ne_zero _) (hx.orth _ _ yy') e (hx.orth _ _ hu)
    (hx.not_parallel _ _ h1.symm) (hx.not_parallel _ _ hne)

theorem arrow_lt (hd : Module.finrank 𝕜 F = 3) (hx : Embeds 𝕜 G x) {v u u' : V}
    (h : Arrow G v u u') : overlap 𝕜 (x u) (x v) < overlap 𝕜 (x u') (x v) := by
  obtain ⟨hne, y, hu, h⟩ := h
  exact arrow_lt' hd hx h hu hne

theorem no_cycle (hd : Module.finrank 𝕜 F = 3) {v u : V}
    (h : Relation.TransGen (Arrow G v) u u) : ¬∃ x : V → F, Embeds 𝕜 G x := by
  rintro ⟨x, hx⟩
  have key : ∀ w, Relation.TransGen (Arrow G v) u w →
      overlap 𝕜 (x u) (x v) < overlap 𝕜 (x w) (x v) := by
    intro w h
    induction h with
    | single h => exact arrow_lt hd hx h
    | tail _ h ih => exact ih.trans (arrow_lt hd hx h)
  exact lt_irrefl _ (key u h)

theorem mate_unique (hd : Module.finrank 𝕜 F = 3) (hx : Embeds 𝕜 G x) {v y y' y'' : V}
    (h : Mates G v y y') (h' : Mates G v y y'') : y' = y'' := by
  by_contra hne
  have h1 := mates_sum hd hx h
  have h2 := mates_sum hd hx h'
  have hy : G.Adj y'' y := by obtain ⟨-, -, a, -, -, -, h⟩ := h'; exact h.symm
  have := arrow_lt' hd hx h hy (Ne.symm hne)
  linarith

end

theorem matesSum (𝕜 : Type*) [RCLike 𝕜] : MatesSum 𝕜 := fun _ _ hd hx _ _ _ h => mates_sum hd hx h
theorem crossSum (𝕜 : Type*) [RCLike 𝕜] : CrossSum 𝕜 := by
  intro V F _ _ G x hd hx v u y y' h hu hne
  have h1 := mates_sum hd hx h
  have h2 := arrow_lt' hd hx h hu hne
  linarith
theorem arrowLt (𝕜 : Type*) [RCLike 𝕜] : ArrowLt 𝕜 := fun _ _ hd hx _ _ _ h => arrow_lt hd hx h
theorem noCycle (𝕜 : Type*) [RCLike 𝕜] : NoCycle 𝕜 := fun _ _ _ hd h => no_cycle hd h
theorem mateUnique (𝕜 : Type*) [RCLike 𝕜] : MateUnique 𝕜 :=
  fun _ _ hd hx _ _ _ _ h h' => mate_unique hd hx h h'

theorem embeds_iff {V : Type*} {G : SimpleGraph V} {x : V → E} : Embeds ℝ G x ↔ IsEmbedding G x :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

theorem overlap_real (x v : E) : overlap ℝ x v = ThreeSquares.cosSq x v := by
  unfold overlap ThreeSquares.cosSq; rw [Real.norm_eq_abs, sq_abs]

end StrictOrder
