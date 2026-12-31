import IslandField.Double

/-!
# The field of squared cosines from one selection (math-model 064b)

Throughout: `x` has no right-angle colouring (`IsKS`), `S` is a one-failure independent set with missed base `F` (`IsOneFailure`), and `S` has representatives with all
mutual inner products positive (`Positive`).  No order, no criticality and no maximality of `S` is assumed.  What depends on the order is only whether `S` (with one
axis) generates; that is a hypothesis here, and `through_thirty` takes it from `OneFailure.recover` (059c).
-/

open scoped InnerProductSpace
open TriangleRules CosineField LinearRelations OneFailure SevenPairs

namespace IslandField

variable {V : Type} {x : V → E} {S : Set V} {F : Fin 3 → V}

/-! ### Units, and the two cases of section 1 together -/

/-- Unit representatives with positive products, 0 outside `S`. -/
theorem Positive.units0 (h : Positive x S) : ∃ y : V → E, (∀ v ∈ S, ⟪y v, y v⟫_ℝ = 1 ∧ ∃ r : ℝ, r ≠ 0 ∧ y v = r • x v) ∧ (∀ v ∉ S, y v = 0) ∧
    ∀ v ∈ S, ∀ w ∈ S, 0 < ⟪y v, y w⟫_ℝ := by
  classical
  obtain ⟨y, h1, h2⟩ := h.units
  exact ⟨fun v => if v ∈ S then y v else 0, fun v hv => by simpa only [if_pos hv] using h1 v hv, fun v hv => ite_eq_right hv,
    fun v hv w hw => by simpa only [if_pos hv, if_pos hw] using h2 v hv w hw⟩

/-- **Section 1**: the rays of `S` are known over the field `L` of their own squared cosines. -/
theorem known (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) (hp : Positive x S) : Known (partField x S) x S := by
  obtain ⟨y, hy, hz, pos⟩ := hp.units0
  have hL : ∀ v ∈ S, ∀ w ∈ S, ⟪y v, y w⟫_ℝ ^ 2 ∈ partField x S := fun v hv w hw => by
    rw [← cosSq_units hy hv hw]; exact Subfield.subset_closure ⟨v, hv, w, hw, rfl⟩
  by_cases one : ∃ i s, ∀ a, a ∈ blockers (orthGraph x) S (F i) ↔ a = s
  · obtain ⟨i, s, hs⟩ := one
    obtain ⟨a, b, m, -, -⟩ := exact_product hx h hs
    obtain ⟨sS, aS, bS⟩ := m.mem
    have c1 := cosSq_units hy aS sS
    have c2 := cosSq_units hy sS bS
    have l1 := m.left.2; have l2 := m.right.2
    rw [c1, real_inner_comm] at l1
    rw [c2] at l2
    have p1 := pos s sS a aS; have p2 := pos s sS b bS
    refine known_of_middle hy hL (fun v hv w hw => (pos v hv w hw).ne') sS aS bS l1 l2 ?_ fun t ht => ?_
    · have := m.cosines
      rw [cosSq_units hy aS bS, c1, c2, ← mul_pow] at this
      rw [real_inner_comm (y a) (y s)]
      exact (pow_left_inj₀ (pos a aS b bS).le (mul_pos (pos a aS s sS) p2).le two_ne_zero).1 this
    · have q1 := pos a aS t ht; have q2 := pos b bS t ht; have q3 := pos s sS t ht
      have d1 : 0 < 1 / ⟪y s, y a⟫_ℝ ^ 2 - 1 := sub_pos.2 ((one_lt_div (by positivity)).2 l1)
      have d2 : 0 < 1 / ⟪y s, y b⟫_ℝ ^ 2 - 1 := sub_pos.2 ((one_lt_div (by positivity)).2 l2)
      positivity
  · push Not at one
    obtain ⟨e, he⟩ := exists_signed hx h hy hz pos
    choose u hu using blockers_nonempty (square_of_ks hx) h (noColouring_of_ks hx)
    have two : ∀ i, ∃ u' ∈ blockers (orthGraph x) S (F i), u i ≠ u' := fun i => by
      by_contra n
      push Not at n
      obtain ⟨a, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := one i (u i)
      · exact h2 (n _ h1).symm
      · exact h1 (h2 ▸ hu i)
    obtain ⟨u', h1, h2⟩ := two 0
    obtain ⟨v', h3, h4⟩ := two 1
    exact known_of_double hy hx h hL he (hu 0) h1 (hu 1) h3 (hu 2) h2 h4

theorem partField_le_cosField : partField x S ≤ cosField x := Subfield.closure_le.2 (by
  rintro _ ⟨v, -, w, -, rfl⟩; exact Subfield.subset_closure ⟨v, w, rfl⟩)

/-- What is generated from rays known over `K` has its squared cosines in `K`. -/
theorem cosField_le_of_known (hx : IsKS x) {K : Subfield ℝ} {β : Module.Basis (Fin 3) ℝ E} (hG : GramIn K β) {Y : Set V} (hY : ∀ v ∈ Y, IsKRay K β (x v))
    (h : reached x Y = Set.univ) : cosField x ≤ K := by
  have k : ∀ v, IsKRay K β (x v) := fun v => EightPairs.reached_kRays hG hx (Y := Y) hY (h ▸ Set.mem_univ v)
  refine Subfield.closure_le.2 ?_
  rintro _ ⟨v, w, rfl⟩
  exact cosSq_kray hG (k v) (k w)

/-- **`K = L` when `S` generates.** -/
theorem field_eq (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) (hp : Positive x S) (hr : reached x S = Set.univ) : cosField x = partField x S := by
  obtain ⟨β, hG, hS⟩ := known hx h hp
  exact le_antisymm (cosField_le_of_known hx hG hS hr) partField_le_cosField

/-! ### Section 2: the discriminant -/

/-- The three squared cosines of three blockers in the frame. -/
theorem three_cosines {y : V → E} (hy : ∀ v ∈ S, ⟪y v, y v⟫_ℝ = 1 ∧ ∃ r : ℝ, r ≠ 0 ∧ y v = r • x v) {e : Fin 3 → E} (he : Signed x S F y e) {u : Fin 3 → V}
    (hu : ∀ i, u i ∈ blockers (orthGraph x) S (F i)) :
    cosSq (x (u 0)) (x (u 1)) = ⟪e 2, y (u 0)⟫_ℝ ^ 2 * ⟪e 2, y (u 1)⟫_ℝ ^ 2 ∧
    cosSq (x (u 0)) (x (u 2)) = (1 - ⟪e 2, y (u 0)⟫_ℝ ^ 2) * ⟪e 1, y (u 2)⟫_ℝ ^ 2 ∧
    cosSq (x (u 1)) (x (u 2)) = (1 - ⟪e 2, y (u 1)⟫_ℝ ^ 2) * (1 - ⟪e 1, y (u 2)⟫_ℝ ^ 2) ∧
    ⟪e 1, y (u 0)⟫_ℝ ^ 2 = 1 - ⟪e 2, y (u 0)⟫_ℝ ^ 2 ∧ ⟪e 0, y (u 1)⟫_ℝ ^ 2 = 1 - ⟪e 2, y (u 1)⟫_ℝ ^ 2 ∧ ⟪e 0, y (u 2)⟫_ℝ ^ 2 = 1 - ⟪e 1, y (u 2)⟫_ℝ ^ 2 := by
  have z0 := he.zero _ 0 (hu 0).2; have z1 := he.zero _ 1 (hu 1).2; have z2 := he.zero _ 2 (hu 2).2
  have n0 := (hy _ (hu 0).1).1; have n1 := (hy _ (hu 1).1).1; have n2 := (hy _ (hu 2).1).1
  rw [he.expand, z0] at n0; rw [he.expand, z1] at n1; rw [he.expand, z2] at n2
  have m0 : ⟪e 1, y (u 0)⟫_ℝ ^ 2 = 1 - ⟪e 2, y (u 0)⟫_ℝ ^ 2 := by linarith
  have m1 : ⟪e 0, y (u 1)⟫_ℝ ^ 2 = 1 - ⟪e 2, y (u 1)⟫_ℝ ^ 2 := by linarith
  have m2 : ⟪e 0, y (u 2)⟫_ℝ ^ 2 = 1 - ⟪e 1, y (u 2)⟫_ℝ ^ 2 := by linarith
  refine ⟨?_, ?_, ?_, m0, m1, m2⟩
  · rw [cosSq_units hy (hu 0).1 (hu 1).1, he.expand, z0, z1]; ring
  · rw [cosSq_units hy (hu 0).1 (hu 2).1, he.expand, z0, z2, ← m0]; ring
  · rw [cosSq_units hy (hu 1).1 (hu 2).1, he.expand, z1, z2, ← m1, ← m2]; ring

/-- **`D ≥ 0`, and `D` is the square of a geometric number**: in a frame along `F` (unit vectors `e i`), for unit representatives `y`,
`D = ((u₃ v₁ w₂)² - (u₂ v₃ w₁)²)²`.  Any blocker of each axis will do; no generation is assumed. -/
theorem disc_geometric (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) (hp : Positive x S) {u : Fin 3 → V} (hu : ∀ i, u i ∈ blockers (orthGraph x) S (F i)) :
    ∃ (y : V → E) (e : Fin 3 → E), (∀ v ∈ S, ⟪y v, y v⟫_ℝ = 1 ∧ ∃ r : ℝ, r ≠ 0 ∧ y v = r • x v) ∧ Signed x S F y e ∧
      discOf x (u 0) (u 1) (u 2) = ((⟪e 2, y (u 0)⟫_ℝ * ⟪e 0, y (u 1)⟫_ℝ * ⟪e 1, y (u 2)⟫_ℝ) ^ 2 - (⟪e 1, y (u 0)⟫_ℝ * ⟪e 2, y (u 1)⟫_ℝ * ⟪e 0, y (u 2)⟫_ℝ) ^ 2) ^ 2 := by
  obtain ⟨y, hy, hz, pos⟩ := hp.units0
  obtain ⟨e, he⟩ := exists_signed hx h hy hz pos
  obtain ⟨c1, c2, c3, m0, m1, m2⟩ := three_cosines hy he hu
  refine ⟨y, e, hy, he, ?_⟩
  rw [discOf, c1, c2, c3, disc_square, mul_pow, mul_pow, mul_pow, mul_pow, m0, m1, m2]

theorem disc_nonneg (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) (hp : Positive x S) {u : Fin 3 → V} (hu : ∀ i, u i ∈ blockers (orthGraph x) S (F i)) :
    0 ≤ discOf x (u 0) (u 1) (u 2) := by
  obtain ⟨y, e, -, -, eq⟩ := disc_geometric hx h hp hu
  rw [eq]; positivity

/-- **When `D = 0`**: exactly when the three blockers are the shadows of one direction on the three planes of `F`. -/
theorem disc_zero_iff (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) (hp : Positive x S) {u : Fin 3 → V} (hu : ∀ i, u i ∈ blockers (orthGraph x) S (F i)) :
    discOf x (u 0) (u 1) (u 2) = 0 ↔ Shadows x F u := by
  obtain ⟨y, e, hy, he, hD⟩ := disc_geometric hx h hp hu
  have z0 := he.zero _ 0 (hu 0).2; have z1 := he.zero _ 1 (hu 1).2; have z2 := he.zero _ 2 (hu 2).2
  have p01 := he.pos _ (hu 0).1 0 (hu 0).2 1 (by decide); have p02 := he.pos _ (hu 0).1 0 (hu 0).2 2 (by decide)
  have p10 := he.pos _ (hu 1).1 1 (hu 1).2 0 (by decide); have p12 := he.pos _ (hu 1).1 1 (hu 1).2 2 (by decide)
  have p20 := he.pos _ (hu 2).1 2 (hu 2).2 0 (by decide); have p21 := he.pos _ (hu 2).1 2 (hu 2).2 1 (by decide)
  have e1 : discOf x (u 0) (u 1) (u 2) = 0 ↔ ⟪e 2, y (u 0)⟫_ℝ * ⟪e 0, y (u 1)⟫_ℝ * ⟪e 1, y (u 2)⟫_ℝ = ⟪e 1, y (u 0)⟫_ℝ * ⟪e 2, y (u 1)⟫_ℝ * ⟪e 0, y (u 2)⟫_ℝ := by
    rw [hD, pow_eq_zero_iff two_ne_zero, sub_eq_zero]
    exact pow_left_inj₀ (by positivity) (by positivity) two_ne_zero
  rw [e1]
  -- equality of vectors is equality of the coordinates in the frame
  have ext : ∀ p q : E, (∀ i, ⟪e i, p⟫_ℝ = ⟪e i, q⟫_ℝ) → p = q := fun p q hpq => by
    have : ⟪p - q, p - q⟫_ℝ = 0 := by rw [he.expand]; simp only [inner_sub_right, hpq, sub_self, mul_zero, add_zero]
    exact sub_eq_zero.1 (inner_self_eq_zero.1 this)
  have ee : ∀ i j, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 := fun i j => by
    split_ifs with c
    · rw [c]; exact he.norm j
    · exact he.orth i j c
  constructor
  · intro eq
    obtain ⟨t, t0, t1, t2⟩ : ∃ t : E, ⟪e 0, t⟫_ℝ = ⟪e 0, y (u 1)⟫_ℝ / ⟪e 2, y (u 1)⟫_ℝ ∧ ⟪e 1, t⟫_ℝ = ⟪e 1, y (u 0)⟫_ℝ / ⟪e 2, y (u 0)⟫_ℝ ∧ ⟪e 2, t⟫_ℝ = 1 := by
      refine ⟨(⟪e 0, y (u 1)⟫_ℝ / ⟪e 2, y (u 1)⟫_ℝ) • e 0 + (⟪e 1, y (u 0)⟫_ℝ / ⟪e 2, y (u 0)⟫_ℝ) • e 1 + e 2, ?_, ?_, ?_⟩ <;>
        simp only [inner_add_right, real_inner_smul_right, ee] <;> simp
    -- it is enough to use the unit vectors
    have go : ∀ i (c d : ℝ), c ≠ 0 → t = c • y (u i) + d • e i → ∃ c d : ℝ, c ≠ 0 ∧ t = c • x (u i) + d • x (F i) := fun i c d hc h1 => by
      obtain ⟨-, r, hr, e2⟩ := hy _ (hu i).1
      obtain ⟨r', -, e3⟩ := he.axis i
      exact ⟨c * r, d * r', mul_ne_zero hc hr, by rw [h1, e2, e3, smul_smul, smul_smul]⟩
    refine ⟨t, fun i => ?_⟩
    fin_cases i
    · refine go 0 (⟪e 2, y (u 0)⟫_ℝ)⁻¹ (⟪e 0, t⟫_ℝ) (inv_ne_zero p02.ne') (ext _ _ fun i => ?_)
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ee]
      fin_cases i
      · simp [z0]
      · show ⟪e 1, t⟫_ℝ = _; rw [t1]; simp; field_simp
      · show ⟪e 2, t⟫_ℝ = _; rw [t2]; simp; field_simp
    · refine go 1 (⟪e 2, y (u 1)⟫_ℝ)⁻¹ (⟪e 1, t⟫_ℝ) (inv_ne_zero p12.ne') (ext _ _ fun i => ?_)
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ee]
      fin_cases i
      · show ⟪e 0, t⟫_ℝ = _; rw [t0]; simp; field_simp
      · simp [z1]
      · show ⟪e 2, t⟫_ℝ = _; rw [t2]; simp; field_simp
    · refine go 2 (⟪e 1, y (u 0)⟫_ℝ / (⟪e 2, y (u 0)⟫_ℝ * ⟪e 1, y (u 2)⟫_ℝ)) (⟪e 2, t⟫_ℝ) (div_pos p01 (mul_pos p02 p21)).ne' (ext _ _ fun i => ?_)
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ee]
      fin_cases i
      · show ⟪e 0, t⟫_ℝ = ⟪e 1, y (u 0)⟫_ℝ / (⟪e 2, y (u 0)⟫_ℝ * ⟪e 1, y (u 2)⟫_ℝ) * ⟪e 0, y (u 2)⟫_ℝ + _ * (if (0 : Fin 3) = 2 then 1 else 0)
        rw [t0, ite_eq_right (by decide), mul_zero, add_zero, div_mul_eq_mul_div, div_eq_div_iff p12.ne' (mul_pos p02 p21).ne']; linear_combination eq
      · show ⟪e 1, t⟫_ℝ = ⟪e 1, y (u 0)⟫_ℝ / (⟪e 2, y (u 0)⟫_ℝ * ⟪e 1, y (u 2)⟫_ℝ) * ⟪e 1, y (u 2)⟫_ℝ + _ * (if (1 : Fin 3) = 2 then 1 else 0)
        rw [t1, ite_eq_right (by decide), mul_zero, add_zero]; field_simp
      · simp [z2]
  · rintro ⟨t, ht⟩
    have co : ∀ i, ∃ c : ℝ, c ≠ 0 ∧ ∀ j, j ≠ i → ⟪e j, t⟫_ℝ = c * ⟪e j, y (u i)⟫_ℝ := fun i => by
      obtain ⟨c, d, hc, et⟩ := ht i
      obtain ⟨-, r, hr, e2⟩ := hy _ (hu i).1
      obtain ⟨r', hr', e3⟩ := he.axis i
      refine ⟨c * r⁻¹, mul_ne_zero hc (inv_ne_zero hr), fun j hj => ?_⟩
      have o : ⟪e j, x (F i)⟫_ℝ = 0 := by
        have := he.orth j i hj; rw [e3, real_inner_smul_right] at this; exact (mul_eq_zero.1 this).resolve_left hr'
      rw [et, inner_add_right, real_inner_smul_right, real_inner_smul_right, o, mul_zero, add_zero, e2, real_inner_smul_right]; field_simp
    obtain ⟨a, a0, ha⟩ := co 0
    obtain ⟨b, b0, hb⟩ := co 1
    obtain ⟨c, c0, hc⟩ := co 2
    have k1 := (ha 1 (by decide)).symm.trans (hc 1 (by decide))
    have k2 := (ha 2 (by decide)).symm.trans (hb 2 (by decide))
    have k3 := (hb 0 (by decide)).symm.trans (hc 0 (by decide))
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero a0 b0) c0) ?_
    calc a * b * c * (⟪e 2, y (u 0)⟫_ℝ * ⟪e 0, y (u 1)⟫_ℝ * ⟪e 1, y (u 2)⟫_ℝ)
        = (a * ⟪e 2, y (u 0)⟫_ℝ) * (b * ⟪e 0, y (u 1)⟫_ℝ) * (c * ⟪e 1, y (u 2)⟫_ℝ) := by ring
      _ = a * b * c * (⟪e 1, y (u 0)⟫_ℝ * ⟪e 2, y (u 1)⟫_ℝ * ⟪e 0, y (u 2)⟫_ℝ) := by rw [k2, k3, ← k1]; ring

theorem IsKRay.mono {K K' : Subfield ℝ} (h : K ≤ K') {β : Module.Basis (Fin 3) ℝ E} {p : E} (hp : IsKRay K β p) : IsKRay K' β p :=
  ⟨hp.1, hp.2.imp fun _ hr => ⟨hr.1, fun i => h (hr.2 i)⟩⟩

/-- **The theorem of section 2, any order.**  If `S` with one ray of the missed base generates, then for ANY choice of a blocker `u i` of each axis
`K = L(√D)`, `D` in `L`, `D ≥ 0`. -/
theorem field_disc (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) (hp : Positive x S) {i : Fin 3} (hr : reached x (insert (F i) S) = Set.univ) {u : Fin 3 → V}
    (hu : ∀ i, u i ∈ blockers (orthGraph x) S (F i)) :
    cosField x = rootsField (partField x S) {discOf x (u 0) (u 1) (u 2)} ∧ discOf x (u 0) (u 1) (u 2) ∈ partField x S ∧ 0 ≤ discOf x (u 0) (u 1) (u 2) := by
  have mem : ∀ {v w}, v ∈ S → w ∈ S → cosSq (x v) (x w) ∈ partField x S := fun hv hw => Subfield.subset_closure ⟨_, hv, _, hw, rfl⟩
  have hD : discOf x (u 0) (u 1) (u 2) ∈ partField x S := by
    have h1 := mem (hu 0).1 (hu 1).1; have h2 := mem (hu 0).1 (hu 2).1; have h3 := mem (hu 1).1 (hu 2).1
    have four : (4 : ℝ) ∈ partField x S := by exact_mod_cast natCast_mem (partField x S) 4
    exact Subfield.sub_mem _ (Subfield.pow_mem _ (Subfield.sub_mem _ (Subfield.sub_mem _ (Subfield.sub_mem _ (Subfield.one_mem _) h1) h2) h3) 2)
      (Subfield.mul_mem _ (Subfield.mul_mem _ (Subfield.mul_mem _ four h1) h2) h3)
  refine ⟨?_, hD, disc_nonneg hx h hp hu⟩
  -- the axis `F 2` generates as well
  have hr2 : reached x (insert (F 2) S) = Set.univ := by
    have sub : S ⊆ reached x (insert (F 2) S) := fun v hv => .start v (Or.inr hv)
    have all := axes_reached hx h sub (i := 2) (.start _ (Or.inl rfl))
    refine Set.eq_univ_of_univ_subset (hr ▸ reached_mono fun v hv => ?_)
    rcases hv with rfl | hv
    exacts [all i, sub hv]
  obtain ⟨β, hG, hS⟩ := known hx h hp
  obtain ⟨y, hy, hz, pos⟩ := hp.units0
  obtain ⟨e, he⟩ := exists_signed hx h hy hz pos
  obtain ⟨c1, c2, c3, -, -, -⟩ := three_cosines hy he hu
  have z0 := he.zero _ 0 (hu 0).2; have z1 := he.zero _ 1 (hu 1).2; have z2 := he.zero _ 2 (hu 2).2
  have p01 := he.pos _ (hu 0).1 0 (hu 0).2 1 (by decide); have p02 := he.pos _ (hu 0).1 0 (hu 0).2 2 (by decide)
  have p10 := he.pos _ (hu 1).1 1 (hu 1).2 0 (by decide); have p12 := he.pos _ (hu 1).1 1 (hu 1).2 2 (by decide)
  have p20 := he.pos _ (hu 2).1 2 (hu 2).2 0 (by decide); have p21 := he.pos _ (hu 2).1 2 (hu 2).2 1 (by decide)
  have h1 := mem (hu 0).1 (hu 1).1; have h2 := mem (hu 0).1 (hu 2).1; have h3 := mem (hu 1).1 (hu 2).1
  have r1 : cosSq (x (u 1)) (x (u 2)) ≠ 1 := (cosSq_lt_one hx fun c => blocker_one (square_of_ks hx) h (hu 1).1 (by decide : (1 : Fin 3) ≠ 2) (hu 1).2 (by rw [c]; exact (hu 2).2)).ne
  rw [c1] at h1; rw [c2] at h2; rw [c3] at h3 r1
  obtain ⟨inU, least⟩ := root_field h1 h2 h3 r1
  set K := rootsField (partField x S) {discOf x (u 0) (u 1) (u 2)} with hK
  have eD : disc (⟪e 2, y (u 0)⟫_ℝ ^ 2 * ⟪e 2, y (u 1)⟫_ℝ ^ 2) ((1 - ⟪e 2, y (u 0)⟫_ℝ ^ 2) * ⟪e 1, y (u 2)⟫_ℝ ^ 2)
      ((1 - ⟪e 2, y (u 1)⟫_ℝ ^ 2) * (1 - ⟪e 1, y (u 2)⟫_ℝ ^ 2)) = discOf x (u 0) (u 1) (u 2) := by rw [discOf, c1, c2, c3]
  rw [eD, ← hK] at inU least
  have LK : partField x S ≤ K := fun z hz => Subfield.subset_closure (Or.inl hz)
  apply le_antisymm
  · -- `F 2` is known over `K`
    have hG' : GramIn K β := fun i j => LK (hG i j)
    have hS' : ∀ v ∈ S, IsKRay K β (x v) := fun v hv => IsKRay.mono LK (hS v hv)
    have yk : ∀ v ∈ S, IsKRay K β (y v) := fun v hv => by
      obtain ⟨n, r, hr, e1⟩ := hy v hv
      obtain ⟨q, hq, -, c, -, e2⟩ := (hS' v hv).vec
      exact isKRay_iff.2 ⟨fun c => by rw [c, inner_zero_left] at n; norm_num at n, q, hq, r * c, by rw [e1, e2, smul_smul]⟩
    obtain ⟨u', ku, -, c, hc, eu⟩ := (yk _ (hu 0).1).vec
    obtain ⟨v', kv, -, d, hd, ev⟩ := (yk _ (hu 1).1).vec
    have uu := (hy _ (hu 0).1).1
    rw [eu, real_inner_smul_left, real_inner_smul_right] at uu
    have uv : ⟪y (u 0), y (u 1)⟫_ℝ = ⟪e 2, y (u 0)⟫_ℝ * ⟪e 2, y (u 1)⟫_ℝ := by rw [he.expand, z0, z1]; ring
    have uv0 : ⟪y (u 0), y (u 1)⟫_ℝ ≠ 0 := by rw [uv]; positivity
    have uv' : ⟪y (u 0), y (u 1)⟫_ℝ = c * d * ⟪u', v'⟫_ℝ := by rw [eu, ev, real_inner_smul_left, real_inner_smul_right]; ring
    have w0 : ⟪u', v'⟫_ℝ ≠ 0 := fun h0 => uv0 (by rw [uv', h0, mul_zero])
    -- a vector over `K` in the plane of `u` and `v`, at a right angle to the axis
    let g := ⟪e 2, y (u 0)⟫_ℝ ^ 2 * ⟪u', u'⟫_ℝ / ⟪u', v'⟫_ℝ
    have gK : g ∈ K := K.div_mem (K.mul_mem inU (ku.inner hG' ku)) (ku.inner hG' kv)
    let n := u' - g • v'
    have cn : c • n = y (u 0) - (⟪e 2, y (u 0)⟫_ℝ / ⟪e 2, y (u 1)⟫_ℝ) • y (u 1) := by
      have k : c * g = ⟪e 2, y (u 0)⟫_ℝ / ⟪e 2, y (u 1)⟫_ℝ * d := by
        have q : ⟪e 2, y (u 0)⟫_ℝ * ⟪e 2, y (u 1)⟫_ℝ = c * d * ⟪u', v'⟫_ℝ := uv.symm.trans uv'
        simp only [g]
        rw [mul_div_assoc', div_mul_eq_mul_div, div_eq_div_iff w0 p12.ne']
        linear_combination (⟪e 2, y (u 0)⟫_ℝ * c * ⟪u', u'⟫_ℝ) * q + (⟪e 2, y (u 0)⟫_ℝ * d * ⟪u', v'⟫_ℝ) * uu
      simp only [n]
      rw [smul_sub, smul_smul, k, ← smul_smul, ← ev, ← eu]
    have n2 : ⟪e 2, n⟫_ℝ = 0 := by
      have : c * ⟪e 2, n⟫_ℝ = 0 := by
        rw [← real_inner_smul_right, cn, inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ p12.ne', sub_self]
      exact (mul_eq_zero.1 this).resolve_left hc
    have nc0 : c * ⟪e 0, n⟫_ℝ < 0 := by
      rw [← real_inner_smul_right, cn, inner_sub_right, real_inner_smul_right, z0, zero_sub, neg_neg_iff_pos]; positivity
    have nc1 : 0 < c * ⟪e 1, n⟫_ℝ := by
      rw [← real_inner_smul_right, cn, inner_sub_right, real_inner_smul_right, z1, mul_zero, sub_zero]; exact p01
    have n0 : n ≠ 0 := fun c0 => by rw [c0, inner_zero_right, mul_zero] at nc1; exact lt_irrefl _ nc1
    have kn : IsKRay K β n := isKRay_iff.2 ⟨n0, n, ku.sub (kv.smul gK), 1, (one_smul _ _).symm⟩
    obtain ⟨r, hr', e2⟩ := he.axis 2
    have ax : ∀ p, ⟪e 2, p⟫_ℝ = 0 → ⟪x (F 2), p⟫_ℝ = 0 := fun p o => by
      rw [e2, real_inner_smul_left] at o; exact (mul_eq_zero.1 o).resolve_left hr'
    have kF : IsKRay K β (x (F 2)) := by
      refine kray_of_two hG' (hx.ne_zero _) (yk _ (hu 2).1) kn (fun s es => ?_) (ax _ z2) (ax _ n2)
      rw [es, real_inner_smul_right] at nc0 nc1
      have : 0 < c * (s * ⟪e 1, y (u 2)⟫_ℝ) * ⟪e 0, y (u 2)⟫_ℝ := mul_pos nc1 p20
      have : c * (s * ⟪e 0, y (u 2)⟫_ℝ) * ⟪e 1, y (u 2)⟫_ℝ < 0 := mul_neg_of_neg_of_pos nc0 p21
      linarith [show c * (s * ⟪e 1, y (u 2)⟫_ℝ) * ⟪e 0, y (u 2)⟫_ℝ = c * (s * ⟪e 0, y (u 2)⟫_ℝ) * ⟪e 1, y (u 2)⟫_ℝ by ring]
    exact cosField_le_of_known hx hG' (Y := insert (F 2) S) (by rintro v (rfl | hv); exacts [kF, hS' v hv]) hr2
  · refine least _ partField_le_cosField ?_
    -- `U` is a squared cosine with the axis
    obtain ⟨r, hr', e2⟩ := he.axis 2
    obtain ⟨-, s, hs, e1⟩ := hy _ (hu 0).1
    have : ⟪e 2, y (u 0)⟫_ℝ ^ 2 = cosSq (x (F 2)) (x (u 0)) := by
      rw [← smul_cosSq hr' hs, ← e2, ← e1, cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, he.norm, (hy _ (hu 0).1).1]; simp
    rw [this]; exact Subfield.subset_closure ⟨_, _, rfl⟩

/-- **`[K : L]` is 1 or 2, any order**, if `S` with one ray of the missed base generates. -/
theorem degree (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) (hp : Positive x S) {i : Fin 3} (hr : reached x (insert (F i) S) = Set.univ) :
    (cosField x = partField x S ∧ (partField x S).relfinrank (cosField x) = 1) ∨ (partField x S).relfinrank (cosField x) = 2 := by
  choose u hu using blockers_nonempty (square_of_ks hx) h (noColouring_of_ks hx)
  obtain ⟨e, hD, h0⟩ := field_disc hx h hp hr hu
  rw [e]; exact degree_roots hD h0

/-- If `S` generates alone, `D` is a square in `L`. -/
theorem disc_square_of_alone (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) (hp : Positive x S) (hr : reached x S = Set.univ) {u : Fin 3 → V}
    (hu : ∀ i, u i ∈ blockers (orthGraph x) S (F i)) : ∃ d ∈ partField x S, discOf x (u 0) (u 1) (u 2) = d ^ 2 := by
  have hr' : reached x (insert (F 0) S) = Set.univ := Set.eq_univ_of_univ_subset (hr ▸ reached_mono fun v hv => .start v (Or.inr hv))
  obtain ⟨e, -, h0⟩ := field_disc hx h hp hr' hu
  refine ⟨√(discOf x (u 0) (u 1) (u 2)), ?_, (Real.sq_sqrt h0).symm⟩
  rw [← field_eq hx h hp hr, e]
  exact Subfield.subset_closure (Or.inr ⟨_, rfl, rfl⟩)

/-- If `D = 0`, then `K = L` (also when `S` does not generate alone). -/
theorem field_eq_of_disc_zero (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) (hp : Positive x S) {i : Fin 3} (hr : reached x (insert (F i) S) = Set.univ)
    {u : Fin 3 → V} (hu : ∀ i, u i ∈ blockers (orthGraph x) S (F i)) (h0 : discOf x (u 0) (u 1) (u 2) = 0) : cosField x = partField x S := by
  rw [(field_disc hx h hp hr hu).1, h0]
  refine le_antisymm (Subfield.closure_le.2 ?_) fun r hr => Subfield.subset_closure (Or.inl hr)
  rintro r (hr | ⟨_, rfl, rfl⟩)
  · exact hr
  · rw [Real.sqrt_zero]; exact Subfield.zero_mem _

end IslandField
