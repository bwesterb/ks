import ForcedProjections.Coplanar

/-! # Incidental contacts (057zzy, section 4) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles Topology

namespace ForcedProjections

variable {p q s t h : E} {F G : Fin 3 → E}

theorem swap_placement (P : Placement p q s t F G) : Placement s t p q G F :=
  ⟨⟨P.bases.g_ne, P.bases.f_ne, P.bases.g_orth, P.bases.f_orth, sw P.bases.xy, P.bases.sw, P.bases.tz, P.bases.pu, P.bases.qv⟩, P.G_unit, P.F_unit⟩

/-! ### At every placement -/

/-- `x` lies off the plane of the four rays and, for one of its two orientations, has a positive inner product with all four. -/
theorem x_positive (H : Four p q s t) (P : Placement p q s t F G) : (∀ h : E, h ≠ 0 → ⟪h, p⟫_ℝ = 0 → ⟪h, q⟫_ℝ = 0 → ⟪h, F 0⟫_ℝ ≠ 0) ∧
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * ⟪p, F 0⟫_ℝ ∧ 0 < ε * ⟪q, F 0⟫_ℝ ∧ 0 < ε * ⟪s, F 0⟫_ℝ ∧ 0 < ε * ⟪t, F 0⟫_ℝ := by
  obtain ⟨p0, q0, s0, t0⟩ := H.ne
  obtain ⟨T, r, r0, T0, e, -⟩ := H.param P
  obtain ⟨⟨h, h0, h1, h2, h3, h4⟩, ⟨a1, a2, a3, a4, a5, a6⟩, d1, -⟩ := H
  have T2 := sq_pos_of_ne_zero T0
  have g := gram_pos p0 d1
  constructor
  · intro h h0 h1 h2 h5
    obtain ⟨c, hc⟩ := along p0 d1 h0 (cr_l p q) (cr_r p q) h1 h2
    have := par_n (p := p) (q := q) (k := 1) T
    rw [e, real_inner_smul_right] at h5
    rw [hc, real_inner_smul_left, (mul_eq_zero.1 h5).resolve_left r0, mul_zero] at this
    exact mul_ne_zero (mul_ne_zero T0 one_ne_zero) g.ne' this.symm
  · have key : ∀ a : E, ⟪cr p q, a⟫_ℝ = 0 → 0 < ⟪p, a⟫_ℝ → 0 < ⟪q, a⟫_ℝ → 0 < ⟪a, par p q 1 T⟫_ℝ := fun a h1 h2 h3 => by
      have : ⟪a, par p q 1 T⟫_ℝ = ⟪p, q⟫_ℝ * T ^ 2 * ⟪p, a⟫_ℝ + ⟪q, a⟫_ℝ := by
        simp only [par, inner_add_right, real_inner_smul_right, sw h1, real_inner_comm p a, real_inner_comm q a]; ring
      rw [this]; positivity
    have k1 := key p (cr_l p q) (real_inner_self_pos.2 p0) (by rwa [real_inner_comm])
    have k2 := key q (cr_r p q) a1 (real_inner_self_pos.2 q0)
    have k3 := key s (flat h0 p0 d1 h1 h2 h3) a3 a5
    have k4 := key t (flat h0 p0 d1 h1 h2 h4) a4 a6
    rw [e]
    simp only [real_inner_smul_right]
    rcases lt_or_gt_of_ne r0 with hr | hr
    · have hr' := neg_pos.2 hr
      refine ⟨-1, Or.inr rfl, ?_, ?_, ?_, ?_⟩
      · linarith [mul_pos hr' k1]
      · linarith [mul_pos hr' k2]
      · linarith [mul_pos hr' k3]
      · linarith [mul_pos hr' k4]
    · refine ⟨1, Or.inl rfl, ?_, ?_, ?_, ?_⟩ <;> rw [one_mul]
      exacts [mul_pos hr k1, mul_pos hr k2, mul_pos hr k3, mul_pos hr k4]

theorem x_ne (H : Four p q s t) (P : Placement p q s t F G) : ⟪p, F 0⟫_ℝ ≠ 0 ∧ ⟪q, F 0⟫_ℝ ≠ 0 ∧ ⟪s, F 0⟫_ℝ ≠ 0 ∧ ⟪t, F 0⟫_ℝ ≠ 0 := by
  obtain ⟨-, ε, -, h1, h2, h3, h4⟩ := x_positive H P
  exact ⟨right_ne_zero_of_mul h1.ne', right_ne_zero_of_mul h2.ne', right_ne_zero_of_mul h3.ne', right_ne_zero_of_mul h4.ne'⟩

theorem y_ne (H : Four p q s t) (P : Placement p q s t F G) : ⟪p, G 0⟫_ℝ ≠ 0 ∧ ⟪q, G 0⟫_ℝ ≠ 0 ∧ ⟪s, G 0⟫_ℝ ≠ 0 ∧ ⟪t, G 0⟫_ℝ ≠ 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := x_ne H.swap (swap_placement P)
  exact ⟨h3, h4, h1, h2⟩

theorem perp_different {a b : E} (a0 : a ≠ 0) (b0 : b ≠ 0) (o : ⟪a, b⟫_ℝ = 0) : Different a b := fun r e => by
  rw [e, real_inner_smul_right] at o
  exact b0 (by rw [e, (mul_eq_zero.1 o).resolve_right (inner_self_ne_zero.2 a0), zero_smul])

/-- **The two bases are disjoint**: six different rays. -/
theorem bases_disjoint (H : Four p q s t) (P : Placement p q s t F G) : ∀ i j, Different (F i) (G j) := by
  obtain ⟨x1, x2, x3, x4⟩ := x_ne H P
  obtain ⟨y1, y2, y3, y4⟩ := y_ne H P
  have B := P.bases
  have mv : ∀ {a u w : E} {r : ℝ}, w = r • u → w ≠ 0 → ⟪a, w⟫_ℝ = 0 → ⟪a, u⟫_ℝ = 0 := fun {a u w r} e w0 h => by
    rw [e, real_inner_smul_right] at h
    exact (mul_eq_zero.1 h).resolve_left (by rintro rfl; exact w0 (by rw [e, zero_smul]))
  have mv' : ∀ {a u w : E} {r : ℝ}, w = r • u → ⟪a, u⟫_ℝ = 0 → ⟪a, w⟫_ℝ = 0 := fun {a u w r} e h => by
    rw [e, real_inner_smul_right, h, mul_zero]
  -- a common member of the last two places: `y` is the third ray of the first base
  have deep : ∀ i j k : Fin 3, i ≠ 0 → j ≠ 0 → k ≠ 0 → i ≠ k → ∀ {a : E}, ⟪a, F k⟫_ℝ = 0 → ⟪a, G 0⟫_ℝ ≠ 0 → Different (F i) (G j) :=
    fun i j k hi hj hk hik {a} ha hy r e => by
      have yF : ⟪G 0, F i⟫_ℝ = 0 := mv e (B.g_ne j) (B.g_orth 0 j hj.symm)
      obtain ⟨c, hc⟩ := along (B.f_ne 0) (perp_different (B.f_ne 0) (B.f_ne i) (B.f_orth 0 i hi.symm)) (B.f_ne k) (sw B.xy) yF
        (B.f_orth k 0 hk) (B.f_orth k i hik.symm)
      exact hy (mv' hc ha)
  intro i j
  fin_cases i <;> fin_cases j
  · exact perp_different (B.f_ne 0) (B.g_ne 0) B.xy
  · exact fun r e => x3 (mv e (B.g_ne 1) B.sw)
  · exact fun r e => x4 (mv e (B.g_ne 2) B.tz)
  · exact fun r e => y1 (mv' e B.pu)
  · exact deep 1 1 2 (by decide) (by decide) (by decide) (by decide) B.qv y2
  · exact deep 1 2 2 (by decide) (by decide) (by decide) (by decide) B.qv y2
  · exact fun r e => y2 (mv' e B.qv)
  · exact deep 2 1 1 (by decide) (by decide) (by decide) (by decide) B.pu y1
  · exact deep 2 2 1 (by decide) (by decide) (by decide) (by decide) B.pu y1

/-- **`x ⟂ y` is the only right angle between the two bases.** -/
theorem one_edge (H : Four p q s t) (P : Placement p q s t F G) : ∀ i j, ⟪F i, G j⟫_ℝ = 0 ↔ i = 0 ∧ j = 0 := by
  have D := bases_disjoint H P
  have B := P.bases
  have third : ∀ i : Fin 3, i ≠ 0 → ∃ k : Fin 3, k ≠ 0 ∧ k ≠ i := by decide
  intro i j
  refine ⟨fun o => ?_, by rintro ⟨rfl, rfl⟩; exact B.xy⟩
  by_contra hn
  by_cases hi : i = 0
  · subst hi
    have hj : j ≠ 0 := fun h => hn ⟨rfl, h⟩
    obtain ⟨k, k0, kj⟩ := third j hj
    obtain ⟨r, e⟩ := along (B.g_ne 0) (perp_different (B.g_ne 0) (B.g_ne j) (B.g_orth 0 j hj.symm)) (B.f_ne 0) (B.g_orth k 0 k0)
      (B.g_orth k j kj) B.xy o
    exact D 0 k r e
  by_cases hj : j = 0
  · subst hj
    obtain ⟨k, k0, ki⟩ := third i hi
    obtain ⟨r, e⟩ := along (B.f_ne 0) (perp_different (B.f_ne 0) (B.f_ne i) (B.f_orth 0 i (Ne.symm hi))) (B.f_ne k) (sw B.xy) (sw o)
      (B.f_orth k 0 k0) (B.f_orth k i ki)
    exact D k 0 r e
  · obtain ⟨r, e⟩ := along (B.f_ne i) (D i 0) (B.f_ne 0) (sw o) (B.g_orth j 0 hj) (B.f_orth 0 i (Ne.symm hi)) B.xy
    exact D 0 j r e

/-- **No other contacts with the plane**: a ray `a` of the plane of the four rays (`h` normal) is orthogonal to `u` only if it is `p`, to `v`
only if `q`, to `w` only if `s`, to `z` only if `t`; and to `x`, `y` it is not if it is one of the four (`x_ne`, `y_ne`). -/
theorem no_other_contact (H : Four p q s t) (P : Placement p q s t F G) (h0 : h ≠ 0) (hp : ⟪h, p⟫_ℝ = 0) (hq : ⟪h, q⟫_ℝ = 0)
    (hs : ⟪h, s⟫_ℝ = 0) (ht : ⟪h, t⟫_ℝ = 0) {a : E} (ha : ⟪h, a⟫_ℝ = 0) :
    (Different p a → ⟪a, F 1⟫_ℝ ≠ 0) ∧ (Different q a → ⟪a, F 2⟫_ℝ ≠ 0) ∧ (Different s a → ⟪a, G 1⟫_ℝ ≠ 0) ∧ (Different t a → ⟪a, G 2⟫_ℝ ≠ 0) := by
  obtain ⟨p0, q0, s0, t0⟩ := H.ne
  have B := P.bases
  have key : ∀ {b u x : E}, b ≠ 0 → ⟪h, b⟫_ℝ = 0 → u ≠ 0 → ⟪b, u⟫_ℝ = 0 → ⟪x, u⟫_ℝ = 0 → ⟪h, x⟫_ℝ ≠ 0 → Different b a → ⟪a, u⟫_ℝ ≠ 0 :=
    fun {b u x} b0 hb u0 bu xu hx d au => by
      obtain ⟨r, e⟩ := along b0 d u0 hb ha (sw bu) (sw au)
      exact hx (by rw [e, real_inner_smul_left, sw xu, mul_zero])
  have hx := (x_positive H P).1 h h0 hp hq
  have hy := (x_positive H.swap (swap_placement P)).1 h h0 hs ht
  exact ⟨key p0 hp (B.f_ne 1) B.pu (B.f_orth 0 1 (by decide)) hx, key q0 hq (B.f_ne 2) B.qv (B.f_orth 0 2 (by decide)) hx,
    key s0 hs (B.g_ne 1) B.sw (B.g_orth 0 1 (by decide)) hy, key t0 ht (B.g_ne 2) B.tz (B.g_orth 0 2 (by decide)) hy⟩

/-! ### Finitely many bad parameters -/

theorem quad_three {A B C a b c : ℝ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ha : A * a ^ 2 + B * a + C = 0) (hb : A * b ^ 2 + B * b + C = 0)
    (hc : A * c ^ 2 + B * c + C = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have h1 : A * (a + b) + B = 0 := (mul_eq_zero.1 (show (a - b) * (A * (a + b) + B) = 0 by linear_combination ha - hb)).resolve_left (sub_ne_zero.2 ab)
  have h2 : A * (a + c) + B = 0 := (mul_eq_zero.1 (show (a - c) * (A * (a + c) + B) = 0 by linear_combination ha - hc)).resolve_left (sub_ne_zero.2 ac)
  have h3 : A = 0 := (mul_eq_zero.1 (show (b - c) * A = 0 by linear_combination h1 - h2)).resolve_left (sub_ne_zero.2 bc)
  subst h3
  have h4 : B = 0 := by linarith
  subst h4
  exact ⟨rfl, rfl, by linarith⟩

theorem inner_par (n : E) (T : ℝ) : ⟪par p q 1 T, n⟫_ℝ = ⟪p, q⟫_ℝ * ⟪p, n⟫_ℝ * T ^ 2 + ⟪cr p q, n⟫_ℝ * T + ⟪q, n⟫_ℝ := by
  simp only [par, inner_add_left, real_inner_smul_left]; ring

/-- A plane contains at most two rays of the conic: of three parameters in one plane two are equal. -/
theorem plane_two (c0 : ⟪p, q⟫_ℝ ≠ 0) (p0 : p ≠ 0) (d : Different p q) {n : E} (n0 : n ≠ 0) {a b c : ℝ} (ha : ⟪par p q 1 a, n⟫_ℝ = 0)
    (hb : ⟪par p q 1 b, n⟫_ℝ = 0) (hc : ⟪par p q 1 c, n⟫_ℝ = 0) : a = b ∨ a = c ∨ b = c := by
  by_contra hn
  push Not at hn
  rw [inner_par] at ha hb hc
  obtain ⟨h1, h2, h3⟩ := quad_three hn.1 hn.2.1 hn.2.2 ha hb hc
  have h4 := (mul_eq_zero.1 h1).resolve_left c0
  obtain ⟨r, e⟩ := along p0 d (cr_ne p0 d) (sw h4) (sw h3) (cr_l p q) (cr_r p q)
  rw [e, real_inner_smul_right] at h2
  exact n0 (by rw [e, (mul_eq_zero.1 h2).resolve_right (inner_self_ne_zero.2 (cr_ne p0 d)), zero_smul])

theorem plane_finite (c0 : ⟪p, q⟫_ℝ ≠ 0) (p0 : p ≠ 0) (d : Different p q) {n : E} (n0 : n ≠ 0) : {T : ℝ | ⟪par p q 1 T, n⟫_ℝ = 0}.Finite := by
  by_contra hf
  obtain ⟨S, hS, h3⟩ := Set.Infinite.exists_subset_card_eq hf 3
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := Finset.card_eq_three.1 h3
  rcases plane_two c0 p0 d n0 (hS (by simp : a ∈ _)) (hS (by simp : b ∈ _)) (hS (by simp : c ∈ _)) with h | h | h
  exacts [ab h, ac h, bc h]

/-- **For each `x` at most two `y`** (and by symmetry for each `y` at most two `x`): of three placements with the same ray `x` two have the same
ray `y`. -/
theorem second_two (H : Four p q s t) {x : E} {F₁ G₁ F₂ G₂ F₃ G₃ : Fin 3 → E} (P₁ : Placement p q s t F₁ G₁) (P₂ : Placement p q s t F₂ G₂)
    (P₃ : Placement p q s t F₃ G₃) (h1 : F₁ 0 = x) (h2 : F₂ 0 = x ∨ F₂ 0 = -x) (h3 : F₃ 0 = x ∨ F₃ 0 = -x) :
    (∃ r : ℝ, G₂ 0 = r • G₁ 0) ∨ (∃ r : ℝ, G₃ 0 = r • G₁ 0) ∨ ∃ r : ℝ, G₃ 0 = r • G₂ 0 := by
  obtain ⟨-, -, s0, -⟩ := H.ne
  obtain ⟨a, r, r0, -, e, -⟩ := H.swap.param (swap_placement P₁)
  obtain ⟨b, r', r0', -, e', -⟩ := H.swap.param (swap_placement P₂)
  obtain ⟨c, r'', r0'', -, e'', -⟩ := H.swap.param (swap_placement P₃)
  have x0 : x ≠ 0 := h1 ▸ P₁.bases.f_ne 0
  have on : ∀ {F G : Fin 3 → E} {T r : ℝ}, Placement p q s t F G → (F 0 = x ∨ F 0 = -x) → r ≠ 0 → G 0 = r • par s t 1 T →
      ⟪par s t 1 T, x⟫_ℝ = 0 := fun {F G T r} P h r0 e => by
    have := P.bases.xy
    rw [e, real_inner_smul_right] at this
    have := sw ((mul_eq_zero.1 this).resolve_left r0)
    rcases h with h | h
    · rwa [h] at this
    · rwa [h, inner_neg_right, neg_eq_zero] at this
  have back : ∀ {T : ℝ} {a b : E} {r r' : ℝ}, r ≠ 0 → a = r • par s t 1 T → b = r' • par s t 1 T → ∃ c : ℝ, b = c • a :=
    fun {T a b r r'} r0 ha hb => ⟨r' * r⁻¹, by rw [ha, hb, smul_smul, mul_assoc, inv_mul_cancel₀ r0, mul_one]⟩
  rcases plane_two H.pos.2.1.ne' s0 H.diff.2.1 x0 (on P₁ (Or.inl h1) r0 e) (on P₂ h2 r0' e') (on P₃ h3 r0'' e'') with rfl | rfl | rfl
  exacts [Or.inl (back r0 e e'), Or.inr (Or.inl (back r0 e e'')), Or.inr (Or.inr (back r0' e' e''))]

/-- What has to be avoided for `j`, seen from the first base: finitely many vectors `n` with `x` not in the plane orthogonal to `n`. -/
theorem from_first (p0 : p ≠ 0) (q0 : q ≠ 0) {j : E} (j0 : j ≠ 0) : ∃ N : Set E, N.Finite ∧ (∀ n ∈ N, n ≠ 0) ∧ ∀ F : Fin 3 → E, (∀ i, F i ≠ 0) →
    (∀ i k, i ≠ k → ⟪F i, F k⟫_ℝ = 0) → ⟪p, F 1⟫_ℝ = 0 → ⟪q, F 2⟫_ℝ = 0 → (∀ n ∈ N, ⟪F 0, n⟫_ℝ ≠ 0) →
    (∀ i, Different (F i) j) ∧ ⟪j, F 0⟫_ℝ ≠ 0 ∧ (Different p j → ⟪j, F 1⟫_ℝ ≠ 0) ∧ (Different q j → ⟪j, F 2⟫_ℝ ≠ 0) := by
  obtain ⟨j', j0', hj'⟩ := exists_perp j
  refine ⟨{j, j', cr p j, cr q j} \ {0}, (Set.toFinite _).subset Set.sdiff_subset, fun n hn => hn.2, fun F F0 o h1 h2 hN => ?_⟩
  have x1 : ⟪F 0, j⟫_ℝ ≠ 0 := hN j ⟨by simp, j0⟩
  have side : ∀ {b : E} (i : Fin 3), i ≠ 0 → b ≠ 0 → cr b j ∈ ({j, j', cr p j, cr q j} : Set E) → ⟪b, F i⟫_ℝ = 0 → Different b j → ⟪j, F i⟫_ℝ ≠ 0 :=
    fun {b} i hi b0 hb hbi d e => by
      obtain ⟨r, hr⟩ := along b0 d (F0 i) (cr_l b j) (cr_r b j) (sw hbi) (sw e)
      exact hN _ ⟨hb, cr_ne b0 d⟩ (by rw [hr, real_inner_smul_right, o 0 i hi.symm, mul_zero])
  refine ⟨fun i r e => ?_, fun h => x1 (sw h), side 1 (by decide) p0 (by simp) h1, side 2 (by decide) q0 (by simp) h2⟩
  by_cases hi : i = 0
  · subst hi
    have r0 : r ≠ 0 := by rintro rfl; exact j0 (by rw [e, zero_smul])
    refine hN j' ⟨by simp, j0'⟩ ?_
    rw [e, real_inner_smul_left] at hj'
    exact (mul_eq_zero.1 hj').resolve_left r0
  · exact x1 (by rw [e, real_inner_smul_right, o 0 i (Ne.symm hi), mul_zero])

/-! ### Strict inequality -/

/-- **At strict inequality** there is a family of placements, one for each parameter of an open interval, all different as rays; and for every
finite set `J` of old rays all but finitely many of them have no incidental meeting with any ray of `J`. -/
theorem strict_family (H : Four p q s t) (e : 2 * root p q s t < |root p s q t - root p t q s|) :
    ∃ (Φ Ψ : ℝ → Fin 3 → E) (a b : ℝ), a < b ∧ (∀ T ∈ Set.Ioo a b, Placement p q s t (Φ T) (Ψ T)) ∧
      (∀ T ∈ Set.Ioo a b, ∀ T' ∈ Set.Ioo a b, T ≠ T' → ¬SameRays (Φ T) (Ψ T) (Φ T') (Ψ T')) ∧
      ∀ J : Set E, J.Finite → (∀ j ∈ J, j ≠ 0) → ∃ B : Set ℝ, B.Finite ∧ ∀ T ∈ Set.Ioo a b \ B, ∀ j ∈ J, Avoids p q s t (Φ T) (Ψ T) j := by
  classical
  obtain ⟨p0, q0, s0, t0⟩ := H.ne
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := H.pos
  obtain ⟨d1, d2, -⟩ := H.diff
  have x := root_pos a1 a2
  have yz := add_pos (root_pos a3 a6).1 (root_pos a4 a5).1
  have e2 : 4 * root p q s t ^ 2 - (root p s q t - root p t q s) ^ 2 < 0 := by
    have := pow_lt_pow_left₀ e (by linarith [x.1]) two_ne_zero
    rw [sq_abs] at this; linarith
  obtain ⟨T₀, T0, hT⟩ := H.best
  have neg : dual s t (par p q 1 T₀) < 0 := by
    have k := H.key T₀
    rw [(hT T₀).2 (Or.inl rfl)] at k
    have : (⟪p, q⟫_ℝ * T₀ ^ 2) * (root p s q t + root p t q s) ^ 2 * (4 * root p q s t ^ 2 - (root p s q t - root p t q s) ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) e2
    by_contra hn
    have := mul_nonneg a1.le (not_lt.1 hn)
    linarith
  have ct : Continuous fun T => dual s t (par p q 1 T) := by
    have := cont_par p q 1
    unfold dual; fun_prop
  obtain ⟨a, b, ⟨h1, h2⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((isOpen_lt ct continuous_const).mem_nhds neg)
  have pl : ∀ T, ∃ F G, dual s t (par p q 1 T) ≤ 0 → Placement p q s t F G ∧ ∃ r : ℝ, r ≠ 0 ∧ F 0 = r • par p q 1 T := fun T => by
    by_cases h : dual s t (par p q 1 T) ≤ 0
    · obtain ⟨F, G, h'⟩ := H.place h
      exact ⟨F, G, fun _ => h'⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose Φ Ψ hP using pl
  have hP' := fun T (hT : T ∈ Set.Ioo a b) => hP T (le_of_lt (hab hT))
  refine ⟨Φ, Ψ, a, b, h1.trans h2, fun T hT => (hP' T hT).1, fun T hT T' hT' hne S => ?_, fun J hJ J0 => ?_⟩
  · obtain ⟨-, r, r0, e⟩ := hP' T hT
    obtain ⟨-, r', r0', e'⟩ := hP' T' hT'
    obtain ⟨c, hc⟩ : ∃ c : ℝ, Φ T' 0 = c • Φ T 0 := by
      rcases S.1 0 with h | h
      · exact ⟨1, by rw [one_smul]; exact h⟩
      · exact ⟨-1, by rw [neg_one_smul]; exact h⟩
    rw [e, e', smul_smul] at hc
    exact hne (par_inj (r := r'⁻¹ * (c * r)) p0 d1 one_ne_zero (by rw [mul_smul, ← hc, smul_smul, inv_mul_cancel₀ r0', one_smul])).symm
  · have f1 := fun j : J => from_first p0 q0 (J0 j j.2)
    have f2 := fun j : J => from_first s0 t0 (J0 j j.2)
    choose N N1 N2 N3 using f1
    choose M M1 M2 M3 using f2
    have : Finite J := hJ
    let B₁ : Set ℝ := ⋃ j : J, ⋃ n ∈ N j, {T | ⟪par p q 1 T, n⟫_ℝ = 0}
    let B₂ : Set ℝ := ⋃ j : J, ⋃ n ∈ M j, ⋃ T' ∈ {T' | ⟪par s t 1 T', n⟫_ℝ = 0}, {T | ⟪par p q 1 T, par s t 1 T'⟫_ℝ = 0}
    refine ⟨B₁ ∪ B₂, (Set.finite_iUnion fun j => (N1 j).biUnion fun n hn => plane_finite a1.ne' p0 d1 (N2 j n hn)).union
      (Set.finite_iUnion fun j => (M1 j).biUnion fun n hn => (plane_finite a2.ne' s0 d2 (M2 j n hn)).biUnion fun T' _ =>
        plane_finite a1.ne' p0 d1 (par_ne s0 d2 T')), fun T hT j hj => ?_⟩
    obtain ⟨P, r, r0, e⟩ := hP' T hT.1
    have B := P.bases
    obtain ⟨T', r', r0', -, e', -⟩ := H.swap.param (swap_placement P)
    obtain ⟨g1, g2, g3, g4⟩ := N3 ⟨j, hj⟩ (Φ T) B.f_ne B.f_orth B.pu B.qv (fun n hn h => hT.2 (Or.inl (by
      simp only [B₁, Set.mem_iUnion]
      refine ⟨⟨j, hj⟩, n, hn, ?_⟩
      rw [e, real_inner_smul_left] at h
      exact (mul_eq_zero.1 h).resolve_left r0)))
    obtain ⟨g5, g6, g7, g8⟩ := M3 ⟨j, hj⟩ (Ψ T) B.g_ne B.g_orth B.sw B.tz (fun n hn h => hT.2 (Or.inr (by
      simp only [B₂, Set.mem_iUnion]
      refine ⟨⟨j, hj⟩, n, hn, T', ?_, ?_⟩
      · rw [e', real_inner_smul_left] at h
        exact (mul_eq_zero.1 h).resolve_left r0'
      · have h := B.xy
        rw [e, e', real_inner_smul_left, real_inner_smul_right] at h
        exact (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left r0)).resolve_left r0')))
    exact ⟨g1, g5, g2, g6, g3, g4, g7, g8⟩

/-- **Incidental contacts are avoidable at strict inequality**: for every finite set of old rays. -/
theorem strict_avoid (H : Four p q s t) (e : 2 * root p q s t < |root p s q t - root p t q s|) {J : Set E} (hJ : J.Finite) (J0 : ∀ j ∈ J, j ≠ 0) :
    ∃ F G, Placement p q s t F G ∧ ∀ j ∈ J, Avoids p q s t F G j := by
  obtain ⟨Φ, Ψ, a, b, ab, h1, -, h2⟩ := strict_family H e
  obtain ⟨B, hB, h⟩ := h2 J hJ J0
  obtain ⟨T, hT⟩ := ((Set.Ioo_infinite ab).sdiff hB).nonempty
  exact ⟨Φ T, Ψ T, h1 T hT.1, h T hT⟩

end ForcedProjections
