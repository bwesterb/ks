import RigidCorner.Labels

/-! # Coordinates: a labelled corner is `ray h g t s` after an isometry -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies

namespace RigidCorner

variable {V : Type} {x : V → E} {X Y Z : Fin 5 → V}

/-- Conditions on the parameters. -/
structure Params (h g t s : ℝ) : Prop where
  h0 : 0 < h
  g0 : 0 < g
  one : h ^ 2 + g ^ 2 = 1
  t0 : 0 < t
  s0 : s ≠ 0
  R : h + t * s ≠ 0
  yP : h * t - s ≠ 0
  zU : h * s - t ≠ 0

lemma unit_of {a c : E} (ha : a ≠ 0) (hac : ⟪a, c⟫_ℝ ≠ 0) :
    ∃ e : E, ‖e‖ = 1 ∧ (∃ r : ℝ, r ≠ 0 ∧ a = r • e) ∧ 0 < ⟪e, c⟫_ℝ := by
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have hp : 0 < ‖a‖ := norm_pos_iff.2 ha
  rcases lt_or_gt_of_ne hac with h | h
  · refine ⟨(-‖a‖⁻¹) • a, ?_, ⟨-‖a‖, neg_ne_zero.2 hn, ?_⟩, ?_⟩
    · rw [norm_smul]; simp [hn]
    · rw [smul_smul]; simp [hn]
    · rw [real_inner_smul_left]
      exact mul_pos_of_neg_of_neg (by simpa using hp) h
  · refine ⟨‖a‖⁻¹ • a, ?_, ⟨‖a‖, hn, ?_⟩, ?_⟩
    · rw [norm_smul]; simp [hn]
    · rw [smul_smul]; simp [hn]
    · rw [real_inner_smul_left]; positivity

/-- An orthonormal frame gives an isometry onto the coordinates. -/
lemma frame_iso {e : Fin 3 → E} (h1 : ∀ i, ‖e i‖ = 1) (h : ∀ i j, i ≠ j → ⟪e i, e j⟫_ℝ = 0) :
    ∃ φ : E ≃ₗᵢ[ℝ] E, ∀ v i, φ v i = ⟪e i, v⟫_ℝ := by
  have ho : Orthonormal ℝ e := ⟨h1, fun i j hij => h i j hij⟩
  have hs : ⊤ ≤ Submodule.span ℝ (Set.range e) := by
    have := (basisOfOrthonormalOfCardEqFinrank ho (by simp)).span_eq
    rw [coe_basisOfOrthonormalOfCardEqFinrank] at this
    exact this.ge
  refine ⟨(OrthonormalBasis.mk ho hs).repr, fun v i => ?_⟩
  rw [OrthonormalBasis.repr_apply_apply]
  simp

/-- `u` is a multiple of `w`, not zero. -/
def Mul (u w : E) : Prop := ∃ r : ℝ, r ≠ 0 ∧ u = r • w

lemma mul_of_perp {b d a c : E} (hb : b ≠ 0) (ha : a ≠ 0) (hc : c ≠ 0) (hbd : ∀ r : ℝ, d ≠ r • b)
    (ab : ⟪a, b⟫_ℝ = 0) (ad : ⟪a, d⟫_ℝ = 0) (cb : ⟪c, b⟫_ℝ = 0) (cd : ⟪c, d⟫_ℝ = 0) : Mul c a := by
  obtain ⟨r, rfl⟩ := perp_unique hb ha hbd ab ad cb cd
  exact ⟨r, fun h => hc (by simp [h]), rfl⟩

lemma Mul.orth {u w v : E} (h : Mul u w) : ⟪v, w⟫_ℝ = 0 ↔ ⟪v, u⟫_ℝ = 0 := by
  obtain ⟨r, hr, rfl⟩ := h
  rw [real_inner_smul_right]; simp [hr]

lemma Mul.orth' {u w v : E} (h : Mul u w) : ⟪w, v⟫_ℝ = 0 ↔ ⟪u, v⟫_ℝ = 0 := by
  rw [real_inner_comm, h.orth, real_inner_comm]

lemma Mul.orth2 {u w u' w' : E} (h : Mul u w) (h' : Mul u' w') : ⟪w, w'⟫_ℝ = 0 ↔ ⟪u, u'⟫_ℝ = 0 := by
  rw [h.orth', h'.orth]

lemma ext3 {u v : E} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption

lemma ne_zero_of {u : E} (i : Fin 3) (h : u i ≠ 0) : u ≠ 0 := fun e => h (by simp [e])

/-- The coordinates, for vectors: names as in the text. -/
theorem coords {n a b c d y U U' W W' z P P' Q Q' : E}
    (n0 : n ≠ 0) (a0 : a ≠ 0) (b0 : b ≠ 0) (d0 : d ≠ 0) (U0 : U ≠ 0)
    (U0' : U' ≠ 0) (W0 : W ≠ 0) (W0' : W' ≠ 0) (P0 : P ≠ 0) (P0' : P' ≠ 0) (Q0 : Q ≠ 0)
    (Q0' : Q' ≠ 0)
    (na : ⟪n, a⟫_ℝ = 0) (nb : ⟪n, b⟫_ℝ = 0) (ab : ⟪a, b⟫_ℝ = 0)
    (nc : ⟪n, c⟫_ℝ = 0) (nd : ⟪n, d⟫_ℝ = 0) (cd : ⟪c, d⟫_ℝ = 0)
    (yU : ⟪y, U⟫_ℝ = 0) (yU' : ⟪y, U'⟫_ℝ = 0) (UU' : ⟪U, U'⟫_ℝ = 0)
    (yW : ⟪y, W⟫_ℝ = 0) (yW' : ⟪y, W'⟫_ℝ = 0) (WW' : ⟪W, W'⟫_ℝ = 0)
    (zP : ⟪z, P⟫_ℝ = 0) (zP' : ⟪z, P'⟫_ℝ = 0) (PP' : ⟪P, P'⟫_ℝ = 0)
    (zQ : ⟪z, Q⟫_ℝ = 0) (zQ' : ⟪z, Q'⟫_ℝ = 0) (QQ' : ⟪Q, Q'⟫_ℝ = 0)
    (ya : ⟪y, a⟫_ℝ = 0) (zc : ⟪z, c⟫_ℝ = 0) (cU : ⟪c, U⟫_ℝ = 0) (dW : ⟪d, W⟫_ℝ = 0)
    (aP : ⟪a, P⟫_ℝ = 0) (bQ : ⟪b, Q⟫_ℝ = 0)
    (ac' : ⟪a, c⟫_ℝ ≠ 0) (bc' : ⟪b, c⟫_ℝ ≠ 0) (ny : ⟪n, y⟫_ℝ ≠ 0) (yb : ⟪b, y⟫_ℝ ≠ 0)
    (nz : ⟪n, z⟫_ℝ ≠ 0) (dz : ⟪d, z⟫_ℝ ≠ 0) :
    ∃ h g t s : ℝ, 0 < h ∧ 0 < g ∧ h ^ 2 + g ^ 2 = 1 ∧ 0 < t ∧ s ≠ 0 ∧ ∃ φ : E ≃ₗᵢ[ℝ] E,
      ∀ k i, Mul (φ ((![![n, a, b, c, d], ![y, U, U', W, W'], ![z, P, P', Q, Q']] : Fin 3 → Fin 5 → E) k i))
        (ray h g t s k i) := by
  obtain ⟨e1, l1, ⟨r1, r10, ea⟩, p1⟩ := unit_of a0 ac'
  obtain ⟨e2, l2, ⟨r2, r20, eb⟩, p2⟩ := unit_of b0 bc'
  have hy2 : ⟪e2, y⟫_ℝ ≠ 0 := fun h => yb (by rw [eb, real_inner_smul_left, h, mul_zero])
  obtain ⟨e3, l3, ⟨r3, r30, en⟩, p3⟩ := unit_of (c := ⟪e2, y⟫_ℝ • y) n0 (by
    rw [real_inner_smul_right]; exact mul_ne_zero hy2 ny)
  rw [real_inner_smul_right] at p3
  have e12 : ⟪e1, e2⟫_ℝ = 0 := by
    rw [ea, eb, real_inner_smul_left, real_inner_smul_right] at ab
    simpa [r10, r20] using ab
  have e31 : ⟪e3, e1⟫_ℝ = 0 := by
    rw [ea, en, real_inner_smul_left, real_inner_smul_right] at na
    simpa [r10, r30] using na
  have e32 : ⟪e3, e2⟫_ℝ = 0 := by
    rw [eb, en, real_inner_smul_left, real_inner_smul_right] at nb
    simpa [r20, r30] using nb
  obtain ⟨φ, hφ⟩ := frame_iso (e := ![e1, e2, e3]) (by intro i; fin_cases i <;> assumption) (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | assumption
      | (rw [real_inner_comm]; assumption))
  have f0 : ∀ v, φ v 0 = ⟪e1, v⟫_ℝ := fun v => hφ v 0
  have f1 : ∀ v, φ v 1 = ⟪e2, v⟫_ℝ := fun v => hφ v 1
  have f2 : ∀ v, φ v 2 = ⟪e3, v⟫_ℝ := fun v => hφ v 2
  have I : ∀ u v : E, ⟪u, v⟫_ℝ = 0 → ⟪φ u, φ v⟫_ℝ = 0 := fun u v h => by rwa [φ.inner_map_map]
  have N : ∀ u : E, u ≠ 0 → φ u ≠ 0 := fun u h => by simpa using h
  have ha : φ a = r1 • !₂[1, 0, 0] := by
    apply ext3 <;> simp [f0, f1, f2, ea, l1, real_inner_comm e1 e2, e12, e31]
  have hb : φ b = r2 • !₂[0, 1, 0] := by
    apply ext3 <;> simp [f0, f1, f2, eb, l2, e12, e32]
  have hn : φ n = r3 • !₂[0, 0, 1] := by
    apply ext3 <;> simp [f0, f1, f2, en, l3, real_inner_comm e3, e31, e32]
  have c2 : φ c 2 = 0 := by
    have := I n c nc
    rw [hn, inner_coord] at this; simpa [r30] using this
  have d2 : φ d 2 = 0 := by
    have := I n d nd
    rw [hn, inner_coord] at this; simpa [r30] using this
  rw [← f0] at p1
  rw [← f1] at p2 hy2 p3
  rw [← f2] at p3
  set ρ := √(φ c 0 ^ 2 + φ c 1 ^ 2) with hρ
  have ρ2 : ρ ^ 2 = φ c 0 ^ 2 + φ c 1 ^ 2 := Real.sq_sqrt (by positivity)
  have ρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  obtain ⟨h, hh⟩ : ∃ h, h = φ c 0 / ρ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = φ c 1 / ρ := ⟨_, rfl⟩
  have h0 : 0 < h := by rw [hh]; positivity
  have g0 : 0 < g := by rw [hg]; positivity
  have one : h ^ 2 + g ^ 2 = 1 := by rw [hh, hg]; field_simp; exact ρ2.symm
  have hc : φ c = ρ • !₂[h, g, 0] := by
    apply ext3 <;> simp [c2, hh, hg] <;> field_simp
  have perp : ∀ v, ⟪c, v⟫_ℝ = 0 → φ v 0 = (h * φ v 1 - g * φ v 0) * (-g) ∧
      φ v 1 = (h * φ v 1 - g * φ v 0) * h := by
    intro v hv
    have := I c v hv
    rw [hc, inner_coord] at this
    have : h * φ v 0 + g * φ v 1 = 0 := by
      have h' : ρ * (h * φ v 0 + g * φ v 1) = 0 := by simp at this; linarith
      exact (mul_eq_zero.1 h').resolve_left ρ0.ne'
    constructor
    · linear_combination h * this - φ v 0 * one
    · linear_combination g * this - φ v 1 * one
  obtain ⟨d00, d01⟩ := perp d cd
  obtain ⟨z00, z01⟩ := perp z (by rwa [real_inner_comm])
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = h * φ d 1 - g * φ d 0 := ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ δ, δ = h * φ z 1 - g * φ z 0 := ⟨_, rfl⟩
  rw [← hδ] at d00 d01
  rw [← hζ] at z00 z01
  have hd : φ d = δ • !₂[-g, h, 0] := by apply ext3 <;> simp [d2] <;> linarith
  have δ0 : δ ≠ 0 := fun e => N d d0 (by rw [hd, e, zero_smul])
  have z2 : φ z 2 ≠ 0 := by
    intro e
    apply nz
    rw [← φ.inner_map_map, hn, inner_coord]; simp [e]
  have ζ0 : ζ ≠ 0 := by
    intro e
    apply dz
    rw [← φ.inner_map_map, hd, inner_coord, z00, z01, e]; simp
  have hz : φ z = ζ • !₂[-g, h, φ z 2 / ζ] := by
    apply ext3 <;> simp
    · linarith
    · linarith
    · field_simp
  obtain ⟨s, hs⟩ : ∃ s, s = φ z 2 / ζ := ⟨_, rfl⟩
  have s0 : s ≠ 0 := by rw [hs]; exact div_ne_zero z2 ζ0
  rw [← hs] at hz
  have y00 : φ y 0 = 0 := by
    have := I y a ya
    rw [ha, inner_coord] at this; simpa [r10] using this
  obtain ⟨t, ht⟩ : ∃ t, t = φ y 2 / φ y 1 := ⟨_, rfl⟩
  have t0 : 0 < t := by
    have : t = φ y 1 * φ y 2 / φ y 1 ^ 2 := by rw [ht]; field_simp
    rw [this]; positivity
  have hy : φ y = φ y 1 • !₂[0, 1, t] := by
    apply ext3 <;> simp [y00, ht]; field_simp
  have R0 : ∀ k i, ray h g t s k i ≠ 0 := by
    intro k i
    fin_cases k <;> fin_cases i
    · exact ne_zero_of 2 (by simp [ray])
    · exact ne_zero_of 0 (by simp [ray])
    · exact ne_zero_of 1 (by simp [ray])
    · exact ne_zero_of 0 (by simp [ray, h0.ne'])
    · exact ne_zero_of 1 (by simp [ray, h0.ne'])
    · exact ne_zero_of 1 (by simp [ray])
    · exact ne_zero_of 2 (by simp [ray, h0.ne'])
    · exact ne_zero_of 0 (by simp [ray]; exact ⟨h0.ne', ne_of_gt (by positivity)⟩)
    · exact ne_zero_of 2 (by simp [ray, g0.ne'])
    · exact ne_zero_of 0 (by simp [ray]; exact ⟨g0.ne', ne_of_gt (by positivity)⟩)
    · exact ne_zero_of 1 (by simp [ray, h0.ne'])
    · exact ne_zero_of 2 (by simp [ray, h0.ne'])
    · exact ne_zero_of 0 (by simp [ray]; exact ne_of_gt (by positivity))
    · exact ne_zero_of 2 (by simp [ray, g0.ne'])
    · exact ne_zero_of 1 (by simp [ray]; exact ne_of_gt (by positivity))
  have ma : Mul (φ a) (ray h g t s 0 1) := ⟨r1, r10, ha⟩
  have mb : Mul (φ b) (ray h g t s 0 2) := ⟨r2, r20, hb⟩
  have mc : Mul (φ c) (ray h g t s 0 3) := ⟨ρ, ρ0.ne', hc⟩
  have md : Mul (φ d) (ray h g t s 0 4) := ⟨δ, δ0, hd⟩
  have my : Mul (φ y) (ray h g t s 1 0) := ⟨_, hy2, hy⟩
  have mz : Mul (φ z) (ray h g t s 2 0) := ⟨_, ζ0, hz⟩
  -- a vector orthogonal to two model rays that are not parallel
  have key : ∀ {u v w : E} {ru rv rw : E}, w ≠ 0 → Mul (φ u) ru → Mul (φ v) rv → ru ≠ 0 → rw ≠ 0 →
      (∀ r : ℝ, rv ≠ r • ru) → ⟪rw, ru⟫_ℝ = 0 → ⟪rw, rv⟫_ℝ = 0 → ⟪u, w⟫_ℝ = 0 → ⟪v, w⟫_ℝ = 0 →
      Mul (φ w) rw := by
    intro u v w ru rv rw hw mu mv h1 h2 h3 h4 h5 h6 h7
    refine mul_of_perp h1 h2 (N w hw) h3 h4 h5 ?_ ?_
    · rw [real_inner_comm, mu.orth']; exact I _ _ h6
    · rw [real_inner_comm, mv.orth']; exact I _ _ h7
  have mU : Mul (φ U) (ray h g t s 1 1) := by
    refine key U0 mc my (R0 0 3) (R0 1 1) ?_ ?_ ?_ cU yU
    · intro r e
      have := congrArg (fun v : E => v 2) e
      simp [ray, t0.ne'] at this
    · rw [inner_coord]; simp [ray]; ring
    · rw [inner_coord]; simp [ray]
  have mU' : Mul (φ U') (ray h g t s 1 2) := by
    refine key U0' my mU (R0 1 0) (R0 1 2) ?_ ?_ ?_ yU' UU'
    · intro r e
      have := congrArg (fun v : E => v 0) e
      simp [ray, t0.ne', g0.ne'] at this
    · rw [inner_coord]; simp [ray]; ring
    · rw [inner_coord]; simp [ray]; ring
  have mW : Mul (φ W) (ray h g t s 1 3) := by
    refine key W0 md my (R0 0 4) (R0 1 3) ?_ ?_ ?_ dW yW
    · intro r e
      have := congrArg (fun v : E => v 2) e
      simp [ray, t0.ne'] at this
    · rw [inner_coord]; simp [ray]; ring
    · rw [inner_coord]; simp [ray]
  have mW' : Mul (φ W') (ray h g t s 1 4) := by
    refine key W0' my mW (R0 1 0) (R0 1 4) ?_ ?_ ?_ yW' WW'
    · intro r e
      have := congrArg (fun v : E => v 0) e
      simp [ray, t0.ne', h0.ne'] at this
    · rw [inner_coord]; simp [ray]; ring
    · rw [inner_coord]; simp [ray]; ring
  have mP : Mul (φ P) (ray h g t s 2 1) := by
    refine key P0 ma mz (R0 0 1) (R0 2 1) ?_ ?_ ?_ aP zP
    · intro r e
      have := congrArg (fun v : E => v 2) e
      simp [ray, s0] at this
    · rw [inner_coord]; simp [ray]
    · rw [inner_coord]; simp [ray]; ring
  have mP' : Mul (φ P') (ray h g t s 2 2) := by
    refine key P0' mz mP (R0 2 0) (R0 2 2) ?_ ?_ ?_ zP' PP'
    · intro r e
      have e0 := congrArg (fun v : E => v 0) e
      have e1 := congrArg (fun v : E => v 2) e
      simp [ray, g0.ne'] at e0
      simp [ray, e0, h0.ne'] at e1
    · rw [inner_coord]; simp [ray]; ring
    · rw [inner_coord]; simp [ray]; ring
  have mQ : Mul (φ Q) (ray h g t s 2 3) := by
    refine key Q0 mb mz (R0 0 2) (R0 2 3) ?_ ?_ ?_ bQ zQ
    · intro r e
      have := congrArg (fun v : E => v 2) e
      simp [ray, s0] at this
    · rw [inner_coord]; simp [ray]
    · rw [inner_coord]; simp [ray]; ring
  have mQ' : Mul (φ Q') (ray h g t s 2 4) := by
    refine key Q0' mz mQ (R0 2 0) (R0 2 4) ?_ ?_ ?_ zQ' QQ'
    · intro r e
      have e0 := congrArg (fun v : E => v 1) e
      have e1 := congrArg (fun v : E => v 2) e
      simp [ray, h0.ne'] at e0
      simp [ray, e0, g0.ne'] at e1
    · rw [inner_coord]; simp [ray]; ring
    · rw [inner_coord]; simp [ray]; ring
  refine ⟨h, g, t, s, h0, g0, one, t0, s0, φ, ?_⟩
  intro k i
  fin_cases k <;> fin_cases i
  exacts [⟨r3, r30, hn⟩, ma, mb, mc, md, my, mU, mU', mW, mW', mz, mP, mP', mQ, mQ']

lemma Shows.orth {h g t s : ℝ} (H : Shows x X Y Z h g t s) (k l i j) :
    Orth x (![X, Y, Z] k i) (![X, Y, Z] l j) ↔ ⟪ray h g t s k i, ray h g t s l j⟫_ℝ = 0 := by
  obtain ⟨φ, hφ⟩ := H
  have := Mul.orth2 (hφ k i) (hφ l j)
  rw [this, φ.inner_map_map]; rfl

/-- **Coordinates of a labelled corner.** -/
theorem Labelled.normal (L : Labelled x X Y Z) :
    ∃ h g t s, Params h g t s ∧ Shows x X Y Z h g t s := by
  have hx := L.rays
  have o : ∀ {W : Fin 5 → V}, IsBowTie x W → ∀ i j, i ≠ j → (i = 0 ∨ j = 0 ∨ j = mate i) →
    ⟪x (W i), x (W j)⟫_ℝ = 0 := fun hW i j => mate_orth hW
  have hw : ∀ {W : Fin 5 → V}, IsBowTie x W → ∀ i j, i ≠ 0 → j ≠ 0 → ¬(∃ k, InHalf k i ∧ InHalf k j) →
      ⟪x (W i), x (W j)⟫_ℝ ≠ 0 := by
    intro W hW i j hi hj hk e
    have third : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → ¬(∃ k, InHalf k i ∧ InHalf k j) →
      mate i ≠ 0 ∧ mate i ≠ j ∧ mate i ≠ i := by decide
    obtain ⟨m0, mj, mi⟩ := third i j hi hj hk
    -- `W i ⊥ W 0, W j` and `mate i ⊥ W 0, W i`
    refine no_four (hx.ne_zero (W 0)) (hx.ne_zero (W i)) (hx.ne_zero (W (mate i)))
      (u := x (W j) - (⟪x (W j), x (W (mate i))⟫_ℝ / ⟪x (W (mate i)), x (W (mate i))⟫_ℝ) • x (W (mate i)))
      (sub_ne_zero.2 (hx.not_parallel _ _ (hW.different.ne mj) _))
      (o hW _ _ hi.symm (.inl rfl)) (o hW _ _ m0.symm (.inl rfl)) (o hW _ _ mi.symm (.inr (.inr rfl)))
      ?_ ?_ ?_
    · rw [inner_sub_left, real_inner_smul_left, o hW j 0 hj (.inr (.inl rfl)),
        o hW _ 0 m0 (.inr (.inl rfl))]; simp
    · rw [inner_sub_left, real_inner_smul_left, sym0 e,
        sym0 (o hW i (mate i) mi.symm (.inr (.inr rfl)))]; simp
    · rw [inner_sub_left, real_inner_smul_left]
      have := (inner_self_pos (hx.ne_zero (W (mate i)))).ne'
      field_simp; ring
  have ne : ∀ {v w : V} , Orth x v w → ⟪x v, x w⟫_ℝ = 0 := fun h => h
  obtain ⟨h, g, t, s, h0, g0, one, t0, s0, φ, hφ⟩ := coords (hx.ne_zero (X 0)) (hx.ne_zero (X 1))
    (hx.ne_zero (X 2)) (hx.ne_zero (X 4)) (hx.ne_zero (Y 1))
    (hx.ne_zero (Y 2)) (hx.ne_zero (Y 3)) (hx.ne_zero (Y 4)) (hx.ne_zero (Z 1))
    (hx.ne_zero (Z 2)) (hx.ne_zero (Z 3)) (hx.ne_zero (Z 4))
    (o L.bX 0 1 (by decide) (by decide)) (o L.bX 0 2 (by decide) (by decide))
    (o L.bX 1 2 (by decide) (by decide)) (o L.bX 0 3 (by decide) (by decide))
    (o L.bX 0 4 (by decide) (by decide)) (o L.bX 3 4 (by decide) (by decide))
    (o L.bY 0 1 (by decide) (by decide)) (o L.bY 0 2 (by decide) (by decide))
    (o L.bY 1 2 (by decide) (by decide)) (o L.bY 0 3 (by decide) (by decide))
    (o L.bY 0 4 (by decide) (by decide)) (o L.bY 3 4 (by decide) (by decide))
    (o L.bZ 0 1 (by decide) (by decide)) (o L.bZ 0 2 (by decide) (by decide))
    (o L.bZ 1 2 (by decide) (by decide)) (o L.bZ 0 3 (by decide) (by decide))
    (o L.bZ 0 4 (by decide) (by decide)) (o L.bZ 3 4 (by decide) (by decide))
    L.ya.1 L.zc.1 L.cU.1 L.dV.1 L.aP.1 L.bQ.1
    (hw L.bX 1 3 (by decide) (by decide) (by decide)) (hw L.bX 2 3 (by decide) (by decide) (by decide))
    (fun e => absurd (row_unique hx L.bX (apart_symm L.aXY) (sym0 e) L.ya.1) (by decide))
    (fun e => absurd (row_unique hx L.bX (apart_symm L.aXY) (sym0 e) L.ya.1) (by decide))
    (fun e => absurd (row_unique hx L.bX (apart_symm L.aXZ) (sym0 e) L.zc.1) (by decide))
    (fun e => absurd (row_unique hx L.bX (apart_symm L.aXZ) (sym0 e) L.zc.1) (by decide))
  have S : Shows x X Y Z h g t s := by
    refine ⟨φ, fun k i => ?_⟩
    have := hφ k i
    fin_cases k <;> fin_cases i <;> exact this
  refine ⟨h, g, t, s, ⟨h0, g0, one, t0, s0, ?_, ?_, ?_⟩, S⟩
  · intro e
    have e1 : Orth x (Y 0) (Z 0) := (S.orth 1 2 0 0).2 (by
      rw [inner_coord]; simp [ray]; linear_combination e)
    have e2 : Orth x (Y 1) (Z 1) := (S.orth 1 2 1 1).2 (by
      rw [inner_coord]; simp [ray]; linear_combination h * e)
    exact absurd (half_half_unique hx L.bY L.bZ L.aYZ (by decide : InHalf 0 0) (by decide : InHalf 0 1)
      (by decide : InHalf 0 0) (by decide : InHalf 0 1) e1 e2).1 (by decide)
  · intro e
    have e1 : Orth x (Y 0) (Z 1) := (S.orth 1 2 0 1).2 (by
      rw [inner_coord]; simp [ray]; linear_combination e)
    exact L.ya.2 ⟨Z 1, e1.symm, L.aP.1.symm⟩
  · intro e
    have e1 : Orth x (Z 0) (Y 1) := (S.orth 2 1 0 1).2 (by
      rw [inner_coord]; simp [ray]; linear_combination e - t * one)
    exact L.zc.2 ⟨Y 1, e1.symm, L.cU.1.symm⟩

end RigidCorner
