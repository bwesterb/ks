import ElevenRays.Gram

/-! # Section 1: a common coplanar triple -/

open scoped InnerProductSpace
open TriangleRules

namespace ElevenRays

variable {V : Type}

/-- Equal up to sign. -/
def Pm (p q : E) : Prop := p = q ∨ p = -q

theorem Pm.symm {p q : E} (h : Pm p q) : Pm q p := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (neg_neg _).symm

theorem Pm.trans {p q r : E} (h : Pm p q) (h' : Pm q r) : Pm p r := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl
  exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (neg_neg _)]

theorem Pm.inner {p q : E} (h : Pm p q) (z : E) : ⟪p, z⟫_ℝ = 0 ↔ ⟪q, z⟫_ℝ = 0 := by
  rcases h with rfl | rfl
  · rfl
  · rw [inner_neg_left, neg_eq_zero]

theorem Pm.inner' {p q : E} (h : Pm p q) (z : E) : ⟪z, p⟫_ℝ = 0 ↔ ⟪z, q⟫_ℝ = 0 := by
  rw [real_inner_comm, h.inner, real_inner_comm]

theorem Pm.sq {p q : E} (h : Pm p q) (z : E) : ⟪z, p⟫_ℝ ^ 2 = ⟪z, q⟫_ℝ ^ 2 := by
  rcases h with rfl | rfl
  · rfl
  · rw [inner_neg_right, neg_sq]

/-- Three vectors are independent iff nothing is at a right angle to all of them. -/
theorem indep_iff {p : Fin 3 → E} : LinearIndependent ℝ p ↔ ∀ n : E, (∀ i, ⟪n, p i⟫_ℝ = 0) → n = 0 := by
  have fr : Fintype.card (Fin 3) = Module.finrank ℝ E := by simp
  constructor
  · intro li n hn
    let b := basisOfLinearIndependentOfCardEqFinrank li fr
    refine SignField.ext_dots b fun i => ?_
    rw [inner_zero_left]
    have : b i = p i := by simp [b]
    rw [this]; exact hn i
  · intro h
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ fr
    rw [top_le_iff, ← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro n hn
    exact h n fun i => by rw [real_inner_comm]; exact hn _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Coplanar unit vectors: the determinant fixes the product. -/
theorem gram_det {p q r : E} (hp : ⟪p, p⟫_ℝ = 1) (hq : ⟪q, q⟫_ℝ = 1) (hr : ⟪r, r⟫_ℝ = 1) :
    (∃ n : E, n ≠ 0 ∧ ⟪n, p⟫_ℝ = 0 ∧ ⟪n, q⟫_ℝ = 0 ∧ ⟪n, r⟫_ℝ = 0) ↔
      1 + 2 * (⟪p, q⟫_ℝ * ⟪q, r⟫_ℝ * ⟪r, p⟫_ℝ) - ⟪p, q⟫_ℝ ^ 2 - ⟪q, r⟫_ℝ ^ 2 - ⟪r, p⟫_ℝ ^ 2 = 0 := by
  have e : (Matrix.gram ℝ ![p, q, r]).det = 1 + 2 * (⟪p, q⟫_ℝ * ⟪q, r⟫_ℝ * ⟪r, p⟫_ℝ) - ⟪p, q⟫_ℝ ^ 2 - ⟪q, r⟫_ℝ ^ 2 - ⟪r, p⟫_ℝ ^ 2 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hp, hq, hr, real_inner_comm p q, real_inner_comm q r, real_inner_comm r p]; ring
  rw [← e]
  have := (Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ) (v := ![p, q, r])).trans indep_iff
  rw [← not_iff_not, ← ne_eq (Matrix.det _), this]
  push Not
  constructor
  · intro h n hn
    by_contra n0
    exact h n n0 (hn 0) (hn 1) (hn 2)
  · intro h n n0 h1 h2 h3
    exact n0 (h n fun i => by fin_cases i <;> assumption)

/-! ### The mirror -/

theorem mirror_inner {n : E} (hn : ⟪n, n⟫_ℝ = 1) (p q : E) : ⟪mirror n p, mirror n q⟫_ℝ = ⟪p, q⟫_ℝ := by
  simp only [mirror, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hn, real_inner_comm n p]; ring

theorem mirror_left (n p q : E) : ⟪mirror n p, q⟫_ℝ = ⟪p, q⟫_ℝ - 2 * (⟪n, p⟫_ℝ * ⟪n, q⟫_ℝ) := by
  simp only [mirror, inner_sub_left, real_inner_smul_left]; ring

theorem mirror_right (n p q : E) : ⟪q, mirror n p⟫_ℝ = ⟪q, p⟫_ℝ - 2 * (⟪n, p⟫_ℝ * ⟪n, q⟫_ℝ) := by
  rw [real_inner_comm, mirror_left, real_inner_comm]

theorem mirror_iso {n : E} (hn : ⟪n, n⟫_ℝ = 1) : ∃ R : E ≃ₗᵢ[ℝ] E, ∀ p, mirror n p = R p := by
  obtain ⟨R, h⟩ := iso_of_gram (V := E) (X := id) (Y := mirror n) fun p q => (mirror_inner hn p q).symm
  exact ⟨R, h⟩

theorem mirror_map (R : E ≃ₗᵢ[ℝ] E) (n p : E) : R (mirror n p) = mirror (R n) (R p) := by
  simp only [mirror, map_sub, map_smul, R.inner_map_map]

theorem mirror_smul (n p : E) (r : ℝ) : mirror n (r • p) = r • mirror n p := by
  simp only [mirror, real_inner_smul_right, smul_sub, smul_smul]; congr 2; ring

/-! ### Two of three -/

theorem two_of_three {P Q : Fin 3 → Prop} (h : ∀ i, P i ∨ Q i) : (∃ i j, i ≠ j ∧ P i ∧ P j) ∨ ∃ i j, i ≠ j ∧ Q i ∧ Q j := by
  rcases h 0 with a | a <;> rcases h 1 with b | b <;> rcases h 2 with c | c
  exacts [Or.inl ⟨0, 1, by decide, a, b⟩, Or.inl ⟨0, 1, by decide, a, b⟩, Or.inl ⟨0, 2, by decide, a, c⟩, Or.inr ⟨1, 2, by decide, b, c⟩,
    Or.inl ⟨1, 2, by decide, b, c⟩, Or.inr ⟨0, 2, by decide, a, c⟩, Or.inr ⟨0, 1, by decide, a, b⟩, Or.inr ⟨0, 1, by decide, a, b⟩]

theorem not_line {p q : E} (hp : ⟪p, p⟫_ℝ = 1) (hq : ⟪q, q⟫_ℝ = 1) (h : ⟪p, q⟫_ℝ ^ 2 ≠ 1) (r : ℝ) : q ≠ r • p := by
  rintro rfl
  rw [real_inner_smul_left, real_inner_smul_right, hp] at hq
  rw [real_inner_smul_right, hp] at h
  exact h (by linear_combination hq)

theorem ne_zero_of_one {p : E} (hp : ⟪p, p⟫_ℝ = 1) : p ≠ 0 := by rintro rfl; simp at hp

/-- **The projection to the plane is known**: a unit vector with the same squared products with three lines of a plane is the same up to sign and reflection in the plane. -/
theorem dich {a : Fin 3 → E} (ha : ∀ i, ⟪a i, a i⟫_ℝ = 1) (ne : ∀ i j, i ≠ j → ⟪a i, a j⟫_ℝ ^ 2 ≠ 1) {k : E} (hk : ⟪k, k⟫_ℝ = 1) (ka : ∀ i, ⟪a i, k⟫_ℝ = 0) {p q : E} (hp : ⟪p, p⟫_ℝ = 1)
    (hq : ⟪q, q⟫_ℝ = 1) (h : ∀ i, ⟪a i, q⟫_ℝ ^ 2 = ⟪a i, p⟫_ℝ ^ 2) : Pm q p ∨ Pm q (mirror k p) := by
  have main : ∀ q : E, ⟪q, q⟫_ℝ = 1 → (∃ i j, i ≠ j ∧ ⟪a i, p - q⟫_ℝ = 0 ∧ ⟪a j, p - q⟫_ℝ = 0) → q = p ∨ q = mirror k p := by
    rintro q hq ⟨i, j, ij, h1, h2⟩
    obtain ⟨r, hr⟩ := Fields.parallel_of_orth (ne_zero_of_one (ha i)) (not_line (ha i) (ha j) (ne i j ij)) (ne_zero_of_one hk) (ka i) (ka j) h1 h2
    have e : q = p - r • k := by rw [← hr]; abel
    rw [e] at hq
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hk, hp, real_inner_comm k p] at hq
    have : r * (r - 2 * ⟪k, p⟫_ℝ) = 0 := by linear_combination hq
    rcases mul_eq_zero.1 this with z | z
    · left; rw [e, z]; simp
    · right; rw [e, mirror, sub_eq_zero.1 z]
  have hq' : ⟪-q, -q⟫_ℝ = 1 := by rw [inner_neg_neg]; exact hq
  rcases two_of_three (P := fun i => ⟪a i, p - q⟫_ℝ = 0) (Q := fun i => ⟪a i, p - -q⟫_ℝ = 0) fun i => by
      rcases pm_of_sq (h i) with e | e
      · left; rw [inner_sub_right, e, sub_self]
      · right; rw [inner_sub_right, inner_neg_right, e]; ring with k | k
  · rcases main q hq k with e | e
    exacts [Or.inl (Or.inl e), Or.inr (Or.inl e)]
  · rcases main (-q) hq' k with e | e
    exacts [Or.inl (Or.inr (by rw [← e, neg_neg])), Or.inr (Or.inr (by rw [← e, neg_neg]))]

/-! ### The frame -/

theorem expand {e : Fin 3 → E} (he : Orthonormal ℝ e) (p q : E) : ⟪p, q⟫_ℝ = ⟪e 0, p⟫_ℝ * ⟪e 0, q⟫_ℝ + ⟪e 1, p⟫_ℝ * ⟪e 1, q⟫_ℝ + ⟪e 2, p⟫_ℝ * ⟪e 2, q⟫_ℝ := by
  rw [SignField.expand he, Fin.sum_univ_three]

theorem flip_pos {e : Fin 3 → E} {k i : Fin 3} {x : V → E} {v : V} (h : InPlane e x i v) : flip e k i x v = mirror (e k) (x v) := ite_eq_left h
theorem flip_neg {e : Fin 3 → E} {k i : Fin 3} {x : V → E} {v : V} (h : ¬InPlane e x i v) : flip e k i x v = x v := ite_eq_right h

theorem frame_mk {a b c : E} (ha : ⟪a, a⟫_ℝ = 1) (hb : ⟪b, b⟫_ℝ = 1) (hc : ⟪c, c⟫_ℝ = 1) (ab : ⟪a, b⟫_ℝ = 0) (ac : ⟪a, c⟫_ℝ = 0) (bc : ⟪b, c⟫_ℝ = 0) : Orthonormal ℝ ![a, b, c] := by
  have n : ∀ p : E, ⟪p, p⟫_ℝ = 1 → ‖p‖ = 1 := fun p h => by rw [norm_eq_sqrt_real_inner, h, Real.sqrt_one]
  refine ⟨fun i => by fin_cases i; exacts [n _ ha, n _ hb, n _ hc], fun i j ij => ?_⟩
  fin_cases i <;> fin_cases j
  exacts [absurd rfl ij, ab, ac, by rw [real_inner_comm]; exact ab, absurd rfl ij, bc, by rw [real_inner_comm]; exact ac, by rw [real_inner_comm]; exact bc, absurd rfl ij]

/-- **Section 1** for aligned unit vectors: three lines of the plane `k⊥` agree in both placements. -/
theorem aligned_case {X Y : V → E} (h : Two X Y) {a : Fin 3 → V} (inj : ∀ i j, i ≠ j → a i ≠ a j) (al : ∀ i, Pm (Y (a i)) (X (a i))) {k : E} (hk : ⟪k, k⟫_ℝ = 1)
    (ka : ∀ i, ⟪X (a i), k⟫_ℝ = 0) : Cong X Y ∨ ∃ e, ThreePlanes e X ∧ ∀ v, Pm (Y v) (flip e 1 0 X v) := by
  have D : ∀ v, Pm (Y v) (X v) ∨ Pm (Y v) (mirror k (X v)) := fun v =>
    dich (fun i => h.nx (a i)) (fun i j ij => h.ne _ _ (inj i j ij)) hk ka (h.nx v) (h.ny v) fun i => by
      rw [← h.sq, real_inner_comm (Y v), real_inner_comm (Y v), (al i).sq]
  by_cases A : ∀ v, Pm (Y v) (X v)
  · exact Or.inl ⟨LinearIsometryEquiv.refl ℝ E, A⟩
  by_cases B : ∀ v, Pm (Y v) (mirror k (X v))
  · obtain ⟨R, hR⟩ := mirror_iso hk
    exact Or.inl ⟨R, fun v => by rw [← hR]; exact B v⟩
  right
  push Not at A B
  obtain ⟨u, hu⟩ := A
  obtain ⟨c, hc⟩ := B
  -- height and projection of a ray that changes, or stays, are both nonzero
  have ht : ∀ v, ⟪k, X v⟫_ℝ = 0 → Pm (X v) (mirror k (X v)) := fun v e => Or.inl (by rw [mirror, e]; simp)
  have pj : ∀ v, X v - ⟪k, X v⟫_ℝ • k = 0 → Pm (X v) (mirror k (X v)) := fun v e => Or.inr (by
    rw [mirror, two_mul, add_smul, ← sub_sub, e]; rw [sub_eq_zero] at e; rw [← e]; simp)
  have perp : ∀ u c, ¬Pm (Y u) (X u) → ¬Pm (Y c) (mirror k (X c)) → ⟪X u, X c⟫_ℝ = ⟪k, X u⟫_ℝ * ⟪k, X c⟫_ℝ := fun u c hu hc => by
    have u1 := (D u).resolve_left hu
    have c1 := (D c).resolve_right hc
    have hu' : ⟪k, X u⟫_ℝ ≠ 0 := fun e => hu (u1.trans (ht u e).symm)
    have hc' : ⟪k, X c⟫_ℝ ≠ 0 := fun e => hc (c1.trans (ht c e))
    have s := h.sq u c
    rw [c1.sq, real_inner_comm, u1.sq, mirror_right, real_inner_comm] at s
    have : ⟪k, X u⟫_ℝ * ⟪k, X c⟫_ℝ * (⟪X u, X c⟫_ℝ - ⟪k, X u⟫_ℝ * ⟪k, X c⟫_ℝ) = 0 := by linear_combination (-1 / 4) * s
    linarith [(mul_eq_zero.1 this).resolve_left (mul_ne_zero hu' hc')]
  -- the axes
  let P : V → E := fun v => X v - ⟪k, X v⟫_ℝ • k
  let ax : V → E := fun v => ‖P v‖⁻¹ • P v
  have Pk : ∀ v, ⟪P v, k⟫_ℝ = 0 := fun v => by simp only [P, inner_sub_left, real_inner_smul_left, hk]; rw [real_inner_comm]; ring
  have Pin : ∀ v w, ⟪P v, X w⟫_ℝ = ⟪X v, X w⟫_ℝ - ⟪k, X v⟫_ℝ * ⟪k, X w⟫_ℝ := fun v w => by simp only [P, inner_sub_left, real_inner_smul_left]
  have PP : ∀ v w, ⟪P v, P w⟫_ℝ = ⟪P v, X w⟫_ℝ := fun v w => by
    change ⟪P v, X w - ⟪k, X w⟫_ℝ • k⟫_ℝ = _
    rw [inner_sub_right, real_inner_smul_right, Pk]; ring
  have hPu : P u ≠ 0 := fun e => hu (((D u).resolve_left hu).trans (pj u e).symm)
  have hPc : P c ≠ 0 := fun e => hc (((D c).resolve_right hc).trans (pj c e))
  have one : ∀ v, P v ≠ 0 → ⟪ax v, ax v⟫_ℝ = 1 := fun v e => by
    have := norm_ne_zero_iff.2 e
    simp only [ax]; rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  have axz : ∀ v (z : E), P v ≠ 0 → (⟪ax v, z⟫_ℝ = 0 ↔ ⟪P v, z⟫_ℝ = 0) := fun v z e => by
    simp only [ax]; rw [real_inner_smul_left, mul_eq_zero, or_iff_right (inv_ne_zero (norm_ne_zero_iff.2 e))]
  have uc : ⟪P u, X c⟫_ℝ = 0 := by rw [Pin, perp u c hu hc, sub_self]
  have cu : ⟪P c, X u⟫_ℝ = 0 := by rw [Pin, real_inner_comm, perp u c hu hc]; ring
  let e : Fin 3 → E := ![ax c, k, ax u]
  have he : Orthonormal ℝ e := frame_mk (one c hPc) hk (one u hPu) (by rw [axz c _ hPc]; exact Pk c)
    (by rw [axz c _ hPc, real_inner_comm, axz u _ hPu, PP]; exact uc) (by rw [real_inner_comm, axz u _ hPu]; exact Pk u)
  have e0 : e 0 = ax c := rfl
  have e1 : e 1 = k := rfl
  have e2 : e 2 = ax u := rfl
  have changed : ∀ v, ¬Pm (Y v) (X v) → InPlane e X 0 v := fun v hv => by
    have hk0 : ⟪k, X v⟫_ℝ ≠ 0 := fun e => hv (((D v).resolve_left hv).trans (ht v e).symm)
    have z0 : ⟪e 0, X v⟫_ℝ = 0 := by rw [e0, axz c _ hPc, Pin, real_inner_comm, perp v c hv hc]; ring
    refine ⟨z0, fun j hj => ?_⟩
    fin_cases j
    · exact absurd rfl hj
    · exact hk0
    · intro z
      change ⟪e 2, X v⟫_ℝ = 0 at z
      apply hv
      refine ((D v).resolve_left hv).trans (pj v ?_).symm
      have : ⟪P v, P v⟫_ℝ = 0 := by
        have z1 := expand he (X v) (X v)
        rw [z0, z, e1] at z1
        rw [PP, Pin, z1]; ring
      exact inner_self_eq_zero.1 this
  have fixed : ∀ v, ¬Pm (Y v) (mirror k (X v)) → InPlane e X 2 v := fun v hv => by
    have hk0 : ⟪k, X v⟫_ℝ ≠ 0 := fun e => hv (((D v).resolve_right hv).trans (ht v e))
    have z2 : ⟪e 2, X v⟫_ℝ = 0 := by rw [e2, axz u _ hPu, Pin, perp u v hu hv]; ring
    refine ⟨z2, fun j hj => ?_⟩
    fin_cases j
    · intro z
      change ⟪e 0, X v⟫_ℝ = 0 at z
      apply hv
      refine ((D v).resolve_right hv).trans (pj v ?_)
      have : ⟪P v, P v⟫_ℝ = 0 := by
        have z1 := expand he (X v) (X v)
        rw [z2, z, e1] at z1
        rw [PP, Pin, z1]; ring
      exact inner_self_eq_zero.1 this
    · exact hk0
    · exact absurd rfl hj
  refine ⟨e, ⟨he, fun v => ?_, fun i => ?_⟩, fun v => ?_⟩
  · by_cases hv : Pm (Y v) (X v)
    · by_cases hv' : Pm (Y v) (mirror k (X v))
      · rcases hv.symm.trans hv' with m | m
        · refine ⟨1, ?_⟩
          rw [e1]
          have : ⟪k, X v⟫_ℝ = ⟪k, mirror k (X v)⟫_ℝ := by rw [← m]
          rw [mirror_right, hk] at this; linarith
        · refine ⟨0, ?_⟩
          rw [e0]
          have : ⟪ax c, X v⟫_ℝ = ⟪ax c, -mirror k (X v)⟫_ℝ := by rw [← m]
          have z : ⟪k, ax c⟫_ℝ = 0 := by rw [real_inner_comm, axz c _ hPc]; exact Pk c
          rw [inner_neg_right, mirror_right, z] at this; linarith
      · exact ⟨2, (fixed v hv').1⟩
    · exact ⟨0, (changed v hv).1⟩
  · fin_cases i
    · exact ⟨u, changed u hu⟩
    · by_contra no
      push Not at no
      have z1 : ∀ i, ⟪e 1, X (a i)⟫_ℝ = 0 := fun i => by rw [e1, real_inner_comm]; exact ka i
      have T : ∀ i, ⟪e 0, X (a i)⟫_ℝ = 0 ∨ ⟪e 2, X (a i)⟫_ℝ = 0 := fun i => by
        by_contra n
        push Not at n
        exact no (a i) ⟨z1 i, fun j hj => by fin_cases j; exacts [n.1, absurd rfl hj, n.2]⟩
      rcases two_of_three T with ⟨i, j, ij, zi, zj⟩ | ⟨i, j, ij, zi, zj⟩
      · refine h.ne _ _ (inj i j ij) ?_
        have ei := (expand he _ _).symm.trans (h.nx (a i)); have ej := (expand he _ _).symm.trans (h.nx (a j))
        rw [expand he, zi, zj, z1, z1]
        rw [zi, z1] at ei; rw [zj, z1] at ej
        linear_combination ei * ⟪e 2, X (a j)⟫_ℝ ^ 2 + ej
      · refine h.ne _ _ (inj i j ij) ?_
        have ei := (expand he _ _).symm.trans (h.nx (a i)); have ej := (expand he _ _).symm.trans (h.nx (a j))
        rw [expand he, zi, zj, z1, z1]
        rw [zi, z1] at ei; rw [zj, z1] at ej
        linear_combination ei * ⟪e 0, X (a j)⟫_ℝ ^ 2 + ej
    · exact ⟨c, fixed c hc⟩
  · by_cases hv : InPlane e X 0 v
    · rw [flip_pos hv]
      by_contra n
      exact (fixed v n).2 0 (by decide) hv.1
    · rw [flip_neg hv]
      by_contra n
      exact hv (changed v n)

/-- **Section 1**, unit vectors: a triple that is coplanar in both placements. -/
theorem plane_case {X Y : V → E} (h : Two X Y) (hc : CommonPlane X Y) : Cong X Y ∨ ∃ e, ThreePlanes e X ∧ Cong (flip e 1 0 X) Y := by
  obtain ⟨a, b, c, ab, ac, bc, h1, m, m0, m1, m2, m3⟩ := hc
  have d := (gram_det (h.nx a) (h.nx b) (h.nx c)).1 h1
  have d' := (gram_det (h.ny a) (h.ny b) (h.ny c)).1 ⟨m, m0, m1, m2, m3⟩
  obtain ⟨R, hR⟩ := h.align ![a, b, c] (by
    change ⟪Y a, Y b⟫_ℝ * ⟪Y b, Y c⟫_ℝ * ⟪Y c, Y a⟫_ℝ = ⟪X a, X b⟫_ℝ * ⟪X b, X c⟫_ℝ * ⟪X c, X a⟫_ℝ
    linear_combination (1 / 2) * (d' - d + h.sq a b + h.sq b c + h.sq c a))
  have inj : ∀ i j : Fin 3, i ≠ j → ![a, b, c] i ≠ ![a, b, c] j := by
    intro i j ij
    fin_cases i <;> fin_cases j
    exacts [absurd rfl ij, ab, ac, ab.symm, absurd rfl ij, bc, ac.symm, bc.symm, absurd rfl ij]
  have mn := norm_ne_zero_iff.2 m0
  have hm : ∀ i, ⟪m, Y (![a, b, c] i)⟫_ℝ = 0 := fun i => by fin_cases i <;> assumption
  rcases aligned_case (h.map R) inj hR (k := ‖m‖⁻¹ • m) (by rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp) (fun i => by
      rw [real_inner_smul_right, real_inner_comm, (Pm.inner' (hR i) m).1 (hm i), mul_zero]) with g | ⟨e, he, g⟩
  · exact Or.inl g.of_map
  · have ie : ∀ i v, ⟪R.symm (e i), X v⟫_ℝ = ⟪e i, R (X v)⟫_ℝ := fun i v => by rw [← R.inner_map_map, R.apply_symm_apply]
    have ip : ∀ i v, InPlane (fun i => R.symm (e i)) X i v ↔ InPlane e (fun v => R (X v)) i v := fun i v => by simp only [InPlane, ie]
    refine Or.inr ⟨fun i => R.symm (e i), ⟨he.frame.comp_linearIsometryEquiv R.symm, fun v => ?_, fun i => ?_⟩, R, fun v => ?_⟩
    · obtain ⟨i, hi⟩ := he.cover v; exact ⟨i, by rw [ie]; exact hi⟩
    · obtain ⟨v, hv⟩ := he.each i; exact ⟨v, (ip i v).2 hv⟩
    · have : R (flip (fun i => R.symm (e i)) 1 0 X v) = flip e 1 0 (fun v => R (X v)) v := by
        by_cases k : InPlane e (fun v => R (X v)) 0 v
        · rw [flip_pos k, flip_pos ((ip 0 v).2 k), mirror_map, R.apply_symm_apply]
        · rw [flip_neg k, flip_neg fun n => k ((ip 0 v).1 n)]
      rw [this]; exact g v

end ElevenRays
