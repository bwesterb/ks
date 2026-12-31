import RepeatedSupports.Test
import FourAngles.FieldCore

/-! # Two conics: at most four common points, each of degree at most four (049zk, section 4) -/

open scoped InnerProductSpace IntermediateField
open TriangleRules ThreeSquares LinearRelations FourAngles TwoBaseMatrix Polynomial Module

namespace RepeatedSupports

/-- Symmetric bilinear forms (quadratic forms through their polar form). -/
abbrev Form := E →ₗ[ℝ] E →ₗ[ℝ] ℝ

variable {A B : Form} {v₀ v₁ v₂ : E}

/-! ### Five points -/

/-- A nonsingular conic contains no line: two different points on it are not conjugate. -/
theorem polar_ne (sA : ∀ x y, A x y = A y x) (nd : ∀ x, (∀ y, A x y = 0) → x = 0) (h0 : v₀ ≠ 0) (h1 : v₁ ≠ 0) (d : Different v₀ v₁) (i0 : A v₀ v₀ = 0)
    (i1 : A v₁ v₁ = 0) : A v₀ v₁ ≠ 0 := fun h => by
  set w := cr v₀ v₁ with hw
  have n0 := cr_ne h0 d
  -- `v₀, v₁, w` span
  have sp : ∀ y : E, ∃ a c e : ℝ, y = a • v₀ + c • v₁ + e • w := fun y => by
    have ww : ⟪w, w⟫_ℝ ≠ 0 := inner_self_ne_zero.2 n0
    obtain ⟨a, c, e⟩ := span_plane (p := y - (⟪w, y⟫_ℝ / ⟪w, w⟫_ℝ) • w) n0 (cr_l v₀ v₁) (cr_r v₀ v₁) (fun a c e => indep h0 d e)
      (by rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ ww, sub_self])
    exact ⟨a, c, _, by rw [← e]; abel⟩
  have z := nd (A v₁ w • v₀ - A v₀ w • v₁) fun y => by
    obtain ⟨a, c, e, rfl⟩ := sp y
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, i0, i1, h, sA v₁ v₀]; ring
  have := indep h0 d (a := A v₁ w) (b := -A v₀ w) (by rw [neg_smul, ← sub_eq_add_neg]; exact z)
  have k0 : A v₀ w = 0 := by linarith [this.2]
  refine h0 (nd v₀ fun y => ?_)
  obtain ⟨a, c, e, rfl⟩ := sp y
  simp [i0, h, k0]

/-- No three points of a nonsingular conic are collinear. -/
theorem no_three (sA : ∀ x y, A x y = A y x) (nd : ∀ x, (∀ y, A x y = 0) → x = 0) (h0 : v₀ ≠ 0) (h1 : v₁ ≠ 0) (d : Different v₀ v₁)
    (d0 : Different v₀ v₂) (d1 : Different v₁ v₂) (i0 : A v₀ v₀ = 0) (i1 : A v₁ v₁ = 0) (i2 : A v₂ v₂ = 0) (a c : ℝ) : v₂ ≠ a • v₀ + c • v₁ := by
  rintro rfl
  have n := polar_ne sA nd h0 h1 d i0 i1
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, i0, i1, sA v₁ v₀] at i2
  have : a * c * A v₀ v₁ = 0 := by linarith
  rcases mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right n) with rfl | rfl
  · exact d1 c (by simp)
  · exact d0 a (by simp)

/-- **At most four common points**: if a nonsingular form `A` and a form `B` vanish at five different points, then `B` is a multiple of `A`. -/
theorem five_points (sA : ∀ x y, A x y = A y x) (sB : ∀ x y, B x y = B y x) (nd : ∀ x, (∀ y, A x y = 0) → x = 0) {v : Fin 5 → E}
    (h0 : ∀ i, v i ≠ 0) (hd : ∀ i j, i ≠ j → Different (v i) (v j)) (hA : ∀ i, A (v i) (v i) = 0) (hB : ∀ i, B (v i) (v i) = 0) :
    ∃ l : ℝ, ∀ x y, B x y = l * A x y := by
  have D : ∀ i j, i ≠ j → A (v i) (v j) ≠ 0 := fun i j h => polar_ne sA nd (h0 i) (h0 j) (hd i j h) (hA i) (hA j)
  have li : LinearIndependent ℝ ![v 0, v 1, v 2] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have g2 : g 2 = 0 := by
      by_contra hn
      refine no_three sA nd (h0 0) (h0 1) (hd 0 1 (by decide)) (hd 0 2 (by decide)) (hd 1 2 (by decide)) (hA 0) (hA 1) (hA 2)
        (-(g 2)⁻¹ * g 0) (-(g 2)⁻¹ * g 1) ?_
      have : (g 2)⁻¹ • (g 0 • v 0 + g 1 • v 1 + g 2 • v 2) = 0 := by rw [hg, smul_zero]
      rw [smul_add, smul_smul (g 2)⁻¹ (g 2), inv_mul_cancel₀ hn, one_smul] at this
      rw [eq_neg_of_add_eq_zero_right this]; module
    rw [g2, zero_smul, add_zero] at hg
    have := indep (h0 0) (hd 0 1 (by decide)) hg
    intro i; fin_cases i
    exacts [this.1, this.2, g2]
  let e := basisOfLinearIndependentOfCardEqFinrank li (by simp)
  have ee : ∀ i, e i = (![v 0, v 1, v 2] : Fin 3 → E) i := fun i => by simp [e]
  have ex : ∀ x : E, ∃ a c d : ℝ, x = a • v 0 + c • v 1 + d • v 2 := fun x => by
    refine ⟨e.repr x 0, e.repr x 1, e.repr x 2, ?_⟩
    conv_lhs => rw [← e.sum_repr x, Fin.sum_univ_three, ee, ee, ee]
    simp
  -- a point besides `v 0, v 1, v 2` has nonzero coordinates
  have co : ∀ i : Fin 5, i ≠ 0 → i ≠ 1 → i ≠ 2 → ∃ a c d : ℝ, a ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ v i = a • v 0 + c • v 1 + d • v 2 ∧
      a * c * A (v 0) (v 1) + a * d * A (v 0) (v 2) + c * d * A (v 1) (v 2) = 0 ∧
      a * c * B (v 0) (v 1) + a * d * B (v 0) (v 2) + c * d * B (v 1) (v 2) = 0 := fun i i0 i1 i2 => by
    obtain ⟨a, c, d, h⟩ := ex (v i)
    have N := fun (j k : Fin 5) (jk : j ≠ k) (ji : j ≠ i) (ki : k ≠ i) => no_three sA nd (h0 j) (h0 k) (hd j k jk) (hd j i ji) (hd k i ki)
      (hA j) (hA k) (hA i)
    have qA := hA i; have qB := hB i
    rw [h] at qA qB
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hA, hB, sA (v 1) (v 0), sA (v 2) (v 0), sA (v 2) (v 1),
      sB (v 1) (v 0), sB (v 2) (v 0), sB (v 2) (v 1)] at qA qB
    refine ⟨a, c, d, ?_, ?_, ?_, h, by linarith, by linarith⟩ <;> rintro rfl
    · exact N 1 2 (by decide) i1.symm i2.symm c d (by rw [h]; simp)
    · exact N 0 2 (by decide) i0.symm i2.symm a d (by rw [h]; simp)
    · exact N 0 1 (by decide) i0.symm i1.symm a c (by rw [h]; simp)
  obtain ⟨a, c, d, a0, c0, d0, e3, A3, B3⟩ := co 3 (by decide) (by decide) (by decide)
  obtain ⟨a', c', d', a0', c0', d0', e4, A4, B4⟩ := co 4 (by decide) (by decide) (by decide)
  have A01 := D 0 1 (by decide)
  set l := B (v 0) (v 1) / A (v 0) (v 1) with hl
  have l1 : B (v 0) (v 1) = l * A (v 0) (v 1) := by rw [hl, div_mul_cancel₀ _ A01]
  have dt : a * c' - c * a' ≠ 0 := fun h => by
    -- then `v 4` is a multiple of `v 3`
    have k : a' / a * a = a' := div_mul_cancel₀ _ a0
    have k' : a' / a * c = c' := by field_simp; linarith
    refine hd 3 4 (by decide) (a' / a) ?_
    have : d' = a' / a * d := by
      set m := a' / a
      have m0 : m ≠ 0 := div_ne_zero a0' a0
      rw [← k, ← k'] at A4
      have s : a * A (v 0) (v 2) + c * A (v 1) (v 2) ≠ 0 := fun h0 => mul_ne_zero (mul_ne_zero a0 c0) A01 (by linear_combination A3 - d * h0)
      have : m * (d' - m * d) * (a * A (v 0) (v 2) + c * A (v 1) (v 2)) = 0 := by linear_combination A4 - m ^ 2 * A3
      linarith [(mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right s)).resolve_left m0]
    rw [e3, e4, this]; nth_rewrite 1 [← k]; rw [← k']; module
  have r1 : a * (B (v 0) (v 2) - l * A (v 0) (v 2)) + c * (B (v 1) (v 2) - l * A (v 1) (v 2)) = 0 := by
    refine (mul_eq_zero.1 (?_ : d * _ = 0)).resolve_left d0; linear_combination B3 - l * A3 - a * c * l1
  have r2 : a' * (B (v 0) (v 2) - l * A (v 0) (v 2)) + c' * (B (v 1) (v 2) - l * A (v 1) (v 2)) = 0 := by
    refine (mul_eq_zero.1 (?_ : d' * _ = 0)).resolve_left d0'; linear_combination B4 - l * A4 - a' * c' * l1
  have l2 : B (v 0) (v 2) = l * A (v 0) (v 2) := by
    have : (a * c' - c * a') * (B (v 0) (v 2) - l * A (v 0) (v 2)) = 0 := by linear_combination c' * r1 - c * r2
    linarith [(mul_eq_zero.1 this).resolve_left dt]
  have l3 : B (v 1) (v 2) = l * A (v 1) (v 2) := by
    have : (a * c' - c * a') * (B (v 1) (v 2) - l * A (v 1) (v 2)) = 0 := by linear_combination a * r2 - a' * r1
    linarith [(mul_eq_zero.1 this).resolve_left dt]
  refine ⟨l, fun x y => ?_⟩
  obtain ⟨x0, x1, x2, rfl⟩ := ex x
  obtain ⟨y0, y1, y2, rfl⟩ := ex y
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hA, hB, sA (v 1) (v 0), sA (v 2) (v 0), sA (v 2) (v 1),
      sB (v 1) (v 0), sB (v 2) (v 0), sB (v 2) (v 1), l1, l2, l3]
  ring

/-! ### Degrees -/

/-- A root of a nonzero polynomial of degree at most `n`. -/
theorem degree_adjoin {F : Type*} [Field F] [Algebra F ℝ] {P : F[X]} (P0 : P ≠ 0) {n : ℕ} (hn : P.natDegree ≤ n) {x : ℝ} (hx : aeval x P = 0) :
    FiniteDimensional F F⟮x⟯ ∧ finrank F F⟮x⟯ ≤ n := by
  have int : IsIntegral F x := (show IsAlgebraic F x from ⟨P, P0, hx⟩).isIntegral
  refine ⟨IntermediateField.adjoin.finiteDimensional int, ?_⟩
  rw [IntermediateField.adjoin.finrank int]
  exact (natDegree_le_of_dvd (minpoly.dvd F x hx) P0).trans hn

variable {K : Subfield ℝ} {b : Basis (Fin 3) ℝ E}

/-- Two steps of degree at most two. -/
theorem tower {M : IntermediateField K ℝ} {t : ℝ} (f1 : FiniteDimensional K M) (d1 : finrank K M ≤ 2) (f2 : FiniteDimensional M M⟮t⟯)
    (d2 : finrank M M⟮t⟯ ≤ 2) : ∃ L : IntermediateField K ℝ, FiniteDimensional K L ∧ finrank K L ≤ 4 ∧ (∀ u ∈ M, u ∈ L) ∧ t ∈ L := by
  haveI : Module.Free M M⟮t⟯ := Module.Free.of_divisionRing _ _
  haveI : Module.Free K M := Module.Free.of_divisionRing _ _
  have m : finrank K M * finrank M M⟮t⟯ = finrank K M⟮t⟯ := finrank_mul_finrank _ _ _
  refine ⟨(M⟮t⟯).restrictScalars K, FiniteDimensional.trans K M M⟮t⟯, ?_, fun u hu => (M⟮t⟯).algebraMap_mem ⟨u, hu⟩,
    IntermediateField.mem_adjoin_simple_self _ t⟩
  calc finrank K M⟮t⟯ = _ := m.symm
    _ ≤ 2 * 2 := Nat.mul_le_mul d1 d2

theorem le_field (L : IntermediateField K ℝ) : K ≤ L.toSubfield := fun r hr => L.algebraMap_mem ⟨r, hr⟩

/-- Values of a form over `K`. -/
theorem form_mem (hA : ∀ i j, A (b i) (b j) ∈ K) {x y : E} (hx : KVec K b x) (hy : KVec K b y) : A x y ∈ K := by
  rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  exact K.sum_mem fun i _ => K.mul_mem (hy i) (K.sum_mem fun j _ => K.mul_mem (hx j) (hA _ _))

theorem basis_vec (i : Fin 3) : KVec K b (b i) := fun j => by
  rw [b.repr_self, Finsupp.single_apply]; split_ifs
  exacts [K.one_mem, K.zero_mem]

theorem poly_two (c₀ c₁ c₂ : K) : ∃ P : K[X], P = C c₂ * X ^ 2 + C c₁ * X + C c₀ ∧ P.natDegree ≤ 2 ∧
    ∀ T : ℝ, aeval T P = c₂ * T ^ 2 + c₁ * T + c₀ := ⟨_, rfl, by compute_degree, fun T => by simp [Subfield.smul_def]; rfl⟩

/-- The point in the chart `v = t e + u f + g`, where `e` is over `K` and not on the first conic. -/
theorem chart (sA : ∀ x y, A x y = A y x) (sB : ∀ x y, B x y = B y x) (nd : ∀ x, (∀ y, A x y = 0) → x = 0) (hA : ∀ i j, A (b i) (b j) ∈ K)
    (hB : ∀ i j, B (b i) (b j) ∈ K) (np : ¬∃ l : ℝ, ∀ x y, B x y = l * A x y) {e f g : E} (ke : KVec K b e) (kf : KVec K b f) (kg : KVec K b g)
    (sp : ∀ x : E, ∃ t u w : ℝ, x = t • e + u • f + w • g) (ind : ∀ t u w : ℝ, t • e + u • f + w • g = 0 → t = 0 ∧ u = 0 ∧ w = 0)
    (a0 : A e e ≠ 0) {t u : ℝ} (vA : A (t • e + u • f + g) (t • e + u • f + g) = 0) (vB : B (t • e + u • f + g) (t • e + u • f + g) = 0) :
    ∃ L : IntermediateField K ℝ, FiniteDimensional K L ∧ finrank K L ≤ 4 ∧ t ∈ L ∧ u ∈ L := by
  -- the second form without the square of `t`
  obtain ⟨α, hα⟩ : ∃ c : K, (c : ℝ) = A e e := ⟨⟨_, form_mem hA ke ke⟩, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ c : K, (c : ℝ) = B e e := ⟨⟨_, form_mem hB ke ke⟩, rfl⟩
  obtain ⟨l₁, hl₁⟩ : ∃ c : K, (c : ℝ) = A e f := ⟨⟨_, form_mem hA ke kf⟩, rfl⟩
  obtain ⟨l₀, hl₀⟩ : ∃ c : K, (c : ℝ) = A e g := ⟨⟨_, form_mem hA ke kg⟩, rfl⟩
  obtain ⟨q₂, hq₂⟩ : ∃ c : K, (c : ℝ) = A f f := ⟨⟨_, form_mem hA kf kf⟩, rfl⟩
  obtain ⟨q₁, hq₁⟩ : ∃ c : K, (c : ℝ) = A f g := ⟨⟨_, form_mem hA kf kg⟩, rfl⟩
  obtain ⟨q₀, hq₀⟩ : ∃ c : K, (c : ℝ) = A g g := ⟨⟨_, form_mem hA kg kg⟩, rfl⟩
  obtain ⟨a₁, ha₁⟩ : ∃ c : K, (c : ℝ) = A e e * B e f - B e e * A e f :=
    ⟨⟨_, K.sub_mem (K.mul_mem (form_mem hA ke ke) (form_mem hB ke kf)) (K.mul_mem (form_mem hB ke ke) (form_mem hA ke kf))⟩, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ c : K, (c : ℝ) = A e e * B e g - B e e * A e g :=
    ⟨⟨_, K.sub_mem (K.mul_mem (form_mem hA ke ke) (form_mem hB ke kg)) (K.mul_mem (form_mem hB ke ke) (form_mem hA ke kg))⟩, rfl⟩
  obtain ⟨b₂, hb₂⟩ : ∃ c : K, (c : ℝ) = A e e * B f f - B e e * A f f :=
    ⟨⟨_, K.sub_mem (K.mul_mem (form_mem hA ke ke) (form_mem hB kf kf)) (K.mul_mem (form_mem hB ke ke) (form_mem hA kf kf))⟩, rfl⟩
  obtain ⟨b₁, hb₁⟩ : ∃ c : K, (c : ℝ) = A e e * B f g - B e e * A f g :=
    ⟨⟨_, K.sub_mem (K.mul_mem (form_mem hA ke ke) (form_mem hB kf kg)) (K.mul_mem (form_mem hB ke ke) (form_mem hA kf kg))⟩, rfl⟩
  obtain ⟨b₀, hb₀⟩ : ∃ c : K, (c : ℝ) = A e e * B g g - B e e * A g g :=
    ⟨⟨_, K.sub_mem (K.mul_mem (form_mem hA ke ke) (form_mem hB kg kg)) (K.mul_mem (form_mem hB ke ke) (form_mem hA kg kg))⟩, rfl⟩
  have exA : ∀ x y z : ℝ, A (x • e + y • f + z • g) (x • e + y • f + z • g) =
      α * x ^ 2 + 2 * x * (l₁ * y + l₀ * z) + (q₂ * y ^ 2 + 2 * q₁ * y * z + q₀ * z ^ 2) := fun x y z => by
    rw [hα, hl₁, hl₀, hq₂, hq₁, hq₀]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, sA f e, sA g e, sA g f]; ring
  have exB : ∀ x y z : ℝ, A e e * B (x • e + y • f + z • g) (x • e + y • f + z • g) - B e e * A (x • e + y • f + z • g) (x • e + y • f + z • g) =
      2 * x * (a₁ * y + a₂ * z) + (b₂ * y ^ 2 + 2 * b₁ * y * z + b₀ * z ^ 2) := fun x y z => by
    rw [ha₁, ha₂, hb₂, hb₁, hb₀]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, sA f e, sA g e, sA g f, sB f e, sB g e, sB g f]; ring
  have E1 := exA t u 1
  have E2 := exB t u 1
  rw [one_smul, vA] at E1
  rw [one_smul, vA, vB] at E2
  simp only [mul_zero, sub_zero, mul_one, one_pow] at E1 E2
  by_cases ha : (a₁ : ℝ) * u + a₂ = 0
  · -- then `u` has degree at most two, and `t` adds at most two
    obtain ⟨P, P0, P2, Pu⟩ : ∃ P : K[X], P ≠ 0 ∧ P.natDegree ≤ 2 ∧ aeval u P = 0 := by
      by_cases z : a₁ = 0 ∧ a₂ = 0
      · obtain ⟨P, eP, P2, hP⟩ := poly_two b₀ (2 * b₁) b₂
        refine ⟨P, fun h => np ⟨B e e / A e e, fun x y => ?_⟩, P2, ?_⟩
        · rw [eP] at h
          have c2 := congrArg (coeff · 2) h; have c1 := congrArg (coeff · 1) h; have c0 := congrArg (coeff · 0) h
          simp [coeff_X, coeff_C] at c2 c1 c0
          have z1 := z.1; have z2 := z.2
          subst c2 c0 z1 z2
          rw [c1] at hb₁
          push_cast at ha₁ ha₂ hb₂ hb₁ hb₀
          obtain ⟨x0, x1, x2, rfl⟩ := sp x
          obtain ⟨y0, y1, y2, rfl⟩ := sp y
          rw [div_mul_eq_mul_div, eq_div_iff a0]
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, sA f e, sA g e, sA g f, sB f e, sB g e, sB g f]
          linear_combination (-(x0 * y1 + x1 * y0)) * ha₁ - (x0 * y2 + x2 * y0) * ha₂ - x1 * y1 * hb₂ - (x1 * y2 + x2 * y1) * hb₁ - x2 * y2 * hb₀
        · rw [hP]; push_cast; rw [show ((2 : K) : ℝ) = 2 from rfl]; rw [ha] at E2; linarith
      · obtain ⟨P, eP, P2, hP⟩ := poly_two a₂ a₁ 0
        refine ⟨P, fun h => z ?_, P2, by rw [hP]; push_cast; linarith⟩
        rw [eP] at h
        have c1 := congrArg (coeff · 1) h; have c0 := congrArg (coeff · 0) h
        simp [coeff_X, coeff_C] at c1 c0
        exact ⟨c1, c0⟩
    obtain ⟨f1, d1⟩ := degree_adjoin P0 P2 Pu
    have mu : u ∈ K⟮u⟯ := IntermediateField.mem_adjoin_simple_self K u
    have mk : ∀ c : K, (c : ℝ) ∈ K⟮u⟯ := fun c => K⟮u⟯.algebraMap_mem c
    have m2 : (2 : ℝ) ∈ K⟮u⟯ := by exact_mod_cast natCast_mem K⟮u⟯ 2
    let c1 : K⟮u⟯ := ⟨2 * (l₁ * u + l₀), mul_mem m2 (add_mem (mul_mem (mk _) mu) (mk _))⟩
    let c0 : K⟮u⟯ := ⟨q₂ * u ^ 2 + 2 * q₁ * u + q₀, add_mem (add_mem (mul_mem (mk _) (pow_mem mu 2)) (mul_mem (mul_mem m2 (mk _)) mu)) (mk _)⟩
    let c2 : K⟮u⟯ := ⟨α, mk _⟩
    let Q : K⟮u⟯[X] := C c2 * X ^ 2 + C c1 * X + C c0
    have Q2 : Q.natDegree ≤ 2 := by simp only [Q]; compute_degree
    have Q0 : Q ≠ 0 := fun h => by
      have := congrArg (coeff · 2) h
      simp [Q, coeff_X, coeff_C] at this
      exact a0 (by rw [← hα]; exact congrArg Subtype.val this)
    have Qt : aeval t Q = 0 := by
      have : aeval t Q = (α : ℝ) * t ^ 2 + 2 * (l₁ * u + l₀) * t + (q₂ * u ^ 2 + 2 * q₁ * u + q₀) := by
        simp only [Q, map_add, map_mul, aeval_C, map_pow, aeval_X]; rfl
      rw [this]; linarith
    obtain ⟨f2, d2⟩ := degree_adjoin Q0 Q2 Qt
    obtain ⟨L, h1, h2, h3, h4⟩ := tower f1 d1 f2 d2
    exact ⟨L, h1, h2, h4, h3 u mu⟩
  · -- `t` is rational in `u`, and `u` is a root of the eliminant
    let a : K[X] := C (2 * a₁) * X + C (2 * a₂)
    let c : K[X] := C b₂ * X ^ 2 + C (2 * b₁) * X + C b₀
    let R : K[X] := C α * c ^ 2 - C 2 * (C l₁ * X + C l₀) * a * c + (C q₂ * X ^ 2 + C (2 * q₁) * X + C q₀) * a ^ 2
    have R4 : R.natDegree ≤ 4 := by simp only [R, a, c]; compute_degree
    have Rv : ∀ T : ℝ, aeval T R = α * (b₂ * T ^ 2 + 2 * b₁ * T + b₀) ^ 2 - 2 * (l₁ * T + l₀) * (2 * a₁ * T + 2 * a₂) * (b₂ * T ^ 2 + 2 * b₁ * T + b₀)
        + (q₂ * T ^ 2 + 2 * q₁ * T + q₀) * (2 * a₁ * T + 2 * a₂) ^ 2 := fun T => by
      simp only [R, a, c, map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X, map_ofNat]; rfl
    have Ru : aeval u R = 0 := by
      rw [Rv, show (b₂ : ℝ) * u ^ 2 + 2 * b₁ * u + b₀ = -(2 * t * (a₁ * u + a₂)) by linarith]
      linear_combination (-(4 : ℝ) * (a₁ * u + a₂) ^ 2) * E1
    have R0 : R ≠ 0 := fun h => by
      -- otherwise infinitely many common points
      let U : Fin 5 → ℝ := fun n => -a₂ / a₁ + (n.1 + 1)
      have Ua : ∀ n, 2 * (a₁ : ℝ) * U n + 2 * a₂ ≠ 0 := fun n => by
        have hn : (n.1 : ℝ) + 1 ≠ 0 := by positivity
        by_cases z : (a₁ : ℝ) = 0
        · rw [z] at ha ⊢; simpa using ha
        · have : 2 * (a₁ : ℝ) * U n + 2 * a₂ = 2 * a₁ * (n.1 + 1) := by simp only [U]; field_simp; ring
          rw [this]; exact mul_ne_zero (mul_ne_zero two_ne_zero z) hn
      let W : Fin 5 → E := fun n => (-((b₂ : ℝ) * U n ^ 2 + 2 * b₁ * U n + b₀)) • e + ((2 * (a₁ : ℝ) * U n + 2 * a₂) * U n) • f
        + (2 * (a₁ : ℝ) * U n + 2 * a₂) • g
      have WA : ∀ n, A (W n) (W n) = 0 := fun n => by
        have := Rv (U n)
        rw [h, map_zero] at this
        simp only [W]; rw [exA]; linear_combination -this
      have WB : ∀ n, B (W n) (W n) = 0 := fun n => by
        have h1 := exB (-((b₂ : ℝ) * U n ^ 2 + 2 * b₁ * U n + b₀)) ((2 * (a₁ : ℝ) * U n + 2 * a₂) * U n) (2 * (a₁ : ℝ) * U n + 2 * a₂)
        have h2 := WA n
        simp only [W] at h2 ⊢
        rw [h2] at h1
        refine (mul_eq_zero.1 (?_ : A e e * _ = 0)).resolve_left a0
        linear_combination h1
      refine np (five_points sA sB nd (v := W) (fun n hn => Ua n (ind _ _ _ hn).2.2) (fun i j hij r hr => hij ?_) WA WB)
      have := ind (-((b₂ : ℝ) * U j ^ 2 + 2 * b₁ * U j + b₀) - r * -((b₂ : ℝ) * U i ^ 2 + 2 * b₁ * U i + b₀))
        ((2 * (a₁ : ℝ) * U j + 2 * a₂) * U j - r * ((2 * (a₁ : ℝ) * U i + 2 * a₂) * U i))
        (2 * (a₁ : ℝ) * U j + 2 * a₂ - r * (2 * (a₁ : ℝ) * U i + 2 * a₂)) (by
          have := sub_eq_zero.2 hr
          simp only [W] at this
          rw [← this]; module)
      have k : (2 * (a₁ : ℝ) * U j + 2 * a₂) * (U j - U i) = 0 := by linear_combination this.2.1 - U i * this.2.2
      have k := (mul_eq_zero.1 k).resolve_left (Ua j)
      simp only [U] at k
      have : (i.1 : ℝ) = j.1 := by linarith
      exact Fin.ext (by exact_mod_cast this)
    obtain ⟨f1, d1⟩ := degree_adjoin R0 R4 Ru
    have mu : u ∈ K⟮u⟯ := IntermediateField.mem_adjoin_simple_self K u
    have mk : ∀ c : K, (c : ℝ) ∈ K⟮u⟯ := fun c => K⟮u⟯.algebraMap_mem c
    have m2 : (2 : ℝ) ∈ K⟮u⟯ := by exact_mod_cast natCast_mem K⟮u⟯ 2
    refine ⟨K⟮u⟯, f1, d1, ?_, mu⟩
    have : t = -(b₂ * u ^ 2 + 2 * b₁ * u + b₀) / (2 * (a₁ * u + a₂)) := by rw [eq_div_iff (mul_ne_zero two_ne_zero ha)]; linarith
    rw [this]
    exact div_mem (neg_mem (add_mem (add_mem (mul_mem (mk _) (pow_mem mu 2)) (mul_mem (mul_mem m2 (mk _)) mu)) (mk _)))
      (mul_mem m2 (add_mem (mul_mem (mk _) mu) (mk _)))

theorem others : ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ l, l = i ∨ l = j ∨ l = k := by decide

/-- **Each common point of two conics over `K` has degree at most four over `K`**: `A` nonsingular, `B` no multiple of `A`. -/
theorem conic_degree (sA : ∀ x y, A x y = A y x) (sB : ∀ x y, B x y = B y x) (nd : ∀ x, (∀ y, A x y = 0) → x = 0) (hA : ∀ i j, A (b i) (b j) ∈ K)
    (hB : ∀ i j, B (b i) (b j) ∈ K) (np : ¬∃ l : ℝ, ∀ x y, B x y = l * A x y) {v : E} (v0 : v ≠ 0) (vA : A v v = 0) (vB : B v v = 0) :
    ∃ L : IntermediateField K ℝ, FiniteDimensional K L ∧ finrank K L ≤ 4 ∧ IsKRay L.toSubfield b v := by
  -- an axis over `K` that is not on the first conic
  obtain ⟨e, ke, a0⟩ : ∃ e, KVec K b e ∧ A e e ≠ 0 := by
    by_contra hn
    push Not at hn
    have z : ∀ i j, A (b i) (b j) = 0 := fun i j => by
      have h1 := hn _ (basis_vec i); have h2 := hn _ (basis_vec j); have h3 := hn _ ((basis_vec i).add (basis_vec j))
      simp only [map_add, LinearMap.add_apply, h1, h2, sA (b j) (b i)] at h3
      linarith
    have : A = 0 := b.ext fun i => b.ext fun j => by simpa using z i j
    exact v0 (nd v fun y => by rw [this]; simp)
  have e0 : e ≠ 0 := by rintro rfl; simp at a0
  obtain ⟨i, hi⟩ : ∃ i, b.repr e i ≠ 0 := by
    by_contra hn; push Not at hn
    exact e0 (b.repr.map_eq_zero_iff.1 (Finsupp.ext hn))
  obtain ⟨j, k, ij, ik, jk, all⟩ := others i
  have sum3 : ∀ x : E, x = b.repr x i • b i + b.repr x j • b j + b.repr x k • b k := fun x => by
    conv_lhs => rw [← b.sum_repr x]
    rw [show (Finset.univ : Finset (Fin 3)) = {i, j, k} by ext l; simpa using all l, Finset.sum_insert (by simp [ij, ik]), Finset.sum_pair jk, add_assoc]
  have sp : ∀ x : E, ∃ t u w : ℝ, x = t • e + u • b j + w • b k := fun x => by
    refine ⟨b.repr x i / b.repr e i, b.repr x j - b.repr x i / b.repr e i * b.repr e j, b.repr x k - b.repr x i / b.repr e i * b.repr e k, ?_⟩
    have h1 := sum3 x; have h2 := sum3 e
    have h3 : b.repr x i = b.repr x i / b.repr e i * b.repr e i := by rw [div_mul_cancel₀ _ hi]
    generalize b.repr x i / b.repr e i = m at h3 ⊢
    rw [h3] at h1
    generalize b.repr e i = e1 at h1 h2
    generalize b.repr e j = e2 at h1 h2 ⊢
    generalize b.repr e k = e3 at h1 h2 ⊢
    generalize b.repr x j = x2 at h1 ⊢
    generalize b.repr x k = x3 at h1 ⊢
    rw [h1, h2]; module
  have ind : ∀ t u w : ℝ, t • e + u • b j + w • b k = 0 → t = 0 ∧ u = 0 ∧ w = 0 := fun t u w h => by
    have c := fun l => congrArg (fun x => b.repr x l) h
    simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul, map_zero, Finsupp.coe_zero,
      Pi.zero_apply] at c
    have c1 := c i; have c2 := c j; have c3 := c k
    simp only [ij, ij.symm, ik, ik.symm, jk, jk.symm, if_true, if_false, mul_zero, add_zero, mul_one] at c1 c2 c3
    have t0 := (mul_eq_zero.1 c1).resolve_right hi
    rw [t0] at c2 c3
    exact ⟨t0, by linarith, by linarith⟩
  -- the scaled point
  have fin : ∀ {f g : E}, KVec K b f → KVec K b g → (∀ x : E, ∃ t u w : ℝ, x = t • e + u • f + w • g) →
      (∀ t u w : ℝ, t • e + u • f + w • g = 0 → t = 0 ∧ u = 0 ∧ w = 0) → ∀ {t u w : ℝ}, w ≠ 0 → v = t • e + u • f + w • g →
      ∃ L : IntermediateField K ℝ, FiniteDimensional K L ∧ finrank K L ≤ 4 ∧ IsKRay L.toSubfield b v := fun {f g} kf kg sp ind {t u w} w0 h => by
    have h' : v = w • ((t / w) • e + (u / w) • f + g) := by
      rw [h, smul_add, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ w0, mul_div_cancel₀ _ w0]
    have z : ∀ {A : Form}, A v v = 0 → A ((t / w) • e + (u / w) • f + g) ((t / w) • e + (u / w) • f + g) = 0 := fun {A} hv => by
      rw [h'] at hv
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hv
      exact (mul_eq_zero.1 ((mul_eq_zero.1 hv).resolve_left w0)).resolve_left w0
    obtain ⟨L, f1, d1, mt, mu⟩ := chart sA sB nd hA hB np ke kf kg sp ind a0 (z vA) (z vB)
    have up : ∀ {x}, KVec K b x → KVec L.toSubfield b x := fun hx => vec_mono (le_field L) hx
    exact ⟨L, f1, d1, isKRay_iff.2 ⟨v0, _, (((up ke).smul mt).add ((up kf).smul mu)).add (up kg), w, h'⟩⟩
  obtain ⟨t, u, w, h⟩ := sp v
  by_cases w0 : w = 0
  · have u0 : u ≠ 0 := by
      rintro rfl
      rw [h, w0] at vA
      simp only [zero_smul, add_zero, map_smul, LinearMap.smul_apply, smul_eq_mul] at vA
      have t0 : t = 0 := by
        rcases mul_eq_zero.1 vA with h | h
        exacts [h, (mul_eq_zero.1 h).resolve_right a0]
      exact v0 (by rw [h, w0, t0]; simp)
    refine fin (basis_vec k) (basis_vec j) (fun x => ?_) (fun t u w h => ?_) u0 (t := t) (u := w) (by rw [h]; abel)
    · obtain ⟨t, u, w, h⟩ := sp x; exact ⟨t, w, u, by rw [h]; abel⟩
    · obtain ⟨h1, h2, h3⟩ := ind t w u (by rw [← h]; abel); exact ⟨h1, h3, h2⟩
  · exact fin (basis_vec j) (basis_vec k) sp ind w0 h

end RepeatedSupports
