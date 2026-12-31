import ElevenRays.Statement

/-! # Unit vectors with the same inner products up to sign -/

open scoped InnerProductSpace
open TriangleRules

namespace ElevenRays

variable {V : Type}

/-- Equal inner products: an isometry of space. -/
theorem iso_of_gram {X Y : V → E} (h : ∀ v w, ⟪X v, X w⟫_ℝ = ⟪Y v, Y w⟫_ℝ) : ∃ R : E ≃ₗᵢ[ℝ] E, ∀ v, Y v = R (X v) := by
  let T := Finsupp.linearCombination ℝ X
  let T' := Finsupp.linearCombination ℝ Y
  have hin : ∀ f, ⟪T f, T f⟫_ℝ = ⟪T' f, T' f⟫_ℝ := fun f => by
    simp only [T, T', Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, h]
  have hn : ∀ f, ‖T f‖ = ‖T' f‖ := fun f => by rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hin]
  have hk : LinearMap.ker T ≤ LinearMap.ker T' := fun f hf => by
    rw [LinearMap.mem_ker] at hf ⊢
    rw [← norm_eq_zero, ← hn, hf, norm_zero]
  let φ : LinearMap.range T →ₗ[ℝ] E := (LinearMap.ker T).liftQ T' hk ∘ₗ T.quotKerEquivRange.symm.toLinearMap
  have hφ : ∀ f, φ ⟨T f, f, rfl⟩ = T' f := fun f => by
    have : T.quotKerEquivRange.symm ⟨T f, f, rfl⟩ = Submodule.Quotient.mk f := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, this]
    rfl
  let ψ : LinearMap.range T →ₗᵢ[ℝ] E := ⟨φ, by rintro ⟨_, f, rfl⟩; rw [hφ, ← hn]; rfl⟩
  let R := LinearIsometryEquiv.ofSurjective ψ.extend (LinearMap.surjective_of_injective ψ.extend.injective)
  refine ⟨R, fun v => ?_⟩
  have e1 : T (Finsupp.single v 1) = X v := by simp [T]
  have e2 : T' (Finsupp.single v 1) = Y v := by simp [T']
  have : ψ.extend (X v) = Y v := by
    have := ψ.extend_apply ⟨T (Finsupp.single v 1), _, rfl⟩
    rw [← e2, ← hφ]
    simp only [e1] at this
    exact this.trans (congrArg φ (Subtype.ext e1.symm))
  exact this.symm

/-- Two families of unit vectors, the inner products equal up to sign, in the first no two on one line. -/
structure Two (X Y : V → E) : Prop where
  nx : ∀ v, ⟪X v, X v⟫_ℝ = 1
  ny : ∀ v, ⟪Y v, Y v⟫_ℝ = 1
  sq : ∀ v w, ⟪Y v, Y w⟫_ℝ ^ 2 = ⟪X v, X w⟫_ℝ ^ 2
  ne : ∀ v w, v ≠ w → ⟪X v, X w⟫_ℝ ^ 2 ≠ 1

/-- Congruent, for unit vectors. -/
def Cong (X Y : V → E) : Prop := ∃ R : E ≃ₗᵢ[ℝ] E, ∀ v, Y v = R (X v) ∨ Y v = -R (X v)

theorem Two.swap {X Y : V → E} (h : Two X Y) : Two Y X := ⟨h.ny, h.nx, fun v w => (h.sq v w).symm, fun v w vw => by rw [h.sq]; exact h.ne v w vw⟩

theorem Two.map {X Y : V → E} (h : Two X Y) (R : E ≃ₗᵢ[ℝ] E) : Two (fun v => R (X v)) Y :=
  ⟨fun v => by rw [R.inner_map_map]; exact h.nx v, h.ny, fun v w => by rw [R.inner_map_map]; exact h.sq v w, fun v w vw => by rw [R.inner_map_map]; exact h.ne v w vw⟩

theorem Cong.of_map {X Y : V → E} {R : E ≃ₗᵢ[ℝ] E} (h : Cong (fun v => R (X v)) Y) : Cong X Y := by
  obtain ⟨Q, h⟩ := h
  exact ⟨R.trans Q, h⟩

theorem pm_of_sq {a b : ℝ} (h : a ^ 2 = b ^ 2) : a = b ∨ a = -b := sq_eq_sq_iff_eq_or_eq_neg.1 h

/-- Signs of three numbers with the same product. -/
theorem signs3 {p q r p' q' r' : ℝ} (hp : p' ^ 2 = p ^ 2) (hq : q' ^ 2 = q ^ 2) (hr : r' ^ 2 = r ^ 2) (h : p' * q' * r' = p * q * r) :
    ∃ s : Fin 3 → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ p' = s 0 * s 1 * p ∧ q' = s 1 * s 2 * q ∧ r' = s 2 * s 0 * r := by
  have mk : ∀ a b c : ℝ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (c = 1 ∨ c = -1) → p' = a * b * p → q' = b * c * q → r' = c * a * r →
      ∃ s : Fin 3 → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ p' = s 0 * s 1 * p ∧ q' = s 1 * s 2 * q ∧ r' = s 2 * s 0 * r := fun a b c ha hb hc h1 h2 h3 =>
    ⟨![a, b, c], fun i => by fin_cases i <;> assumption, h1, h2, h3⟩
  have P : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have M : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have odd : p * q * r = 0 → p = 0 ∨ q = 0 ∨ r = 0 := fun h => by
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h <;> tauto
    · tauto
  rcases pm_of_sq hp with e1 | e1 <;> rcases pm_of_sq hq with e2 | e2 <;> rcases pm_of_sq hr with e3 | e3
  · exact mk 1 1 1 P P P (by rw [e1]; ring) (by rw [e2]; ring) (by rw [e3]; ring)
  · rcases odd (by rw [e1, e2, e3] at h; linarith) with z | z | z
    · exact mk 1 (-1) (-1) P M M (by rw [e1, z]; ring) (by rw [e2]; ring) (by rw [e3]; ring)
    · exact mk 1 1 (-1) P P M (by rw [e1]; ring) (by rw [e2, z]; ring) (by rw [e3]; ring)
    · exact mk 1 1 1 P P P (by rw [e1]; ring) (by rw [e2]; ring) (by rw [e3, z]; ring)
  · rcases odd (by rw [e1, e2, e3] at h; linarith) with z | z | z
    · exact mk 1 (-1) 1 P M P (by rw [e1, z]; ring) (by rw [e2]; ring) (by rw [e3]; ring)
    · exact mk 1 1 1 P P P (by rw [e1]; ring) (by rw [e2, z]; ring) (by rw [e3]; ring)
    · exact mk 1 1 (-1) P P M (by rw [e1]; ring) (by rw [e2]; ring) (by rw [e3, z]; ring)
  · exact mk 1 1 (-1) P P M (by rw [e1]; ring) (by rw [e2]; ring) (by rw [e3]; ring)
  · rcases odd (by rw [e1, e2, e3] at h; linarith) with z | z | z
    · exact mk 1 1 1 P P P (by rw [e1, z]; ring) (by rw [e2]; ring) (by rw [e3]; ring)
    · exact mk 1 (-1) 1 P M P (by rw [e1]; ring) (by rw [e2, z]; ring) (by rw [e3]; ring)
    · exact mk (-1) 1 1 M P P (by rw [e1]; ring) (by rw [e2]; ring) (by rw [e3, z]; ring)
  · exact mk (-1) 1 1 M P P (by rw [e1]; ring) (by rw [e2]; ring) (by rw [e3]; ring)
  · exact mk 1 (-1) 1 P M P (by rw [e1]; ring) (by rw [e2]; ring) (by rw [e3]; ring)
  · rcases odd (by rw [e1, e2, e3] at h; linarith) with z | z | z
    · exact mk 1 1 (-1) P P M (by rw [e1, z]; ring) (by rw [e2]; ring) (by rw [e3]; ring)
    · exact mk (-1) 1 (1) M P P (by rw [e1]; ring) (by rw [e2, z]; ring) (by rw [e3]; ring) |> fun k => k
    · exact mk 1 (-1) 1 P M P (by rw [e1]; ring) (by rw [e2]; ring) (by rw [e3, z]; ring)

/-- The product of the three inner products. -/
def pr (g : V → V → ℝ) (a b c : V) : ℝ := g a b * g b c * g c a

/-- **Alignment.**  Two symmetric matrices with diagonal 1 and entries equal up to sign: on a triple with the same product the signs can be moved to the vectors. -/
theorem align {g g' : V → V → ℝ} (s : ∀ v w, g v w = g w v) (s' : ∀ v w, g' v w = g' w v) (d : ∀ v, g v v = 1) (d' : ∀ v, g' v v = 1) (sq : ∀ v w, g' v w ^ 2 = g v w ^ 2)
    (a : Fin 3 → V) (h : pr g' (a 0) (a 1) (a 2) = pr g (a 0) (a 1) (a 2)) :
    ∃ t : Fin 3 → ℝ, (∀ i, t i = 1 ∨ t i = -1) ∧ ∀ i j, g' (a i) (a j) = t i * t j * g (a i) (a j) := by
  obtain ⟨t, ht, h1, h2, h3⟩ := signs3 (sq _ _) (sq _ _) (sq _ _) h
  have tt : ∀ i, t i * t i = 1 := fun i => by rcases ht i with e | e <;> rw [e] <;> norm_num
  refine ⟨t, ht, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [d, d', tt, one_mul]
  · exact h1
  · rw [s', h3, s (a 2)]; ring
  · rw [s', h1, s (a 0)]; ring
  · rw [d, d', tt, one_mul]
  · exact h2
  · exact h3
  · rw [s', h2, s (a 1)]; ring
  · rw [d, d', tt, one_mul]

theorem inner_neg_one {t : ℝ} (ht : t = 1 ∨ t = -1) (p : E) : t • p = p ∨ t • p = -p := by
  rcases ht with rfl | rfl
  · left; simp
  · right; simp

/-- **Alignment for vectors**: an isometry takes the three vectors to the three others, up to sign. -/
theorem Two.align {X Y : V → E} (h : Two X Y) (a : Fin 3 → V)
    (e : pr (fun v w => ⟪Y v, Y w⟫_ℝ) (a 0) (a 1) (a 2) = pr (fun v w => ⟪X v, X w⟫_ℝ) (a 0) (a 1) (a 2)) :
    ∃ R : E ≃ₗᵢ[ℝ] E, ∀ i, Y (a i) = R (X (a i)) ∨ Y (a i) = -R (X (a i)) := by
  obtain ⟨t, ht, h⟩ := ElevenRays.align (g := fun v w => ⟪X v, X w⟫_ℝ) (g' := fun v w => ⟪Y v, Y w⟫_ℝ) (fun _ _ => real_inner_comm _ _) (fun _ _ => real_inner_comm _ _) h.nx h.ny h.sq a e
  have tt : ∀ i, t i * t i = 1 := fun i => by rcases ht i with e | e <;> rw [e] <;> norm_num
  obtain ⟨R, hR⟩ := iso_of_gram (X := fun i => X (a i)) (Y := fun i => t i • Y (a i)) fun i j => by
    rw [real_inner_smul_left, real_inner_smul_right, h]
    linear_combination (-(t j * t j * ⟪X (a i), X (a j)⟫_ℝ)) * tt i - ⟪X (a i), X (a j)⟫_ℝ * tt j
  refine ⟨R, fun i => ?_⟩
  have := hR i
  rcases ht i with e | e <;> rw [e] at this
  · left; rw [← this]; simp
  · right; rw [← this]; simp

/-- Unit vectors on the lines of `x`. -/
noncomputable def unit (x : V → E) (v : V) : E := ‖x v‖⁻¹ • x v

theorem unit_inner (x : V → E) (v w : V) : ⟪unit x v, unit x w⟫_ℝ = ⟪x v, x w⟫_ℝ / (‖x v‖ * ‖x w‖) := by
  unfold unit; rw [real_inner_smul_left, real_inner_smul_right, div_eq_mul_inv, mul_inv]; ring

theorem unit_sq (x : V → E) (v w : V) : ⟪unit x v, unit x w⟫_ℝ ^ 2 = CosineField.cosSq (x v) (x w) := by
  rw [unit_inner, div_pow, mul_pow]; rfl

theorem unit_self {x : V → E} {v : V} (h : x v ≠ 0) : ⟪unit x v, unit x v⟫_ℝ = 1 := by
  have := norm_ne_zero_iff.2 h
  rw [unit_inner, real_inner_self_eq_norm_sq]; field_simp

theorem unit_tri (x : V → E) (a b c : V) : pr (fun v w => ⟪unit x v, unit x w⟫_ℝ) a b c = SignField.tri (x a) (x b) (x c) := by
  simp only [pr, unit_inner, SignField.tri]
  rw [div_mul_div_comm, div_mul_div_comm]
  congr 1; ring

theorem two_unit {x y : V → E} (hx : BowTies.IsRays x) (hy : ∀ v, y v ≠ 0) (h : SameCosines x y) : Two (unit x) (unit y) :=
  ⟨fun v => unit_self (hx.ne_zero v), fun v => unit_self (hy v), fun v w => by rw [unit_sq, unit_sq]; exact h v w, fun v w vw e => by
    rw [unit_sq, CosineField.cosSq_eq_one (hx.ne_zero v) (hx.ne_zero w)] at e
    obtain ⟨r, hr⟩ := e
    exact hx.not_parallel v w vw r hr⟩

theorem Cong.congruent {x y : V → E} (hx : ∀ v, x v ≠ 0) (hy : ∀ v, y v ≠ 0) (h : Cong (unit x) (unit y)) : CosineField.Congruent x y := by
  obtain ⟨R, h⟩ := h
  refine ⟨R, fun v => ?_⟩
  have a := norm_ne_zero_iff.2 (hx v); have b := norm_ne_zero_iff.2 (hy v)
  have e : y v = ‖y v‖ • unit y v := by unfold unit; rw [smul_smul, mul_inv_cancel₀ b, one_smul]
  have m : R (unit x v) = ‖x v‖⁻¹ • R (x v) := by unfold unit; rw [map_smul]
  rcases h v with h | h
  · exact ⟨‖y v‖ * ‖x v‖⁻¹, by positivity, by rw [h, m, smul_smul] at e; exact e⟩
  · exact ⟨-(‖y v‖ * ‖x v‖⁻¹), by simpa using ⟨hy v, hx v⟩, by rw [h, m, smul_neg, smul_smul] at e; rw [neg_smul]; exact e⟩

end ElevenRays
