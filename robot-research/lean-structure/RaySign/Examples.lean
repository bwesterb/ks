import RaySign.Closing
import RaySign.Nine
import OneOffPlanes.Examples

/-! # Controls -/

open scoped InnerProductSpace
open TriangleRules LinearRelations OneOffPlanes

namespace RaySign.Examples

/-- A smallest system exists, so the theorems about it speak about something. -/
theorem smallest_exists : ∃ (V : Type) (_ : Fintype V) (x : V → E), IsSmallestKS x ∧ Fintype.card V ≤ 31 := OneOffPlanes.Examples.smallest_exists

/-! ### Two neighbours are not enough for the sign -/

/-- **With two neighbours a ray can be reversed**: a base turns half a round about its third ray. -/
theorem reversal_with_two_neighbours : ∃ p q r : ℝ → E, Continuous p ∧ Continuous q ∧ Continuous r ∧
    (∀ t, p t ≠ 0 ∧ q t ≠ 0 ∧ r t ≠ 0 ∧ ⟪p t, q t⟫_ℝ = 0 ∧ ⟪p t, r t⟫_ℝ = 0 ∧ ∀ c : ℝ, r t ≠ c • q t) ∧
    p Real.pi = (-1 : ℝ) • p 0 ∧ q Real.pi = (-1 : ℝ) • q 0 ∧ r Real.pi = (1 : ℝ) • r 0 := by
  have h1 : ∀ t : ℝ, (!₂[Real.cos t, Real.sin t, 0] : E) ≠ 0 := fun t h => by
    have a := congrArg (fun v : E => v 0) h; have c := congrArg (fun v : E => v 1) h
    simp at a c
    have := Real.sin_sq_add_cos_sq t
    rw [a, c] at this; norm_num at this
  have h2 : ∀ t : ℝ, (!₂[-Real.sin t, Real.cos t, 0] : E) ≠ 0 := fun t h => by
    have a := congrArg (fun v : E => v 0) h; have c := congrArg (fun v : E => v 1) h
    simp at a c
    have := Real.sin_sq_add_cos_sq t
    rw [a, c] at this; norm_num at this
  have h3 : (!₂[0, 0, 1] : E) ≠ 0 := fun h => by simpa using congrArg (fun v : E => v 2) h
  refine ⟨fun t => !₂[Real.cos t, Real.sin t, 0], fun t => !₂[-Real.sin t, Real.cos t, 0], fun _ => !₂[0, 0, 1], by fun_prop, by fun_prop, by fun_prop,
    fun t => ⟨h1 t, h2 t, h3, ?_, ?_, fun c hc => ?_⟩, ?_, ?_, ?_⟩
  · simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  · simp [PiLp.inner_apply, Fin.sum_univ_three]
  · have := congrArg (fun v : E => v 2) hc; simp at this
  all_goals ext i; fin_cases i <;> simp

/-! ### "Smallest system" is needed in 072e -/

theorem exists_transcendental : ∃ t : ℝ, Transcendental (⊥ : Subfield ℝ) t := by
  obtain ⟨t, -, ht⟩ := RealEmbeddings.Examples.exists_t
  have htr : ¬IsAlgebraic ℚ t := fun h => ht (by
    have h1 : IsAlgebraic ℚ (1 : ℝ) := isAlgebraic_one
    have := (h1.add (h.pow 2)).inv
    rwa [← one_div] at this)
  refine ⟨t, fun ⟨p, p0, hp⟩ => htr ?_⟩
  have bot : (⊥ : Subfield ℝ) ≤ (algebraicClosure ℚ ℝ).toSubfield := bot_le
  let φ : (⊥ : Subfield ℝ) →+* algebraicClosure ℚ ℝ := Subfield.inclusion bot
  have h1 : IsAlgebraic (algebraicClosure ℚ ℝ) t := by
    refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).2 p0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact hp
  exact h1.restrictScalars ℚ

/-- The standard frame. -/
noncomputable abbrev B₀ : OrthonormalBasis (Fin 3) ℝ E := EuclideanSpace.basisFun (Fin 3) ℝ

theorem r₀ (p : E) (i : Fin 3) : B₀.toBasis.repr p i = p i := by
  rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]

/-- A vector with coordinates in `K` is a `K`-ray. -/
theorem isk {K : Subfield ℝ} {p : E} (h0 : p ≠ 0) (h : ∀ i, p i ∈ K) : IsKRay K B₀.toBasis p :=
  ⟨h0, 1, one_ne_zero, fun i => by rw [r₀, one_mul]; exact h i⟩

/-- A ratio of two coordinates outside `K`: no `K`-ray. -/
theorem notk {K : Subfield ℝ} {p : E} (i j : Fin 3) (h : p i / p j ∉ K) : ¬IsKRay K B₀.toBasis p := by
  rintro ⟨-, c, hc, hk⟩
  have h1 := hk i; have h2 := hk j
  rw [r₀] at h1 h2
  exact h (by rw [← mul_div_mul_left _ _ hc]; exact K.div_mem h1 h2)

/-- **Without "smallest system" the parity theorem and the theorem on one more ray are false**: one base, turned about its third ray by a transcendental slope
`t`.  The first ray is `(1, t, 0)`, the field of the system is `ℚ(t)`, of degree 1 over `ℚ(t)`; the third ray is rational and generates the base together with
the first one, but the first ray is not algebraic. -/
theorem needs_smallest : ∃ (t : ℝ) (x : Fin 3 → E), Transcendental (⊥ : Subfield ℝ) t ∧ Par ⊥ B₀.toBasis t (x 0) !₂[1, 0, 0] !₂[0, 1, 0] ∧
    (∀ v, x v ≠ 0) ∧ (∀ v w, v ≠ w → (orthGraph x).Adj v w) ∧ (slopeField ⊥ t).relfinrank (allField ⊥ B₀.toBasis x) = 1 ∧
    IsKRay ⊥ B₀.toBasis (x 2) ∧ OnKPlane ⊥ B₀.toBasis (x 0) ∧ (∀ v, Generated x ({2} ∪ {0}) v) ∧ ¬IsKRay (algField ⊥) B₀.toBasis (x 0) := by
  obtain ⟨t, ht⟩ := exists_transcendental
  let x := OneOffPlanes.Examples.turn t
  have pl := OneOffPlanes.Examples.turn_placed t
  have adj : ∀ v w, v ≠ w → (orthGraph x).Adj v w := fun v w hne => ⟨hne, by
    fin_cases v <;> fin_cases w <;> simp [x, OneOffPlanes.Examples.turn, PiLp.inner_apply, Fin.sum_univ_three] at hne ⊢⟩
  have g2 : Generated x ({2} ∪ {0}) 2 := .mem (Or.inl rfl)
  have g0 : Generated x ({2} ∪ {0}) 0 := .mem (Or.inr rfl)
  refine ⟨t, x, ht, ⟨?_, ?_, 1, one_ne_zero, ?_⟩, pl.ne_zero, adj, Subfield.relfinrank_eq_one_iff.2 ?_, isk (pl.ne_zero 2) ?_, ?_, ?_, notk 1 0 ?_⟩
  · intro i; rw [r₀]; fin_cases i <;> simp [one_mem, zero_mem]
  · intro i; rw [r₀]; fin_cases i <;> simp [one_mem, zero_mem]
  · ext i; fin_cases i <;> simp [x, OneOffPlanes.Examples.turn]
  · refine Subfield.closure_le.2 (Set.union_subset (K_le_slope ⊥ t) ?_)
    rintro _ ⟨v, i, j, rfl⟩
    have m : ∀ v i, x v i ∈ slopeField ⊥ t := fun v i => by
      have := t_mem_slope ⊥ t
      fin_cases v <;> fin_cases i <;> simp [x, OneOffPlanes.Examples.turn, one_mem, zero_mem, this]
    rw [r₀, r₀]; exact div_mem (m _ _) (m _ _)
  · intro i; fin_cases i <;> simp [x, OneOffPlanes.Examples.turn, one_mem, zero_mem]
  · refine ⟨![0, 0, 1], fun i => by fin_cases i <;> simp [one_mem, zero_mem], fun h => by simpa using congrFun h 2, ?_⟩
    rw [Fin.sum_univ_three, r₀, r₀, r₀]; simp [x, OneOffPlanes.Examples.turn]
  · intro v
    fin_cases v
    exacts [g0, .cross g2 g0 (by decide) (adj _ _ (by decide)) (adj _ _ (by decide)), g2]
  · have : x 0 1 / x 0 0 = t := by simp [x, OneOffPlanes.Examples.turn]
    rw [this]; exact fun h => ht (mem_algField.1 h)

/-! ### Wings -/

theorem ap (i j : Fin 3) {p q : E} (h : p i * q j ≠ p j * q i) : Apart p q := fun c hc => h (by rw [hc]; simp; ring)

/-- **One wing is not enough in result 1**: the wing with leaf `(1, t, 0)`, `t` transcendental, and the fixed rays `(0,0,1)`, `(1,0,1)`. -/
theorem one_wing_moves : ∃ x u v a b : E, Wing ⊥ B₀ x u v a b ∧ ¬AlgRay ⊥ B₀ x := by
  obtain ⟨t, ht⟩ := exists_transcendental
  have nA : t ∉ algField ⊥ := fun h => ht (mem_algField.1 h)
  have t0 : t ≠ 0 := by rintro rfl; exact nA (zero_mem _)
  have nK : t ∉ (⊥ : Subfield ℝ) := fun h => nA (le_algField _ h)
  have ne : ∀ {p : E} (i : Fin 3), p i ≠ 0 → p ≠ 0 := fun i h h0 => h (by rw [h0]; rfl)
  have xA : ¬AlgRay ⊥ B₀ !₂[t ^ 2, -t, 1 + t ^ 2] := notk 0 1 (by
    have : (!₂[t ^ 2, -t, 1 + t ^ 2] : E) 0 / (!₂[t ^ 2, -t, 1 + t ^ 2] : E) 1 = -t := by simp; field_simp
    rw [this]; exact fun h => nA (neg_mem_iff.1 h))
  refine ⟨!₂[t ^ 2, -t, 1 + t ^ 2], !₂[1, t, 0], !₂[-t, 1, t], !₂[0, 0, 1], !₂[1, 0, 1], ⟨ne 1 (by simpa using t0), ne 0 (by simp), ne 1 (by simp),
    ?_, ?_, ?_, ?_, ?_, isk (ne 2 (by simp)) ?_, isk (ne 0 (by simp)) ?_, fun h => xA (kray_mono (le_algField _) h), notk 1 0 (by simpa using nK),
    notk 0 1 (by simpa using nK), ap 0 2 (by simp)⟩, xA⟩
  · simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  · simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  · simp [PiLp.inner_apply, Fin.sum_univ_three]
  · simp [PiLp.inner_apply, Fin.sum_univ_three]
  · simp [PiLp.inner_apply, Fin.sum_univ_three]
  · intro i; fin_cases i <;> simp [one_mem, zero_mem]
  · intro i; fin_cases i <;> simp [one_mem, zero_mem]

theorem sqrt_not : √2 ∉ (⊥ : Subfield ℝ) := fun h => by
  obtain ⟨q, hq⟩ : ∃ q : ℚ, (q : ℝ) = √2 := by
    have : (⊥ : Subfield ℝ) ≤ (algebraMap ℚ ℝ).fieldRange := bot_le
    exact this h
  exact irrational_sqrt_two ⟨q, hq⟩

/-- **The hypotheses can be met**: a base with three wings over `ℚ`, six different fixed rays, and a second wing at `x`; coordinates in `ℚ(√2)`. -/
theorem wings_exist : (∃ (x y z u₁ v₁ u₂ v₂ u₃ v₃ : E) (r : Fin 6 → E), ThreeWings ⊥ B₀ x y z u₁ v₁ u₂ v₂ u₃ v₃ r ∧ ∀ i j, i ≠ j → Apart (r i) (r j)) ∧
    ∃ x u v a b u' v' a' b' : E, Wing ⊥ B₀ x u v a b ∧ Wing ⊥ B₀ x u' v' a' b' ∧ Apart u u' ∧ Apart u v' := by
  have s2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have s0 : √2 ≠ 0 := by positivity
  have nK := sqrt_not
  have ne : ∀ {p : E} (i : Fin 3), p i ≠ 0 → p ≠ 0 := fun i h h0 => h (by rw [h0]; rfl)
  -- a ratio `m √2` with rational `m`
  have irr : ∀ {p : E} (i j : Fin 3) (m : ℚ), m ≠ 0 → p i / p j = m * √2 → ¬IsKRay ⊥ B₀.toBasis p := fun {p} i j m hm h => notk i j (by
    rw [h]; intro hk
    refine nK ?_
    have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    rw [show √2 = (m * √2) / m by field_simp]
    exact div_mem hk (SubfieldClass.ratCast_mem _ m))
  have w₁ : Wing ⊥ B₀ !₂[1, √2, 1] !₂[0, 1, -√2] !₂[3 * √2, -2, -√2] !₂[1, 0, 0] !₂[1, 0, 3] := by
    refine ⟨ne 0 (by simp), ne 1 (by simp), ne 1 (by simp), ?_, ?_, ?_, ?_, ?_, isk (ne 0 (by simp)) ?_, isk (ne 0 (by simp)) ?_, irr 1 0 1 (by norm_num) (by simp <;> ring),
      irr 2 1 (-1) (by norm_num) (by simp <;> ring), irr 0 1 (-3 / 2) (by norm_num) (by simp <;> ring), ap 0 2 (by simp)⟩
    · simp [PiLp.inner_apply, Fin.sum_univ_three]
    · simp [PiLp.inner_apply, Fin.sum_univ_three] <;> ring
    · simp [PiLp.inner_apply, Fin.sum_univ_three]
    · simp [PiLp.inner_apply, Fin.sum_univ_three]
    · simp [PiLp.inner_apply, Fin.sum_univ_three] <;> ring
    · intro i; fin_cases i <;> simp [one_mem, zero_mem]
    · intro i; fin_cases i <;> simp [one_mem, zero_mem, ofNat_mem]
  have w₁' : Wing ⊥ B₀ !₂[1, √2, 1] !₂[√2, -1, 0] !₂[√2, 2, -(3 * √2)] !₂[0, 0, 1] !₂[3, 0, 1] := by
    refine ⟨ne 0 (by simp), ne 1 (by simp), ne 1 (by simp), ?_, ?_, ?_, ?_, ?_, isk (ne 2 (by simp)) ?_, isk (ne 2 (by simp)) ?_, irr 1 0 1 (by norm_num) (by simp <;> ring),
      irr 0 1 (-1) (by norm_num) (by simp <;> ring), irr 0 1 (1 / 2) (by norm_num) (by simp <;> ring), ap 0 2 (by simp)⟩
    · simp [PiLp.inner_apply, Fin.sum_univ_three]
    · simp [PiLp.inner_apply, Fin.sum_univ_three] <;> ring
    · simp [PiLp.inner_apply, Fin.sum_univ_three]
    · simp [PiLp.inner_apply, Fin.sum_univ_three]
    · simp [PiLp.inner_apply, Fin.sum_univ_three] <;> ring
    · intro i; fin_cases i <;> simp [one_mem, zero_mem]
    · intro i; fin_cases i <;> simp [one_mem, zero_mem, ofNat_mem]
  have w₂ : Wing ⊥ B₀ !₂[√2, -1, 0] !₂[1, √2, √2] !₂[-2, -(2 * √2), 3 * √2] !₂[0, 1, -1] !₂[0, 3, 2] := by
    refine ⟨ne 1 (by simp), ne 0 (by simp), ne 0 (by simp), ?_, ?_, ?_, ?_, ?_, isk (ne 1 (by simp)) ?_, isk (ne 1 (by simp)) ?_, irr 0 1 (-1) (by norm_num) (by simp <;> ring),
      irr 1 0 1 (by norm_num) (by simp <;> ring), irr 1 0 1 (by norm_num) (by simp <;> ring), ap 1 2 (by norm_num)⟩
    · simp [PiLp.inner_apply, Fin.sum_univ_three]
    · simp [PiLp.inner_apply, Fin.sum_univ_three] <;> ring
    · simp [PiLp.inner_apply, Fin.sum_univ_three] <;> nlinarith
    · simp [PiLp.inner_apply, Fin.sum_univ_three]
    · simp [PiLp.inner_apply, Fin.sum_univ_three] <;> ring
    · intro i; fin_cases i <;> simp [one_mem, zero_mem, neg_mem_iff]
    · intro i; fin_cases i <;> simp [one_mem, zero_mem, ofNat_mem]
  have w₃ : Wing ⊥ B₀ !₂[1, √2, -3] !₂[√2, -1, 0] !₂[-√2, -2, -√2] !₂[0, 0, 1] !₂[1, 0, -1] := by
    refine ⟨ne 0 (by simp), ne 1 (by simp), ne 1 (by simp), ?_, ?_, ?_, ?_, ?_, isk (ne 2 (by simp)) ?_, isk (ne 0 (by simp)) ?_, irr 1 0 1 (by norm_num) (by simp <;> ring),
      irr 0 1 (-1) (by norm_num) (by simp <;> ring), irr 0 1 (1 / 2) (by norm_num) (by simp <;> ring), ap 0 2 (by simp)⟩
    · simp [PiLp.inner_apply, Fin.sum_univ_three]
    · simp [PiLp.inner_apply, Fin.sum_univ_three] <;> ring
    · simp [PiLp.inner_apply, Fin.sum_univ_three]
    · simp [PiLp.inner_apply, Fin.sum_univ_three]
    · simp [PiLp.inner_apply, Fin.sum_univ_three]
    · intro i; fin_cases i <;> simp [one_mem, zero_mem]
    · intro i; fin_cases i <;> simp [one_mem, zero_mem, neg_mem_iff]
  refine ⟨⟨_, _, _, _, _, _, _, _, _, ![!₂[1, 0, 0], !₂[1, 0, 3], !₂[0, 1, -1], !₂[0, 3, 2], !₂[0, 0, 1], !₂[1, 0, -1]], ⟨?_, ?_, ?_, w₁, w₂, w₃⟩,
    fun i j hij => ?_⟩, _, _, _, _, _, _, _, _, _, w₁, w₁', ap 0 1 (by simpa using s0.symm), ap 0 1 (by simpa using s0.symm)⟩
  · simp [PiLp.inner_apply, Fin.sum_univ_three]
  · simp [PiLp.inner_apply, Fin.sum_univ_three] <;> nlinarith
  · simp [PiLp.inner_apply, Fin.sum_univ_three]
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (refine ap 0 1 ?_; norm_num; done)
      | (refine ap 0 2 ?_; norm_num; done)
      | (refine ap 1 2 ?_; norm_num; done)

end RaySign.Examples
