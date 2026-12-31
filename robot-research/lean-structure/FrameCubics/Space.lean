import FrameCubics.Basic

/-! # The seven-dimensional space of harmonic cubics and its duality with frames -/

open scoped InnerProductSpace
open TriangleRules (E)

namespace FrameCubics

theorem ip (x y : E) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The symmetric form of the monomial `sᵢ sⱼ sₖ`. -/
noncomputable def mono (i j k : Fin 3) (x y z : E) : ℝ :=
  (x i * y j * z k + x i * y k * z j + x j * y i * z k + x j * y k * z i + x k * y i * z j
    + x k * y j * z i) / 6

theorem mono_cubic (i j k : Fin 3) : IsCubic (mono i j k) where
  add x x' y z := by simp only [mono, PiLp.add_apply]; ring
  smul r x y z := by simp only [mono, PiLp.smul_apply, smul_eq_mul]; ring
  swap x y z := by simp only [mono]; ring
  swap' x y z := by simp only [mono]; ring

/-- Seven orthogonal harmonic cubics. -/
noncomputable def basic : Fin 7 → E → E → E → ℝ := fun k x y z => match k with
  | 0 => mono 0 1 2 x y z
  | 1 => mono 0 0 0 x y z - 3 * mono 0 1 1 x y z
  | 2 => 3 * mono 0 0 1 x y z - mono 1 1 1 x y z
  | 3 => mono 0 0 2 x y z - mono 1 1 2 x y z
  | 4 => 2 * mono 2 2 2 x y z - 3 * mono 0 0 2 x y z - 3 * mono 1 1 2 x y z
  | 5 => 4 * mono 0 2 2 x y z - mono 0 0 0 x y z - mono 0 1 1 x y z
  | 6 => 4 * mono 1 2 2 x y z - mono 0 0 1 x y z - mono 1 1 1 x y z

/-- The inverses of their squared norms. -/
noncomputable def wgt : Fin 7 → ℝ := ![6, 1/4, 1/4, 3/2, 1/10, 3/20, 3/20]

theorem wgt_pos (k : Fin 7) : 0 < wgt k := by fin_cases k <;> norm_num [wgt]

/-- The form with coefficients `w`. -/
noncomputable def formOf (w : Fin 7 → ℝ) (x y z : E) : ℝ := ∑ k, w k * basic k x y z

theorem formOf_cubic (w : Fin 7 → ℝ) : IsCubic (formOf w) where
  add x x' y z := by
    rw [formOf, formOf, formOf, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    fin_cases k <;> simp only [basic, (mono_cubic _ _ _).add] <;> ring
  smul r x y z := by
    rw [formOf, formOf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    fin_cases k <;> simp only [basic, (mono_cubic _ _ _).smul] <;> ring
  swap x y z := by
    refine Finset.sum_congr rfl fun k _ => ?_
    fin_cases k <;> simp only [basic, (mono_cubic _ _ _).swap x y]
  swap' x y z := by
    refine Finset.sum_congr rfl fun k _ => ?_
    fin_cases k <;> simp only [basic, (mono_cubic _ _ _).swap' x y]

theorem formOf_harmonic (w : Fin 7 → ℝ) : IsHarmonic (formOf w) := by
  intro z
  simp only [formOf]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← Finset.mul_sum, Fin.sum_univ_three]
  apply mul_eq_zero_of_right
  fin_cases k <;> simp [basic, mono] <;> ring

/-- The polynomial with coefficients `w` with respect to the dual basis. -/
noncomputable def polyOf : (Fin 7 → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun w := fun s => ∑ k, w k * (wgt k * basic k s s s)
  map_add' w w' := by ext s; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r w := by ext s; simp [mul_assoc, Finset.mul_sum]

theorem coef_zero {w : Fin 7 → ℝ} (h : ∀ s, ∑ k, w k * basic k s s s = 0) : w = 0 := by
  have q : ∀ p q r : ℝ, _ := fun p q r => h (WithLp.toLp 2 ![p, q, r])
  simp only [Fin.sum_univ_seven, basic, mono, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at q
  have h1 := q 1 0 0
  have h2 := q 0 1 0
  have h3 := q 0 0 1
  have h4 := q 1 1 0
  have h5 := q 1 (-1) 0
  have h6 := q 1 0 1
  have h7 := q 1 0 (-1)
  have h8 := q 0 1 1
  have h9 := q 0 1 (-1)
  have h10 := q 1 1 1
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  ext k
  fin_cases k <;> simp <;> linarith

theorem polyOf_injective : Function.Injective polyOf := by
  rw [injective_iff_map_eq_zero]
  intro w h
  have := coef_zero (w := fun k => w k * wgt k) fun s => by
    have := congrFun h s
    simpa [polyOf, mul_assoc] using this
  ext k
  exact (mul_eq_zero.1 (congrFun this k)).resolve_right (wgt_pos k).ne'

theorem range_polyOf : LinearMap.range polyOf = harmonicCubics := by
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    refine ⟨formOf fun k => w k * wgt k, formOf_cubic _, formOf_harmonic _, fun s => ?_⟩
    simp [polyOf, formOf, mul_assoc]
  · rintro f ⟨C, hC, hh, hf⟩
    set u : OrthonormalBasis (Fin 3) ℝ E := EuclideanSpace.basisFun (Fin 3) ℝ with hu
    have co : ∀ i (s : E), ⟪u i, s⟫_ℝ = s i := fun i s => by
      rw [hu, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]; simp
    have t0 := hh.trace hC u (u 0)
    have t1 := hh.trace hC u (u 1)
    have t2 := hh.trace hC u (u 2)
    have k : ∀ i j, C (u j) (u j) (u i) = C (u i) (u j) (u j) := fun i j => by rw [hC.swap', hC.swap]
    have p1 : ∀ i j, C (u j) (u i) (u j) = C (u i) (u j) (u j) := fun i j => hC.swap _ _ _
    rw [k 0 1, k 0 2] at t0
    rw [k 1 0, k 1 2] at t1
    rw [k 2 0, k 2 1] at t2
    refine ⟨fun k => (![6 * C (u 0) (u 1) (u 2), (C (u 0) (u 0) (u 0) - 3 * C (u 0) (u 1) (u 1)) / 4,
      (3 * C (u 1) (u 0) (u 0) - C (u 1) (u 1) (u 1)) / 4, 3 * (C (u 2) (u 0) (u 0) - C (u 2) (u 1) (u 1)) / 2,
      C (u 2) (u 2) (u 2) / 2, 3 * C (u 0) (u 2) (u 2) / 4, 3 * C (u 1) (u 2) (u 2) / 4] : Fin 7 → ℝ) k / wgt k, ?_⟩
    ext s
    have c : ∀ k : Fin 7, ∀ a b : ℝ, a / wgt k * (wgt k * b) = a * b := fun k a b => by
      have := (wgt_pos k).ne'; field_simp
    rw [hf]
    simp only [polyOf, LinearMap.coe_mk, AddHom.coe_mk, c]
    have es := exp3 u s
    rw [co, co, co] at es
    have eC : C s s s = _ := congrArg (fun y => C y y y) es
    rw [eC]
    simp only [hC.add, hC.add2, hC.add3, hC.smul, hC.smul2, hC.smul3]
    rw [k 0 1, k 0 2, k 1 0, k 1 2, k 2 0, k 2 1, p1 0 1, p1 0 2, p1 1 0, p1 1 2, p1 2 0, p1 2 1,
      hC.swap' (u 0) (u 2) (u 1), hC.swap (u 1) (u 0) (u 2), hC.swap' (u 1) (u 2) (u 0),
      hC.swap (u 1) (u 0) (u 2), hC.swap (u 2) (u 0) (u 1), hC.swap' (u 0) (u 2) (u 1),
      hC.swap' (u 2) (u 1) (u 0), hC.swap (u 2) (u 0) (u 1), hC.swap' (u 0) (u 2) (u 1)]
    simp only [Fin.sum_univ_seven, basic, mono, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have t0' : C (u 0) (u 2) (u 2) = -C (u 0) (u 0) (u 0) - C (u 0) (u 1) (u 1) := by linarith
    have t1' : C (u 1) (u 2) (u 2) = -C (u 1) (u 0) (u 0) - C (u 1) (u 1) (u 1) := by linarith
    have t2' : C (u 2) (u 2) (u 2) = -C (u 2) (u 0) (u 0) - C (u 2) (u 1) (u 1) := by linarith
    rw [t0', t1', t2']
    ring

/-- **The harmonic cubics have dimension seven.** -/
theorem finrank_harmonicCubics : Module.finrank ℝ harmonicCubics = 7 := by
  rw [← range_polyOf, LinearMap.finrank_range_of_inj polyOf_injective]
  simp

/-- The coordinates of a frame. -/
noncomputable def tau (a b c : E) : Fin 7 → ℝ := fun k => basic k a b c

/-- The polynomial of a frame is harmonic, with coordinates `tau`. -/
theorem framePoly_eq {a b c : E} (h : IsFrame a b c) : framePoly a b c = polyOf (tau a b c) := by
  have h1 := h.ab
  have h2 := h.ac
  have h3 := h.bc
  rw [ip] at h1 h2 h3
  ext s
  simp only [framePoly, polyOf, LinearMap.coe_mk, AddHom.coe_mk, tau, ip, Fin.sum_univ_seven, basic, mono,
    wgt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination ((s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2) / 5) * ((c 0 * s 0 + c 1 * s 1 + c 2 * s 2) * h1
    + (b 0 * s 0 + b 1 * s 1 + b 2 * s 2) * h2 + (a 0 * s 0 + a 1 * s 1 + a 2 * s 2) * h3)

/-- **Duality.**  If only the cubic 0 vanishes on all given frames, their polynomials span the
harmonic cubics, and seven of them are independent. -/
theorem span_of_no_cubic {I : Type*} (S : Set I) (a b c : I → E) (hf : ∀ i ∈ S, IsFrame (a i) (b i) (c i))
    (hker : ∀ C, IsCubic C → IsHarmonic C → (∀ i ∈ S, C (a i) (b i) (c i) = 0) → ∀ x y z, C x y z = 0) :
    Submodule.span ℝ ((fun i => framePoly (a i) (b i) (c i)) '' S) = harmonicCubics ∧
      ∃ n : Fin 7 → I, (∀ j, n j ∈ S) ∧
        LinearIndependent ℝ fun j => framePoly (a (n j)) (b (n j)) (c (n j)) := by
  set t : I → Fin 7 → ℝ := fun i => tau (a i) (b i) (c i) with ht
  have top : Submodule.span ℝ (t '' S) = ⊤ := by
    by_contra hn
    obtain ⟨f, f0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hn)
    have fs : ∀ w, f w = ∑ k, f (Pi.single k 1) * w k := fun w => by
      rw [LinearMap.pi_apply_eq_sum_univ f w]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_eq_mul, mul_comm]
      congr 2
      ext j; simp [Pi.single_apply, eq_comm]
    have z := hker (formOf fun k => f (Pi.single k 1)) (formOf_cubic _) (formOf_harmonic _) fun i hi => by
      have := hle (Submodule.subset_span (Set.mem_image_of_mem t hi))
      rw [LinearMap.mem_ker, fs] at this
      exact this
    have w0 := coef_zero (w := fun k => f (Pi.single k 1)) fun s => z s s s
    apply f0
    ext k
    simpa using congrFun w0 k
  have im : (fun i => framePoly (a i) (b i) (c i)) '' S = polyOf '' (t '' S) := by
    rw [Set.image_image]
    exact Set.image_congr fun i hi => framePoly_eq (hf i hi)
  refine ⟨?_, ?_⟩
  · rw [im, Submodule.span_image, top, Submodule.map_top, range_polyOf]
  · obtain ⟨B, hBS, hB, li⟩ := exists_linearIndependent ℝ (t '' S)
    rw [top] at hB
    let bs := Module.Basis.mk li (by rw [Subtype.range_coe]; exact hB.ge)
    have := Module.Finite.finite_basis bs
    let _ := Fintype.ofFinite B
    have card : Fintype.card B = 7 := by
      rw [← Module.finrank_eq_card_basis bs]; simp
    let e := (Fintype.equivFinOfCardEq card).symm
    have ch : ∀ j, ∃ i ∈ S, t i = e j := fun j => hBS (e j).2
    choose n hn hn' using ch
    refine ⟨n, hn, ?_⟩
    have : (fun j => framePoly (a (n j)) (b (n j)) (c (n j))) = polyOf ∘ (fun x : B => (x : Fin 7 → ℝ)) ∘ e := by
      funext j
      rw [framePoly_eq (hf _ (hn j))]
      exact congrArg polyOf (hn' j)
    rw [this]
    exact (li.comp e e.injective).map' polyOf (LinearMap.ker_eq_bot.2 polyOf_injective)

/-- Seven frames on which only the cubic 0 vanishes have independent polynomials. -/
theorem independent_of_no_cubic (a b c : Fin 7 → E) (hf : ∀ i, IsFrame (a i) (b i) (c i))
    (hker : ∀ C, IsCubic C → IsHarmonic C → (∀ i, C (a i) (b i) (c i) = 0) → ∀ x y z, C x y z = 0) :
    LinearIndependent ℝ fun j => framePoly (a j) (b j) (c j) := by
  obtain ⟨n, -, li⟩ := (span_of_no_cubic Set.univ a b c (fun i _ => hf i)
    fun C h1 h2 h => hker C h1 h2 fun i => h i trivial).2
  have inj : Function.Injective n := fun i j h => li.injective (by simp only [h])
  let e := Equiv.ofBijective n (Finite.injective_iff_bijective.1 inj)
  have h := li.comp e.symm e.symm.injective
  have : (fun j => framePoly (a j) (b j) (c j)) = (fun j => framePoly (a (n j)) (b (n j)) (c (n j))) ∘ e.symm := by
    funext j
    have : n (e.symm j) = j := e.apply_symm_apply j
    simp only [Function.comp, this]
  rw [this]
  exact h

end FrameCubics
