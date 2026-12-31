import OneFullTriple.Main
import OneFullTriple.Sharp

/-!
# Controls

* `sharp_rays`: the bound `c_b` of section 1 is attained by `b` real orthogonal triples of ℝ³, for every `b ≥ 2`.
* `nineteen`: one full triple and at most 18 others can forbid a ray at one.  So the number of pairs in the main theorem cannot be raised to 18.
-/

open scoped InnerProductSpace
open Real TriangleRules

namespace OneFullTriple

/-! ### From slopes back to rays of ℝ³ -/

section Back

variable {e : E}

/-- The horizontal plane. -/
noncomputable abbrev Plane (e : E) : Submodule ℝ E := (ℝ ∙ e)ᗮ

theorem plane_rank (he : ‖e‖ = 1) : Module.finrank ℝ (Plane e) = 2 := by
  have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
  rw [finrank_span_singleton (by rintro rfl; simp at he)] at h1
  simp at h1
  unfold Plane; omega

/-- The ray of slope `u`. -/
noncomputable def ray (e : E) (u : Plane e) : E := (u : E) + e

theorem inner_e (u : Plane e) : ⟪e, (u : E)⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 u.2

theorem e_ray (he : ‖e‖ = 1) (u : Plane e) : ⟪e, ray e u⟫_ℝ = 1 := by
  rw [ray, inner_add_right, inner_e, real_inner_self_eq_norm_sq, he]; norm_num

theorem ray_ne (he : ‖e‖ = 1) (u : Plane e) : ray e u ≠ 0 := fun h => by have := e_ray he u; rw [h, inner_zero_right] at this; norm_num at this

theorem ray_inner (he : ‖e‖ = 1) (u w : Plane e) : ⟪ray e u, ray e w⟫_ℝ = ⟪u, w⟫_ℝ + 1 := by
  have h1 : ⟪(u : E), e⟫_ℝ = 0 := by rw [real_inner_comm]; exact inner_e u
  have h2 : ⟪(u : E), (w : E)⟫_ℝ = ⟪u, w⟫_ℝ := rfl
  rw [ray, ray, inner_add_left, inner_add_right, inner_add_right, inner_e, h1, h2, real_inner_self_eq_norm_sq, he]; ring

theorem ray_cos (he : ‖e‖ = 1) (u : Plane e) : ⟪e, ray e u⟫_ℝ ^ 2 / (‖e‖ ^ 2 * ‖ray e u‖ ^ 2) = overlap u := by
  rw [e_ray he, he, ← real_inner_self_eq_norm_sq (ray e u), ray_inner he, real_inner_self_eq_norm_sq, overlap]
  rw [one_pow, one_mul, one_div, add_comm]

/-- Every binary pair is a base of ℝ³ with one ray orthogonal to `e`. -/
theorem complete (he : ‖e‖ = 1) {T : Plane e} (T0 : T ≠ 0) : ∃ n : E, TenRequired.IsBase ![ray e T, ray e (opp T), n] ∧ ⟪e, n⟫_ℝ = 0 := by
  classical
  have r1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (({ray e T, ray e (opp T)} : Finset E) : Set E))
  have r2 : Module.finrank ℝ (Submodule.span ℝ (({ray e T, ray e (opp T)} : Finset E) : Set E)) ≤ _ := finrank_span_finset_le_card (R := ℝ) ({ray e T, ray e (opp T)} : Finset E)
  have r3 : ({ray e T, ray e (opp T)} : Finset E).card ≤ 2 := Finset.card_le_two
  have r4 : Module.finrank ℝ E = 3 := by simp
  obtain ⟨⟨n, hn⟩, n0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)
    (M := (Submodule.span ℝ (({ray e T, ray e (opp T)} : Finset E) : Set E))ᗮ)).1 (by omega)
  have n0 : n ≠ 0 := fun h => n0 (Subtype.ext h)
  have h1 : ⟪ray e T, n⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).1 hn _ (Submodule.subset_span (by simp))
  have h2 : ⟪ray e (opp T), n⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).1 hn _ (Submodule.subset_span (by simp))
  have h3 : ⟪ray e T, ray e (opp T)⟫_ℝ = 0 := by
    have c : ⟪T, opp T⟫_ℝ = -1 := conflict_opp T0
    rw [ray_inner he, c]; norm_num
  refine ⟨n, ⟨fun k => ?_, fun k l hkl => ?_⟩, ?_⟩
  · fin_cases k
    exacts [ray_ne he _, ray_ne he _, n0]
  · fin_cases k <;> fin_cases l
    exacts [absurd rfl hkl, h3, h1, (real_inner_comm _ _).trans h3, absurd rfl hkl, h2, (real_inner_comm _ _).trans h1, (real_inner_comm _ _).trans h2, absurd rfl hkl]
  · have q := sq_pos T0
    have o : ((opp T : Plane e) : E) = -((‖T‖ ^ 2)⁻¹ • (T : E)) := rfl
    rw [ray, o, inner_add_left, inner_neg_left, real_inner_smul_left] at h2
    rw [ray, inner_add_left] at h1
    have : (1 + (‖T‖ ^ 2)⁻¹) * ⟪e, n⟫_ℝ = 0 := by linear_combination h2 + (‖T‖ ^ 2)⁻¹ * h1
    exact (mul_eq_zero.1 this).resolve_left (by positivity)

/-- The slopes of a colouring have no conflict. -/
theorem free_of (he : ‖e‖ = 1) {c : E → Prop} (hc : TenRequired.IsColouring c) : Free {u : Plane e | c (ray e u)} := fun u hu w hw h => by
  have h' : ⟪u, w⟫_ℝ = -1 := h
  exact hc.orth _ _ (ray_ne he u) (ray_ne he w) (by rw [ray_inner he, h']; norm_num) ⟨hu, hw⟩

/-- Binary pairs as a list of bases of ℝ³. -/
theorem bases_of (he : ‖e‖ = 1) (A : Finset (Plane e)) (h0 : (0 : Plane e) ∉ A) : ∃ b : Fin A.card → Fin 3 → E, (∀ i, TenRequired.IsBase (b i)) ∧
    (∀ i, ∃ k, ⟪e, b i k⟫_ℝ = 0) ∧
    ∀ r, Blocks A r → ∀ c, TenRequired.IsColouring c → c e → c (ray e r) → ∃ i, ∀ k, ¬c (b i k) := by
  have key : ∀ i : Fin A.card, ∃ n : E, TenRequired.IsBase ![ray e (A.equivFin.symm i : Plane e), ray e (opp (A.equivFin.symm i : Plane e)), n] ∧ ⟪e, n⟫_ℝ = 0 :=
    fun i => complete he fun h => h0 (h ▸ (A.equivFin.symm i).2)
  choose n h1 h2 using key
  refine ⟨fun i => ![ray e (A.equivFin.symm i : Plane e), ray e (opp (A.equivFin.symm i : Plane e)), n i], h1, fun i => ⟨2, h2 i⟩, fun r hr c hc ce cr => ?_⟩
  obtain ⟨T, hT, a, b⟩ := hr _ (free_of he hc) cr
  refine ⟨A.equivFin ⟨T, hT⟩, fun k => ?_⟩
  have e0 : e ≠ 0 := by rintro rfl; simp at he
  fin_cases k
  · simpa using a
  · simpa using b
  · exact fun h => hc.orth e _ e0 ((h1 _).ne_zero 2) (h2 _) ⟨ce, h⟩

end Back

theorem exists_unit : ∃ e : E, ‖e‖ = 1 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  exact exists_norm_eq E zero_le_one

/-- **Section 1 is sharp in ℝ³, for every `b ≥ 2`.**  There are rays `v`, `r` with squared cosine exactly `c_b` and at most `b` orthogonal triples,
each with a ray orthogonal to `v`, such that no colouring with a 1 in every triple selects both `v` and `r`. -/
theorem sharp_rays {b : ℕ} (hb : 2 ≤ b) : ∃ (v r : E) (n : ℕ) (B : Fin n → Fin 3 → E), n ≤ b ∧ (∀ i, TenRequired.IsBase (B i)) ∧
    (∀ i, ∃ k, ⟪v, B i k⟫_ℝ = 0) ∧ ⟪v, r⟫_ℝ ^ 2 / (‖v‖ ^ 2 * ‖r‖ ^ 2) = bound b ∧
    ∀ c, TenRequired.IsColouring c → c v → c r → ∃ i, ∀ k, ¬c (B i k) := by
  obtain ⟨e, he⟩ := exists_unit
  obtain ⟨r, A, h1, h2, h3, h4⟩ := attained (P := Plane e) (plane_rank he).ge hb
  obtain ⟨B, b1, b2, b3⟩ := bases_of he A h2
  exact ⟨e, ray e r, A.card, B, h1, b1, b2, by rw [ray_cos he, h4], b3 r h3⟩

/-! ### One full triple and 18 pairs -/

section Eighteen

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] {g h : P}

/-- The slope of length `s` at angle `φ`. -/
noncomputable def pt (g h : P) (s φ : ℝ) : P := s • dir g h φ

variable (hg : ‖g‖ = 1) (hh : ‖h‖ = 1) (o : ⟪g, h⟫_ℝ = 0)
include hg hh o

theorem pt_inner (s t φ ψ : ℝ) : ⟪pt g h s φ, pt g h t ψ⟫_ℝ = s * t * cos (ψ - φ) := by
  rw [pt, pt, real_inner_smul_left, real_inner_smul_right, dir_inner hg hh o]; ring

theorem pt_norm {s : ℝ} (hs : 0 < s) (φ : ℝ) : ‖pt g h s φ‖ = s := by
  rw [pt, norm_smul, dir_norm hg hh o, mul_one, Real.norm_of_nonneg hs.le]

theorem pt_ne {s : ℝ} (hs : 0 < s) (φ : ℝ) : pt g h s φ ≠ 0 := norm_pos_iff.1 (by rw [pt_norm hg hh o hs]; exact hs)

theorem pt_step {s : ℝ} (_ : 0 < s) {δ : ℝ} (φ : ℝ) {t ψ : ℝ} (e1 : ψ = φ + δ) (e2 : t = s * cos δ) : Step (pt g h s φ) (pt g h t ψ) := by
  unfold Step
  rw [pt_inner hg hh o, ← real_inner_self_eq_norm_sq, pt_inner hg hh o, sub_self, cos_zero, e1, add_sub_cancel_left, e2]; ring

theorem opp_pt {s : ℝ} (hs : 0 < s) (φ : ℝ) : opp (pt g h s φ) = pt g h s⁻¹ (φ + π) := by
  rw [opp, pt_norm hg hh o hs, pt, pt, dir, dir, cos_add_pi, sin_add_pi, smul_smul, ← smul_neg, neg_add, neg_smul, neg_smul]
  congr 1; field_simp

omit hg hh o in
theorem pt_period (s φ : ℝ) : pt g h s (φ + 2 * π) = pt g h s φ := by rw [pt, pt, dir, dir, cos_add_two_pi, sin_add_two_pi]

omit hg hh o in
/-- The turn `θ` with `cos² θ cos(π/3 - 2θ) = √(2/3)`. -/
theorem exists_turn : ∃ θ : ℝ, 0 < cos θ ∧ 0 < cos (π / 3 - 2 * θ) ∧ √2 * (cos θ ^ 2 * cos (π / 3 - 2 * θ)) = 2 / √3 := by
  have c : ContinuousOn (fun θ : ℝ => √2 * (cos θ ^ 2 * cos (π / 3 - 2 * θ))) (Set.Icc 0 (π / 9)) := by fun_prop
  have s2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have s3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have p2 : 0 < √2 := by positivity
  have p3 : 0 < √3 := by positivity
  have hp := pi_pos
  obtain ⟨θ, ⟨t0, t1⟩, h⟩ := intermediate_value_Icc (by positivity) c (show 2 / √3 ∈ _ from by
    constructor
    · simp only [cos_zero, mul_zero, sub_zero, cos_pi_div_three]
      rw [le_div_iff₀ p3]
      nlinarith [sq_nonneg (√2 * √3 - 2), mul_pos p2 p3]
    · have e : π / 3 - 2 * (π / 9) = π / 9 := by ring
      rw [div_le_iff₀ p3]
      simp only [e]
      have q : 0.938 ≤ cos (π / 9) := by
        have := one_sub_sq_div_two_le_cos (x := π / 9)
        nlinarith [pi_lt_d2]
      have q3 : 0.825 ≤ cos (π / 9) ^ 2 * cos (π / 9) := by nlinarith [mul_self_nonneg (cos (π / 9) - 0.938)]
      have r : 2.449 ≤ √2 * √3 := by
        rw [← sqrt_mul (by norm_num)]; exact le_sqrt_of_sq_le (by norm_num)
      nlinarith)
  exact ⟨θ, cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, h⟩

open Classical in
/-- **A full triple with 18 binary pairs that prevent each of its three slopes**: all three slopes have length `√2`, and each is prevented
by a chain of seven pairs; any two of the three chains have a pair in common. -/
theorem eighteen : ∃ (A : Finset P) (a b k : P), A.card ≤ 18 ∧ (0 : P) ∉ A ∧ Triple a b k ∧ Blocks A a ∧ Blocks A b ∧ Blocks A k := by
  obtain ⟨θ, c0, c1, hθ⟩ := exists_turn
  have p2 : 0 < √2 := by positivity
  have p3 : 0 < √3 := by positivity
  have s2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have s3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  set τ : ℝ := 2 * π / 3 with hτ
  -- lengths and angles of the six pairs of one chain
  set l : Fin 6 → ℝ := ![√2 * cos θ, √2 * cos θ ^ 2, 2 / √3, 1, (√2 * cos θ ^ 2)⁻¹, (√2 * cos θ)⁻¹] with hl
  set f : Fin 6 → ℝ := ![θ, 2 * θ, π / 3, π / 2, π - 2 * θ, π - θ] with hf
  have l0 : ∀ i, 0 < l i := by intro i; fin_cases i <;> simp [hl] <;> positivity
  set A : Finset P := (Finset.univ : Finset (Fin 6 × Fin 3)).image fun q => pt g h (l q.1) (f q.1 + q.2.val * τ) with hA
  have mem : ∀ i (j : Fin 3), pt g h (l i) (f i + j.val * τ) ∈ A := fun i j => Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩
  -- one chain, for the root at angle `j τ`
  have chain : ∀ j j' : Fin 3, (j.val : ℝ) * τ + 2 * π = j'.val * τ + τ ∨ (j.val : ℝ) * τ = j'.val * τ + τ → Blocks A (pt g h (√2) (j.val * τ)) := by
    intro j j' hj c hc hr
    by_contra hh'
    push Not at hh'
    have go : ∀ u w : P, w ≠ 0 → u ∈ c → Step u w → (w ∈ A ∨ opp w ∈ A) → w ∈ c := by
      intro u w w0 hu st hm
      by_contra hn
      have : opp w ∈ c := by
        rcases hm with hm | hm
        · exact hh' w hm hn
        · by_contra h2; have := hh' _ hm h2; rw [opp_opp] at this; exact hn this
      exact hc u hu _ this ((step_iff w0).1 st)
    set φ : ℝ := j.val * τ with hφ
    have x0 := go _ (pt g h (l 0) (f 0 + φ)) (pt_ne hg hh o (l0 0) _) hr (pt_step hg hh o p2 (δ := θ) φ (by simp [hf]; ring) (by simp [hl])) (Or.inl (mem 0 j))
    have x1 := go _ (pt g h (l 1) (f 1 + φ)) (pt_ne hg hh o (l0 1) _) x0 (pt_step hg hh o (l0 0) (δ := θ) _ (by simp [hf]; ring) (by simp [hl]; ring)) (Or.inl (mem 1 j))
    have x2 := go _ (pt g h (l 2) (f 2 + φ)) (pt_ne hg hh o (l0 2) _) x1 (pt_step hg hh o (l0 1) (δ := π / 3 - 2 * θ) _ (by simp [hf]; ring) (by simp [hl]; rw [← hθ]; ring)) (Or.inl (mem 2 j))
    have x3 := go _ (pt g h (l 3) (f 3 + φ)) (pt_ne hg hh o (l0 3) _) x2 (pt_step hg hh o (l0 2) (δ := π / 6) _ (by simp [hf]; ring)
      (by simp only [hl, Matrix.cons_val]; rw [cos_pi_div_six]; field_simp)) (Or.inl (mem 3 j))
    have hy : opp (pt g h (√3 / 2) (τ + φ)) ∈ A := by
      rw [opp_pt hg hh o (by positivity)]
      have := mem 2 j'
      have e : l 2 = (√3 / 2)⁻¹ := by simp [hl]
      have e2 : f 2 = π / 3 := by simp [hf]
      rw [e, e2] at this
      rcases hj with hj | hj
      · convert this using 2; rw [hτ] at *; linarith
      · rw [← pt_period] at this
        convert this using 2; rw [hτ] at *; linarith
    have x4 := go _ (pt g h (√3 / 2) (τ + φ)) (pt_ne hg hh o (by positivity) _) x3 (pt_step hg hh o (l0 3) (δ := π / 6) _ (by simp [hf, hτ]; ring)
      (by simp only [hl, Matrix.cons_val]; rw [cos_pi_div_six, one_mul])) (Or.inr hy)
    have x5 := go _ (pt g h (l 4) (f 4 + φ)) (pt_ne hg hh o (l0 4) _) x4 (pt_step hg hh o (by positivity) (δ := π / 3 - 2 * θ) _ (by simp [hf, hτ]; ring)
      (by
        simp only [hl, Matrix.cons_val]
        rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_iff_eq_inv, eq_comm, inv_eq_of_mul_eq_one_right]
        have : √3 * (√2 * (cos θ ^ 2 * cos (π / 3 - 2 * θ))) = 2 := by rw [hθ]; field_simp
        linear_combination this / 2)) (Or.inl (mem 4 j))
    have x6 := go _ (pt g h (l 5) (f 5 + φ)) (pt_ne hg hh o (l0 5) _) x5 (pt_step hg hh o (l0 4) (δ := θ) _ (by simp [hf]; ring)
      (by simp only [hl, Matrix.cons_val]; field_simp)) (Or.inl (mem 5 j))
    refine hc _ x6 _ hr ?_
    unfold Conflict
    rw [pt_inner hg hh o]
    simp only [hl, hf, Matrix.cons_val]
    rw [show φ - (π - θ + φ) = θ - π by ring, cos_sub_pi]
    field_simp
  have ov : ∀ φ, overlap (pt g h (√2) φ) = 1 / 3 := by intro φ; rw [overlap, pt_norm hg hh o p2, s2]; norm_num
  have c23 : cos (2 * π / 3) = -(1 / 2) := by rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  have c43 : cos (2 * (2 * π / 3)) = -(1 / 2) := by rw [cos_two_mul, c23]; norm_num
  have cf : ∀ φ ψ, (ψ - φ = 2 * π / 3 ∨ ψ - φ = 2 * (2 * π / 3)) → Conflict (pt g h (√2) φ) (pt g h (√2) ψ) := by
    intro φ ψ hh'
    unfold Conflict
    rw [pt_inner hg hh o]
    rcases hh' with hh' | hh' <;> rw [hh']
    · rw [c23]; linear_combination -(1 / 2) * s2
    · rw [c43]; linear_combination -(1 / 2) * s2
  refine ⟨A, _, _, _, Finset.card_image_le.trans (by simp), ?_, ⟨cf _ _ (Or.inl ?_), cf _ _ (Or.inr ?_), cf _ _ (Or.inl ?_), ?_⟩, chain 0 2 (Or.inl ?_), chain 1 0 (Or.inr ?_), chain 2 1 (Or.inr ?_)⟩
  · intro hm
    obtain ⟨q, -, hq⟩ := Finset.mem_image.1 hm
    exact pt_ne hg hh o (l0 _) _ hq
  all_goals simp [hτ, ov]
  all_goals ring_nf

end Eighteen

/-- **One full triple and 18 others can forbid a ray at one.**  At most 19 orthogonal triples of ℝ³, only the first of them without a ray orthogonal to
`v`, such that every colouring that selects `v` misses one of them completely. -/
theorem nineteen : ∃ (v : E) (t : Fin 3 → E) (n : ℕ) (B : Fin n → Fin 3 → E), n ≤ 18 ∧ TenRequired.IsBase t ∧ (∀ k, ⟪v, t k⟫_ℝ ≠ 0) ∧
    (∀ i, TenRequired.IsBase (B i)) ∧ (∀ i, ∃ k, ⟪v, B i k⟫_ℝ = 0) ∧
    ∀ c, TenRequired.IsColouring c → c v → (∀ k, ¬c (t k)) ∨ ∃ i, ∀ k, ¬c (B i k) := by
  obtain ⟨e, he⟩ := exists_unit
  have rk := plane_rank he
  have : FiniteDimensional ℝ (Plane e) := inferInstance
  let u := (stdOrthonormalBasis ℝ (Plane e)).reindex (finCongr rk)
  obtain ⟨A, a, b, k, cA, A0, tr, ha, hb, hk⟩ := eighteen (g := u 0) (h := u 1) (u.norm_eq_one 0) (u.norm_eq_one 1) (u.inner_eq_zero (by decide))
  obtain ⟨B, b1, b2, b3⟩ := bases_of he A A0
  have q : ∀ {x y : Plane e}, Conflict x y → ⟪ray e x, ray e y⟫_ℝ = 0 := fun {x y} h => by
    have h' : ⟪x, y⟫_ℝ = -1 := h
    rw [ray_inner he, h']; norm_num
  refine ⟨e, ![ray e a, ray e b, ray e k], A.card, B, cA, ⟨fun i => ?_, fun i j hij => ?_⟩, fun i => ?_, b1, b2, fun c hc ce => ?_⟩
  · fin_cases i <;> exact ray_ne he _
  · fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, q tr.ab, q tr.ak, q tr.ab.symm, absurd rfl hij, q tr.bk, q tr.ak.symm, q tr.bk.symm, absurd rfl hij]
  · fin_cases i <;> · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]; rw [e_ray he]; exact one_ne_zero
  · by_contra hh
    rw [not_or] at hh
    obtain ⟨h1, h2⟩ := hh
    apply h1
    intro i hi
    fin_cases i
    exacts [h2 (b3 a ha c hc ce hi), h2 (b3 b hb c hc ce hi), h2 (b3 k hk c hc ce hi)]

/-- So "at most nine bases" cannot be dropped from the main theorem. -/
theorem nine_needed : ¬∀ (v : E), v ≠ 0 → ∀ (n : ℕ) (b : Fin n → Fin 3 → E), (∀ i, TenRequired.IsBase (b i)) →
    (∀ i j, (∀ k, ⟪v, b i k⟫_ℝ ≠ 0 ∧ ∀ r : ℝ, b i k ≠ r • v) → (∀ k, ⟪v, b j k⟫_ℝ ≠ 0 ∧ ∀ r : ℝ, b j k ≠ r • v) → i = j) →
    ∃ c : E → Prop, TenRequired.IsColouring c ∧ c v ∧ ∀ i, ∃! k, c (b i k) := by
  intro H
  obtain ⟨v, t, n, B, -, h1, h2, h3, h4, h5⟩ := nineteen
  have v0 : v ≠ 0 := by rintro rfl; exact h2 0 (inner_zero_left _)
  obtain ⟨c, hc, cv, hm⟩ := H v v0 (n + 1) (Fin.cons t B) (fun i => by refine Fin.cases ?_ (fun i => ?_) i; exacts [h1, h3 i]) (fun i j hi hj => by
    have : ∀ i : Fin (n + 1), (∀ k, ⟪v, (Fin.cons t B : Fin (n + 1) → Fin 3 → E) i k⟫_ℝ ≠ 0 ∧ ∀ r : ℝ, (Fin.cons t B : Fin (n + 1) → Fin 3 → E) i k ≠ r • v) → i = 0 := by
      intro i
      refine Fin.cases (fun _ => rfl) (fun i hi => ?_) i
      obtain ⟨k, hk⟩ := h4 i
      exact absurd hk (hi k).1
    rw [this i hi, this j hj])
  rcases h5 c hc cv with h | ⟨i, h⟩
  · obtain ⟨k, hk, -⟩ := hm 0; exact h k hk
  · obtain ⟨k, hk, -⟩ := hm i.succ; exact h k hk

end OneFullTriple
