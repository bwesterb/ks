import OneGenerator.Fields

/-!
# Controls

* `two_occurs`, `sqrt_two_occurs`: both rows of the table occur, with finite systems.
* `golden_colourable`: `t = (√5-1)/2` has `t + t² = 1` (one even, one odd) and all of `X(t)` has a
  colouring: the condition on the parity cannot be left out.
* `golden_orthogonal`: that set contains a base of three interior rays.
* `third_colourable`: the powers of 3.
* `two_three`: `t² + t³ = 1` implies `t + t⁵ = 1`: one solution of odd difference does not exclude
  one of the same parity.
-/

open scoped InnerProductSpace
open TriangleRules CosineField

namespace OneGenerator.Examples

/-- It is enough to look at the generator. -/
theorem allReal_closure {t : ℝ}
    (h : ∀ f : Subfield.closure {t} →+* ℂ, (f ⟨t, Subfield.subset_closure rfl⟩).im = 0) :
    AllReal (Subfield.closure {t}) := by
  intro f z
  obtain ⟨z, hz⟩ := z
  have conj : ∀ w : ℂ, w.im = 0 ↔ (starRingEnd ℂ) w = w := fun w => Complex.conj_eq_iff_im.symm
  refine Subfield.closure_induction (p := fun z hz => (f ⟨z, hz⟩).im = 0) ?_ ?_ ?_ ?_ ?_ ?_ hz
  · rintro _ rfl; exact h f
  · change (f 1).im = 0; simp
  · intro x y hx hy a b
    change (f (⟨x, hx⟩ + ⟨y, hy⟩)).im = 0
    rw [map_add, Complex.add_im, a, b, add_zero]
  · intro x hx a
    change (f (-⟨x, hx⟩)).im = 0
    rw [map_neg, Complex.neg_im, a, neg_zero]
  · intro x hx a
    change (f (⟨x, hx⟩⁻¹)).im = 0
    rw [conj] at a ⊢
    rw [map_inv₀, map_inv₀, a]
  · intro x y hx hy a b
    change (f (⟨x, hx⟩ * ⟨y, hy⟩)).im = 0
    rw [map_mul, Complex.mul_im, a, b]; ring

/-- A complex number with `w² + b w = c`, `b² + 4c ≥ 0`, is real. -/
theorem im_zero {w : ℂ} {b c : ℝ} (h : w ^ 2 + b * w = c) (hd : 0 ≤ b ^ 2 + 4 * c) : w.im = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [sq] at h1 h2
  by_contra hn
  have : 2 * w.re + b = 0 := by
    apply mul_right_cancel₀ hn; linear_combination h2
  have : 0 < w.im * w.im := mul_self_pos.2 hn
  nlinarith

theorem allReal_sqrt_two : AllReal (Subfield.closure {√2}) := by
  refine allReal_closure fun f => im_zero (b := 0) (c := 2) ?_ (by norm_num)
  rw [← map_pow]
  have : (⟨√2, Subfield.subset_closure rfl⟩ : Subfield.closure {√2}) ^ 2 = 2 :=
    Subtype.ext (Real.sq_sqrt (by norm_num))
  rw [this, map_ofNat]; simp

theorem allReal_bot : AllReal ⊥ := by
  intro f z
  have hz : (z : ℝ) ∈ (algebraMap ℚ ℝ).fieldRange :=
    (bot_le : (⊥ : Subfield ℝ) ≤ (algebraMap ℚ ℝ).fieldRange) z.2
  obtain ⟨q, hq⟩ := hz
  have : z = (q : (⊥ : Subfield ℝ)) := Subtype.ext (by rw [← hq]; simp)
  rw [this, map_ratCast]; exact Complex.ratCast_im q

/-! ### Both rows of the table -/

/-- The three axes of `E`. -/
noncomputable def axes : Fin 3 → E := fun i => EuclideanSpace.single i 1

theorem axes_isAxes : IsAxes axes := by
  refine ⟨fun i h => ?_, fun i j hij => ?_⟩
  · have := congrArg (fun p : E => p i) h; simp [axes] at this
  · simp [axes, EuclideanSpace.inner_single_left, hij]

theorem coord_axes (p : E) (i : Fin 3) : coord axes p i = p i := by
  simp [coord, axes, EuclideanSpace.inner_single_right]

/-- One more ray can be added to a finite system. -/
theorem add_ray {V : Type} [Fintype V] {x : V → E} (hx : IsKS x) {p : E} (hp : p ≠ 0) :
    ∃ (W : Type) (_ : Fintype W) (y : W → E), IsKS y ∧ (∀ w, (∃ v, y w = x v) ∨ y w = p) ∧
      ∃ w, ∃ r : ℝ, r ≠ 0 ∧ p = r • y w := by
  by_cases h : ∃ v, ∃ r : ℝ, p = r • x v
  · obtain ⟨v, r, h⟩ := h
    exact ⟨V, inferInstance, x, hx, fun w => Or.inl ⟨w, rfl⟩, v, r,
      by rintro rfl; exact hp (by rw [h, zero_smul]), h⟩
  push Not at h
  refine ⟨Option V, inferInstance, fun o => o.elim p x, ⟨?_, ?_, ?_⟩, ?_, none, 1, one_ne_zero,
    (one_smul ℝ p).symm⟩
  · rintro (_ | v); exacts [hp, hx.ne_zero v]
  · rintro (_ | v) (_ | w) hvw r e
    · exact hvw rfl
    · change x w = r • p at e
      have hr : r ≠ 0 := by rintro rfl; exact hx.ne_zero w (by rw [e, zero_smul])
      exact h w r⁻¹ (by rw [e, smul_smul, inv_mul_cancel₀ hr, one_smul])
    · exact h v r e
    · exact hx.not_parallel v w (fun e => hvw (by rw [e])) r e
  · intro c hc
    obtain ⟨u, v, w, h1, h2, h3, o1, o2, o3, a, b, d⟩ := hx.uncolourable {v | some v ∈ c}
      fun v hv w hw hvw => hc _ hv _ hw fun e => hvw (Option.some.inj e)
    exact ⟨some u, some v, some w, by simpa using h1, by simpa using h2, by simpa using h3,
      o1, o2, o3, a, b, d⟩
  · rintro (_ | v); exacts [Or.inr rfl, Or.inl ⟨v, rfl⟩]

/-- For every `t` with (1): a finite system with `Γ = t^ℤ` exactly. -/
theorem exists_gamma {t : ℝ} (h0 : 0 < t) (hS : SameParity t) :
    ∃ (V : Type) (_ : Fintype V) (x : V → E), IsKS x ∧ (gamma x axes : Set ℝ) = powers t := by
  obtain ⟨V, _, x, -, hx, hX, -⟩ := side_bases h0 hS
  have p0 : (!₂[1, t, 0] : E) ≠ 0 := fun h => by
    have := congrArg (fun p : E => p 0) h; simp at this
  have pX : InProg t !₂[1, t, 0] := inProg_pw h0 Pw.one (Or.inr ⟨1, Or.inl (by simp)⟩) Pw.zero
  obtain ⟨W, i, y, hy, hyx, w, r, hr, hw⟩ := add_ray hx p0
  have hY : ∀ w, InProg t (y w) := fun w => by
    rcases hyx w with ⟨v, e⟩ | e <;> rw [e]
    exacts [hX v, pX]
  refine ⟨W, i, y, hy, Set.ext fun s => ⟨fun hs => ?_, ?_⟩⟩
  · refine Submonoid.closure_induction (motive := fun s _ => s ∈ powers t) ?_ ⟨0, by simp⟩ ?_ hs
    · rintro _ ⟨_, ⟨v, i, j, hi, hj, rfl⟩, rfl⟩
      rw [coord_axes] at hi hj ⊢
      rw [coord_axes]
      exact hY v i j hi hj
    · rintro _ _ _ _ ⟨n, rfl⟩ ⟨m, rfl⟩
      exact ⟨n + m, (zpow_add₀ h0.ne' n m).symm⟩
  · have e0 : (1 : ℝ) = r * y w 0 := by simpa using congrArg (fun p : E => p 0) hw
    have e1 : t = r * y w 1 := by simpa using congrArg (fun p : E => p 1) hw
    have n0 : y w 0 ≠ 0 := by intro h; rw [h] at e0; norm_num at e0
    have n1 : y w 1 ≠ 0 := by intro h; rw [h] at e1; linarith
    have tm : t ∈ gamma y axes := by
      refine Submonoid.subset_closure ⟨_, ⟨w, 1, 0, by rwa [coord_axes], by rwa [coord_axes], rfl⟩, ?_⟩
      rw [coord_axes, coord_axes, ← mul_div_mul_left _ _ hr, ← e0, ← e1, div_one, abs_of_pos h0]
    rintro ⟨n, rfl⟩
    rcases n with n | n
    · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact Submonoid.pow_mem _ tm n
    · rw [zpow_negSucc]; exact gamma_inv (Submonoid.pow_mem _ tm _)

/-- First row: `Γ = 2^ℤ`, field `ℚ`; the hypotheses of `two_or_sqrt_two` are met. -/
theorem two_occurs : ∃ (V : Type) (_ : Fintype V) (x : V → E), IsKS x ∧
    (gamma x axes : Set ℝ) = powers 2 ∧ coordField x axes = ⊥ ∧ AllReal (coordField x axes) := by
  obtain ⟨V, i, x, hx, hg⟩ := exists_gamma (t := 2⁻¹) (by norm_num)
    ⟨1, 1, by norm_num, by norm_num, rfl, by norm_num⟩
  rw [powers_inv] at hg
  have e : coordField x axes = ⊥ := by
    rw [coordField_eq_closure hg]
    exact le_antisymm (Subfield.closure_le.2 (Set.singleton_subset_iff.2 (ofNat_mem _ 2))) bot_le
  exact ⟨V, i, x, hx, hg, e, e ▸ allReal_bot⟩

/-- Second row: `Γ = (√2)^ℤ`, field `ℚ(√2)`. -/
theorem sqrt_two_occurs : ∃ (V : Type) (_ : Fintype V) (x : V → E), IsKS x ∧
    (gamma x axes : Set ℝ) = powers √2 ∧ coordField x axes = Subfield.closure {√2} ∧
      AllReal (coordField x axes) := by
  have h2 : (√2 : ℝ)⁻¹ ^ 2 = 2⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
  obtain ⟨V, i, x, hx, hg⟩ := exists_gamma (t := (√2)⁻¹) (by positivity)
    ⟨2, 2, by norm_num, by norm_num, rfl, by rw [h2]; norm_num⟩
  rw [powers_inv] at hg
  have e := coordField_eq_closure hg
  exact ⟨V, i, x, hx, hg, e, e ▸ allReal_sqrt_two⟩

/-! ### The parity is needed -/

/-- `(√5-1)/2`. -/
noncomputable def gold : ℝ := (√5 - 1) / 2

theorem gold_eq : gold ^ 1 + gold ^ 2 = 1 := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold gold; linarith

theorem gold_bounds : 3 / 5 < gold ∧ gold < 7 / 10 := by
  have h1 : (11 / 5 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √5 < (12 / 5 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold gold; constructor <;> linarith

theorem gold_not : ¬SameParity gold := by
  intro h
  obtain ⟨b1, b2⟩ := gold_bounds
  have H := gold_eq
  have r : AllReal (Subfield.closure {gold}) := by
    refine allReal_closure fun f => im_zero (b := 1) (c := 1) ?_ (by norm_num)
    have : (⟨gold, Subfield.subset_closure rfl⟩ : Subfield.closure {gold}) ^ 2 +
        ⟨gold, Subfield.subset_closure rfl⟩ = 1 := Subtype.ext (by
      change gold ^ 2 + gold = 1; linarith)
    have := congrArg f this
    rw [map_add, map_pow, map_one] at this
    simpa using this
  rcases half_or_sqrt_half (by linarith) (by linarith) h r with e | e
  · rw [e] at b1; norm_num at b1
  · have h2 : gold ^ 2 = 2⁻¹ := by rw [e, inv_pow, Real.sq_sqrt (by norm_num)]
    have : gold = 2⁻¹ := by linarith
    rw [this] at b1; norm_num at b1

/-- `t + t² = 1` alone gives no Kochen-Specker system: all of `X(t)` has a colouring. -/
theorem golden_colourable : gold ^ 1 + gold ^ 2 = 1 ∧ ∃ c, IsColouring {p | InProg gold p} c := by
  obtain ⟨b1, b2⟩ := gold_bounds
  obtain ⟨c, hc⟩ := colouring (by linarith) (by linarith) gold_not
  exact ⟨gold_eq, c, hc.mono fun p hp _ => hp⟩

/-- That set contains a base of three interior rays: `(1, t, t²)`, `(t, -t², -1)`, `(-t², 1, -t)`; so
the part of the colouring for interior rays is needed. -/
theorem golden_orthogonal : ∃ p q r : E, (InProg gold p ∧ InProg gold q ∧ InProg gold r) ∧
    (∀ i, p i ≠ 0 ∧ q i ≠ 0 ∧ r i ≠ 0) ∧ ⟪p, q⟫_ℝ = 0 ∧ ⟪p, r⟫_ℝ = 0 ∧ ⟪q, r⟫_ℝ = 0 := by
  obtain ⟨b1, -⟩ := gold_bounds
  have g0 : 0 < gold := by linarith
  have H := gold_eq
  have p1 : Pw gold gold := Or.inr ⟨1, Or.inl (by simp)⟩
  have p2 : Pw gold (gold ^ 2) := Or.inr ⟨2, Or.inl (by norm_cast)⟩
  have p3 : Pw gold (-gold ^ 2) := Or.inr ⟨2, Or.inr (by norm_cast)⟩
  have p4 : Pw gold (-gold) := Or.inr ⟨1, Or.inr (by simp)⟩
  have n2 : gold ^ 2 ≠ 0 := by positivity
  refine ⟨!₂[1, gold, gold ^ 2], !₂[gold, -gold ^ 2, -1], !₂[-gold ^ 2, 1, -gold],
    ⟨inProg_pw g0 Pw.one p1 p2, inProg_pw g0 p1 p3 (Or.inr ⟨0, Or.inr (by simp)⟩),
      inProg_pw g0 p3 Pw.one p4⟩, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [g0.ne']
  all_goals rw [inner_dot]; simp [dot]
  · linear_combination -gold * H
  · linear_combination -gold * H
  · linear_combination -gold * H

/-- The powers of 3: a colouring. -/
theorem third_colourable : ∃ c, IsColouring {p | InProg 3⁻¹ p} c := by
  obtain ⟨c, hc⟩ := colouring (t := 3⁻¹) (by norm_num) (by norm_num) (by
    rintro ⟨a, b, ha, hb, -, h⟩
    have h1 : (3⁻¹ : ℝ) ^ a ≤ 3⁻¹ ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
    have h2 : (3⁻¹ : ℝ) ^ b ≤ 3⁻¹ ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
    norm_num at h1 h2 h
    linarith)
  exact ⟨c, hc.mono fun p hp _ => hp⟩

/-- `t² + t³ = 1` (exponents of different parity) implies (1), with the exponents 1 and 5. -/
theorem two_three {t : ℝ} (h : t ^ 2 + t ^ 3 = 1) : t ^ 1 + t ^ 5 = 1 ∧ SameParity t := by
  have : t ^ 1 + t ^ 5 = 1 := by linear_combination (t ^ 2 - t + 1) * h
  exact ⟨this, 1, 5, by norm_num, by norm_num, rfl, this⟩

end OneGenerator.Examples
