import RigidCorner.Cost
import RigidCorner.Exists

/-! # Main theorems -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies

namespace RigidCorner

lemma extra_perm {V : Type} {x : V → E} {P Q : Fin 5 → V} (ρ σ : Equiv.Perm (Fin 5)) (i j) :
    Extra x (P i) (Q j) ↔ Extra x ((P ∘ ρ) (ρ⁻¹ i)) ((Q ∘ σ) (σ⁻¹ j)) := by simp

lemma inv0 {ρ : Equiv.Perm (Fin 5)} (h : Renumbers ρ) {i : Fin 5} : ρ⁻¹ i = 0 ↔ i = 0 := by
  rw [Equiv.Perm.inv_eq_iff_eq, h.1]

theorem arrow_excludes : ArrowExcludes := by
  intro V x X Y Z C H i j hi hj
  obtain ⟨ρ, σ, τ, hρ, hσ, hτ, L⟩ := C.labelled
  have H' : Arrow x (Y ∘ σ) (Z ∘ τ) ∨ Arrow x (Z ∘ τ) (Y ∘ σ) := by
    refine H.imp ?_ ?_
    · rintro ⟨k, hk, e⟩
      exact ⟨τ⁻¹ k, fun h => hk ((inv0 hτ).1 h), by simpa [hσ.1] using e⟩
    · rintro ⟨k, hk, e⟩
      exact ⟨σ⁻¹ k, fun h => hk ((inv0 hσ).1 h), by simpa [hτ.1] using e⟩
  have := L.arrow H' (σ⁻¹ i) (τ⁻¹ j) (fun h => hi ((inv0 hσ).1 h)) (fun h => hj ((inv0 hτ).1 h))
  simpa using this

theorem two_forms : TwoForms := by
  intro V x X Y Z C h2
  obtain ⟨ρ, σ, τ, hρ, hσ, hτ, L⟩ := C.labelled
  obtain ⟨h, g, t, s, P, S⟩ := L.normal
  have h2' : 2 ≤ (extraPairs x (Y ∘ σ) (Z ∘ τ)).card := by rwa [card_comp]
  obtain ⟨s0, F⟩ := L.form P S h2'
  refine ⟨fun i j e => ?_, ρ, σ, τ, hρ, hσ, hτ, h, g, t, s, P.h0, P.g0, P.one, P.t0, s0, S, F⟩
  have m : (σ⁻¹ i, τ⁻¹ j) ∈ extraPairs x (Y ∘ σ) (Z ∘ τ) := mem_extra.2 ((extra_perm σ τ i j).1 e)
  obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne (show 1 < (extraPairs x (Y ∘ σ) (Z ∘ τ)).card by omega) (σ⁻¹ i, τ⁻¹ j)
  have := L.compat P S (mem_extra.1 m).1 (mem_extra.1 hq).1 hqp.symm
  have no0 : ∀ q : Fin 5 × Fin 5, ∀ p : Fin 5 × Fin 5, ok p q → p.1 ≠ 0 ∧ p.2 ≠ 0 := by decide +kernel
  obtain ⟨a, b⟩ := no0 _ _ this
  exact ⟨fun h => a ((inv0 hσ).2 h), fun h => b ((inv0 hτ).2 h)⟩

/-- With three pairs: the labelled corner is `rigid r`. -/
theorem Labelled.three {V : Type} {x : V → E} {X Y Z : Fin 5 → V} (L : Labelled x X Y Z)
    (h3 : 3 ≤ (extraPairs x Y Z).card) :
    ∃ r, IsRoot r ∧ (extraPairs x Y Z).card = 3 ∧ Shows x X Y Z (r ^ 2) √(1 - r ^ 4) √r √r := by
  obtain ⟨h, g, t, s, P, S⟩ := L.normal
  obtain ⟨s0, F⟩ := L.form P S (by omega)
  have t0 := P.t0
  rcases F with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, rfl, eh, er⟩
  · rw [e] at h3; exact absurd h3 (by decide)
  · rw [e] at h3; exact absurd h3 (by decide)
  · rw [e] at h3; exact absurd h3 (by decide)
  · rw [e] at h3; exact absurd h3 (by decide)
  · refine ⟨t * t, ⟨by positivity, er⟩, by rw [e]; decide, ?_⟩
    have hg : √(1 - (t * t) ^ 4) = g := by
      rw [show 1 - (t * t) ^ 4 = g ^ 2 by
        have : h ^ 2 = (t * t) ^ 4 := by rw [eh]; ring
        rw [← this]; linarith [P.one]]
      exact Real.sqrt_sq P.g0.le
    rw [hg, Real.sqrt_mul_self t0.le, ← eh]
    exact S

theorem three_rigid : ThreeRigid := by
  intro V x X Y Z C h3
  obtain ⟨ρ, σ, τ, hρ, hσ, hτ, L⟩ := C.labelled
  obtain ⟨r, hr, c3, φ, hφ⟩ := L.three (by rwa [card_comp])
  rw [card_comp] at c3
  refine ⟨r, hr, c3, fun i j hi hj e e' => ?_, ρ, σ, τ, hρ, hσ, hτ, φ, hφ⟩
  have e1 : i = ρ 1 := row_unique C.rays C.bowtieX (apart_symm C.apartXY) e.1
    (by simpa [hσ.1] using L.ya.1)
  have e2 : j = ρ 3 := row_unique C.rays C.bowtieX (apart_symm C.apartXZ) e'.1
    (by simpa [hτ.1] using L.zc.1)
  subst e1 e2
  obtain ⟨a, a0, ha⟩ := hφ 0 1
  obtain ⟨c, c0, hc⟩ := hφ 0 3
  have ha : φ (x (X (ρ 1))) = a • ray (r ^ 2) √(1 - r ^ 4) √r √r 0 1 := ha
  have hc : φ (x (X (ρ 3))) = c • ray (r ^ 2) √(1 - r ^ 4) √r √r 0 3 := hc
  have r1 : r ^ 4 ≤ 1 := by
    have : r ≤ 1 := by have := hr.2; have := pow_pos hr.1 3; linarith
    exact pow_le_one₀ hr.1.le this
  have one : (r ^ 2) ^ 2 + √(1 - r ^ 4) ^ 2 = 1 := by rw [Real.sq_sqrt (by linarith)]; ring
  have n : ∀ i, ‖ray (r ^ 2) √(1 - r ^ 4) √r √r 0 i‖ = 1 := fun i => by
    have := nX (t := √r) (s := √r) one i
    rw [real_inner_self_eq_norm_sq] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  rw [← φ.inner_map_map, ← φ.norm_map (x (X (ρ 1))), ← φ.norm_map (x (X (ρ 3))), ha, hc, norm_smul, norm_smul,
    n, n, real_inner_smul_left, real_inner_smul_right, eXX one, abs_mul, abs_mul]
  have : |tXX (r ^ 2) √(1 - r ^ 4) 1 3| = r ^ 2 := by simp [tXX]
  rw [this]; simp only [Real.norm_eq_abs]; ring

/-- The exception: `s = h t` or `t = h s` in a form only for `h² = 1/3` (in `BG` or `CG`). -/
theorem exception {h g t s : ℝ} (h0 : 0 < h) (g0 : 0 < g) (one : h ^ 2 + g ^ 2 = 1) (t0 : 0 < t)
    (s0 : 0 < s) {S : Finset (Fin 5 × Fin 5)} (F : IsForm h g t s S) (e : s = h * t ∨ t = h * s) :
    h ^ 2 = 1 / 3 := by
  have g2 : 0 < g ^ 2 := by positivity
  have h1 : h < 1 := by nlinarith
  -- the forms with `G`, for `s = h t`
  have bg : ∀ {t s : ℝ}, 0 < t → 0 < s → (t * s) ^ 2 + h * (t * s) = g ^ 2 → t ^ 2 = h / (t * s) →
      s = h * t ∨ t = h * s → h ^ 2 = 1 / 3 := by
    intro t s t0 s0 e1 e2 e
    rw [eq_div_iff (by positivity)] at e2
    have r1 : t * s < 1 := by nlinarith [mul_pos t0 s0, mul_pos h0 (mul_pos t0 s0), sq_nonneg h]
    rcases e with rfl | rfl
    · have t4 : t ^ 4 = 1 := by
        have : h * (t ^ 4 - 1) = 0 := by linear_combination e2
        have := (mul_eq_zero.1 this).resolve_left h0.ne'
        linarith
      have t2 : t ^ 2 = 1 := by nlinarith [sq_nonneg t]
      have : t * (h * t) = h := by linear_combination h * t2
      rw [this] at e1
      linarith
    · have : (h * s * s) * ((h * s) ^ 2 * 1) = h := by linear_combination e2
      have a : h * s * s = h * s ^ 2 := by ring
      have b : h * ((h * s ^ 2) ^ 2 - 1) = 0 := by linear_combination e2
      have := (mul_eq_zero.1 b).resolve_left h0.ne'
      have p : 0 < h * s ^ 2 := by positivity
      rw [a] at r1
      nlinarith
  have ag : ∀ {t s : ℝ}, 0 < t → 0 < s → (t * s) ^ 2 + h * (t * s) = g ^ 2 →
      t ^ 2 + s ^ 2 = (t * s) ^ 3 / h - h ^ 2 → s = h * t → False := by
    rintro t _ t0 s0 e1 e2 rfl
    rw [eq_sub_iff_add_eq, eq_div_iff h0.ne'] at e2
    have r1 : h * t ^ 2 < 1 := by
      have p : 0 < h * t ^ 2 := by positivity
      have : (h * t ^ 2) ^ 2 + h * (h * t ^ 2) = g ^ 2 := by rw [← e1]; ring
      nlinarith [mul_pos h0 p]
    have : h * (t ^ 2 + (h * t) ^ 2 + h ^ 2) = h * (t ^ 2 * (h * t ^ 2) ^ 2) := by linear_combination e2
    have := mul_left_cancel₀ h0.ne' this
    have q : (h * t ^ 2) ^ 2 < 1 := by have : 0 < h * t ^ 2 := by positivity
                                       nlinarith
    have : t ^ 2 * (h * t ^ 2) ^ 2 < t ^ 2 * 1 := by gcongr
    nlinarith [sq_nonneg (h * t)]
  have same : t = s → h ^ 2 = 1 / 3 := by
    rintro rfl
    exfalso
    rcases e with e | e <;> nlinarith
  rcases F with ⟨-, e1, -⟩ | ⟨-, e1, e2, -⟩ | ⟨-, e1, e2, -⟩ | ⟨-, e1, e2⟩ | ⟨-, e1, -⟩
  · exact same e1
  · exact bg t0 s0 e1 e2 e
  · exact bg s0 t0 (by rw [mul_comm s t]; exact e1) (by rw [mul_comm s t]; exact e2) e.symm
  · rcases e with e | e
    · exact (ag t0 s0 e1 e2 e).elim
    · exact (ag s0 t0 (by rw [mul_comm s t]; exact e1) (by rw [mul_comm s t, add_comm]; exact e2) e).elim
  · exact same e1

theorem forms_occur : FormsOccur := by
  intro h g t s S h0 g0 one t0 s0 F ne
  obtain ⟨a, b, -⟩ := form_corner h0 g0 one t0 s0 (fun e => ne (exception h0 g0 one t0 s0 F (.inl e)))
    (fun e => ne (exception h0 g0 one t0 s0 F (.inr e))) F
  exact ⟨a, b⟩

lemma root_unique {r r' : ℝ} (h : IsRoot r) (h' : IsRoot r') : r = r' := by
  obtain ⟨a, b⟩ := h
  obtain ⟨a', b'⟩ := h'
  have : (r - r') * (r ^ 2 + r * r' + r' ^ 2 + 1) = 0 := by linear_combination b - b'
  have := (mul_eq_zero.1 this).resolve_right (by positivity)
  linarith

theorem three_unique : ThreeUnique := by
  intro V V' x X Y Z x' X' Y' Z' C C' h3 h3'
  obtain ⟨ρ, σ, τ, hρ, hσ, hτ, L⟩ := C.labelled
  obtain ⟨ρ', σ', τ', hρ', hσ', hτ', L'⟩ := C'.labelled
  obtain ⟨r, hr, -, φ, hφ⟩ := L.three (by rwa [card_comp])
  obtain ⟨r', hr', -, φ', hφ'⟩ := L'.three (by rwa [card_comp])
  obtain rfl := root_unique hr hr'
  have cmp : ∀ {a b : Equiv.Perm (Fin 5)}, Renumbers a → Renumbers b → Renumbers (a * b⁻¹) := by
    decide +kernel
  refine ⟨ρ * ρ'⁻¹, σ * σ'⁻¹, τ * τ'⁻¹, cmp hρ hρ', cmp hσ hσ', cmp hτ hτ', φ.trans φ'.symm, ?_⟩
  have go : ∀ v v' : E, ∀ u : E, (∃ c : ℝ, c ≠ 0 ∧ φ v = c • u) → (∃ c : ℝ, c ≠ 0 ∧ φ' v' = c • u) →
      ∃ c : ℝ, c ≠ 0 ∧ (φ.trans φ'.symm) v = c • v' := by
    rintro v v' u ⟨c, c0, e⟩ ⟨d, d0, e'⟩
    refine ⟨c * d⁻¹, mul_ne_zero c0 (inv_ne_zero d0), ?_⟩
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_eq, map_smul, e', e, smul_smul,
      mul_assoc, inv_mul_cancel₀ d0, mul_one]
  intro k i
  fin_cases k
  · exact go _ _ _ (hφ 0 (ρ'⁻¹ i)) (by simpa using hφ' 0 (ρ'⁻¹ i))
  · exact go _ _ _ (hφ 1 (σ'⁻¹ i)) (by simpa using hφ' 1 (σ'⁻¹ i))
  · exact go _ _ _ (hφ 2 (τ'⁻¹ i)) (by simpa using hφ' 2 (τ'⁻¹ i))

lemma root_exists : ∃ r : ℝ, IsRoot r := by
  have hc : ContinuousOn (fun r : ℝ => r ^ 3 + r) (Set.Icc 0 1) := by fun_prop
  obtain ⟨r, ⟨a, b⟩, e⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hc
    (show (1 : ℝ) ∈ Set.Icc _ _ by norm_num)
  refine ⟨r, lt_of_le_of_ne a ?_, e⟩
  rintro rfl
  norm_num at e

theorem rigid_exists : RigidExists := by
  obtain ⟨r, hr⟩ := root_exists
  obtain ⟨r0, er⟩ := id hr
  have r1 : r < 1 := by have := pow_pos r0 3; linarith
  have r4 : r ^ 4 < 1 := pow_lt_one₀ r0.le r1 (by decide)
  have g0 : 0 < √(1 - r ^ 4) := Real.sqrt_pos.2 (by linarith)
  have one : (r ^ 2) ^ 2 + √(1 - r ^ 4) ^ 2 = 1 := by rw [Real.sq_sqrt (by linarith)]; ring
  have t0 : 0 < √r := Real.sqrt_pos.2 r0
  have h0 : 0 < r ^ 2 := by positivity
  have h1 : r ^ 2 < 1 := pow_lt_one₀ r0.le r1 (by decide)
  have tt : √r * √r = r := Real.mul_self_sqrt r0.le
  have ne : √r ≠ r ^ 2 * √r := fun e => by nlinarith
  have P : Params (r ^ 2) √(1 - r ^ 4) √r √r := ⟨h0, g0, one, t0, t0.ne', by positivity,
    fun e => ne (by linarith), fun e => ne (by linarith)⟩
  have F : IsForm (r ^ 2) √(1 - r ^ 4) √r √r {(2, 3), (3, 2), (4, 4)} :=
    .inr (.inr (.inr (.inr ⟨rfl, rfl, by rw [tt], by rw [tt]; exact er⟩)))
  obtain ⟨S', m, sub, hz⟩ := zeros P t0 F
  have eS : S' = [(2, 3), (3, 2), (4, 4)] := by
    revert sub; revert S'
    have : ∀ S' ∈ ([[(2, 3), (3, 2)], [(2, 3), (4, 4)], [(3, 2), (4, 4)],
      [(2, 2), (4, 4)], [(2, 3), (3, 2), (4, 4)]] : List (List (Fin 5 × Fin 5))),
      ({(2, 3), (3, 2), (4, 4)} : Finset _) ⊆ S'.toFinset → S' = [(2, 3), (3, 2), (4, 4)] := by decide
    exact fun S' m _ sub => this S' m sub
  subst eS
  have pat := pattern h0 g0 one t0 t0 hz
  obtain ⟨c1, c2⟩ := corner_of pat (sys_ne_zero h0 g0 one) (fine_all _ m)
  refine ⟨r, hr, c1, ?_, ?_⟩
  · exact (congrArg Finset.card c2).trans (by decide)
  · have : (Finset.univ.filter fun p : (Fin 3 × Fin 5) × (Fin 3 × Fin 5) =>
        Orth (fun p : Fin 3 × Fin 5 => rigid r p.1 p.2) p.1 p.2) =
        Finset.univ.filter fun p => adj [(2, 3), (3, 2), (4, 4)] p.1 p.2 = true :=
      Finset.filter_congr fun p _ => pat p.1 p.2
    rw [this]; decide +kernel

lemma pairCost_comp {V : Type} {x : V → E} (P Q : Fin 5 → V) {ρ σ : Equiv.Perm (Fin 5)}
    (hρ : Renumbers ρ) (hσ : Renumbers σ) (e : Fin 5 × Fin 5) :
    pairCost x (P ∘ ρ) (Q ∘ σ) e = pairCost x P Q (ρ.prodCongr σ e) := by
  have h : ∀ {W : Fin 5 → V} {ρ : Equiv.Perm (Fin 5)}, Renumbers ρ → ∀ i w,
      endCost x (W ∘ ρ) i w = endCost x W (ρ i) w := by
    intro W ρ hρ i w
    have : ρ i = 0 ↔ i = 0 := by
      conv_lhs => rw [← hρ.1]
      exact ρ.injective.eq_iff
    simp only [endCost, Function.comp, hρ.2, this]
  obtain ⟨i, j⟩ := e
  simp only [pairCost, h hρ, h hσ]; rfl

lemma sum_comp {V : Type} {x : V → E} (P Q : Fin 5 → V) {ρ σ : Equiv.Perm (Fin 5)}
    (hρ : Renumbers ρ) (hσ : Renumbers σ) :
    ∑ e ∈ extraPairs x (P ∘ ρ) (Q ∘ σ), pairCost x (P ∘ ρ) (Q ∘ σ) e =
      ∑ e ∈ extraPairs x P Q, pairCost x P Q e :=
  Finset.sum_equiv (ρ.prodCongr σ) (extraPairs_comp P Q ρ σ) fun e _ => pairCost_comp P Q hρ hσ e

theorem cost_bound : CostBound := by
  intro V x X Y Z C p hp q hq hpq
  obtain ⟨ρ, σ, τ, hρ, hσ, hτ, L⟩ := C.labelled
  obtain ⟨p, rfl⟩ := (σ.prodCongr τ).surjective p
  obtain ⟨q, rfl⟩ := (σ.prodCongr τ).surjective q
  rw [← extraPairs_comp] at hp hq
  have := L.cost (mem_extra.1 hp).1 (mem_extra.1 hq).1 (fun e => hpq (by rw [e]))
  rwa [sum_comp X Y hρ hσ, sum_comp X Z hρ hτ, pairCost_comp Y Z hσ hτ, pairCost_comp Y Z hσ hτ] at this

end RigidCorner
