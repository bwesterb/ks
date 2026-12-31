import ThreeContacts.Vec

/-!
# A loose base has at most two placements

`w 0, w 1, w 2` lie on three different rays, the base `f` has `f i ⟂ w i`.  The ray of `f 0` lies in
the plane `(w 0)^⊥` and satisfies the quadratic equation
`(w 1 · w 2) (x · x) = (x · w 1) (x · w 2)`; this is not an identity on that plane, so there are at most
two such rays, and each of them leaves one possibility for `f 1` and `f 2`.
-/

open Matrix

namespace ThreeContacts

section Field
variable {K : Type*} [Field K]

/-- A placement over any field: no vector of the base is orthogonal to itself. -/
structure GPlacement (w f : Fin 3 → Fin 3 → K) : Prop where
  aniso : ∀ i, f i ⬝ᵥ f i ≠ 0
  base : ∀ i j, i ≠ j → f i ⬝ᵥ f j = 0
  contact : ∀ i, f i ⬝ᵥ w i = 0

variable {w f g h : Fin 3 → Fin 3 → K}

theorem GPlacement.ne_zero (hf : GPlacement w f) (i : Fin 3) : f i ≠ 0 := fun e =>
  hf.aniso i (by simp [e])

theorem GPlacement.cross_ne (hf : GPlacement w f) {i j : Fin 3} (hij : i ≠ j) :
    f i ⨯₃ f j ≠ 0 := fun e => by
  obtain ⟨r, hr⟩ := of_cross (hf.ne_zero i) e
  have := hf.base i j hij
  rw [hr, dotProduct_smul, smul_eq_mul] at this
  rcases mul_eq_zero.1 this with rfl | h
  · exact hf.ne_zero j (by simpa using hr)
  · exact hf.aniso i h

/-- The quadratic equation for the first ray. -/
theorem GPlacement.quad (hf : GPlacement w f) :
    (w 1 ⬝ᵥ w 2) * (f 0 ⬝ᵥ f 0) = (f 0 ⬝ᵥ w 1) * (f 0 ⬝ᵥ w 2) := by
  have b01 := hf.base 0 1 (by decide)
  have b10 := hf.base 1 0 (by decide)
  have b02 := hf.base 0 2 (by decide)
  have b20 := hf.base 2 0 (by decide)
  have b12 := hf.base 1 2 (by decide)
  have b21 := hf.base 2 1 (by decide)
  obtain ⟨α, β, h1⟩ := comb (hf.cross_ne (i := 0) (j := 2) (by decide)) (hf.ne_zero 1) b01 b21
    (by rw [dotProduct_comm]; exact hf.contact 1)
  obtain ⟨γ, δ, h2⟩ := comb (hf.cross_ne (i := 0) (j := 1) (by decide)) (hf.ne_zero 2) b02 b12
    (by rw [dotProduct_comm]; exact hf.contact 2)
  rw [h1, h2]
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, b01, b02, b20, b21,
    smul_eq_mul]
  ring

/-- The first ray determines the other two. -/
theorem GPlacement.unique (h12 : w 1 ⨯₃ w 2 ≠ 0) (hf : GPlacement w f) (hg : GPlacement w g)
    (e : f 0 ⨯₃ g 0 = 0) : ∀ i, f i ⨯₃ g i = 0 := by
  obtain ⟨r, hr⟩ := of_cross (hf.ne_zero 0) e
  have r0 : r ≠ 0 := by rintro rfl; exact hg.ne_zero 0 (by simpa using hr)
  have hg0 : ∀ j, j ≠ 0 → g j ⬝ᵥ f 0 = 0 := fun j hj => by
    have := hg.base j 0 hj
    rw [hr, dotProduct_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left r0
  have step : ∀ i j : Fin 3, i ≠ 0 → j ≠ 0 → i ≠ j → f 0 ⨯₃ w i ≠ 0 →
      f i ⨯₃ g i = 0 ∧ f j ⨯₃ g j = 0 := fun i j hi hj hij hc => by
    have h1 : f i ⨯₃ g i = 0 := perp2' hc (hf.base i 0 hi) (hf.contact i) (hg0 i hi) (hg.contact i)
    refine ⟨h1, perp2' (hf.cross_ne hi) (hf.base j i hij.symm) (hf.base j 0 hj) ?_ (hg0 j hj)⟩
    obtain ⟨s, hs⟩ := of_cross (hf.ne_zero i) h1
    have s0 : s ≠ 0 := by rintro rfl; exact hg.ne_zero i (by simpa using hs)
    have := hg.base j i hij.symm
    rw [hs, dotProduct_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left s0
  have H : f 0 ⨯₃ w 1 ≠ 0 ∨ f 0 ⨯₃ w 2 ≠ 0 := by
    by_contra H
    push Not at H
    obtain ⟨a, ha⟩ := of_cross (hf.ne_zero 0) H.1
    obtain ⟨b, hb⟩ := of_cross (hf.ne_zero 0) H.2
    exact h12 (by rw [ha, hb]; simp)
  rcases H with H | H
  · obtain ⟨p, q⟩ := step 1 2 (by decide) (by decide) (by decide) H
    intro i; fin_cases i <;> assumption
  · obtain ⟨p, q⟩ := step 2 1 (by decide) (by decide) (by decide) H
    intro i; fin_cases i <;> assumption

/-- **At most two placements**, over any field of characteristic not 2. -/
theorem at_most_two_field (two : (2 : K) ≠ 0) (h01 : (w 0 ⨯₃ w 1) ⬝ᵥ (w 0 ⨯₃ w 1) ≠ 0)
    (h02 : w 0 ⨯₃ w 2 ≠ 0) (h12 : w 1 ⨯₃ w 2 ≠ 0)
    (hf : GPlacement w f) (hg : GPlacement w g) (hh : GPlacement w h) :
    (∀ i, f i ⨯₃ g i = 0) ∨ (∀ i, f i ⨯₃ h i = 0) ∨ ∀ i, g i ⨯₃ h i = 0 := by
  by_contra H
  push Not at H
  obtain ⟨H1, H2, H3⟩ := H
  have fg : f 0 ⨯₃ g 0 ≠ 0 := fun e => by
    obtain ⟨i, hi⟩ := H1; exact hi (hf.unique h12 hg e i)
  have fh : f 0 ⨯₃ h 0 ≠ 0 := fun e => by
    obtain ⟨i, hi⟩ := H2; exact hi (hf.unique h12 hh e i)
  have gh : g 0 ⨯₃ h 0 ≠ 0 := fun e => by
    obtain ⟨i, hi⟩ := H3; exact hi (hg.unique h12 hh e i)
  have w01 : w 0 ⨯₃ w 1 ≠ 0 := fun e => h01 (by simp [e])
  have w0 : w 0 ≠ 0 := by intro e; simp [e] at w01
  have cf := hf.contact 0
  have cg := hg.contact 0
  have qf := hf.quad
  have qg := hg.quad
  have qh := hh.quad
  obtain ⟨r, s, hrs⟩ := comb fg w0 cf cg (hh.contact 0)
  have r0 : r ≠ 0 := by rintro rfl; exact gh (by rw [hrs]; simp)
  have s0 : s ≠ 0 := by rintro rfl; exact fh (by rw [hrs]; simp)
  have sy := dotProduct_comm (g 0) (f 0)
  -- the polar form vanishes too
  have pol : 2 * ((w 1 ⬝ᵥ w 2) * (f 0 ⬝ᵥ g 0)) =
      (f 0 ⬝ᵥ w 1) * (g 0 ⬝ᵥ w 2) + (g 0 ⬝ᵥ w 1) * (f 0 ⬝ᵥ w 2) := by
    rw [hrs] at qh
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, sy]
      at qh
    have : r * s ≠ 0 := mul_ne_zero r0 s0
    refine mul_left_cancel₀ this ?_
    linear_combination qh - r ^ 2 * qf - s ^ 2 * qg
  -- so the form is zero on the plane; look at `w 0 × w 1`
  obtain ⟨x, y, hxy⟩ := comb fg w0 cf cg (u := w 0 ⨯₃ w 1)
    (by rw [dotProduct_comm]; exact dot_self_cross _ _)
  have hn : (w 0 ⨯₃ w 1) ⬝ᵥ w 1 = 0 := by rw [dotProduct_comm]; exact dot_cross_self _ _
  have w12 : w 1 ⬝ᵥ w 2 = 0 := by
    refine (mul_eq_zero.1 (?_ : (w 1 ⬝ᵥ w 2) * ((w 0 ⨯₃ w 1) ⬝ᵥ (w 0 ⨯₃ w 1)) = 0)).resolve_right h01
    have : (w 1 ⬝ᵥ w 2) * ((w 0 ⨯₃ w 1) ⬝ᵥ (w 0 ⨯₃ w 1)) =
        ((w 0 ⨯₃ w 1) ⬝ᵥ w 1) * ((w 0 ⨯₃ w 1) ⬝ᵥ w 2) := by
      rw [hxy]
      simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, sy]
      linear_combination x ^ 2 * qf + y ^ 2 * qg + x * y * pol
    rw [this, hn, zero_mul]
  rw [w12] at qf qg pol
  simp only [zero_mul, mul_zero] at qf qg pol
  -- `w 1` or `w 2` would be orthogonal to the whole plane `(w 0)^⊥`
  have bad : ∀ j, w 0 ⨯₃ w j ≠ 0 → f 0 ⬝ᵥ w j = 0 → g 0 ⬝ᵥ w j = 0 → False := fun j hj p q => by
    refine hj (perp2' fg ?_ ?_ ?_ ?_)
    · rw [dotProduct_comm]; exact cf
    · rw [dotProduct_comm]; exact cg
    · rw [dotProduct_comm]; exact p
    · rw [dotProduct_comm]; exact q
  rcases mul_eq_zero.1 qf.symm with p | p <;> rcases mul_eq_zero.1 qg.symm with q | q
  · exact bad 1 w01 p q
  · rw [p, zero_mul, zero_add] at pol
    rcases mul_eq_zero.1 pol.symm with t | t
    · exact bad 1 w01 p t
    · exact bad 2 h02 t q
  · rw [p, mul_zero, add_zero] at pol
    rcases mul_eq_zero.1 pol.symm with t | t
    · exact bad 1 w01 t q
    · exact bad 2 h02 p t
  · exact bad 2 h02 p q

end Field

/-! ### The real case -/

theorem self_ne {v : Fin 3 → ℝ} (h : v ≠ 0) : v ⬝ᵥ v ≠ 0 := fun e => h (dotProduct_self_eq_zero.1 e)

theorem Different.cross {v w : Fin 3 → ℝ} (h : Different v w) : v ⨯₃ w ≠ 0 := fun e => by
  obtain ⟨r, hr⟩ := of_cross h.1 e; exact h.2.2 r hr

theorem same_of_cross {v w : Fin 3 → ℝ} (hv : v ≠ 0) (hw : w ≠ 0) (h : v ⨯₃ w = 0) : Same v w := by
  obtain ⟨r, hr⟩ := of_cross hv h
  exact ⟨r, by rintro rfl; exact hw (by simpa using hr), hr⟩

theorem IsPlacement.gen {w f : Fin 3 → Fin 3 → ℝ} (h : IsPlacement w f) : GPlacement w f :=
  ⟨fun i => self_ne (h.ne_zero i), h.base, h.contact⟩

/-- **A loose base has at most two placements.**  Let `w 0, w 1, w 2` be nonzero vectors on three
different rays.  Of any three bases `f, g, h` with `f i ⟂ w i`, `g i ⟂ w i`, `h i ⟂ w i` for all `i`, two
consist of the same rays, label by label.  (The rays of the base may coincide with blockers.) -/
theorem loose_base {w f g h : Fin 3 → Fin 3 → ℝ} (hw : ∀ i j, i ≠ j → Different (w i) (w j))
    (hf : IsPlacement w f) (hg : IsPlacement w g) (hh : IsPlacement w h) :
    (∀ i, Same (f i) (g i)) ∨ (∀ i, Same (f i) (h i)) ∨ ∀ i, Same (g i) (h i) := by
  rcases at_most_two_field two_ne_zero (self_ne (hw 0 1 (by decide)).cross)
    (hw 0 2 (by decide)).cross (hw 1 2 (by decide)).cross hf.gen hg.gen hh.gen with H | H | H
  · exact .inl fun i => same_of_cross (hf.ne_zero i) (hg.ne_zero i) (H i)
  · exact .inr (.inl fun i => same_of_cross (hf.ne_zero i) (hh.ne_zero i) (H i))
  · exact .inr (.inr fun i => same_of_cross (hg.ne_zero i) (hh.ne_zero i) (H i))

theorem rays_eq {f g : Fin 3 → Fin 3 → ℝ} (h : ∀ i, Same (f i) (g i)) : rays f = rays g := by
  funext i
  obtain ⟨r, hr, e⟩ := h i
  simp only [rays, e]
  exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 r hr) _).symm

/-- The same as a count: at most two labelled triples of rays. -/
theorem loose_base_card {w : Fin 3 → Fin 3 → ℝ} (hw : ∀ i j, i ≠ j → Different (w i) (w j)) :
    (rays '' {f | IsPlacement w f}).encard ≤ 2 := by
  by_contra H
  push Not at H
  have H' : (3 : ℕ∞) ≤ _ := Order.add_one_le_of_lt H
  obtain ⟨t, ht, ht3⟩ := Set.exists_subset_encard_eq H'
  obtain ⟨x, y, z, a, b, c, rfl⟩ := Set.encard_eq_three.1 ht3
  obtain ⟨f, hf, rfl⟩ := ht (by simp : x ∈ _)
  obtain ⟨g, hg, rfl⟩ := ht (by simp : y ∈ _)
  obtain ⟨h, hh, rfl⟩ := ht (by simp : z ∈ _)
  rcases loose_base hw hf hg hh with E | E | E
  · exact a (rays_eq E)
  · exact b (rays_eq E)
  · exact c (rays_eq E)

end ThreeContacts
