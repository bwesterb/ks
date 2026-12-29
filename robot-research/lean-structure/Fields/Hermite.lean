import Fields.Lattice

/-! # Hermite: a positive definite ternary lattice of determinant 1 has an orthonormal basis -/

namespace Fields

/-- Reduction of a positive binary form, applied to anything that the elementary steps preserve. -/
theorem binary_reduce (P : ℤ → ℤ → ℤ → Prop) (d : ℤ)
    (swap : ∀ A C G, P A C G → P C A G) (add : ∀ A C G k, P A C G → P A (C + 2 * k * G + k ^ 2 * A) (G + k * A))
    (pos : ∀ A C G, P A C G → 0 < A ∧ A * C - G ^ 2 = d) :
    ∀ (n : ℕ) (A C G : ℤ), A.toNat = n → P A C G → ∃ A C G, P A C G ∧ 3 * A ^ 2 ≤ 4 * d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A C G hn H
    obtain ⟨hA, hd⟩ := pos _ _ _ H
    obtain ⟨k, h1, h2⟩ : ∃ k : ℤ, -A ≤ 2 * (G + k * A) ∧ 2 * (G + k * A) ≤ A := by
      refine ⟨-((2 * G + A) / (2 * A)), ?_, ?_⟩
      · have := Int.ediv_mul_le (2 * G + A) (b := 2 * A) (by omega); nlinarith
      · have := Int.lt_ediv_add_one_mul_self (2 * G + A) (b := 2 * A) (by omega); nlinarith
    have H2 := add _ _ _ k H
    obtain ⟨-, hd2⟩ := pos _ _ _ H2
    have H3 := swap _ _ _ H2
    obtain ⟨hC, -⟩ := pos _ _ _ H3
    generalize C + 2 * k * G + k ^ 2 * A = C' at *
    generalize G + k * A = G' at *
    by_cases h : A ≤ C'
    · exact ⟨A, C', G', H2, by nlinarith⟩
    · exact ih C'.toNat (by omega) C' A G' rfl H3

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : LinearMap.BilinForm ℚ V}

theorem Fr.pos (hs : ∀ u v, B u v = B v u) (hpos : ∀ v, v ≠ 0 → 0 < B v v) {a b c f g h : ℤ} (H : Fr B a b c f g h)
    (hd : dt a b c f g h = 1) : 0 < a ∧ 0 < a * b - f ^ 2 := by
  obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6⟩ := H
  have hu : u ≠ 0 := by
    rintro rfl
    have ha : a = 0 := by have : (a : ℚ) = 0 := by rw [← h1]; simp
                          exact_mod_cast this
    have hf : f = 0 := by have : (f : ℚ) = 0 := by rw [← h4]; simp
                          exact_mod_cast this
    have hh : h = 0 := by have : (h : ℚ) = 0 := by rw [← h6]; simp
                          exact_mod_cast this
    simp [dt, ha, hf, hh] at hd
  have ha : 0 < a := by have := hpos u hu; rw [h1] at this; exact_mod_cast this
  refine ⟨ha, ?_⟩
  have h0 : 0 ≤ (a : ℚ) * (a * b - f ^ 2) := by
    have e : (a : ℚ) * (a * b - f ^ 2)
        = B ((a : ℚ) • v - (f : ℚ) • u) ((a : ℚ) • v - (f : ℚ) • u) := by
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hs v u, h1, h2, h4]; ring
    rw [e]
    by_cases hz : (a : ℚ) • v - (f : ℚ) • u = 0
    · rw [hz]; simp
    · exact (hpos _ hz).le
  have h0' : 0 ≤ a * b - f ^ 2 := by
    have : 0 ≤ a * (a * b - f ^ 2) := by exact_mod_cast h0
    exact nonneg_of_mul_nonneg_right this ha
  rcases h0'.lt_or_eq with h' | h'
  · exact h'
  · have : a * dt a b c f g h = (a * b - f ^ 2) * (a * c - h ^ 2) - (a * g - f * h) ^ 2 := by
      unfold dt; ring
    rw [← h', hd] at this
    nlinarith [sq_nonneg (a * g - f * h)]

theorem orthonormal (hs : ∀ u v, B u v = B v u) (hpos : ∀ v, v ≠ 0 → 0 < B v v) :
    ∀ (n : ℕ) (a b c f g h : ℤ), a.toNat = n → Fr B a b c f g h → dt a b c f g h = 1 →
      Fr B 1 1 1 0 0 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c f g h hn H hd
    have ha := (H.pos hs hpos hd).1
    -- reduce the projection to the plane orthogonal to the first vector
    let P : ℤ → ℤ → ℤ → Prop := fun X Y Z => ∃ b c f g h, Fr B a b c f g h ∧ dt a b c f g h = 1 ∧
      X = a * b - f ^ 2 ∧ Y = a * c - h ^ 2 ∧ Z = a * g - f * h
    obtain ⟨X, Y, Z, ⟨b, c, f, g, h, H, hd, rfl, rfl, rfl⟩, hX⟩ :=
      binary_reduce P a
      (by rintro _ _ _ ⟨b, c, f, g, h, H, hd, rfl, rfl, rfl⟩
          exact ⟨c, b, h, g, f, H.swap12 hs, by rw [← hd]; unfold dt; ring, rfl, rfl, by ring⟩)
      (by rintro _ _ _ k ⟨b, c, f, g, h, H, hd, rfl, rfl, rfl⟩
          have H2 := (((((H.swap12 hs).swap01 hs).add hs 0 k)).swap01 hs).swap12 hs
          exact ⟨_, _, _, _, _, H2, by rw [← hd]; unfold dt; ring, by ring, by ring, by ring⟩)
      (by rintro _ _ _ ⟨b, c, f, g, h, H, hd, rfl, rfl, rfl⟩
          refine ⟨(H.pos hs hpos hd).2, ?_⟩
          have : a * dt a b c f g h = (a * b - f ^ 2) * (a * c - h ^ 2) - (a * g - f * h) ^ 2 := by
            unfold dt; ring
          rw [← this, hd, mul_one])
      _ _ _ _ rfl ⟨b, c, f, g, h, H, hd, rfl, rfl, rfl⟩
    have hX0 := (H.pos hs hpos hd).2
    obtain ⟨k, h1, h2⟩ : ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a := by
      refine ⟨-((2 * f + a) / (2 * a)), ?_, ?_⟩
      · have := Int.ediv_mul_le (2 * f + a) (b := 2 * a) (by omega); nlinarith
      · have := Int.lt_ediv_add_one_mul_self (2 * f + a) (b := 2 * a) (by omega); nlinarith
    have H2 := (H.swap01 hs).add hs k 0
    have hd2 : dt (b + 2 * k * f + 2 * 0 * g + k ^ 2 * a + 2 * k * 0 * h + 0 ^ 2 * c) a c
        (f + k * a + 0 * h) h (g + k * h + 0 * c) = 1 := by rw [← hd]; unfold dt; ring
    have hb := (H2.pos hs hpos hd2).1
    have hX' : a * (b + 2 * k * f + 2 * 0 * g + k ^ 2 * a + 2 * k * 0 * h + 0 ^ 2 * c)
        = (a * b - f ^ 2) + (f + k * a) ^ 2 := by ring
    by_cases ha2 : 2 ≤ a
    · refine ih _ ?_ _ _ _ _ _ _ rfl H2 hd2
      have : b + 2 * k * f + 2 * 0 * g + k ^ 2 * a + 2 * k * 0 * h + 0 ^ 2 * c < a := by
        generalize b + 2 * k * f + 2 * 0 * g + k ^ 2 * a + 2 * k * 0 * h + 0 ^ 2 * c = b' at *
        generalize a * b - f ^ 2 = X at *
        generalize f + k * a = f' at *
        by_contra hlt
        have h4 : 4 * f' ^ 2 ≤ a ^ 2 := by nlinarith
        have h5 : a * a ≤ a * b' := mul_le_mul_of_nonneg_left (by omega) ha.le
        have h6 : 3 * a ^ 2 ≤ 4 * X := by nlinarith
        have h7 : a ≤ X := by nlinarith
        nlinarith
      omega
    · have ha1 : a = 1 := by omega
      subst ha1
      have e1 : b - f ^ 2 = 1 := by nlinarith
      -- clear the first row
      have H3 := (H.swap01 hs).add hs (-f) 0
      have H4 := ((H3.swap01 hs).swap12 hs).swap01 hs
      have H5 := H4.add hs (-h) (-(g - f * h))
      have H6 := (H5.swap01 hs).swap12 hs
      have hd' : c - h ^ 2 - (g - f * h) ^ 2 = 1 := by
        rw [← hd]; unfold dt; linear_combination (c - h ^ 2) * (-e1)
      convert H6 using 1
      · linear_combination -e1
      · linear_combination -hd' + (g - f * h) ^ 2 * (-e1)
      · ring
      · linear_combination (g - f * h) * e1
      · ring

end Fields
