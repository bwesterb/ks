import Fields.Lattice
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Descent at one prime -/

namespace Fields

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : LinearMap.BilinForm ℚ V}

theorem spans (hs : ∀ u v, B u v = B v u) (h3 : Module.finrank ℚ V = 3) {a b c f g h : ℤ} {u v w : V}
    (h1 : B u u = a) (h2 : B v v = b) (h3' : B w w = c) (h4 : B u v = f) (h5 : B v w = g)
    (h6 : B u w = h) (hd : dt a b c f g h ≠ 0) (x : V) :
    ∃ i j k : ℚ, x = i • u + j • v + k • w := by
  have li : LinearIndependent ℚ ![u, v, w] := by
    rw [Fintype.linearIndependent_iff]
    intro r hr
    have hr' : r 0 • u + r 1 • v + r 2 • w = 0 := by simpa [Fin.sum_univ_three] using hr
    have e1 : B u (r 0 • u + r 1 • v + r 2 • w) = 0 := by rw [hr', map_zero]
    have e2 : B v (r 0 • u + r 1 • v + r 2 • w) = 0 := by rw [hr', map_zero]
    have e3 : B w (r 0 • u + r 1 • v + r 2 • w) = 0 := by rw [hr', map_zero]
    simp only [map_add, map_smul, smul_eq_mul, hs v u, hs w u, hs w v, h1, h2, h3', h4, h5, h6]
      at e1 e2 e3
    have hM : !![(a : ℚ), f, h; f, b, g; h, g, c].det ≠ 0 := by
      have : ((dt a b c f g h : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hd
      rw [Matrix.det_fin_three]; simp [dt] at this ⊢
      intro h0; apply this; linear_combination h0
    have : r = 0 := by
      by_contra hne
      apply hM
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨r, hne, ?_⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · linear_combination e1
      · linear_combination e2
      · linear_combination e3
    intro i; rw [this]; rfl
  let bs := basisOfLinearIndependentOfCardEqFinrank li (by simp [h3])
  refine ⟨bs.repr x 0, bs.repr x 1, bs.repr x 2, ?_⟩
  have := bs.sum_repr x
  simpa [Fin.sum_univ_three, bs] using this.symm

/-- Clear denominators and common factors. -/
theorem primitive (p : ℕ) [hp : Fact p.Prime] (i j k : ℚ) (hne : ¬(i = 0 ∧ j = 0 ∧ k = 0)) :
    ∃ (t : ℚ) (i' j' k' : ℤ), t ≠ 0 ∧ t * i = i' ∧ t * j = j' ∧ t * k = k' ∧
      ¬((p : ℤ) ∣ i' ∧ (p : ℤ) ∣ j' ∧ (p : ℤ) ∣ k') := by
  let N : ℚ := i.den * j.den * k.den
  have hN : N ≠ 0 := by simp [N]
  let i1 : ℤ := i.num * j.den * k.den
  let j1 : ℤ := j.num * i.den * k.den
  let k1 : ℤ := k.num * i.den * j.den
  have ei : N * i = i1 := by
    simp only [N, i1]; push_cast; nth_rw 2 [← Rat.num_div_den i]; field_simp
  have ej : N * j = j1 := by
    simp only [N, j1]; push_cast; nth_rw 2 [← Rat.num_div_den j]; field_simp
  have ek : N * k = k1 := by
    simp only [N, k1]; push_cast; nth_rw 2 [← Rat.num_div_den k]; field_simp
  let G : ℤ := gcd i1 (gcd j1 k1)
  have hG : G ≠ 0 := by
    intro h0
    obtain ⟨h1, h2⟩ := (gcd_eq_zero_iff _ _).1 h0
    obtain ⟨h2, h3⟩ := (gcd_eq_zero_iff _ _).1 h2
    apply hne
    refine ⟨?_, ?_, ?_⟩
    · have := ei; rw [h1] at this; simpa [hN] using this
    · have := ej; rw [h2] at this; simpa [hN] using this
    · have := ek; rw [h3] at this; simpa [hN] using this
  obtain ⟨i2, hi⟩ : G ∣ i1 := gcd_dvd_left _ _
  obtain ⟨j2, hj⟩ : G ∣ j1 := (gcd_dvd_right _ _).trans (gcd_dvd_left _ _)
  obtain ⟨k2, hk⟩ : G ∣ k1 := (gcd_dvd_right _ _).trans (gcd_dvd_right _ _)
  have hG' : (G : ℚ) ≠ 0 := by exact_mod_cast hG
  refine ⟨N / G, i2, j2, k2, div_ne_zero hN hG', ?_, ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, ei, hi]; push_cast; field_simp
  · rw [div_mul_eq_mul_div, ej, hj]; push_cast; field_simp
  · rw [div_mul_eq_mul_div, ek, hk]; push_cast; field_simp
  · rintro ⟨h1, h2, h3⟩
    have : G * p ∣ G := dvd_gcd (hi ▸ mul_dvd_mul_left G h1)
      (dvd_gcd (hj ▸ mul_dvd_mul_left G h2) (hk ▸ mul_dvd_mul_left G h3))
    have h1 : (p : ℤ) ∣ 1 := (mul_dvd_mul_iff_left hG).1 (by simpa using this)
    exact hp.out.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1)

theorem val_scale (p : ℕ) [Fact p.Prime] (x : V) (t : ℚ) (ht : t ≠ 0)
    (hx : B x x ≠ 0) (he : Even (padicValRat p (B x x))) :
    Even (padicValRat p (B (t • x) (t • x))) := by
  have : B (t • x) (t • x) = t * t * B x x := by simp; ring
  rw [this, padicValRat.mul (mul_ne_zero ht ht) hx, padicValRat.mul ht ht]
  exact (Even.add_self _).add he

/-- Even order forces the third coordinate to be prime to `p`. -/
theorem third_coord (p : ℕ) [hp : Fact p.Prime] (hs : ∀ u v, B u v = B v u)
    {a b c f g h : ℤ} {u v w : V}
    (h1 : B u u = (p * a : ℤ)) (h2 : B v v = (p * b : ℤ)) (h3 : B w w = c) (h4 : B u v = (p * f : ℤ))
    (h5 : B v w = (p * g : ℤ)) (h6 : B u w = (p * h : ℤ))
    (hQ : ∀ s t : ℤ, (p : ℤ) ∣ a * s ^ 2 + 2 * f * s * t + b * t ^ 2 → (p : ℤ) ∣ s ∧ (p : ℤ) ∣ t)
    (i j k : ℤ) (hn : ¬((p : ℤ) ∣ i ∧ (p : ℤ) ∣ j ∧ (p : ℤ) ∣ k)) (x : V)
    (hx : x = (i : ℚ) • u + (j : ℚ) • v + (k : ℚ) • w)
    (he : Even (padicValRat p (B x x))) : ¬(p : ℤ) ∣ k := by
  rintro ⟨k', rfl⟩
  have hm : ¬(p : ℤ) ∣ a * i ^ 2 + 2 * f * i * j + b * j ^ 2 := fun h =>
    hn ⟨(hQ _ _ h).1, (hQ _ _ h).2, ⟨k', rfl⟩⟩
  have e : B x x = ((p : ℤ) * ((a * i ^ 2 + 2 * f * i * j + b * j ^ 2)
      + p * (2 * k' * (h * i + g * j) + k' ^ 2 * c)) : ℤ) := by
    rw [hx]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hs v u, hs w u, hs w v, h1, h2, h3, h4, h5, h6]
    push_cast; ring
  have hm' : ¬(p : ℤ) ∣ (a * i ^ 2 + 2 * f * i * j + b * j ^ 2)
      + p * (2 * k' * (h * i + g * j) + k' ^ 2 * c) := by
    rwa [Int.dvd_add_left (Dvd.intro _ rfl)]
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hm0 : (a * i ^ 2 + 2 * f * i * j + b * j ^ 2)
      + p * (2 * k' * (h * i + g * j) + k' ^ 2 * c) ≠ 0 := fun h0 => hm' (by rw [h0]; exact dvd_zero _)
  rw [e, padicValRat.of_int, padicValInt.mul hp0 hm0, padicValInt.eq_zero_of_not_dvd hm',
    padicValInt.self hp.out.one_lt] at he
  revert he; decide

/-- What the failure of the `p`-colouring gives. -/
def Free (B : LinearMap.BilinForm ℚ V) (p : ℕ) : Prop :=
  ∃ x y : V, B x x ≠ 0 ∧ B y y ≠ 0 ∧ B x y = 0 ∧ Even (padicValRat p (B x x)) ∧
    Even (padicValRat p (B y y))

theorem not_free (p : ℕ) [hp : Fact p.Prime] (hs : ∀ u v, B u v = B v u)
    (hfin : Module.finrank ℚ V = 3) {a b c f g h : ℤ}
    (H : Fr B (p * a) (p * b) c (p * f) (p * g) (p * h))
    (hd : dt (p * a) (p * b) c (p * f) (p * g) (p * h) ≠ 0) (hc : ¬(p : ℤ) ∣ c)
    (hQ : ∀ s t : ℤ, (p : ℤ) ∣ a * s ^ 2 + 2 * f * s * t + b * t ^ 2 → (p : ℤ) ∣ s ∧ (p : ℤ) ∣ t) :
    ¬Free B p := by
  rintro ⟨x, y, hx, hy, hxy, ex, ey⟩
  obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6⟩ := H
  have main : ∀ x : V, B x x ≠ 0 → Even (padicValRat p (B x x)) →
      ∃ (t : ℚ) (i j k : ℤ), t • x = (i : ℚ) • u + (j : ℚ) • v + (k : ℚ) • w ∧ ¬(p : ℤ) ∣ k := by
    intro x hx ex
    obtain ⟨i, j, k, e⟩ := spans hs hfin h1 h2 h3 h4 h5 h6 hd x
    obtain ⟨t, i', j', k', ht, e1, e2, e3, hn⟩ := primitive p i j k (by
      rintro ⟨rfl, rfl, rfl⟩; apply hx; rw [e]; simp)
    have e' : t • x = (i' : ℚ) • u + (j' : ℚ) • v + (k' : ℚ) • w := by
      rw [e, ← e1, ← e2, ← e3]; module
    exact ⟨t, i', j', k', e', third_coord p hs h1 h2 h3 h4 h5 h6 hQ i' j' k' hn _ e'
      (val_scale p x t ht hx ex)⟩
  obtain ⟨t, i, j, k, e, hk⟩ := main x hx ex
  obtain ⟨t', i', j', k', e', hk'⟩ := main y hy ey
  have h0 : B (t • x) (t' • y) = 0 := by simp [hxy]
  rw [e, e'] at h0
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hs v u, hs w u, hs w v, h1, h2, h3, h4, h5, h6] at h0
  have h0' : (p : ℤ) * (i * i' * a + (i * j' + j * i') * f + j * j' * b + (i * k' + k * i') * h
      + (j * k' + k * j') * g) + c * (k * k') = 0 := by
    have : (((p : ℤ) * (i * i' * a + (i * j' + j * i') * f + j * j' * b + (i * k' + k * i') * h
      + (j * k' + k * j') * g) + c * (k * k') : ℤ) : ℚ) = 0 := by
      rw [← h0]; push_cast; ring
    exact_mod_cast this
  have hdv : (p : ℤ) ∣ c * (k * k') :=
    (Int.dvd_add_right (Dvd.intro _ rfl)).1 (h0' ▸ dvd_zero (p : ℤ))
  have pp := Nat.prime_iff_prime_int.1 hp.out
  rcases pp.dvd_or_dvd hdv with h | h
  · exact hc h
  · rcases pp.dvd_or_dvd h with h | h
    · exact hk h
    · exact hk' h

/-- **Descent step.** -/
theorem step (p : ℕ) [hp : Fact p.Prime] (hs : ∀ u v, B u v = B v u)
    (hfin : Module.finrank ℚ V = 3)
    (hsq : ∀ a b c f g h, Fr B a b c f g h → IsSquare (dt a b c f g h))
    (hfree : p ≠ 2 → Free B p) {a b c f g h : ℤ}
    (H : Fr B a b c f g h) (hd : dt a b c f g h ≠ 0) (hpd : (p : ℤ) ∣ dt a b c f g h) :
    Down B p (dt a b c f g h) := by
  have pp := Nat.prime_iff_prime_int.1 hp.out
  have hp0 : (p : ℤ) ≠ 0 := pp.ne_zero
  obtain ⟨a, b, c, f, g, h, H, D, ⟨a, rfl⟩, ⟨f, rfl⟩, ⟨h, rfl⟩⟩ := kernel hs H hpd
  rw [← D] at hd hpd ⊢
  clear D
  by_cases ha : (p : ℤ) ∣ a
  · exact down_of p H (by rw [pow_two]; exact mul_dvd_mul_left _ ha) ⟨_, rfl⟩ ⟨_, rfl⟩
  -- the determinant is a square, so divisible by p ^ 2
  have hsqd : ∀ {a b c f g h : ℤ}, Fr B a b c f g h → (p : ℤ) ∣ dt a b c f g h →
      (p : ℤ) ^ 2 ∣ dt a b c f g h := by
    intro a b c f g h H hd
    obtain ⟨r, hr⟩ := hsq _ _ _ _ _ _ H
    rw [hr] at hd ⊢
    rcases pp.dvd_or_dvd hd with h | h <;> rw [pow_two] <;> exact mul_dvd_mul h h
  have hbc : (p : ℤ) ∣ b * c - g ^ 2 := by
    have h1 := hsqd H hpd
    have h2 : (p : ℤ) * p ∣ p * (a * (b * c - g ^ 2)) := by
      have : (p : ℤ) * (a * (b * c - g ^ 2)) = dt (p * a) b c (p * f) g (p * h)
        - p ^ 2 * (2 * f * g * h - b * h ^ 2 - c * f ^ 2) := by unfold dt; ring
      rw [this, ← pow_two]; exact dvd_sub h1 (Dvd.intro _ rfl)
    exact (pp.dvd_or_dvd ((mul_dvd_mul_iff_left hp0).1 h2)).resolve_left ha
  -- a second row that vanishes mod p
  obtain ⟨b', c', f', g', h', H, D, ⟨b, rfl⟩, ⟨g, rfl⟩, ⟨f, rfl⟩, ⟨h, rfl⟩⟩ :
      ∃ b' c' f' g' h', Fr B (p * a) b' c' f' g' h' ∧
      dt (p * a) b' c' f' g' h' = dt (p * a) b c (p * f) g (p * h) ∧ (p : ℤ) ∣ b' ∧ (p : ℤ) ∣ g' ∧
      (p : ℤ) ∣ f' ∧ (p : ℤ) ∣ h' := by
    by_cases hc : (p : ℤ) ∣ c
    · have hg : (p : ℤ) ∣ g := by
        have : (p : ℤ) ∣ g ^ 2 := by
          have := dvd_sub (hc.mul_left b) hbc; simpa using this
        exact pp.dvd_of_dvd_pow this
      exact ⟨_, _, _, _, _, H.swap12 hs, by unfold dt; ring, hc, hg, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · -- v + k w with g + k c = 0 mod p
      have hc' : (c : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective (-(g : ZMod p) / (c : ZMod p))
      have hk' : (g : ZMod p) + k * c = 0 := by rw [hk]; field_simp; simp
      have hg' : (p : ℤ) ∣ g + k * c := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact hk'
      have H2 := (((H.swap01 hs).swap12 hs).add hs k 0)
      have H3 := (H2.swap12 hs).swap01 hs
      refine ⟨_, _, _, _, _, H3, by unfold dt; ring, ?_, ?_, ?_, ?_⟩
      · have h1 : (p : ℤ) ∣ c * (b + 2 * k * g + k ^ 2 * c) := by
          have : c * (b + 2 * k * g + k ^ 2 * c) = (b * c - g ^ 2) + (g + k * c) * (g + k * c) := by
            ring
          rw [this]; exact dvd_add hbc (hg'.mul_right _)
        have := (pp.dvd_or_dvd h1).resolve_left hc
        convert this using 1; ring
      · convert hg' using 1; ring
      · exact ⟨f + k * h, by ring⟩
      · exact ⟨h, by ring⟩
  rw [← D] at hd hpd ⊢
  clear D hbc
  by_cases hc : (p : ℤ) ∣ c'
  · obtain ⟨c, rfl⟩ := hc
    apply down_all hs p H
    have e : dt (p * a) (p * b) (p * c) (p * f) (p * g) (p * h) = p ^ 3 * dt a b c f g h := by
      unfold dt; ring
    obtain ⟨r, hr⟩ := hsq _ _ _ _ _ _ H
    rw [e] at hr
    have h1 : (p : ℤ) ∣ r := by
      have : (p : ℤ) ∣ r * r := hr ▸ ⟨p ^ 2 * dt a b c f g h, by ring⟩
      rcases pp.dvd_or_dvd this with h | h <;> exact h
    obtain ⟨r, rfl⟩ := h1
    have h2 : (p : ℤ) * dt a b c f g h = r * r := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hp0); linear_combination hr
    have h1 : (p : ℤ) ∣ r := by
      have : (p : ℤ) ∣ r * r := h2 ▸ ⟨_, rfl⟩
      rcases pp.dvd_or_dvd this with h | h <;> exact h
    obtain ⟨r, rfl⟩ := h1
    exact ⟨r * r, by apply mul_left_cancel₀ hp0; linear_combination h2⟩
  -- a zero of the binary form gives a step
  have zero : ∀ {a b f g h : ℤ}, Fr B (p * a) (p * b) c' (p * f) (p * g) (p * h) → ∀ s t : ℤ,
      (p : ℤ) ∣ a * s ^ 2 + 2 * f * s * t + b * t ^ 2 → ¬(p : ℤ) ∣ s →
      Down B p (dt (p * a) (p * b) c' (p * f) (p * g) (p * h)) := by
    intro a b f g h H s t hst hns
    have hs' : (s : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective ((t : ZMod p) / (s : ZMod p))
    have hk' : (k : ZMod p) * s = t := by rw [hk]; field_simp
    have hst' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hst
    have h1 : (p : ℤ) ∣ a + 2 * f * k + b * k ^ 2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast at hst' ⊢
      apply mul_right_cancel₀ (pow_ne_zero 2 hs')
      rw [zero_mul, ← hst', ← hk']; ring
    obtain ⟨m, hm⟩ := h1
    have H2 := H.add hs k 0
    have := down_of p H2 ⟨m, by linear_combination (p : ℤ) * hm⟩ ⟨f + k * b, by ring⟩
      ⟨h + k * g, by ring⟩
    convert this using 1
    unfold dt; ring
  by_cases hQ : ∀ s t : ℤ, (p : ℤ) ∣ a * s ^ 2 + 2 * f * s * t + b * t ^ 2 →
      (p : ℤ) ∣ s ∧ (p : ℤ) ∣ t
  · by_cases h2 : p = 2
    · -- p = 2: a + 2 f + b is even if a and b are odd
      exfalso
      subst h2
      have hb : ¬((2 : ℕ) : ℤ) ∣ b := fun hb => by
        have := (hQ 0 1 (by simpa using hb)).2
        revert this; decide
      have := (hQ 1 1 (by push_cast at *; omega)).1
      revert this; decide
    · exact absurd (hfree h2) (not_free p hs hfin H hd hc hQ)
  · push Not at hQ
    obtain ⟨s, t, hst, hn⟩ := hQ
    by_cases h1 : (p : ℤ) ∣ s
    · have := zero (H.swap01 hs) t s (by convert hst using 1; ring) (hn h1)
      convert this using 1
      unfold dt; ring
    · exact zero H s t hst h1

/-- **Descent.**  A lattice of determinant 1. -/
theorem unimodular (hs : ∀ u v, B u v = B v u) (hfin : Module.finrank ℚ V = 3)
    (hsq : ∀ a b c f g h, Fr B a b c f g h → IsSquare (dt a b c f g h))
    (hfree : ∀ p, p.Prime → p ≠ 2 → Free B p) :
    ∀ (n : ℕ) (a b c f g h : ℤ), Fr B a b c f g h → dt a b c f g h = n → n ≠ 0 →
      ∃ a b c f g h, Fr B a b c f g h ∧ dt a b c f g h = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c f g h H hd hn
    by_cases h1 : n = 1
    · exact ⟨a, b, c, f, g, h, H, by rw [hd, h1]; rfl⟩
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
    have := Fact.mk hp
    obtain ⟨a', b', c', f', g', h', H', D⟩ := step p hs hfin hsq (hfree p hp) H
      (by rw [hd]; exact_mod_cast hn) (by rw [hd]; exact_mod_cast hpn)
    rw [hd] at D
    have hpos : 0 < dt a' b' c' f' g' h' := by
      have h1 : 0 < (p : ℤ) ^ 2 := by have := hp.pos; positivity
      have h2 : 0 < (p : ℤ) ^ 2 * dt a' b' c' f' g' h' := by rw [D]; positivity
      exact (mul_pos_iff_of_pos_left h1).1 h2
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hpos.le
    refine ih m ?_ a' b' c' f' g' h' H' hm (by rintro rfl; simp [hm] at hpos)
    rw [hm] at D hpos
    have D' : p ^ 2 * m = n := by exact_mod_cast D
    have : 0 < m := by exact_mod_cast hpos
    have h2 : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero hp.one_lt
    rw [← D']; exact lt_mul_of_one_lt_left this h2

end Fields
