import DyadicAngles.Main

/-!
# General forms

* `many_pivots`: no valuation is needed for the first bound.  Any subring `R` of `ℝ` that is closed under square roots, with
  a ring map to a ring `κ` in which any `m` unit vectors can be 0 together, gives more than `m` pivots with an angle whose
  squared cosine is not in `R`.  The rays need not be different.
* `sphere_iff`: a field `κ` of characteristic 2 has a colouring of its unit vectors iff `t⁴ = t` in `κ`, so exactly for the
  fields with two and four elements.  The method stops at `q = 4`.
* `avoid_sharp`: three unit vectors cannot always be 0 together, over no ring.  So `m = 2` is the best value.
* `ring_iff_four`, `ring_iff_two`: formula (2) says exactly that there is no ring map to the field with `q` elements.
* `exceptional_mono`: a pivot that is exceptional for 4 is exceptional for 2.
* `small_residues`, `rational_half`: a system with rational squared cosines meets the hypothesis of formula (3).
-/

open scoped InnerProductSpace
open TriangleRules

namespace DyadicAngles

variable {V : Type} {x : V → E}

/-- **More than `m` exceptional pivots**, for any subring closed under square roots. -/
theorem many_pivots (h0 : ∀ v, x v ≠ 0) (hx : Uncolourable x) (R : Subring ℝ) (hroot : ∀ t : ℝ, t ^ 2 ∈ R → t ∈ R)
    {κ : Type*} [CommRing κ] (φ : R →+* κ) {m : ℕ} (hm : Avoids κ m) :
    m + 1 ≤ {v | ∃ a b, (orthGraph x).Adj v a ∧ (orthGraph x).Adj v b ∧ a ≠ b ∧ sqCos (x a) (x b) ∉ R}.encard :=
  bound h0 hroot φ hx hm

theorem exceptional_mono (O : ValuationSubring ℝ) : exceptional x O 4 ⊆ exceptional x O 2 := by
  rintro v ⟨a, b, ha, hb, hab, h⟩
  refine ⟨a, b, ha, hb, hab, fun ⟨h1, h2⟩ => h ⟨h1, ?_⟩⟩
  rw [show 4 = 2 * 2 from rfl, pow_mul, h2, h2]

/-! ### Which fields have a colouring -/

section Sphere
variable {κ : Type*} [Field κ] (h2 : (2 : κ) = 0)
include h2

/-- No choice of points of the plane `κ²` with `(1, 0)` in it contains exactly one of `z, w, z + w` whenever
`det (z, w) = 1`, if `κ` has more than four elements. -/
theorem plane {T : κ → κ → Prop} (pair : ∀ a b c d, a * d + b * c = 1 → T a b → ¬T c d)
    (base : ∀ a b c d, a * d + b * c = 1 → T a b ∨ T c d ∨ T (a + c) (b + d)) (h1 : T 1 0) {u v : κ}
    (hu : u ≠ 0) (hu1 : u ≠ 1) (hv : v ≠ 0) (hv1 : v ≠ 1) (huv : u + v ≠ 0) (huv1 : u + v ≠ 1) : False := by
  have off : ∀ a, ¬T a 1 := fun a => pair 1 0 a 1 (by ring) h1
  have ne1 : ∀ {b : κ}, b ≠ 1 → b + 1 ≠ 0 := fun hb h => hb (by linear_combination h - h2)
  -- the points `(1/b, 0)` are not selected
  have axis : ∀ b, b ≠ 0 → b ≠ 1 → ¬T b⁻¹ 0 := by
    intro b hb hb1 hT
    have hb' := ne1 hb1
    have row : ∀ y, T y (b + 1) := by
      intro y
      have e1 := base ((y * b + 1) / (b + 1)) b ((1 + (y * b + 1) / (b + 1)) / b) 1 (by
        field_simp; linear_combination (y * b + 1) * h2)
      rcases e1 with h | h | h
      · exact absurd h (pair b⁻¹ 0 _ b (by field_simp; ring) hT)
      · exact absurd h (off _)
      · convert h using 1
        field_simp; linear_combination (-1 - b) * h2
    exact pair 0 (b + 1) (b + 1)⁻¹ (b + 1) (by field_simp; ring) (row _) (row _)
  have flip : ∀ a b, b ≠ 0 → b ≠ 1 → (T (a + b⁻¹) b ↔ ¬T a b) := by
    intro a b hb hb1
    constructor
    · intro h; exact pair _ _ _ _ (by field_simp; linear_combination (a * b) * h2) h
    · intro h
      rcases base b⁻¹ 0 a b (by field_simp; ring) with k | k | k
      · exact absurd k (axis b hb hb1)
      · exact absurd k h
      · rwa [zero_add, add_comm] at k
  have step : ∀ a b w, b ≠ 0 → b ≠ 1 → w ≠ 0 → w ≠ 1 → T a b → ¬T (a + b * w ^ 2) b := by
    intro a b w hb hb1 hw hw1 h
    have hw' : w⁻¹ ≠ 1 := fun k => hw1 (inv_eq_one.1 k)
    have k1 := pair a b ((1 + a * w⁻¹) / b) w⁻¹ (by field_simp; linear_combination a * h2) h
    have k2 := (flip _ _ (inv_ne_zero hw) hw').2 k1
    rw [inv_inv] at k2
    exact pair _ _ _ _ (by field_simp; linear_combination (a + b * w ^ 2) * h2) k2
  obtain ⟨a, ha⟩ : ∃ a, T a u := by
    by_cases h : T 0 u
    · exact ⟨0, h⟩
    · exact ⟨_, (flip 0 u hu hu1).2 h⟩
  have s1 := step a u u hu hu1 hu hu1 ha
  have s2 := (flip _ _ hu hu1).2 s1
  have s3 := step _ u v hu hu1 hv hv1 s2
  have s4 := (flip _ _ hu hu1).2 s3
  refine step a u (u + v) hu hu1 huv huv1 ha ?_
  convert s4 using 1
  linear_combination (u ^ 2 * v - u⁻¹) * h2

/-- **No colouring over a field of characteristic 2 with more than four elements.** -/
theorem no_sphere {t : κ} (ht : t ^ 4 ≠ t) (S : Set (Fin 3 → κ)) : ¬SphereColouring κ S := by
  intro hS
  let P : κ → κ → Fin 3 → κ := fun a b => ![1 + a, 1 + b, 1 + a + b]
  have un : ∀ a b, P a b ⬝ᵥ P a b = 1 := fun a b => by
    rw [dot3]; simp only [P, Matrix.cons_val]
    linear_combination (1 + 2 * a + 2 * b + a ^ 2 + b ^ 2 + a * b) * h2
  have or : ∀ a b c d, a * d + b * c = 1 → P a b ⬝ᵥ P c d = 0 := fun a b c d h => by
    rw [dot3]; simp only [P, Matrix.cons_val]
    linear_combination h + (2 + a + b + c + d + a * c + b * d) * h2
  let T : κ → κ → Prop := fun a b => P a b ∈ S
  have pair : ∀ a b c d, a * d + b * c = 1 → T a b → ¬T c d := fun a b c d h h1 =>
    hS.pair _ _ (un _ _) (un _ _) (or _ _ _ _ h) h1
  have base : ∀ a b c d, a * d + b * c = 1 → T a b ∨ T c d ∨ T (a + c) (b + d) := fun a b c d h =>
    hS.base _ _ _ (un _ _) (un _ _) (un _ _) (or _ _ _ _ h)
      (or _ _ _ _ (by linear_combination h + (a * b) * h2)) (or _ _ _ _ (by linear_combination h + (c * d) * h2))
  have t0 : t ≠ 0 := by rintro rfl; exact ht (by norm_num)
  have t1 : t ≠ 1 := by rintro rfl; exact ht (by norm_num)
  have t2 : t ^ 2 ≠ 0 := pow_ne_zero 2 t0
  have t3 : t ^ 2 ≠ 1 := fun h => ht (by
    have : (t - 1) ^ 2 = 0 := by linear_combination h + (1 - t) * h2
    exact absurd (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)) t1)
  have t4 : t + t ^ 2 ≠ 0 := fun h => by
    have : t * (t + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with k | k
    · exact t0 k
    · exact t1 (by linear_combination k - h2)
  have t5 : t + t ^ 2 ≠ 1 := fun h => ht (by
    linear_combination (t ^ 2 - t + 2) * h + (1 - 2 * t) * h2)
  rcases base 1 0 0 1 (by ring) with h | h | h
  · exact plane h2 pair base h t0 t1 t2 t3 t4 t5
  · refine plane h2 (T := fun a b => T b a) (fun a b c d k => pair _ _ _ _ (by linear_combination k))
      (fun a b c d k => base _ _ _ _ (by linear_combination k)) h t0 t1 t2 t3 t4 t5
  · refine plane h2 (T := fun a b => T a (a + b)) (fun a b c d k => pair _ _ _ _ (by linear_combination k + a * c * h2))
      (fun a b c d k => ?_) ?_ t0 t1 t2 t3 t4 t5
    · have := base a (a + b) c (c + d) (by linear_combination k + a * c * h2)
      rwa [show a + b + (c + d) = a + c + (b + d) by ring] at this
    · change T (1 + 0) (0 + 1) at h
      rw [add_zero, zero_add] at h
      rwa [add_zero]

/-- **A field of characteristic 2 has a colouring of its unit vectors iff it has at most four elements** (all satisfy
`t⁴ = t`). -/
theorem sphere_iff : (∃ S, SphereColouring κ S) ↔ ∀ t : κ, t ^ 4 = t := by
  constructor
  · rintro ⟨S, hS⟩ t
    by_contra ht
    exact no_sphere h2 ht S hS
  · intro h
    obtain ⟨φ, -⟩ := to_four h2 (RingHom.id κ) h
    obtain ⟨S, hS, -⟩ := F4.avoids ∅ (by simp)
    have dot : ∀ r s : Fin 3 → κ, (φ ∘ r) ⬝ᵥ (φ ∘ s) = φ (r ⬝ᵥ s) := fun r s => by
      rw [dot3, dot3]; simp
    refine ⟨{r | φ ∘ r ∈ S}, fun r s hr hs hrs => hS.pair _ _ ?_ ?_ ?_, fun r s t hr hs ht h1 h2 h3 =>
      hS.base _ _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> rw [dot] <;> simp [*]
end Sphere

/-- **Three vectors cannot always be 0 together.** -/
theorem avoid_sharp (κ : Type*) [CommRing κ] : ¬Avoids κ 3 := by
  classical
  intro h
  obtain ⟨S, hS, hP⟩ := h {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]} Finset.card_le_three
  rcases hS.base ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) with k | k | k <;> exact hP _ (by simp) k

/-! ### The ring condition as "no map" -/

theorem map_of {U : Set ℝ} {q n : ℕ} (hq : q = 2 ^ n) {F : Type*} [CommRing F]
    (hF : ∀ {k : Type} [Field k] (θ : Subring.closure U →+* k), (2 : k) = 0 → (∀ a, θ a ^ q = θ a) →
      Nonempty (Subring.closure U →+* F)) (h : 1 ∉ dyadicIdeal U q) : Nonempty (Subring.closure U →+* F) := by
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (fun e => h ((Ideal.eq_top_iff_one _).1 e))
  let : Field (Subring.closure U ⧸ M) := Ideal.Quotient.field M
  have h2 : (2 : Subring.closure U ⧸ M) = 0 := by
    have : Ideal.Quotient.mk M 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span (Or.inl rfl)))
    rwa [map_ofNat] at this
  have : CharP (Subring.closure U ⧸ M) 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  refine hF (Ideal.Quotient.mk M) h2 ?_
  subst hq
  let f := (iterateFrobenius (Subring.closure U ⧸ M) 2 n).comp (Ideal.Quotient.mk M)
  have key : ∀ (t : ℝ) (ht : t ∈ Subring.closure U), f ⟨t, ht⟩ = Ideal.Quotient.mk M ⟨t, ht⟩ := by
    intro t ht
    induction ht using Subring.closure_induction with
    | mem u hu =>
      have := Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span (Or.inr ⟨⟨u, Subring.subset_closure hu⟩, hu, rfl⟩)))
      rw [map_sub, map_pow, sub_eq_zero] at this
      exact this
    | zero => exact (map_zero f).trans (map_zero (Ideal.Quotient.mk M)).symm
    | one => exact (map_one f).trans (map_one (Ideal.Quotient.mk M)).symm
    | add a b ha hb h1 h2 =>
      exact (map_add f ⟨a, ha⟩ ⟨b, hb⟩).trans (by rw [h1, h2, ← map_add])
    | neg a ha h1 => exact (map_neg f ⟨a, ha⟩).trans (by rw [h1, ← map_neg])
    | mul a b ha hb h1 h2 =>
      exact (map_mul f ⟨a, ha⟩ ⟨b, hb⟩).trans (by rw [h1, h2, ← map_mul])
  exact fun a => key a.1 a.2

/-- **Formula (2) for `q = 4` says that there is no ring map to the field with four elements**, for any set `U`. -/
theorem ring_iff_four {U : Set ℝ} : 1 ∈ dyadicIdeal U 4 ↔ IsEmpty (Subring.closure U →+* F4) := by
  refine ⟨no_map_of (by decide) (by decide) (by decide), fun h => ?_⟩
  by_contra hn
  exact not_nonempty_iff.2 h (map_of (n := 2) rfl (fun θ h2 h4 => ⟨(to_four h2 θ h4).choose⟩) hn)

/-- **Formula (2) for `q = 2` says that there is no ring map to the field with two elements**, for any set `U`. -/
theorem ring_iff_two {U : Set ℝ} : 1 ∈ dyadicIdeal U 2 ↔ IsEmpty (Subring.closure U →+* ZMod 2) := by
  refine ⟨no_map_of (by decide) (by decide) (by decide), fun h => ?_⟩
  by_contra hn
  exact not_nonempty_iff.2 h (map_of (n := 1) rfl (fun θ h2 h4 => ⟨(to_two h2 θ h4).choose⟩) hn)

/-! ### Rational systems -/

/-- If all squared cosines are rational, the residue fields over 2 have two elements. -/
theorem small_residues (hq : ∀ a b, ∃ r : ℚ, (r : ℝ) = sqCos (x a) (x b)) : SmallResidues x 2 := by
  intro P hP t
  have h2 : (2 : IsLocalRing.ResidueField P) = 0 := by
    have : IsLocalRing.residue P 2 = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff]; exact hP
    rwa [map_ofNat] at this
  have hle : angleField x ≤ (algebraMap ℚ ℝ).fieldRange := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨a, b, rfl⟩
    obtain ⟨r, hr⟩ := hq a b
    exact ⟨r, hr⟩
  obtain ⟨r, hr⟩ := hle t.1.2
  have e : t * (r.den : P) = (r.num : P) := by
    apply Subtype.ext; apply Subtype.ext
    push_cast
    rw [← hr, eq_ratCast]
    exact_mod_cast Rat.mul_den_eq_num r
  have e' := congrArg (IsLocalRing.residue P) e
  rw [map_mul, map_natCast, map_intCast] at e'
  have odd : ∀ m : ℤ, ¬(2 : ℤ) ∣ m → (m : IsLocalRing.ResidueField P) = 1 := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    push_cast; rw [h2, zero_mul, zero_add]
  have even : ∀ m : ℤ, (2 : ℤ) ∣ m → (m : IsLocalRing.ResidueField P) = 0 := by
    rintro _ ⟨k, rfl⟩; push_cast; rw [h2, zero_mul]
  have hden : ((r.den : ℤ) : IsLocalRing.ResidueField P) = (r.den : IsLocalRing.ResidueField P) := by norm_cast
  by_cases hd : (2 : ℤ) ∣ r.den
  · have hn : ¬(2 : ℤ) ∣ r.num := by
      intro h3
      have h4 : 2 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd (Int.natCast_dvd.1 h3) (by exact_mod_cast hd)
      rw [r.reduced] at h4; omega
    rw [← hden, even _ hd, odd _ hn, mul_zero] at e'
    exact absurd e' zero_ne_one
  · rw [← hden, odd _ hd, mul_one] at e'
    rw [e']
    by_cases hn : (2 : ℤ) ∣ r.num
    · rw [even _ hn]; norm_num
    · rw [odd _ hn]; norm_num

/-- **Rational systems**: without the angles at any three pivots, one half is still an integer polynomial in the squared
cosines. -/
theorem rational_half (hx : IsKS x) (hq : ∀ a b, ∃ r : ℚ, (r : ℝ) = sqCos (x a) (x b)) {D : Set V}
    (hD : D.encard ≤ 3) : (1 / 2 : ℝ) ∈ localRing x D := half_mem_two hx (small_residues hq) hD

end DyadicAngles
