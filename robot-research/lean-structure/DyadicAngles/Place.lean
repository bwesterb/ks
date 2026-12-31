import DyadicAngles.Patch
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.CharP.Two

/-! # Places over 2 and reduction into the fields with two and four elements -/

open IsLocalRing

namespace DyadicAngles

/-! ### Rings that map to a field in which `t ^ q = t` on the image -/

section Lift
variable {A k : Type*} [CommRing A] [Field k]

theorem lift {F K : Type*} [CommRing F] [CommRing K] (ψ : F →+* K) (hψ : Function.Injective ψ) (θ : A →+* K)
    (h : ∀ a, ∃ b, ψ b = θ a) : ∃ φ : A →+* F, ∀ a, ψ (φ a) = θ a := by
  choose f hf using h
  exact ⟨{ toFun := f
           map_one' := hψ (by rw [hf, map_one, map_one])
           map_zero' := hψ (by rw [hf, map_zero, map_zero])
           map_add' := fun a b => hψ (by rw [hf, map_add, map_add, hf, hf])
           map_mul' := fun a b => hψ (by rw [hf, map_mul, map_mul, hf, hf]) }, hf⟩

theorem to_two (h2 : (2 : k) = 0) (θ : A →+* k) (h : ∀ a, θ a ^ 2 = θ a) :
    ∃ φ : A →+* ZMod 2, ∀ a, φ a = 0 → θ a = 0 := by
  have : CharP k 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  obtain ⟨φ, hφ⟩ := lift (ZMod.castHom (dvd_refl 2) k) (RingHom.injective _) θ fun a => by
    have : θ a * (θ a - 1) = 0 := by linear_combination h a
    rcases mul_eq_zero.1 this with e | e
    · exact ⟨0, by rw [map_zero, e]⟩
    · exact ⟨1, by rw [map_one]; exact (sub_eq_zero.1 e).symm⟩
  exact ⟨φ, fun a ha => by rw [← hφ, ha, map_zero]⟩

/-- `F4` in a field that contains a root of `t² + t + 1`. -/
def F4.hom {K : Type*} [Field K] (h2 : (2 : K) = 0) (ω : K) (hω : ω ^ 2 + ω + 1 = 0) : F4 →+* K where
  toFun a := match a with | .o => 0 | .i => 1 | .w => ω | .v => ω + 1
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := by
    cases a <;> cases b <;> simp only [show (F4.o : F4) = 0 from rfl, zero_add, add_zero] <;>
      first
      | rfl
      | (change (0 : K) = _; linear_combination -h2)
      | (change (0 : K) = _; linear_combination (-ω) * h2)
      | (change (0 : K) = _; linear_combination (-ω - 1) * h2)
      | (change (1 : K) = _; linear_combination (-ω) * h2)
      | (change (ω : K) = _; linear_combination -h2)
      | (change (ω + 1 : K) = _; ring)
  map_mul' a b := by
    cases a <;> cases b <;>
      first
      | (change (0 : K) = _; ring1)
      | (change (1 : K) = _; ring1)
      | (change (ω : K) = _; ring1)
      | (change (ω + 1 : K) = _; ring1)
      | (change (ω + 1 : K) = ω * ω; linear_combination (-1 : K) * hω + (ω + 1) * h2)
      | (change (1 : K) = ω * (ω + 1); linear_combination (-1 : K) * hω + h2)
      | (change (1 : K) = (ω + 1) * ω; linear_combination (-1 : K) * hω + h2)
      | (change (ω : K) = (ω + 1) * (ω + 1); linear_combination (-1 : K) * hω)

theorem to_four (h2 : (2 : k) = 0) (θ : A →+* k) (h : ∀ a, θ a ^ 4 = θ a) :
    ∃ φ : A →+* F4, ∀ a, φ a = 0 → θ a = 0 := by
  let K := AlgebraicClosure k
  have h2' : (2 : K) = 0 := by
    have := congrArg (algebraMap k K) h2; rwa [map_ofNat, map_zero] at this
  obtain ⟨ω, hω⟩ : ∃ ω : K, ω ^ 2 + ω + 1 = 0 := by
    obtain ⟨ω, h⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial K) (by
      have : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial K).degree = 2 := by compute_degree!
      rw [this]; norm_num)
    exact ⟨ω, by simpa [Polynomial.IsRoot] using h⟩
  have hinj : Function.Injective (F4.hom h2' ω hω) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    cases a
    · rfl
    · exact absurd (show (1 : K) = 0 from ha) one_ne_zero
    · have e : ω = 0 := ha
      rw [e] at hω; norm_num at hω
    · have e : ω + 1 = 0 := ha
      exact absurd (show (1 : K) = 0 by linear_combination hω - ω * e) one_ne_zero
  obtain ⟨φ, hφ⟩ := lift (F4.hom h2' ω hω) hinj ((algebraMap k K).comp θ) fun a => by
    set r : K := (algebraMap k K).comp θ a with hr
    have e : r ^ 4 = r := by rw [hr, RingHom.comp_apply, ← map_pow, h]
    have : r * ((r - 1) * ((r - ω) * (r - (ω + 1)))) = 0 := by
      linear_combination e + r * (r - 1) * hω - r * (r - 1) * ((ω + 1) * r + 1) * h2'
    rcases mul_eq_zero.1 this with e | e
    · exact ⟨.o, e.symm⟩
    rcases mul_eq_zero.1 e with e | e
    · exact ⟨.i, (sub_eq_zero.1 e).symm⟩
    rcases mul_eq_zero.1 e with e | e
    · exact ⟨.w, (sub_eq_zero.1 e).symm⟩
    · exact ⟨.v, (sub_eq_zero.1 e).symm⟩
  refine ⟨φ, fun a ha => (algebraMap k K).injective ?_⟩
  rw [map_zero, ← RingHom.comp_apply, ← hφ, ha, map_zero]

end Lift

/-! ### Valuation rings over 2 -/

/-- A proper ideal that contains 2, in a subring of `ℝ`, lies in the maximal ideal of a valuation ring over 2. -/
theorem exists_over {A : Subring ℝ} (I : Ideal A) (hI : I ≠ ⊤) (h2 : (2 : A) ∈ I) :
    ∃ O : ValuationSubring ℝ, OverTwo O ∧ (∀ a ∈ A, a ∈ O) ∧ ∀ a ∈ I, (a : ℝ) ∈ O.nonunits := by
  obtain ⟨O, h, k⟩ := I.image_subset_nonunits_valuationSubring hI
  exact ⟨O, k ⟨2, h2, rfl⟩, fun a ha => h ha, fun a ha => k ⟨a, ha, rfl⟩⟩

section
variable {O : ValuationSubring ℝ}

theorem residue_zero {t : O} : residue O t = 0 ↔ (t : ℝ) ∈ O.nonunits := by
  rw [residue_eq_zero_iff, ValuationSubring.coe_mem_nonunits_iff]

theorem reduces_iff {q : ℕ} {t : ℝ} : Reduces O q t ↔ t ∈ O ∧ t ^ q - t ∈ O.nonunits := by
  constructor
  · rintro ⟨h, e⟩
    refine ⟨h, ?_⟩
    have : residue O (⟨t, h⟩ ^ q - ⟨t, h⟩) = 0 := by rw [map_sub, map_pow, e, sub_self]
    exact residue_zero.1 this
  · rintro ⟨h, e⟩
    refine ⟨h, ?_⟩
    have : residue O (⟨t, h⟩ ^ q - ⟨t, h⟩) = 0 := residue_zero.2 e
    rwa [map_sub, map_pow, sub_eq_zero] at this

theorem root_mem {t : ℝ} (h : t ^ 2 ∈ O) : t ∈ O := by
  rcases O.mem_or_inv_mem t with k | k
  · exact k
  · by_cases h0 : t = 0
    · rw [h0]; exact O.zero_mem
    · have : t = t ^ 2 * t⁻¹ := by field_simp
      rw [this]; exact O.mul_mem _ _ h k

variable (hO : OverTwo O)
include hO

theorem two_zero : (2 : ResidueField O) = 0 := by
  have : residue O 2 = 0 := residue_zero.2 hO
  rwa [map_ofNat] at this

/-- The numbers whose residue lies in the field with `2 ^ n` elements. -/
noncomputable def fixRing (n : ℕ) : Subring ℝ :=
  have : CharP (ResidueField O) 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (two_zero hO)
  (((iterateFrobenius (ResidueField O) 2 n).eqLocus (RingHom.id _)).comap (residue O)).map O.subtype

theorem mem_fix {n : ℕ} {t : ℝ} : t ∈ fixRing hO n ↔ Reduces O (2 ^ n) t := by
  have : CharP (ResidueField O) 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (two_zero hO)
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s.2, hs⟩
  · rintro ⟨h, e⟩
    exact ⟨⟨t, h⟩, e, rfl⟩

theorem fix_root {n : ℕ} (t : ℝ) (h : t ^ 2 ∈ fixRing hO n) : t ∈ fixRing hO n := by
  rw [mem_fix] at h ⊢
  obtain ⟨h, e⟩ := h
  have ht := root_mem h
  refine ⟨ht, ?_⟩
  rw [show (⟨t ^ 2, h⟩ : O) = ⟨t, ht⟩ ^ 2 from rfl, map_pow] at e
  have : (residue O ⟨t, ht⟩ ^ 2 ^ n - residue O ⟨t, ht⟩) ^ 2 = 0 := by
    have e' : (residue O ⟨t, ht⟩ ^ 2 ^ n) ^ 2 = residue O ⟨t, ht⟩ ^ 2 := by rw [← pow_mul, mul_comm, pow_mul, e]
    linear_combination e' + (residue O ⟨t, ht⟩ ^ 2 - residue O ⟨t, ht⟩ ^ 2 ^ n * residue O ⟨t, ht⟩) * two_zero hO
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- Reduction on `fixRing`. -/
noncomputable def resHom (n : ℕ) : fixRing hO n →+* ResidueField O where
  toFun t := residue O ⟨t, ((mem_fix hO).1 t.2).1⟩
  map_one' := map_one (residue O)
  map_zero' := map_zero (residue O)
  map_add' a b := map_add (residue O) ⟨a, ((mem_fix hO).1 a.2).1⟩ ⟨b, ((mem_fix hO).1 b.2).1⟩
  map_mul' a b := map_mul (residue O) ⟨a, ((mem_fix hO).1 a.2).1⟩ ⟨b, ((mem_fix hO).1 b.2).1⟩

theorem resHom_pow (n : ℕ) (t : fixRing hO n) : resHom hO n t ^ 2 ^ n = resHom hO n t := ((mem_fix hO).1 t.2).2

theorem fix_inv {n : ℕ} (t : fixRing hO n) (h : resHom hO n t ≠ 0) : (t : ℝ)⁻¹ ∈ fixRing hO n := by
  have hm := ((mem_fix hO).1 t.2).1
  have hnot : (t : ℝ) ∉ O.nonunits := fun k => h (residue_zero.2 k)
  rw [ValuationSubring.mem_nonunits_iff_or] at hnot
  push Not at hnot
  obtain ⟨ht0, hi⟩ := hnot
  refine (mem_fix hO).2 ⟨hi, ?_⟩
  have e : residue O ⟨_, hi⟩ = (resHom hO n t)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    change residue O ⟨_, hi⟩ * residue O ⟨t, hm⟩ = 1
    rw [← map_mul, show (⟨_, hi⟩ * ⟨t, hm⟩ : O) = 1 from Subtype.ext (inv_mul_cancel₀ ht0), map_one]
  rw [e, inv_pow, resHom_pow]

theorem odd_unit {m : ℤ} (hm : ¬(2 : ℤ) ∣ m) : (m : ℝ) ∉ O.nonunits := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
  intro h
  have : residue O ((k : O) * 2 + 1) = 0 := residue_zero.2 (by push_cast at h ⊢; rwa [mul_comm])
  rw [map_add, map_mul, map_one, map_ofNat, two_zero hO, mul_zero, zero_add] at this
  exact one_ne_zero this

/-- A rational number that is integral over 2 has an odd denominator. -/
theorem rat_den {r : ℚ} (h : (r : ℝ) ∈ O) : ¬2 ∣ r.den := by
  have e : (r : ℝ) * r.den = r.num := by exact_mod_cast Rat.mul_den_eq_num r
  intro h2
  have hn : ¬(2 : ℤ) ∣ r.num := by
    intro h3
    have := r.reduced
    have h4 : 2 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd (Int.natCast_dvd.1 h3) h2
    rw [this] at h4; omega
  apply odd_unit hO hn
  obtain ⟨k, hk⟩ := h2
  have : residue O (⟨r, h⟩ * (2 * (k : O))) = 0 := by
    rw [map_mul, map_mul, map_ofNat, two_zero hO, zero_mul, mul_zero]
  have := residue_zero.1 this
  rw [← e, hk]; push_cast at this ⊢; exact this

/-- A rational number has a residue (0 or 1) iff its denominator is odd. -/
theorem reduces_rat {r : ℚ} : Reduces O 2 (r : ℝ) ↔ ¬2 ∣ r.den := by
  have hd0 : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  have e : (r : ℝ) * r.den = r.num := by exact_mod_cast Rat.mul_den_eq_num r
  constructor
  · rintro ⟨h, -⟩; exact rat_den hO h
  · intro h
    have int : ∀ m : ℤ, (m : ℝ) ∈ fixRing hO 1 := fun m => intCast_mem (fixRing hO 1) m
    have hu := odd_unit hO (m := r.den) (by exact_mod_cast h)
    have hi := fix_inv hO (n := 1) ⟨_, int r.den⟩ (fun h0 => hu (residue_zero.1 h0))
    refine (mem_fix hO (n := 1)).1 ?_
    have : (r : ℝ) = r.num * (((r.den : ℤ) : ℝ))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ (by exact_mod_cast hd0)]; exact_mod_cast e
    rw [this]; exact (fixRing hO 1).mul_mem (int _) hi

end

/-! ### Small lemmas for the main theorems -/

theorem component_conn {V : Type} {G : SimpleGraph V} {s : Set V} (C : (G.induce s).ConnectedComponent) :
    (G.induce (Subtype.val '' C.supp)).Preconnected := by
  have h := C.connected_toSimpleGraph.preconnected
  let f : C.toSimpleGraph →g G.induce (Subtype.val '' C.supp) :=
    { toFun := fun v => ⟨v.1.1, v.1, v.2, rfl⟩
      map_rel' := fun h => h }
  rintro ⟨_, v, hv, rfl⟩ ⟨_, w, hw, rfl⟩
  exact (h ⟨v, hv⟩ ⟨w, hw⟩).map f

theorem no_map_of {U : Set ℝ} {q : ℕ} {F : Type*} [CommRing F] (h1 : (1 : F) ≠ 0) (h2 : (2 : F) = 0)
    (hq : ∀ a : F, a ^ q = a) (h : 1 ∈ dyadicIdeal U q) : IsEmpty (Subring.closure U →+* F) := by
  refine ⟨fun φ => h1 ?_⟩
  have : dyadicIdeal U q ≤ RingHom.ker φ := by
    refine Ideal.span_le.2 ?_
    rintro r (rfl | ⟨u, -, rfl⟩)
    · change φ 2 = 0; rw [map_ofNat, h2]
    · change φ (u ^ q - u) = 0; rw [map_sub, map_pow, hq, sub_self]
  rw [← map_one φ]; exact this h

end DyadicAngles
