import RaySign.Core
import OneOffPlanes.Main
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Orienting every ray and the parity of a field degree (math-model 072e): main theorems

Section 1 is in `Sign.lean` (`orient_spec`, `orient_unique`, `orient_smul`, `orient_continuousOn`, `no_reversal`, `smallest_no_reversal`).  Here `x` is a
Kochen-Specker system of least size, `K` a subfield of the real numbers that contains the entries of the metric in the basis `b`.

* `parity_hom`, `parity`, `parity_basis`: section 2;
* `one_more_ray`, `one_more_ray_free`, `finitely_many_positions`: section 3;
* `no_rational_component`: the form in which 072f uses the result.
-/

open Polynomial TriangleRules LinearRelations OneOffPlanes
open scoped InnerProductSpace

namespace RaySign

variable {V : Type} {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E} {x : V → E} {t : ℝ}

/-! ### `K(t)` as a field of fractions -/

theorem K_le_slope (K : Subfield ℝ) (t : ℝ) : K ≤ slopeField K t := fun _ hr => Subfield.subset_closure (Or.inl hr)
theorem t_mem_slope (K : Subfield ℝ) (t : ℝ) : t ∈ slopeField K t := Subfield.subset_closure (Or.inr rfl)

/-- Every element of `K(t)` is a fraction. -/
theorem slope_fraction {r : ℝ} (hr : r ∈ slopeField K t) : ∃ p q : K[X], aeval t q ≠ 0 ∧ r = aeval t p / aeval t q := by
  induction hr using Subfield.closure_induction with
  | mem r hr =>
    rcases hr with hr | rfl
    · exact ⟨C ⟨r, hr⟩, 1, by simp, by simp only [aeval_C, map_one, div_one]; rfl⟩
    · exact ⟨X, 1, by simp, by simp⟩
  | one => exact ⟨1, 1, by simp, by simp⟩
  | add r s _ _ h1 h2 =>
    obtain ⟨p, q, q0, rfl⟩ := h1
    obtain ⟨p', q', q0', rfl⟩ := h2
    exact ⟨p * q' + q * p', q * q', by simp [q0, q0'], by simp only [map_add, map_mul]; field_simp⟩
  | mul r s _ _ h1 h2 =>
    obtain ⟨p, q, q0, rfl⟩ := h1
    obtain ⟨p', q', q0', rfl⟩ := h2
    exact ⟨p * p', q * q', by simp [q0, q0'], by simp only [map_mul]; field_simp⟩
  | neg r _ h1 =>
    obtain ⟨p, q, q0, rfl⟩ := h1
    exact ⟨-p, q, q0, by rw [map_neg, neg_div]⟩
  | inv r _ h1 =>
    obtain ⟨p, q, q0, rfl⟩ := h1
    by_cases p0 : aeval t p = 0
    · exact ⟨0, 1, by simp, by simp [p0]⟩
    · exact ⟨q, p, p0, by rw [inv_div]⟩

/-- `K[X] → K(t)`. -/
noncomputable def toSlope (K : Subfield ℝ) (t : ℝ) : K[X] →+* slopeField K t :=
  eval₂RingHom (Subfield.inclusion (K_le_slope K t)) ⟨t, t_mem_slope K t⟩

theorem toSlope_val (p : K[X]) : ((toSlope K t p : slopeField K t) : ℝ) = aeval t p := by
  have : ((slopeField K t).subtype.comp (toSlope K t)) = (aeval t : K[X] →ₐ[K] ℝ).toRingHom := by
    ext a
    · simp [toSlope]; rfl
    · simp [toSlope]
  exact congrArg (fun f => f p) this

theorem slope_isFraction (ht : Transcendental K t) : @IsFractionRing K[X] _ (slopeField K t) _ (toSlope K t).toAlgebra := by
  letI := (toSlope K t).toAlgebra
  have val : ∀ p : K[X], ((algebraMap K[X] (slopeField K t) p : slopeField K t) : ℝ) = aeval t p := toSlope_val
  haveI : FaithfulSMul K[X] (slopeField K t) := (faithfulSMul_iff_algebraMap_injective _ _).2 (by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra h0
    exact ht ⟨p, h0, by rw [← val, hp]; rfl⟩)
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨p, q, q0, h⟩ := slope_fraction z.2
  exact ⟨p, q, Subtype.ext (by rw [h, ← val, ← val]; rfl)⟩

/-! ### Section 2 -/

/-- The parity theorem for fields `F` and `M` that are only given up to isomorphism; `ρ` is the embedding in the real numbers. -/
theorem no_odd_real [Fintype V] (hx : IsSmallestKS x) (hG : GramIn K b) {F M : Type*} [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Field M]
    [Algebra F M] [FiniteDimensional F M] (ρ : M →+* ℝ) (hρ : ∀ p, ρ (inc K F M p) = aeval t p)
    (mem : ∀ w i j, ∃ m : M, ρ m = b.repr (x w) i / b.repr (x w) j) {v : V} {a : ℕ → E} {d : ℕ}
    (hd : Odd d) (ha : ∀ i, KVec K b (a i)) (nz : ∀ r s : ℝ, (r ≠ 0 ∨ s ≠ 0) → homVec a d r s ≠ 0) {c : ℝ} (hc : c ≠ 0)
    (hv : x v = c • homVec a d 1 t) (hodd : Odd (Module.finrank F M)) : False := by
  -- coordinates in the field
  obtain ⟨p, q, r, vp, vq, vr, pq, qr, rp⟩ := neighbours_of_third (third_of_critical (OneCut.rayCritical_of_smallest hx) v)
  have piv : ∀ w, ∃ j, b.repr (x w) j ≠ 0 := fun w => by
    by_contra hcon; push Not at hcon
    exact hx.ks.ne_zero w (b.repr.map_eq_zero_iff.1 (Finsupp.ext hcon))
  choose j hj using piv
  choose Y hY using fun w i => mem w i (j w)
  let P : Fin 3 → K[X] := fun i => ∑ k ∈ Finset.range (d + 1), C (⟨b.repr (a k) i, ha k i⟩ : K) * X ^ k
  have hP : ∀ i (s : ℝ), aeval s (P i) = b.repr (homVec a d 1 s) i := fun i s => by
    simp only [P, homVec, map_sum, map_mul, aeval_C, map_pow, aeval_X, one_pow, one_mul, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  classical
  let y : V → Fin 3 → M := fun w i => if w = v then inc K F M (P i) else Y w i
  -- each `y w` is a multiple of `x w`
  have ym : ∀ w, ∃ m : ℝ, m ≠ 0 ∧ ∀ i, ρ (y w i) = m * b.repr (x w) i := fun w => by
    by_cases h : w = v
    · refine ⟨c⁻¹, inv_ne_zero hc, fun i => ?_⟩
      simp only [y, ite_eq_left h]
      rw [hρ, hP, h, hv, map_smul, Finsupp.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    · refine ⟨(b.repr (x w) (j w))⁻¹, inv_ne_zero (hj w), fun i => ?_⟩
      simp only [y, ite_eq_right h]; rw [hY, div_eq_inv_mul]
  have y0 : ∀ w, y w ≠ 0 := fun w h0 => by
    obtain ⟨m, m0, h⟩ := ym w
    have := h (j w)
    rw [h0, Pi.zero_apply, map_zero] at this
    exact mul_ne_zero m0 (hj w) this.symm
  let G : Fin 3 → Fin 3 → K := fun i j => ⟨⟪b i, b j⟫_ℝ, hG i j⟩
  have orth : ∀ w w', (orthGraph x).Adj w w' → qf (fun i j => inc K F M (C (G i j))) (y w) (y w') = 0 := fun w w' a => by
    obtain ⟨m, -, h⟩ := ym w
    obtain ⟨m', -, h'⟩ := ym w'
    refine ρ.injective ?_
    have e1 : ∀ i k, ρ (inc K F M (C (G i k))) = ⟪b i, b k⟫_ℝ := fun i k => by rw [hρ, aeval_C]; rfl
    have e : ρ (qf (fun i j => inc K F M (C (G i j))) (y w) (y w')) = m * m' * ⟪x w, x w'⟫_ℝ := by
      rw [inner_repr (b := b), qf_map, qf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [e1, Function.comp_apply, Function.comp_apply, h, h']; ring
    rw [e, a.2, mul_zero, map_zero]
  have deg : ∀ i, (P i).natDegree ≤ d := fun i => by
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := Finset.mem_range.1 hk; omega
  have nz' : ∀ s : ℝ, polyAt P s ≠ 0 := fun s h0 => by
    refine nz 1 s (Or.inl one_ne_zero) (b.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => ?_))
    rw [← hP]; exact congrFun h0 i
  have lead : ∃ i, (P i).coeff d ≠ 0 := by
    have : homVec a d 0 1 = a d := by
      rw [homVec, Finset.sum_range_succ, Finset.sum_eq_zero fun k hk => ?_]
      · simp
      · have := Finset.mem_range.1 hk
        rw [zero_pow (by omega), zero_mul, zero_smul]
    have a0 := nz 0 1 (Or.inr one_ne_zero)
    rw [this] at a0
    by_contra hcon; push Not at hcon
    refine a0 (b.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => ?_))
    have := congrArg (fun r : K => (r : ℝ)) (hcon i)
    simpa [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow] using this
  exact no_odd (K := K) (F := F) (M := M) (b := b) (noCollision_of_smallest hx) vp vq vr pq qr rp (G := G) (y := y) (X := P) (fun _ _ => rfl) y0 orth hd
    (fun i => by simp only [y, ite_eq_left]) deg nz' lead hodd

/-- The same for two subfields of the real numbers. -/
theorem no_odd_sub [Fintype V] (hx : IsSmallestKS x) (hG : GramIn K b) {A B : Subfield ℝ} (le : A ≤ B) [Algebra K[X] A] [IsFractionRing K[X] A]
    (hA : ∀ p : K[X], ((algebraMap K[X] A p : A) : ℝ) = aeval t p) (hB : ∀ w i j, b.repr (x w) i / b.repr (x w) j ∈ B) {v : V} {a : ℕ → E} {d : ℕ}
    (hd : Odd d) (ha : ∀ i, KVec K b (a i)) (nz : ∀ r s : ℝ, (r ≠ 0 ∨ s ≠ 0) → homVec a d r s ≠ 0) {c : ℝ} (hc : c ≠ 0)
    (hv : x v = c • homVec a d 1 t) (hodd : Odd (A.relfinrank B)) : False := by
  rw [Subfield.relfinrank_eq_finrank_of_le le] at hodd
  generalize hM : Subfield.extendScalars le = M at hodd
  have mB : ∀ r ∈ B, r ∈ M := fun r hr => by rw [← hM]; exact hr
  haveI := Module.finite_of_finrank_pos hodd.pos
  exact no_odd_real hx hG (F := A) (M := M) (algebraMap M ℝ) hA (fun w i j => ⟨⟨_, mB _ (hB w i j)⟩, rfl⟩) hd ha nz hc hv hodd

/-- **The parity theorem.**  Some ray of a smallest system is represented by a homogeneous vector over `K` of odd degree `d` in `[1 : t]` that is not 0
at any real `[r : s]`; `t` is transcendental over `K` and lies in the field of all coordinate ratios.  Then the degree of that field over `K(t)` is even, or
infinite (`relfinrank` is 0 for an infinite degree). -/
theorem parity_hom [Fintype V] (hx : IsSmallestKS x) (hG : GramIn K b) (ht : Transcendental K t) (htE : t ∈ allField K b x) {v : V} {a : ℕ → E} {d : ℕ}
    (hd : Odd d) (ha : ∀ i, KVec K b (a i)) (nz : ∀ r s : ℝ, (r ≠ 0 ∨ s ≠ 0) → homVec a d r s ≠ 0) {c : ℝ} (hc : c ≠ 0)
    (hv : x v = c • homVec a d 1 t) : Even ((slopeField K t).relfinrank (allField K b x)) := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  have le : slopeField K t ≤ allField K b x := Subfield.closure_le.2 (Set.union_subset (fun r hr => Subfield.subset_closure (Or.inl hr))
    (Set.singleton_subset_iff.2 htE))
  letI := (toSlope K t).toAlgebra
  haveI := slope_isFraction ht
  exact no_odd_sub hx hG le toSlope_val (fun w i j => Subfield.subset_closure (Or.inr ⟨w, i, j, rfl⟩)) hd ha nz hc hv hodd

/-- Independent over `K` implies independent over the real numbers, for vectors with coordinates in `K`. -/
theorem indep_of_K {p q : E} (hp : KVec K b p) (hq : KVec K b q) (h : ∀ r ∈ K, ∀ s ∈ K, r • p + s • q = 0 → r = 0 ∧ s = 0) : Indep p q := by
  intro r s hrs
  have e : ∀ i, r * b.repr p i + s * b.repr q i = 0 := fun i => by
    have := congrArg (fun v => b.repr v i) hrs; simpa using this
  by_contra hne
  have z : ∀ i, b.repr p i = 0 ∧ b.repr q i = 0 := fun i => by
    have := h _ (hq i) _ (K.neg_mem (hp i)) (b.repr.injective (Finsupp.ext fun k => by
      simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply]
      by_cases hr : r = 0
      · have hs : s ≠ 0 := fun hs => hne ⟨hr, hs⟩
        have h1 := e i; have h2 := e k
        rw [hr, zero_mul, zero_add] at h1 h2
        rw [(mul_eq_zero.1 h1).resolve_left hs, (mul_eq_zero.1 h2).resolve_left hs]; ring
      · apply mul_left_cancel₀ hr; linear_combination b.repr q i * e k - b.repr q k * e i))
    exact ⟨neg_eq_zero.1 this.2, this.1⟩
  have p0 : p = 0 := b.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => (z i).1)
  exact one_ne_zero (h 1 K.one_mem 0 K.zero_mem (by rw [p0]; simp)).1

/-- The coordinate ratios of `p + t q` generate `K(t)`; in particular `t` belongs to the field of the system. -/
theorem t_mem_all (h0 : ∀ w, x w ≠ 0) {v : V} {p q : E} (h : Par K b t (x v) p q) (hi : Indep p q) (ht : t ∉ K) : t ∈ allField K b x := by
  have nk : ¬IsKRay K b (x v) := fun hk => by
    obtain ⟨m, km, -, e, e0, hm⟩ := hk.vec
    obtain ⟨kp, kq, c, c0, hc⟩ := h
    have key : ∀ i j, b.repr p i * b.repr q j = b.repr p j * b.repr q i := fun i j => by
      have e1 : ∀ i, e * b.repr m i = c * (b.repr p i + t * b.repr q i) := fun i => by
        rw [mul_add]
        have := congrArg (fun v => b.repr v i) (hm.symm.trans hc); simpa [mul_add] using this
      have e2 : b.repr m i * (b.repr p j + t * b.repr q j) = b.repr m j * (b.repr p i + t * b.repr q i) := by
        apply mul_left_cancel₀ (mul_ne_zero e0 c0); linear_combination c * (b.repr p j + t * b.repr q j) * e1 i - c * (b.repr p i + t * b.repr q i) * e1 j
      obtain ⟨-, z⟩ := split_zero ht (α := b.repr m i * b.repr p j - b.repr m j * b.repr p i) (β := b.repr m i * b.repr q j - b.repr m j * b.repr q i)
        (K.sub_mem (K.mul_mem (km _) (kp _)) (K.mul_mem (km _) (kp _))) (K.sub_mem (K.mul_mem (km _) (kq _)) (K.mul_mem (km _) (kq _)))
        (by linear_combination e2)
      obtain ⟨z', -⟩ := split_zero ht (α := b.repr m i * b.repr p j - b.repr m j * b.repr p i) (β := b.repr m i * b.repr q j - b.repr m j * b.repr q i)
        (K.sub_mem (K.mul_mem (km _) (kp _)) (K.mul_mem (km _) (kp _))) (K.sub_mem (K.mul_mem (km _) (kq _)) (K.mul_mem (km _) (kq _)))
        (by linear_combination e2)
      by_cases mi : b.repr m i = 0
      · by_cases mj : b.repr m j = 0
        · have h1 := e1 i; have h2 := e1 j
          rw [mi, mul_zero] at h1; rw [mj, mul_zero] at h2
          have h1 := (mul_eq_zero.1 h1.symm).resolve_left c0
          have h2 := (mul_eq_zero.1 h2.symm).resolve_left c0
          obtain ⟨a1, a2⟩ := split_zero ht (kp i) (kq i) h1
          obtain ⟨a3, a4⟩ := split_zero ht (kp j) (kq j) h2
          rw [a1, a2]; ring
        · apply mul_left_cancel₀ mj; linear_combination b.repr p j * z - b.repr q j * z'
      · apply mul_left_cancel₀ mi; linear_combination b.repr p i * z - b.repr q i * z'
    have q0 : q ≠ 0 := by rintro rfl; exact one_ne_zero (hi 0 1 (by simp)).2
    obtain ⟨j, hj⟩ : ∃ j, b.repr q j ≠ 0 := by
      by_contra hcon; push Not at hcon
      exact q0 (b.repr.map_eq_zero_iff.1 (Finsupp.ext hcon))
    refine hj (hi (b.repr q j) (-b.repr p j) (b.repr.injective (Finsupp.ext fun i => ?_))).1
    simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply]
    linear_combination key i j
  have e := rayField_par h (h0 v) nk ht
  exact rayField_le_all v (by rw [e]; exact Subfield.subset_closure (Or.inr rfl))

/-- **The parity theorem for a slope**: `x v` is a multiple of `p + t q` with `p`, `q` independent over `K`. -/
theorem parity [Fintype V] (hx : IsSmallestKS x) (hG : GramIn K b) (ht : Transcendental K t) {v : V} {p q : E} (h : Par K b t (x v) p q)
    (hpq : ∀ r ∈ K, ∀ s ∈ K, r • p + s • q = 0 → r = 0 ∧ s = 0) :
    t ∈ allField K b x ∧ Even ((slopeField K t).relfinrank (allField K b x)) := by
  have hi := indep_of_K h.left h.right hpq
  have tK : t ∉ K := fun h => ht (isAlgebraic_algebraMap (⟨t, h⟩ : K))
  have m := t_mem_all hx.ks.ne_zero h hi tK
  obtain ⟨c, hc, e⟩ := h.eq
  have hom : ∀ r s : ℝ, homVec (fun i => if i = 0 then p else q) 1 r s = r • p + s • q := fun r s => by
    simp [homVec, Finset.sum_range_succ]
  refine ⟨m, parity_hom hx hG ht m (v := v) (a := fun i => if i = 0 then p else q) odd_one (fun i => ?_) (fun r s hrs h0 => ?_) hc (by rw [hom, e, one_smul])⟩
  · split_ifs
    exacts [h.left, h.right]
  · rw [hom] at h0
    obtain ⟨h1, h2⟩ := hi r s h0
    exact hrs.elim (fun k => k h1) fun k => k h2

/-- **Any transcendence basis through the slope.**  `S` is algebraically independent over `K`, contained in the field of the system, and contains `t`.
Then the degree of the field of the system over `K(S)` is even or infinite.  (For a transcendence basis the degree is finite.) -/
theorem parity_basis [Fintype V] (hx : IsSmallestKS x) (hG : GramIn K b) {S : Set ℝ} (hS : AlgebraicIndependent K (Subtype.val : S → ℝ))
    (hSE : S ⊆ allField K b x) (htS : t ∈ S) {v : V} {p q : E} (h : Par K b t (x v) p q)
    (hpq : ∀ r ∈ K, ∀ s ∈ K, r • p + s • q = 0 → r = 0 ∧ s = 0) :
    Even ((Subfield.closure ((K : Set ℝ) ∪ S)).relfinrank (allField K b x)) := by
  set K' := Subfield.closure ((K : Set ℝ) ∪ (S \ {t})) with hK'
  have le : K ≤ K' := fun r hr => Subfield.subset_closure (Or.inl hr)
  have tr : Transcendental K' t := by
    have h1 := hS.transcendental_adjoin (s := {i | (i : ℝ) ≠ t}) (i := ⟨t, htS⟩) (by simp)
    have h2 := (IntermediateField.transcendental_adjoin_iff (F := K) (E := ℝ)).2 h1
    intro h3
    refine h2 ?_
    obtain ⟨p, p0, hp⟩ := h3
    have sub : ∀ r ∈ K', r ∈ IntermediateField.adjoin K (Subtype.val '' {i : S | (i : ℝ) ≠ t}) := fun r hr => by
      refine (Subfield.closure_le (t := (IntermediateField.adjoin K (Subtype.val '' {i : S | (i : ℝ) ≠ t})).toSubfield)).2
        (Set.union_subset (fun r hr => ?_) fun r hr => ?_) hr
      · exact (IntermediateField.adjoin K _).algebraMap_mem ⟨r, hr⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨⟨r, hr.1⟩, hr.2, rfl⟩
    let f : K' →+* IntermediateField.adjoin K (Subtype.val '' {i : S | (i : ℝ) ≠ t}) := 
      { toFun := fun r => ⟨r.1, sub r.1 r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
    refine ⟨p.map f, (Polynomial.map_ne_zero_iff f.injective).2 p0, ?_⟩
    rw [aeval_def, eval₂_map]; exact hp
  have hi := indep_of_K h.left h.right hpq
  have m : ∀ {r}, r ∈ K → r ∈ K' := fun hr => le hr
  have h' : Par K' b t (x v) p q := ⟨fun i => le (h.left i), fun i => le (h.right i), h.eq⟩
  have := (parity hx (K := K') (fun i j => le (hG i j)) tr h' fun r _ s _ hrs => hi r s hrs).2
  have e1 : slopeField K' t = Subfield.closure ((K : Set ℝ) ∪ S) := by
    apply le_antisymm
    · refine Subfield.closure_le.2 (Set.union_subset ?_ (Set.singleton_subset_iff.2 (Subfield.subset_closure (Or.inr htS))))
      exact Subfield.closure_mono (Set.union_subset_union_right _ Set.sdiff_subset)
    · refine Subfield.closure_le.2 (Set.union_subset (fun r hr => K_le_slope _ _ (le hr)) fun r hr => ?_)
      by_cases e : r = t
      · rw [e]; exact t_mem_slope _ _
      · exact K_le_slope _ _ (Subfield.subset_closure (Or.inr ⟨hr, e⟩))
  have e2 : allField K' b x = allField K b x := by
    apply le_antisymm
    · refine Subfield.closure_le.2 (Set.union_subset ?_ fun r hr => Subfield.subset_closure (Or.inr hr))
      exact Subfield.closure_le.2 (Set.union_subset (fun r hr => Subfield.subset_closure (Or.inl hr)) (Set.sdiff_subset.trans hSE))
    · exact Subfield.closure_mono (Set.union_subset_union_left _ le)
  rwa [e1, e2] at this

end RaySign
