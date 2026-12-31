import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Relrank
import Mathlib.Basic.Real.Basic

/-!
# Square classes: numbers whose squares lie in a field

For numbers `z` with `z² ∈ L`: a sum of such numbers that lies in `L` splits into the sums over the classes modulo `L`, and each of them is 0 except the one of `L` itself
(`class_sum`).  The proof uses independence of characters of the Galois group; the text argues with a basis of products.  `cl L z` is the class of `z` in `ℝˣ / Lˣ`.
-/

open IntermediateField

namespace SignField

section General
variable {K M ι : Type*} [Field K] [Field M] [Algebra K M]

theorem normal_simple {s : M} (hs : ∃ a : K, s ^ 2 = algebraMap K M a) : Normal K K⟮s⟯ := by
  obtain ⟨a, ha⟩ := hs
  have hp : (Polynomial.X ^ 2 - Polynomial.C a).Monic := Polynomial.monic_X_pow_sub_C a two_ne_zero
  have hr : Polynomial.aeval s (Polynomial.X ^ 2 - Polynomial.C a) = 0 := by simp [ha]
  have hi : IsIntegral K s := ⟨_, hp, by simpa [Polynomial.aeval_def] using hr⟩
  have h1 := Polynomial.natDegree_le_of_dvd (minpoly.dvd K s hr) hp.ne_zero
  rw [Polynomial.natDegree_X_pow_sub_C, ← adjoin.finrank hi] at h1
  have : FiniteDimensional K K⟮s⟯ := adjoin.finiteDimensional hi
  have pos : 0 < Module.finrank K K⟮s⟯ := Module.finrank_pos
  by_cases h2 : Module.finrank K K⟮s⟯ = 2
  · have : Algebra.IsQuadraticExtension K K⟮s⟯ := { finrank_eq_two' := h2 }
    infer_instance
  · have h3 : Module.finrank K K⟮s⟯ = 1 := by omega
    rw [IntermediateField.finrank_eq_one_iff.1 h3]
    infer_instance

/-- **Sums split into classes.**  `z i ≠ 0`, `(z i)² ∈ K`, `∑ z i ∈ K`.  Then for every `j` with `z j ∉ K` the `z i` in the class of `z j` have sum 0. -/
theorem class_sum_gen [CharZero K] [Fintype ι] (z : ι → M) (h0 : ∀ i, z i ≠ 0) (h2 : ∀ i, ∃ a : K, z i ^ 2 = algebraMap K M a) {c : K} (hs : ∑ i, z i = algebraMap K M c) {j : ι}
    (hj : ¬∃ a : K, z j = algebraMap K M a) [DecidablePred fun i => ∃ a : K, z i * z j = algebraMap K M a] :
    ∑ i, (if ∃ a : K, z i * z j = algebraMap K M a then z i else 0) = 0 := by
  classical
  let N : IntermediateField K M := ⨆ i, K⟮z i⟯
  have : ∀ i, Normal K K⟮z i⟯ := fun i => normal_simple (h2 i)
  have : Normal K N := IntermediateField.normal_iSup (F := K) (K := M) (t := fun i => K⟮z i⟯)
  have : ∀ i, FiniteDimensional K K⟮z i⟯ := fun i => by
    obtain ⟨a, ha⟩ := h2 i
    exact adjoin.finiteDimensional ⟨_, Polynomial.monic_X_pow_sub_C a two_ne_zero, by simp [ha]⟩
  have : FiniteDimensional K N := finiteDimensional_iSup_of_finite
  have : IsGalois K N := {}
  have mem : ∀ i, z i ∈ N := fun i => (le_iSup (fun i => K⟮z i⟯) i) (mem_adjoin_simple_self K (z i))
  let y : ι → N := fun i => ⟨z i, mem i⟩
  have y0 : ∀ i, y i ≠ 0 := fun i h => h0 i (congrArg Subtype.val h)
  have fix : ∀ w : N, (∀ s : N ≃ₐ[K] N, s w = w) → ∃ a : K, (w : M) = algebraMap K M a := fun w hw => by
    obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed w).2 hw
    exact ⟨a, by rw [← ha]; rfl⟩
  have ysq : ∀ i, ∃ a : K, y i ^ 2 = algebraMap K N a := fun i => (h2 i).imp fun a ha => Subtype.ext ha
  -- the sign characters
  let χ : ι → (N ≃ₐ[K] N) →* N := fun i =>
    { toFun := fun s => s (y i) / y i
      map_one' := div_self (y0 i)
      map_mul' := fun s t => by
        have e : ∀ s : N ≃ₐ[K] N, s (y i) = y i ∨ s (y i) = -y i := fun s => by
          obtain ⟨a, ha⟩ := ysq i
          rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, ha, AlgEquiv.commutes]
        rw [AlgEquiv.mul_apply]
        rcases e s with h | h <;> rcases e t with h' | h' <;> simp [h, h', y0 i] }
  have act : ∀ i s, s (y i) = χ i s * y i := fun i s => (div_mul_cancel₀ _ (y0 i)).symm
  have sq1 : ∀ i s, χ i s * χ i s = 1 := fun i s => by
    obtain ⟨a, ha⟩ := ysq i
    show s (y i) / y i * (s (y i) / y i) = 1
    rw [div_mul_div_comm, ← map_mul, ← pow_two, ha, AlgEquiv.commutes, div_self]
    rw [← ha]; exact pow_ne_zero 2 (y0 i)
  have same : ∀ i, χ i = χ j ↔ ∃ a : K, z i * z j = algebraMap K M a := fun i => by
    constructor
    · intro h
      refine fix (y i * y j) fun s => ?_
      rw [map_mul, act i, act j, h]; linear_combination (y i * y j) * sq1 j s
    · rintro ⟨a, ha⟩
      have ha' : y i * y j = algebraMap K N a := Subtype.ext ha
      ext s : 1
      have := congrArg s ha'
      rw [AlgEquiv.commutes, ← ha', map_mul, act i, act j] at this
      have e : χ i s * χ j s = 1 := mul_right_cancel₀ (mul_ne_zero (y0 i) (y0 j)) (by linear_combination this)
      linear_combination χ j s * e - χ i s * sq1 j s
  have ne1 : (1 : (N ≃ₐ[K] N) →* N) ≠ χ j := fun h => hj (fix (y j) fun s => by rw [act j, ← h]; simp)
  let f : ((N ≃ₐ[K] N) →* N) →₀ N := ∑ i, Finsupp.single (χ i) (y i) - Finsupp.single 1 (algebraMap K N c)
  have hf : f = 0 := by
    refine (linearIndependent_iff.1 (linearIndependent_monoidHom (N ≃ₐ[K] N) N)) f ?_
    ext s : 1
    have e : ∑ i, y i = algebraMap K N c := Subtype.ext (by simpa [y] using hs)
    have e' := congrArg s e
    rw [map_sum, AlgEquiv.commutes] at e'
    simp only [f, map_sub, map_sum, Finsupp.linearCombination_single, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, MonoidHom.one_apply, mul_one,
      Pi.zero_apply]
    rw [sub_eq_zero, ← e']
    exact Finset.sum_congr rfl fun i _ => by rw [act]; ring
  have h := DFunLike.congr_fun hf (χ j)
  simp only [f, Finsupp.sub_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, ne1, ite_false, sub_zero, Finsupp.zero_apply, same] at h
  have h' := congrArg (Subtype.val : N → M) h
  rw [AddSubmonoidClass.coe_finsetSum] at h'
  refine Eq.trans ?_ h'
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> rfl

end General

/-- The same for a subfield of the real numbers. -/
theorem class_sum {ι : Type*} [Fintype ι] {L : Subfield ℝ} (z : ι → ℝ) (h0 : ∀ i, z i ≠ 0) (h2 : ∀ i, z i ^ 2 ∈ L) (hs : ∑ i, z i ∈ L) {j : ι} (hj : z j ∉ L)
    [DecidablePred fun i => z i * z j ∈ L] : ∑ i, (if z i * z j ∈ L then z i else 0) = 0 := by
  classical
  have e : ∀ r : ℝ, (∃ a : L, r = algebraMap L ℝ a) ↔ r ∈ L := fun r => ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun h => ⟨⟨r, h⟩, rfl⟩⟩
  have := class_sum_gen (K := L) z h0 (fun i => (e _).2 (h2 i)) (c := ⟨_, hs⟩) rfl (j := j) (fun h => hj ((e _).1 h))
  simpa only [e] using this

/-! ### The group of classes -/

/-- The nonzero numbers of `L` inside the group of nonzero real numbers. -/
def unitsIn (L : Subfield ℝ) : Subgroup ℝˣ where
  carrier := {u | (u : ℝ) ∈ L}
  one_mem' := L.one_mem
  mul_mem' := fun h h' => L.mul_mem h h'
  inv_mem' := fun {u} h => by show ((u⁻¹ : ℝˣ) : ℝ) ∈ L; rw [Units.val_inv_eq_inv_val]; exact L.inv_mem h

/-- The group of nonzero real numbers modulo those of `L`. -/
def Cls (L : Subfield ℝ) : Type := ℝˣ ⧸ unitsIn L

noncomputable instance (L : Subfield ℝ) : CommGroup (Cls L) := inferInstanceAs (CommGroup (ℝˣ ⧸ unitsIn L))

open Classical in
/-- The class of a nonzero number modulo `L` (1 for the number 0). -/
noncomputable def cl (L : Subfield ℝ) (z : ℝ) : Cls L := if h : z ≠ 0 then (QuotientGroup.mk (Units.mk0 z h) : ℝˣ ⧸ unitsIn L) else 1

variable {L : Subfield ℝ} {z w : ℝ}

theorem cl_of_ne (hz : z ≠ 0) : cl L z = (QuotientGroup.mk (Units.mk0 z hz) : ℝˣ ⧸ unitsIn L) := by unfold cl; exact dite_eq_left hz

theorem cl_mul (hz : z ≠ 0) (hw : w ≠ 0) : cl L (z * w) = cl L z * cl L w := by
  rw [cl_of_ne hz, cl_of_ne hw, cl_of_ne (mul_ne_zero hz hw), Units.mk0_mul]; rfl

theorem cl_eq_one (hz : z ≠ 0) : cl L z = 1 ↔ z ∈ L := by
  rw [cl_of_ne hz]; exact QuotientGroup.eq_one_iff (N := unitsIn L) _

theorem cl_sq (h : z ^ 2 ∈ L) : cl L z * cl L z = 1 := by
  by_cases hz : z = 0
  · rw [show cl L z = 1 by simp [cl, hz], one_mul]
  · rw [← cl_mul hz hz, cl_eq_one (mul_ne_zero hz hz), ← pow_two]; exact h

theorem cl_eq (hz : z ≠ 0) (hw : w ≠ 0) (h : w ^ 2 ∈ L) : cl L z = cl L w ↔ z * w ∈ L := by
  rw [← cl_eq_one (mul_ne_zero hz hw), cl_mul hz hw]
  constructor
  · intro e; rw [e]; exact cl_sq h
  · intro e; rw [← mul_one (cl L z), ← cl_sq (L := L) h, ← mul_assoc, e, one_mul]

theorem cl_neg (hz : z ≠ 0) : cl L (-z) = cl L z := by
  rw [show -z = -1 * z by ring, cl_mul (by norm_num) hz, (cl_eq_one (by norm_num)).2 (L.neg_mem L.one_mem), one_mul]

end SignField
