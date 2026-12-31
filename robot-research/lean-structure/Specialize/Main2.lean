import Specialize.Main1
import Specialize.Order
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Sections 3 and 4 of 069c

* `real_place`: every valuation ring of `F` whose residue field embeds in `ℝ` contains all squared cosines; reduction gives a placement.
* `algebraic_injective`, `algebraic_embedding`: for algebraic squared cosines all substitutions come from real embeddings of `F`.
-/

open scoped InnerProductSpace
open TriangleRules CosineField DyadicAngles

namespace Specialize

variable {V : Type} {x : V → E}

/-- Every valuation ring of `F` with a residue field that embeds in `ℝ` contains the ring `A`. -/
theorem place_integral (hx : IsKS x) (O : ValuationSubring (cosField x)) (ρ : IsLocalRing.ResidueField O →+* ℝ) (v w : V) :
    RealEmbeddings.cosF x v w ∈ O := by
  refine bounded_mem O ρ _ fun i j => ?_
  obtain ⟨h0, h1, -⟩ := @RealEmbeddings.image_bounds V x hx (cosField x) _ i j (RingHom.id (cosField x)) v w
  exact ⟨h0, h1⟩

/-- A subring of `ℝ` inside a valuation ring of a subfield maps to it. -/
theorem to_place {A : Subring ℝ} {F : Subfield ℝ} (O : ValuationSubring F) (h : A ≤ O.toSubring.map F.subtype) :
    ∃ i : A →+* O, ∀ t : A, ((i t : F) : ℝ) = t := by
  let e := O.toSubring.equivMapOfInjective F.subtype F.subtype_injective
  refine ⟨(e.symm : _ →+* O.toSubring).comp (Subring.inclusion h), fun t => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (Subring.inclusion h t))

/-- **Every real place is usable** (section 3): the residues of the squared cosines at any place of `F` with residue field in `ℝ` are the
squared cosines of a real placement.  The place need not be compatible with the ordering that `F` has as a subfield of `ℝ`. -/
theorem real_place (hx : IsKS x) (O : ValuationSubring (cosField x)) (ρ : IsLocalRing.ResidueField O →+* ℝ) :
    ∃ (m : ∀ v w, RealEmbeddings.cosF x v w ∈ O) (y : V → E), (∀ v, y v ≠ 0) ∧ Uncolourable y ∧
      (∀ v w, cosSq (y v) (y w) = ρ (IsLocalRing.residue O ⟨_, m v w⟩)) ∧ ∀ v w, ⟪x v, x w⟫_ℝ = 0 → ⟪y v, y w⟫_ℝ = 0 := by
  have m := place_integral hx O ρ
  obtain ⟨i, hi'⟩ := to_place (A := angleRing x) O (by
    refine Subring.closure_le.2 ?_
    rintro _ ⟨v, w, rfl⟩
    exact ⟨_, m v w, rfl⟩)
  have hi : ∀ v w, i (ang x v w) = ⟨RealEmbeddings.cosF x v w, m v w⟩ := fun v w =>
    Subtype.ext (Subtype.ext (hi' (ang x v w)))
  obtain ⟨y, -, hy⟩ := substitution hx.ne_zero hx.uncolourable ((ρ.comp (IsLocalRing.residue O)).comp i)
  refine ⟨m, y, hy.ne_zero, hy.uncolourable hx.ne_zero hx.uncolourable, fun v w => ?_, fun v w => hy.orth hx.ne_zero⟩
  rw [hy.table, RingHom.comp_apply, hi, RingHom.comp_apply]

/-- **Algebraic squared cosines** (section 4): every ring map from `A` to `ℝ` is injective. -/
theorem algebraic_injective (ha : ∀ v w, IsAlgebraic ℚ (cosSq (x v) (x w))) (φ : angleRing x →+* ℝ) : Function.Injective φ := by
  have alg : ∀ a : angleRing x, IsAlgebraic ℤ a := by
    intro a
    have : angleRing x ≤ (algebraicClosure ℚ ℝ).toSubring := by
      refine Subring.closure_le.2 ?_
      rintro _ ⟨v, w, rfl⟩
      exact mem_algebraicClosure_iff.2 (ha v w)
    have h : IsAlgebraic ℚ (a : ℝ) := mem_algebraicClosure_iff.1 (this a.2)
    have h' : IsAlgebraic ℤ (a : ℝ) := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).2 h
    obtain ⟨p, hp, e⟩ := h'
    refine ⟨p, hp, Subtype.ext ?_⟩
    rw [ZeroMemClass.coe_zero, ← e]
    exact (Polynomial.aeval_algHom_apply (angleRing x).subtype.toIntAlgHom a p).symm
  rw [injective_iff_map_eq_zero]
  intro a h0
  by_contra hne
  obtain ⟨n, hn, b, hb⟩ := (alg a).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hne)
  have := congrArg φ hb
  rw [map_mul, h0, zero_mul, eq_intCast, map_intCast] at this
  exact hn (by exact_mod_cast this)

/-- **Then it is the restriction of a real embedding of the field `F`.** -/
theorem algebraic_embedding (ha : ∀ v w, IsAlgebraic ℚ (cosSq (x v) (x w))) (φ : angleRing x →+* ℝ) :
    ∃ σ : cosField x →+* ℝ, ∀ v w, σ (RealEmbeddings.cosF x v w) = φ (ang x v w) := by
  have le : angleRing x ≤ (cosField x).toSubring := by
    refine Subring.closure_le.2 ?_
    rintro _ ⟨v, w, rfl⟩
    exact cosSq_mem x v w
  let : Algebra (angleRing x) (cosField x) := (Subring.inclusion le).toAlgebra
  have : FaithfulSMul (angleRing x) (cosField x) := (faithfulSMul_iff_algebraMap_injective _ _).2 (Subring.inclusion_injective le)
  have : IsFractionRing (angleRing x) (cosField x) := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨a, ha, b, hb, e⟩ := Subfield.mem_closure_iff.1 z.2
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext e.symm⟩
  exact ⟨IsFractionRing.lift (algebraic_injective ha φ), fun v w => IsFractionRing.lift_algebraMap (algebraic_injective ha φ) (ang x v w)⟩

end Specialize
