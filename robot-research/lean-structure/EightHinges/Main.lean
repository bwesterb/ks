import EightHinges.Reconstruct
import EightHinges.Kernel
import ForcedOne24.Main

/-!
# At least eight hinges: main theorems (math-model 079b; 079 sections 1 and 5)

Hypotheses of the two theorems of 079b: `ThreeLoose.ZeroNeeds 20`, `ForcedOne.OneNeeds 24`.  The theorems on 079 have no named input.
-/

open Matrix Hinges
open scoped InnerProductSpace
open TriangleRules BowTies OneCut

namespace EightHinges

/-- **079b for one derivation**: at least eight hinges. -/
theorem eight_for_derivations : EightForDerivations := fun h20 h24 _ _ _ hc hn _ _ _ P => eight ⟨hc, hn, h20, h24, P⟩

/-- **079b, the theorem**: at least eight rays with a transcendental squared cosine between two neighbours. -/
theorem eight_for_fields : EightForFields := eight_fields

/-- The same, with the searches behind the two inputs as the only hypothesis. -/
theorem eight_from_searches (S : ForcedOne24.Searches) (V : Type) [Fintype V] (y : V → E) (hc : RayCritical y) (hn : Fintype.card V ≤ 31)
    (hu : ∀ v, ‖y v‖ = 1) (k : Subfield ℝ) (hk : ∃ u w, Transcendental k (⟪y u, y w⟫_ℝ ^ 2)) : 8 ≤ {v | FieldHinge k y v}.ncard :=
  eight_fields (SeventeenActive.zeroNeeds_twenty S.fifteen S.sixteen) S.oneNeeds_24 V y hc hn hu k hk

/-- **Section 1**: a block with two hinges `a`, `b` is a right angle, or the gadget of Clifton, or there are exactly eight hinges. -/
theorem two_hinge_block {V : Type} [Fintype V] {y : V → E} {L : Subfield ℝ} {x : V → Fin 3 → L} {D : Derivation ℤ L L} (S : Setting y L x D)
    {A : Fin 3 → L} {a b : V} (ab : a ≠ b) (tr : ∀ w, w ∈ Block x D A ∧ Hinge x D w ↔ w = a ∨ w = b) :
    Block x D A = {a, b} ∧ Orth y a b ∨ SmallCuts.IsClifton y (Block x D A) a b ∨ {v | Hinge x D v}.ncard = 8 := two_block S ab tr

/-- **Section 1, the calculation**: if the large side of a Clifton cut has a constant shape, all six interior rays are hinges. -/
theorem clifton_calculation {F V : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {x : V → Fin 3 → F} {D : Derivation ℤ F F}
    (hu : UnitRays x) (hd : Distinct x) {A : Fin 3 → F} {p q r u v y w z : V} (h : Small x D A p q r u v y w z) :
    Hinge x D r ∧ Hinge x D u ∧ Hinge x D v ∧ Hinge x D y ∧ Hinge x D w ∧ Hinge x D z := h.all hu hd

/-- **Section 2, inequality (1).** -/
theorem incidence {α : Type*} [DecidableEq α] {H : Finset α} {B : Finset (Finset α)} (F : Family H B) {s : Finset α} (hs : s ∈ B) :
    s.card + ∑ u ∈ s, ∑ t ∈ B with t ≠ s ∧ u ∈ t, (t.card - 1) ≤ H.card := F.incidence hs

/-- **Section 2**: with at most seven hinges there are exactly two disjoint triples, three pairs that match them, and no other block. -/
theorem only_prism {α : Type*} [DecidableEq α] {H : Finset α} {B : Finset (Finset α)} (F : Family H B) (ne : H.Nonempty) (h7 : H.card ≤ 7) :
    ∃ a b, Prism H B a b := F.prism ne h7

/-- **Section 3**: two blocks joined by three right angles at three different rays on each side are one block. -/
theorem three_contacts {V : Type} {L : Subfield ℝ} {x : V → Fin 3 → L} {D : Derivation ℤ L L} (hu : UnitRays x) (hd : Distinct x) {A B : Fin 3 → L}
    {a b : Fin 3 → V} (ha : ∀ i, a i ∈ Block x D A) (hb : ∀ i, b i ∈ Block x D B) (ia : Function.Injective a) (ib : Function.Injective b)
    (o : ∀ i, x (a i) ⬝ᵥ x (b i) = 0) : A = B := contacts hu hd ⟨_, ha 0⟩ ⟨_, hb 0⟩ ha hb ia ib o

/-! ### 079 -/

/-- **079, section 1**: a derivation of `L = K(T)`, `T` finite, whose constants are exactly the numbers algebraic over `k`. -/
theorem derivation_theorem (k : Subfield ℝ) {T : Set ℝ} (hT : T.Finite) :
    ∃ D : Derivation ℤ (bigField k T) (bigField k T), ∀ a, D a = 0 ↔ IsAlgebraic k (a : ℝ) := exact_derivation k hT

section
variable {V : Type} [Fintype V] {y : V → E} {k : Subfield ℝ}

/-- **079, theorem, first item**, for a field `k`. -/
theorem field_span (M : MovingOver k y) (h₀ : V) (n : E) (hn : ∀ h, FieldHinge k y h → h ≠ h₀ → ⟪n, y h⟫_ℝ = 0) : n = 0 := M.span h₀ n hn

/-- **079, section 5**: `K`, the inner products of the hinges and one square root `δ` give all inner products. -/
theorem field_reconstruction (M : MovingOver k y) : ∃ δ : ℝ, δ ≠ 0 ∧ δ ^ 2 ∈ hingeField k y 0 ∧ ∀ z z', ⟪y z, y z'⟫_ℝ ∈ hingeField k y δ := by
  obtain ⟨a, b, c, ha, hb, hc, h0⟩ := M.three
  refine ⟨_, h0, ?_, M.reconstruction ha hb hc h0⟩
  have m : ∀ i j : Fin 3, ⟪y (![a, b, c] i), y (![a, b, c] j)⟫_ℝ ∈ hingeField k y 0 := fun i j =>
    Subfield.subset_closure (Or.inl (Or.inr ⟨_, _, by fin_cases i <;> assumption, by fin_cases j <;> assumption, rfl⟩))
  rw [det_sq, Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  set F := hingeField k y 0
  exact F.sub_mem (F.add_mem (F.add_mem (F.sub_mem (F.sub_mem (F.mul_mem (F.mul_mem (m _ _) (m _ _)) (m _ _)) (F.mul_mem (F.mul_mem (m _ _) (m _ _)) (m _ _)))
    (F.mul_mem (F.mul_mem (m _ _) (m _ _)) (m _ _))) (F.mul_mem (F.mul_mem (m _ _) (m _ _)) (m _ _))) (F.mul_mem (F.mul_mem (m _ _) (m _ _)) (m _ _)))
    (F.mul_mem (F.mul_mem (m _ _) (m _ _)) (m _ _))

/-- The squared cosines at pairs of hinges, and all squared cosines. -/
def hingeSquares (k : Subfield ℝ) (y : V → E) : Set ℝ := {a | ∃ g h, FieldHinge k y g ∧ FieldHinge k y h ∧ a = ⟪y g, y h⟫_ℝ ^ 2}
def allSquares (y : V → E) : Set ℝ := {a | ∃ g h, a = ⟪y g, y h⟫_ℝ ^ 2}

/-- **079, theorem, second item**: the squared cosines of the hinges have the same transcendence degree over `k` as all squared cosines. -/
theorem field_trdeg (M : MovingOver k y) : Algebra.trdeg k (IntermediateField.adjoin k (hingeSquares k y)) =
    Algebra.trdeg k (IntermediateField.adjoin k (allSquares y)) := by
  set S := IntermediateField.adjoin k (hingeSquares k y) with hS
  set S' := IntermediateField.adjoin k (allSquares y) with hS'
  have le : S ≤ S' := IntermediateField.adjoin.mono _ _ _ (by rintro r ⟨g, h, -, -, e⟩; exact ⟨g, h, e⟩)
  have eS : squareField k y = S.toSubfield := by
    have : S.toSubfield = Subfield.closure (Set.range (algebraMap k ℝ) ∪ hingeSquares k y) := rfl
    rw [this, squareField]
    congr 2
    ext r
    exact ⟨fun h => ⟨⟨r, h⟩, rfl⟩, fun ⟨a, h⟩ => h ▸ a.2⟩
  have alg : ∀ z z', IsAlgebraic S (⟪y z, y z'⟫_ℝ ^ 2) := fun z z' => by
    have h := M.algebraic z z'
    rw [eS] at h
    exact h
  letI := (IntermediateField.inclusion le).toRingHom.toAlgebra
  haveI t1 : IsScalarTower k S S' := .of_algebraMap_eq fun _ => rfl
  haveI t2 : IsScalarTower S S' ℝ := .of_algebraMap_eq fun _ => rfl
  have sub : S'.toSubfield ≤ (algebraicClosure S ℝ).toSubfield := by
    have : S'.toSubfield = Subfield.closure (Set.range (algebraMap k ℝ) ∪ allSquares y) := rfl
    rw [this]
    refine Subfield.closure_le.2 ?_
    rintro r (⟨a, rfl⟩ | ⟨g, h, rfl⟩)
    · exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (algebraMap k S a))
    · exact mem_algebraicClosure_iff.2 (alg g h)
  haveI : Algebra.IsAlgebraic S S' := ⟨fun x => by
    have h : IsAlgebraic S (algebraMap S' ℝ x) := mem_algebraicClosure_iff.1 (sub x.2)
    exact (isAlgebraic_algebraMap_iff (algebraMap S' ℝ).injective).1 h⟩
  haveI : FaithfulSMul k S := (faithfulSMul_iff_algebraMap_injective k S).2 (algebraMap k S).injective
  haveI : FaithfulSMul S S' := (faithfulSMul_iff_algebraMap_injective S S').2 (algebraMap S S').injective
  have := _root_.trdeg_add_eq k S (A := S')
  rwa [_root_.trdeg_eq_zero (R := S) (A := S'), add_zero] at this
end

end EightHinges
