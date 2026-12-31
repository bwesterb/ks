import DisjointObstructions.Crossing
import SmallestTwoFailures.Main

/-! # Two disjoint failures of proper three-colouring through 31 rays (049zzk): the theorem and its consequences -/

open scoped Classical InnerProductSpace
open TriangleRules hiding cross
open BowTies hiding cross
open BalancedCuts OneCopy SmallestTwoFailures

namespace DisjointObstructions

variable {X A B D : Finset Ray}

/-! ### Section 1, no hypothesis -/

theorem main_terminals : Terminals := terminals
theorem main_crossings : Crossings := crossings
theorem main_table : Table := table
theorem main_assignment : Assignment := assignment
theorem main_formal_rule : FormalRule := formal_rule

/-! ### The theorem -/

/-- **Yu-Oh and a disjoint minimal failure with eighteen rays** do not fit in a covered family with at most 31 rays. -/
theorem no_eighteen (S : SearchEighteen) {U : E ≃ₗᵢ[ℝ] E} (cov : AllCovered rep X) (le : X.card ≤ 31) (hU : copy U ⊆ X) (hD : D ⊆ X) (d : Disjoint (copy U) D) (m : Minimal D) (h : D.card = 18) : False := by
  have e : copy U ∪ D = X := Finset.eq_of_subset_of_card_le (Finset.union_subset hU hD) (by rw [Finset.card_union_of_disjoint d, card_copy, h]; exact le)
  obtain ⟨K, pos, im, a⟩ := assignment U D d (by rw [e]; exact cov)
  exact S D m h K pos im a

/-- **Two disjoint minimal failures are two copies of Yu-Oh.** -/
theorem two_copies (I : Inputs) (cov : AllCovered rep X) (le : X.card ≤ 31) (hA : A ⊆ X) (hB : B ⊆ X) (d : Disjoint A B) (mA : Minimal A) (mB : Minimal B) : (∃ U, A = copy U) ∧ ∃ V, B = copy V := by
  obtain ⟨t, ht⟩ := RigidFifteen.exists_root
  have main : ∀ A B : Finset Ray, A ⊆ X → B ⊆ X → Disjoint A B → Minimal A → Minimal B → A.card ≤ B.card → (∃ U, A = copy U) ∧ ∃ V, B = copy V := by
    intro A B hA hB d mA mB ab
    have sub := Finset.union_subset hA hB
    have c : A.card + B.card = (A ∪ B).card := (Finset.card_union_of_disjoint d).symm
    rcases pair_cases I.enumeration I.twoLoose ht cov le hA hB d mA mB ab with ⟨U, V, h, h'⟩ | ⟨U, rfl, k⟩ | ⟨U, rfl, k, k'⟩ | ⟨a, k, k'⟩
    · exact ⟨⟨U, h⟩, V, h'⟩
    · exact (no_eighteen I.eighteen cov le hA hB d mB k).elim
    · exact (no_sixteen I.twoLoose I.sixteenTests cov k' hA hB d mB k).elim
    · have e : A ∪ B = X := Finset.eq_of_subset_of_card_le sub (by omega)
      exact absurd (by rw [e]; exact cov) (I.fifteenSixteen t ht A B a mB k' d)
  rcases Nat.le_total A.card B.card with k | k
  · exact main A B hA hB d mA mB k
  · exact (main B A hB hA d.symm mB mA k).symm

theorem main (I : Inputs) : Main := fun X cov le A hA B hB d fA fB => by
  obtain ⟨A', a, mA⟩ := exists_minimal rfl fA
  obtain ⟨B', b, mB⟩ := exists_minimal rfl fB
  have d' : Disjoint A' B' := Finset.disjoint_of_subset_left a (Finset.disjoint_of_subset_right b d)
  obtain ⟨⟨U, rfl⟩, V, rfl⟩ := two_copies I cov le (a.trans hA) (b.trans hB) d' mA mB
  have t := copies_thirty I.room cov le (a.trans hA) (b.trans hB) d'
  refine ⟨⟨U, a⟩, ⟨V, b⟩, t.1, ?_⟩
  by_cases e : X.card = 30
  · obtain ⟨g, s, c, rfl⟩ := t.2 e
    rw [(families g s c).2.2.2.2.2.1]; norm_num
  · exact thirty_one I.room I.tight X cov (by omega) U V (a.trans hA) (b.trans hB) d'

/-- **Ray-critical systems**: from the degrees alone. -/
theorem none_critical (I : Inputs) : NoneDisjoint RayCritical := fun X h le ⟨A, hA, B, hB, d, fA, fB⟩ => by
  have := (main I X h.covered le A hA B hB d fA fB).2.2.2
  rw [h.degTwo] at this; simp at this

/-- **Covered systems without a KS colouring**, with 049zze (`OneCopy.Positions`) for the two copies. -/
theorem none_uncolourable (I : Inputs) (P : Positions) : NoneDisjoint Uncolourable := fun X h le ⟨A, hA, B, hB, d, fA, fB⟩ => by
  obtain ⟨⟨U, hU⟩, ⟨V, hV⟩, -⟩ := main I X h.1 le A hA B hB d fA fB
  have hU' := hU.trans hA
  have hV' := hV.trans hB
  exact not_disjoint P ⟨hU', hV', le, fun p hp => h.1 p (hU' (body_copy hp)), fun p hp => h.1 p (hV' (body_copy hp))⟩ h.2 (Finset.disjoint_of_subset_left hU (Finset.disjoint_of_subset_right hV d))

/-! ### Consequences -/

theorem complements {P : Finset Ray → Prop} (h : NoneDisjoint P) : Complements P := fun X hX le A hA fA => by
  by_contra k
  exact h X hX le ⟨A, hA, X \ A, Finset.sdiff_subset, Finset.disjoint_sdiff, fA, k⟩

/-- A proper three-colouring gives a KS colouring: its first class. -/
theorem failure_of (h : ¬Colourable X) : Failure X := fun ⟨χ⟩ => h ⟨{v | ∃ k : v ∈ X, χ ⟨v, k⟩ = 0}, fun v ⟨k, _⟩ => k, fun v ⟨k, e⟩ w ⟨k', e'⟩ ne o => by
    have : (graph X).Adj ⟨v, k⟩ ⟨w, k'⟩ := ⟨fun h => ne (congrArg Subtype.val h), o⟩
    exact χ.valid this (e.trans e'.symm), fun T hT mem => by
    have inj : Function.Injective fun i => χ ⟨T i, mem i⟩ := fun i j e => by
      by_contra ij
      have o := hT i j ij
      exact χ.valid (show (graph X).Adj ⟨T i, mem i⟩ ⟨T j, mem j⟩ from ⟨fun h => perp_ne o (congrArg Subtype.val h), o⟩) e
    obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.1 inj) 0
    exact ⟨i, mem i, hi⟩⟩

theorem three_minimal {P : Finset Ray → Prop} (h : NoneDisjoint P) (un : ∀ X, P X → ¬Colourable X) : ThreeMinimal P := fun X hX le del => by
  have pair : ∀ A ⊆ X, ∀ B ⊆ X, Minimal A → Minimal B → ¬Disjoint A B := fun A hA B hB mA mB d => h X hX le ⟨A, hA, B, hB, d, mA.1, mB.1⟩
  have miss : ∀ v, ∃ A ⊆ X, Minimal A ∧ v ∉ A := fun v => by
    by_cases hv : v ∈ X
    · obtain ⟨A, a, m⟩ := exists_minimal rfl (del v hv)
      exact ⟨A, a.trans (Finset.erase_subset _ _), m, fun k => Finset.notMem_erase v X (a k)⟩
    · obtain ⟨A, a, m⟩ := exists_minimal rfl (failure_of (un X hX))
      exact ⟨A, a, m, fun k => hv (a k)⟩
  refine ⟨pair, miss, ?_⟩
  obtain ⟨A, hA, mA⟩ := exists_minimal rfl (failure_of (un X hX))
  -- a common ray of the first with itself, then of the first two
  obtain ⟨v, vA, -⟩ := Finset.not_disjoint_iff.1 (pair A hA A hA mA mA)
  obtain ⟨B, hB, mB, vB⟩ := miss v
  obtain ⟨w, wA, wB⟩ := Finset.not_disjoint_iff.1 (pair A hA B hB mA mB)
  obtain ⟨C, hC, mC, wC⟩ := miss w
  have mem : ∀ {A}, A ⊆ X → Minimal A → A ∈ X.powerset.filter Minimal := fun h m => Finset.mem_filter.2 ⟨Finset.mem_powerset.2 h, m⟩
  have ab : A ≠ B := by rintro rfl; exact vB vA
  have ac : A ≠ C := by rintro rfl; exact wC wA
  have bc : B ≠ C := by rintro rfl; exact wC wB
  exact Finset.two_lt_card.2 ⟨A, mem hA mA, B, mem hB mB, C, mem hC mC, ab, ac, bc⟩

/-- **All consequences for ray-critical systems.** -/
theorem critical_all (I : Inputs) : NoneDisjoint RayCritical ∧ Complements RayCritical ∧ ThreeMinimal RayCritical :=
  ⟨none_critical I, complements (none_critical I), three_minimal (none_critical I) fun _ h => h.1⟩

/-- **All consequences for covered systems without a KS colouring.** -/
theorem uncolourable_all (I : Inputs) (P : Positions) : NoneDisjoint Uncolourable ∧ Complements Uncolourable ∧ ThreeMinimal Uncolourable :=
  ⟨none_uncolourable I P, complements (none_uncolourable I P), three_minimal (none_uncolourable I P) fun _ h => h.2⟩

end DisjointObstructions
