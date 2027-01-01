import CommonVertex.Small
import SmallestTwoFailures.Examples

/-!
# Controls

`root_graph`: the premises of `Roots` can be met (the polarity graph of the plane over the field with four elements, without one self-polar point).
`sharp`: 26 rays with two disjoint failures: the theorem fails without a bound on the number of rays; so there are minimal counterexamples and extensions with at most 26 rays (`extension`).
`one_needed`: thirteen rays that need one deletion.  `keystone_ks`: in `Keystone` the family must have no KS colouring.
-/

/-- The polarity graph without one self-polar point. -/
def CommonVertex.edges20 : List (ℕ × ℕ) :=
  [(0, 15), (0, 16), (0, 17), (0, 18), (0, 19), (1, 2), (1, 6), (1, 10), (1, 14), (1, 15), (2, 5), (2, 9), (2, 13), (2, 15), (3, 4), (3, 5), (3, 6), (3, 19), (4, 10), (4, 13), (4, 16), (5, 9), (5, 12),
   (5, 18), (6, 8), (6, 14), (6, 17), (7, 11), (7, 12), (7, 13), (7, 14), (7, 19), (8, 9), (8, 11), (8, 17), (9, 11), (9, 16), (10, 11), (10, 18), (11, 19), (12, 14), (12, 18), (13, 17), (14, 16), (15, 19), (17, 18)]

def CommonVertex.graph20 : SimpleGraph (Fin 20) := RigidFifteen.listGraph 20 CommonVertex.edges20
instance : DecidableRel CommonVertex.graph20.Adj := inferInstanceAs (DecidableRel (RigidFifteen.listGraph 20 CommonVertex.edges20).Adj)

theorem CommonVertex.square20 : ∀ u v w : Fin 20, u ≠ v → graph20.Adj u w → graph20.Adj v w → ∀ z, graph20.Adj u z → graph20.Adj v z → w = z := by decide +kernel
theorem CommonVertex.degree20 : ∀ v : Fin 20, 4 ≤ (Finset.univ.filter fun w => graph20.Adj v w).card := by decide +kernel

open scoped Classical InnerProductSpace
open TriangleRules hiding cross
open BowTies hiding cross
open BalancedCuts OneCopy SmallestTwoFailures

namespace CommonVertex

theorem root_graph : Fintype.card (Fin 20) = 20 ∧ SevenAndThree.NoSquare graph20 ∧ (∀ v, 4 ≤ (near graph20 v).card) ∧ ∃ v, RootAt graph20 v := by
  have sq : SevenAndThree.NoSquare graph20 := fun u v w z uv h1 h2 h3 h4 => square20 u v w uv h1 h2 z h3 h4
  have low : ∀ v, 4 ≤ (near graph20 v).card := fun v => by have := degree20 v; unfold near; convert this
  exact ⟨by simp, sq, low, roots _ _ (by simp) sq low⟩

theorem sharp : ∃ X : Finset Ray, X.card = 26 ∧ ¬OneDeletion X := by
  obtain ⟨X, ⟨A, hA, B, hB, d, fA, fB⟩, c⟩ := SmallestTwoFailures.not_covered
  refine ⟨X, c, fun h => ?_⟩
  obtain ⟨v, -, k⟩ := (shared_ray X).1 h ⟨A, hA, fA⟩
  exact Finset.disjoint_left.1 d (k A hA fA) (k B hB fB)

/-- The premises of section 1 and of the searches can be met. -/
theorem extension : ∃ H D : Finset Ray, H.card ≤ 26 ∧ Least H ∧ Smallest D H ∧ Extension D H := by
  obtain ⟨X, c, k⟩ := sharp
  obtain ⟨H, hH, h⟩ := exists_least k
  obtain ⟨D, s⟩ := exists_smallest h.failure
  exact ⟨H, D, c ▸ Finset.card_le_card hH, h, s, extends_ H D h s⟩

theorem one_needed (U : E ≃ₗᵢ[ℝ] E) : (copy U).card = 13 ∧ Failure (copy U) ∧ ∀ v ∈ copy U, ¬Failure ((copy U).erase v) :=
  ⟨card_copy, (copy_minimal U).1, fun _ hv => not_minimal_erase (copy_minimal U) hv⟩

/-- A failure with a ray whose deletion is enough and that is in no base: the thirteen rays have a KS colouring. -/
theorem keystone_ks : ∃ X v χ, Failure X ∧ v ∈ X ∧ Proper rep (X.erase v) χ ∧ (bases X).filter (fun t => v ∈ t) = ∅ := by
  let U : E ≃ₗᵢ[ℝ] E := .refl ℝ E
  have hb : pt U (whole (1, 1, 1)) ∈ rays U bodyV := mem_rays.2 ⟨_, by decide +kernel, rfl⟩
  obtain ⟨-, f, h⟩ := one_needed U
  obtain ⟨χ, hχ⟩ := col_iff.1 (h _ (body_copy hb))
  refine ⟨copy U, _, χ, f, body_copy hb, hχ, Finset.filter_eq_empty_iff.2 fun t ht vt => ?_⟩
  obtain ⟨⟨sub, c⟩, o⟩ := mem_bases.1 ht
  obtain ⟨a, b, ab, e⟩ := Finset.card_eq_two.1 (show (t.erase _).card = 2 by rw [Finset.card_erase_of_mem vt, c])
  have ha := Finset.mem_erase.1 (e ▸ (by simp : a ∈ ({a, b} : Finset Ray)) : a ∈ t.erase _)
  have hb' := Finset.mem_erase.1 (e ▸ (by simp : b ∈ ({a, b} : Finset Ray)) : b ∈ t.erase _)
  exact (covered_iff (body_copy hb)).1 ⟨a, sub ha.2, b, sub hb'.2, o _ vt a ha.2 ha.1.symm, o _ vt b hb'.2 hb'.1.symm, o a ha.2 b hb'.2 ab⟩ hb

end CommonVertex
