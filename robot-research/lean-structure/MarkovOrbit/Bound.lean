import MarkovOrbit.Reduce
import MarkovOrbit.Search30
/-! The bound of 31 rays. -/
open scoped InnerProductSpace
open TriangleRules EqualProducts SingleOrbit
namespace MarkovOrbit

/-- A minimal system in coordinates has at least 31 rays. -/
theorem Sys.bound {W : Type} [Fintype W] {y : W → R3} (S : Sys y) : 31 ≤ Fintype.card W := by
  by_contra q
  have h := all_closed (X := fun _ => False) (s := 0) (fun _ _ _ h => h) (fun i hi => absurd hi (by omega))
    (fun i _ hi => acc30 i hi) n30 (by decide)
  refine h W y S (by omega) fun i hi => ?_
  rw [last30] at hi; exact absurd hi not_bit_zero

variable {V : Type} {x : V → E} (b : OrthonormalBasis (Fin 3) ℝ E)

/-- **At least 31 rays**, stated with the equation: every ray of the system off the three coordinate planes is proportional to a signed
Markov triple (nonzero whole numbers, coprime in pairs, `a² + b² + c² = 3 |a b c|`).  This does not use 061. -/
theorem at_least_31_markov [Fintype V] (h0 : ∀ v, x v ≠ 0) (hu : Uncolourable x) (hm : ∀ v, Interior b (x v) → Mk (co b (x v))) :
    31 ≤ Fintype.card V := by
  obtain ⟨W, _, f, hf, S⟩ := reduce b h0 hu hm
  exact S.bound.trans (Fintype.card_le_of_injective f hf)

/-- **At least 31 rays** (math-model 061b, first part).  `x`: finitely many nonzero vectors without a colouring, `b`: any orthonormal
frame.  If all rays off the three coordinate planes of `b` belong to one orbit of the side moves, there are at least 31 rays. -/
theorem at_least_31 [Fintype V] (h0 : ∀ v, x v ≠ 0) (hu : Uncolourable x) (h1 : OneOrbit b x) : 31 ≤ Fintype.card V :=
  at_least_31_markov b h0 hu (markov_of_orbit b h0 hu h1)

end MarkovOrbit
