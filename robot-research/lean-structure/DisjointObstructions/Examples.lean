import DisjointObstructions.Main
import SmallestTwoFailures.Examples

/-!
# Controls

`assigned`: the definition `Assigned` can be met: next to a copy in a family of 30 rays of 049zzj the other 17 rays have an assignment (they are not minimal), so `SearchEighteen` does not hold for a trivial reason.
`sharp`: the bound thirty of `Main` is attained.  `not_covered`: without the bases 26 rays have two disjoint failures.  `values`: every number of the table occurs.
-/

open TriangleRules hiding cross
open BowTies hiding cross
open BalancedCuts OneCopy SmallestTwoFailures

namespace DisjointObstructions

theorem values : let b := whole (1, 1, 1); let b' := whole (-1, 1, 1); let u := whole (-2, 1, 1); let u' := whole (1, -2, 1); let w := whole (2, 1, 1); let w' := whole (1, 2, -1); let w'' := whole (1, -1, 2)
    (b ∈ bodyV ∧ b' ∈ bodyV ∧ u ∈ menu b ∧ u' ∈ menu b ∧ w ∈ menu b' ∧ w' ∈ menu b' ∧ w'' ∈ menu b') ∧
      Has 1 u w' ∧ Has 4 u w ∧ Has 16 u' w' ∧ Has 25 u' w'' ∧ Has 8 u' b' ∧ Has 32 u b' := by decide +kernel

open scoped Classical

theorem failure_mono {A D : Finset Ray} (h : A ⊆ D) (f : Failure A) : Failure D := fun χ => by
  let k : graph A →g graph D := ⟨fun w => ⟨w.1, h w.2⟩, fun {a b} o => ⟨fun e => o.1 (Subtype.ext (Subtype.mk.inj e)), o.2⟩⟩
  exact f (χ.of_hom k)

theorem assigned : ∃ (D : Finset Ray) (K : Finset (Finset Ray)) (pos : Finset Ray → Ray) (im : Finset Ray → Vec), Failure D ∧ D.card = 17 ∧ Assigned D K pos im := by
  let g : E ≃ₗᵢ[ℝ] E := .refl ℝ E
  obtain ⟨c30, cov, h1, h2, h3, -⟩ := families g true 0
  have e : copy g ∪ (rays g (family true 0) \ copy g) = rays g (family true 0) := Finset.union_sdiff_of_subset h1
  obtain ⟨K, pos, im, a⟩ := assignment g (rays g (family true 0) \ copy g) Finset.disjoint_sdiff (by rw [e]; exact cov)
  refine ⟨_, K, pos, im, ?_, ?_, a⟩
  · -- the second copy is inside
    have sub : copy ((halfTurn true).trans g) ⊆ rays g (family true 0) \ copy g := fun p hp => Finset.mem_sdiff.2 ⟨h2 hp, fun k => Finset.disjoint_left.1 h3 k hp⟩
    exact failure_mono sub (copy_minimal _).1
  · rw [Finset.card_sdiff_of_subset h1, c30, card_copy]

theorem sharp : ∃ X : Finset Ray, AllCovered rep X ∧ X.card = 30 ∧ TwoFailures X := by
  obtain ⟨X, h1, h2, h3⟩ := attained; exact ⟨X, h1, h3, h2⟩

theorem not_covered : ∃ X : Finset Ray, X.card = 26 ∧ TwoFailures X := by
  obtain ⟨X, h1, h2⟩ := SmallestTwoFailures.not_covered; exact ⟨X, h2, h1⟩

end DisjointObstructions
