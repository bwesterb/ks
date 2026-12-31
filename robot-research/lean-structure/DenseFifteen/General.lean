import DenseFifteen.Main

/-!
# A count for every flat list of bases (section 3, first line)

`3 T + 3 l ≤ 2 n` for `T` bases on `n` rays, `l` of them loose.  No colouring, no bound on the numbers.
-/

namespace DenseFifteen

open Classical TriangleRules SinksCandidates
open FourLoose (loose)
open FlatBudget (Flat)

/-- **The count of section 3**: `3 T ≤ 2 n - 3 l`. -/
theorem loose_count {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hF : Flat T) :
    3 * T.card + 3 * (loose T).card ≤ 2 * (T.biUnion id).card := by
  have w := without hT hF (Finset.Subset.refl (loose T))
  have c := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun t => (FlatBudget.sharedIn T t).card = 0) T)
  change (T \ loose T).card + (loose T).card = T.card at c
  have hT' : ∀ t ∈ T \ loose T, (orthGraph x).IsNClique 3 t := fun t ht => hT t (Finset.mem_sdiff.1 ht).1
  have hF' : Flat (T \ loose T) := flat_sub hF Finset.sdiff_subset
  obtain ⟨n1, -⟩ := cover_count hT' hF'
  have h := handshake hx hT' hF' (Finset.Subset.refl _)
  rw [inner_self] at h
  have s := Finset.sum_le_card_nsmul (T \ loose T) (fun A => (SharedOnce.nb (GB V) (T \ loose T) A).card) 3 fun A hA => deg_three hx hT' hF' (Finset.Subset.refl _) hA
  rw [h, smul_eq_mul] at s
  omega

end DenseFifteen
