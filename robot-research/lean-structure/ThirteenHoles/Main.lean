import ThirteenHoles.Thirteen
import NineRequired.Main

/-!
# Main theorems (math-model 052f and 052g)
-/

open Classical TriangleRules OddHoles TwoHoles

namespace ThirteenHoles
variable {V : Type} [Fintype V] {c : Fin 5 → V} {x : V → E}

/-- **052f, without any further hypothesis, the integer check in the kernel.**  A Kochen-Specker system with exactly thirteen bases (all orthogonal triples count) on
at least 29 rays, every ray in a base, with a pentagon: there are two odd holes without a common ray, one of them a pentagon `c'` (perhaps not the given one). -/
theorem thirteen_bases (h : IsKS x) (h13 : (bases (orthGraph x)).card = 13) (hn : 29 ≤ Fintype.card V)
    (cov : ∀ v, ∃ t ∈ bases (orthGraph x), v ∈ t) (hc : Ring (orthGraph x) c) :
    ∃ c', Ring (orthGraph x) c' ∧ ∃ C, IsOddHole (orthGraph x) C ∧ ∀ i, c' i ∉ C := by
  have := no_all_thirteen (decide_few h (by omega)) h h13 hn (fun v => covered_iff.1 (cov v)) hc
  unfold Meets at this
  push Not at this
  exact this

/-- **027c for thirteen bases**: every ray lies in at most four of them.  (Used for 052g only.) -/
lemma r_le_four (h : IsKS x) (h13 : (bases (orthGraph x)).card = 13) (v : V) : r (orthGraph x) v ≤ 4 := by
  have h1 := NineRequired.through_le h v
  have e : Cutting.bases x = bases (orthGraph x) := by
    ext t; rw [mem_bases, Cutting.bases, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have e2 : (Cutting.through x v).card = r (orthGraph x) v := by
    unfold Cutting.through r mult; rw [e]
  rw [e, e2] at h1
  omega

/-- **052g, first half, from the search**: a Kochen-Specker system with exactly thirteen bases on 29 or 30 rays, every ray in a base, contains a pentagon. -/
theorem pentagon_of_thirteen (search : NoPentagonSearch) (h : IsKS x) (h13 : (bases (orthGraph x)).card = 13)
    (hn : Fintype.card V = 29 ∨ Fintype.card V = 30) (cov : ∀ v, ∃ t ∈ bases (orthGraph x), v ∈ t) : ∃ c, Ring (orthGraph x) c := by
  by_contra hno
  push Not at hno
  obtain ⟨A, hA, hit⟩ := search (orthGraph x) hn h13 (fun v => ⟨covered_iff.1 (cov v), r_le_four h h13 v⟩) (noFourCycle (ks_rays h)) hno
  obtain ⟨t, ht, miss⟩ := unc_finset (unc h) hA
  obtain ⟨v, hv, hvA⟩ := hit t ht
  exact miss v hv hvA

/-- **The theorem of 052g, from the search**: such a system has two odd holes without a common ray, one of them a pentagon. -/
theorem two_holes_of_thirteen (search : NoPentagonSearch) (h : IsKS x) (h13 : (bases (orthGraph x)).card = 13)
    (hn : Fintype.card V = 29 ∨ Fintype.card V = 30) (cov : ∀ v, ∃ t ∈ bases (orthGraph x), v ∈ t) :
    ∃ c, Ring (orthGraph x) c ∧ ∃ C, IsOddHole (orthGraph x) C ∧ ∀ i, c i ∉ C := by
  obtain ⟨c, hc⟩ := pentagon_of_thirteen search h h13 hn cov
  exact thirteen_bases h h13 (by omega) cov hc

end ThirteenHoles
