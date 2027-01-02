import ManyMisses.Main

/-!
# The choices for a generating selection (consequence with 107i)
-/

open scoped InnerProductSpace
open Classical Finset TriangleRules
open TwoThreefold (bases mul mem_bases)
open FifteenOff (Indep)
open OneCut (RayCritical)
open SevenPairs (reached)
open GeneratingMinimum (Theorem107i no_ks)
open TwoInteriors (TwelveBases)

namespace ManyMisses
variable {V : Type} [Fintype V] {x : V → E}

/-- Some independent selection misses the base `t` only and generates all rays. -/
def GeneratingMiss (x : V → E) (t : Finset V) : Prop := ∃ S : Finset V, Indep x S ∧ (∀ v ∈ t, v ∉ S) ∧ (∀ s ∈ bases (orthGraph x), s ≠ t → ∃ a ∈ s, a ∈ S) ∧ reached x (S : Set V) = Set.univ

theorem cutting_bases : Cutting.bases x = bases (orthGraph x) := by
  ext t; exact Cutting.mem_bases.trans SimpleGraph.mem_cliqueFinset_iff.symm

/-- **The consequence**: for a ray-critical system with `T ≤ 14` bases, `16 - T` different bases are the only miss of a generating selection. -/
theorem many_generating (O : Theorem107i) (Z : ForcedOne.OneNeeds 25) (T12 : TwelveBases) (P : PairsAtFifteen) (rc : RayCritical x) (n30 : Fintype.card V ≤ 30) (T14 : #(bases (orthGraph x)) ≤ 14) :
    16 ≤ #(bases (orthGraph x)) + #{t ∈ bases (orthGraph x) | GeneratingMiss x t} := by
  refine (many_misses Z T12 P rc.ks n30 (by omega)).trans (Nat.add_le_add_left (card_le_card fun t ht => ?_) _)
  obtain ⟨tB, ⟨-, S, ind, hit⟩, nex⟩ := mem_filter.1 ht
  refine mem_filter.2 ⟨tB, S, ind, ?_⟩
  have miss : ∀ v ∈ t, v ∉ S := fun v vt vS => no_ks rc.ks (c := S) (fun a ha b hb => not_adj ind ha hb) fun s hs => by
    by_cases e : s = t
    · exact ⟨v, e ▸ vt, vS⟩
    · exact hit s hs e
  refine ⟨miss, hit, ?_⟩
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := card_eq_three.1 (mem_bases.1 tB).2
  have d := (mem_bases.1 tB).1
  have f : OneFailure.IsOneFailure (orthGraph x) (S : Set V) ![a, b, c] := by
    refine ⟨fun i j ij => ?_, fun p hp q hq => not_adj ind hp hq, fun i => ?_, fun p q r h => ?_⟩
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | (refine d _ ?_ _ ?_ ?_ <;> simp [ab, ac, bc, ab.symm, ac.symm, bc.symm])
    · fin_cases i
      exacts [miss a (by simp), miss b (by simp), miss c (by simp)]
    · have B := base_mk h.1 h.2.1 h.2.2
      by_cases e : ({p, q, r} : Finset V) = {a, b, c}
      · refine Or.inr (Or.inr (Or.inr fun i => ?_))
        have : (![a, b, c] : Fin 3 → V) i ∈ ({p, q, r} : Finset V) := by rw [e]; fin_cases i <;> simp
        simpa using this
      · obtain ⟨z, h1, h2⟩ := hit _ B e
        simp only [mem_insert, mem_singleton] at h1
        rcases h1 with rfl | rfl | rfl
        exacts [Or.inl h2, Or.inr (Or.inl h2), Or.inr (Or.inr (Or.inl h2))]
  refine (O V x (S : Set V) _ rc n30 (by rw [cutting_bases]; exact T14) f).resolve_right fun k => ?_
  obtain ⟨-, one, three, -⟩ := k
  refine nex ⟨tB, fun z hz => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, (![a, b, c] : Fin 3 → V) i = z := by
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  refine ⟨?_, ?_⟩
  · have h : mul (orthGraph x) ((![a, b, c] : Fin 3 → V) i) = OneFailure.mult (orthGraph x) ((![a, b, c] : Fin 3 → V) i) := by
      unfold OneFailure.mult mul SixResidual.times
      rw [← Set.ncard_coe_finset]
      exact congrArg Set.ncard (by ext t; simp [TwoThreefold.bases, SimpleGraph.mem_cliqueFinset_iff])
    rw [h]; exact one i
  · have h := three i
    rw [← h, ← Set.ncard_coe_finset]; exact congrArg Set.ncard (by ext w; simp)
end ManyMisses
