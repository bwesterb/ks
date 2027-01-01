import SevenChoices.Statement
import NoSharedExtra.Odd

/-! # The theorem of 097i -/

open Classical TriangleRules
open TwoThreefold (bases mul triangle)
open LooseFull (Bas bg Flat)
open InternalRays (NoFull)
open NoSharedExtra (IsMatching)

namespace SevenChoices

variable {V : Type} [Fintype V] {x : V → E} {M : Finset V} {p q : V}

/-- A private ray is in one base only. -/
theorem unique (h : mul (orthGraph x) p = 1) {A B : Finset V} (hA : A ∈ bases (orthGraph x)) (hB : B ∈ bases (orthGraph x)) (pA : p ∈ A) (pB : p ∈ B) : A = B := by
  rw [LooseFull.mul_eq] at h
  exact Finset.card_le_one.1 h.le A (Finset.mem_filter.2 ⟨hA, pA⟩) B (Finset.mem_filter.2 ⟨hB, pB⟩)

/-- Rays of which no two are in a common base meet as many bases as the sum of their numbers of bases. -/
theorem card_met (S : Finset V) (d : ∀ t ∈ bases (orthGraph x), ∀ u ∈ S, ∀ v ∈ S, u ∈ t → v ∈ t → u = v) :
    ((bases (orthGraph x)).filter fun t => ∃ v ∈ S, v ∈ t).card = ∑ v ∈ S, mul (orthGraph x) v := by
  have e : ((bases (orthGraph x)).filter fun t => ∃ v ∈ S, v ∈ t) = S.biUnion fun v => (bases (orthGraph x)).filter fun t => v ∈ t := by
    ext t; simp only [Finset.mem_filter, Finset.mem_biUnion]; tauto
  rw [e, Finset.card_biUnion fun u hu v hv n => ?_]
  · rfl
  · refine Finset.disjoint_left.2 fun t h1 h2 => ?_
    exact n (d t (Finset.mem_filter.1 h1).1 u hu v hv (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2)

/-- Seven independent rays as in the text meet exactly twelve bases. -/
theorem fiveTwo (two : ∀ v ∈ M, mul (orthGraph x) v = 2) (five : M.card = 5) (pq : p ≠ q) (hp : mul (orthGraph x) p = 1) (hq : mul (orthGraph x) q = 1)
    (i : ∀ v ∈ insert p (insert q M), ∀ w ∈ insert p (insert q M), ¬(orthGraph x).Adj v w) : FiveTwo x M p q := by
  refine ⟨five, two, ⟨pq, hp, hq⟩, i, ?_⟩
  have qM : q ∉ M := fun k => by have := two q k; omega
  have pM : p ∉ insert q M := fun k => by
    rcases Finset.mem_insert.1 k with k | k
    · exact pq k
    · have := two p k; omega
  rw [card_met _ fun t ht u hu v hv ut vt => by
    by_contra n; exact i u hu v hv (LooseFull.base_adj ht ut vt n), Finset.sum_insert pM, Finset.sum_insert qM, hp, hq, Finset.sum_congr rfl two, Finset.sum_const, five]
  rfl

/-- **Section 2**: without a choice the clauses hold. -/
theorem clauses (no : ¬∃ M p q, FiveTwo x M p q) : Clauses x := by
  intro M hM five A B hA hB AB p pA q qB hp hq
  by_contra k
  push Not at k
  exact no ⟨M, p, q, fiveTwo hM.1 five (fun e => AB (unique hp hA.1 hB.1 pA (e ▸ qB))) hp hq k⟩

/-- **The theorem of 097i**, from 087g (`H`), 094g (`N`), its section 3 (`T`) and the run. -/
theorem exists_fiveTwo (H : LooseFull.ThirteenBases) (N : NoSharedExtra.NoExtra) (T : NoSharedExtra.ThreeOdd) (R : Run) : Exists := by
  intro V _ x fl nf
  by_contra no
  obtain ⟨t3, t5, -⟩ := T V x fl nf
  exact R x ⟨fl.critical H, fl, nf, fun u v hu hv a => ((N V x fl nf u v hu hv).1 a).2, t3, t5, clauses no⟩

theorem onePair : OnePair := by
  intro V _ x fl A hA B hB d p pA p' pA' q qB q' qB' a a'
  have hG := fl.thin
  have e : p = p' := by
    by_contra n
    by_cases m : q = q'
    · subst m
      exact Finset.disjoint_left.1 d (LooseFull.mem_of_two hG hA pA pA' n a a') qB
    · have b := LooseFull.base_adj hA pA pA' n
      have b' := LooseFull.base_adj hB qB qB' m
      have pq' : p ≠ q' := fun k => Finset.disjoint_left.1 d pA (k ▸ qB')
      exact Finset.disjoint_left.1 d pA' (hG p q' p' q pq' b a a'.symm b'.symm ▸ qB)
  subst e
  refine ⟨rfl, ?_⟩
  by_contra m
  exact Finset.disjoint_left.1 d pA (LooseFull.mem_of_two hG hB qB qB' m a.symm a'.symm)

/-- **Section 1**, from 094g. -/
theorem dichotomy (N : NoSharedExtra.NoExtra) : Dichotomy := by
  intro V _ x fl nf no M hM five
  have free := NoSharedExtra.matchingFree N V x fl nf M hM
  constructor
  · have c := card_met M hM.2
    rw [Finset.sum_congr rfl hM.1, Finset.sum_const, five] at c
    have t := Finset.card_filter_add_card_filter_not (s := bases (orthGraph x)) (fun t => ∃ v ∈ M, v ∈ t)
    have e : ((bases (orthGraph x)).filter fun B => Vacant x M B) = (bases (orthGraph x)).filter fun t => ¬∃ v ∈ M, v ∈ t := by
      refine Finset.filter_congr fun t ht => ?_
      unfold Vacant; push Not; exact ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩
    have h13 := fl.thirteen
    rw [e]; simp only [smul_eq_mul] at c; omega
  -- two available rays in different vacancies are at a right angle
  have cross : ∀ p q A B, Available x M p → Available x M q → Vacant x M A → Vacant x M B → p ∈ A → q ∈ B → A ≠ B → (orthGraph x).Adj p q := by
    intro p q A B hp hq hA hB pA qB AB
    by_contra n
    refine no ⟨M, p, q, fiveTwo hM.1 five (fun e => AB (unique hp.1 hA.1 hB.1 pA (e ▸ qB))) hp.1 hq.1 fun v hv w hw a => ?_⟩
    simp only [Finset.mem_insert] at hv hw
    rcases hv with rfl | rfl | hv <;> rcases hw with rfl | rfl | hw
    exacts [a.ne rfl, n a, hp.2.2 w hw a, n a.symm, a.ne rfl, hq.2.2 w hw a, hp.2.2 v hv a.symm, hq.2.2 v hv a.symm, free v hv w hw a]
  by_cases one : ∃ A, Vacant x M A ∧ ∀ p, Available x M p → p ∈ A
  · exact Or.inl one
  right
  push Not at one
  -- a first and a second available ray
  have ex : ∃ p, Available x M p := by
    by_contra k
    push Not at k
    have t := Finset.card_filter_add_card_filter_not (s := bases (orthGraph x)) (fun t => ∃ v ∈ M, v ∈ t)
    have c := card_met M hM.2
    rw [Finset.sum_congr rfl hM.1, Finset.sum_const, five] at c
    have h13 := fl.thirteen
    simp only [smul_eq_mul] at c
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (show 0 < ((bases (orthGraph x)).filter fun t => ¬∃ v ∈ M, v ∈ t).card by omega)
    obtain ⟨ht, h⟩ := Finset.mem_filter.1 ht
    push Not at h
    obtain ⟨p, hp, -⟩ := one t ⟨ht, h⟩
    exact k p hp
  obtain ⟨p, hp⟩ := ex
  obtain ⟨A, hA, pA⟩ := hp.2.1
  obtain ⟨q, hq, qA⟩ := one A hA
  obtain ⟨B, hB, qB⟩ := hq.2.1
  have AB : A ≠ B := fun e => qA (e ▸ qB)
  have pq := cross p q A B hp hq hA hB pA qB AB
  refine ⟨p, q, A, B, hA, hB, AB, pA, qB, pq, fun r => ⟨fun hr => ?_, ?_⟩⟩
  · by_contra k
    push Not at k
    obtain ⟨C, hC, rC⟩ := hr.2.1
    by_cases CA : C = A
    · subst CA
      exact qA (LooseFull.mem_of_two fl.thin hA.1 pA rC k.1.symm pq (cross r q C B hr hq hA hB rC qB AB))
    by_cases CB : C = B
    · subst CB
      have pB := LooseFull.mem_of_two fl.thin hB.1 qB rC k.2.symm pq.symm (cross p r A C hp hr hA hC pA rC (Ne.symm CA)).symm
      exact AB (unique hp.1 hA.1 hB.1 pA pB)
    have t := triangle pq (cross p r A C hp hr hA hC pA rC (Ne.symm CA)) (cross q r B C hq hr hB hC qB rC (Ne.symm CB))
    have e := unique hp.1 hA.1 t pA (by simp)
    exact qA (e ▸ by simp)
  · rintro (rfl | rfl) <;> assumption

end SevenChoices
