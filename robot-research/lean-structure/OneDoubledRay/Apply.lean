import OneDoubledRay.Main
import LayersOfWeight.Repair

/-!
# Three marks on twenty-nine available rays (math-model 107zo, the application): READ THIS
-/

open scoped InnerProductSpace
open Classical
open Finset

namespace OneDoubledRay

open TriangleRules (E)
open FifteenOff (Indep)
open RotatingSectors (IsB)
open DoubleMisses (miss)
open LayersOfWeight (times hits free free_total avoid repair_ten repair_eleven marked mem_miss count_times)

variable {V : Type} [Fintype V] {x : V → E}

/-- The available rays. -/
noncomputable def avail (T : Finset (Finset V)) (A : Finset V) : Finset V := {v | v ∉ A ∧ ∃ t ∈ T, v ∈ t}

/-- Three marked slots of eleven bases, 29 available rays. -/
theorem weight_avail (hx : BowTies.IsRays x) {T : Finset (Finset V)} (hT : ∀ t ∈ T, IsB x t) (c : #T = 11) (A : Finset V)
    (h3 : ∑ v ∈ A, times T v = 3) (h29 : #(avail T A) = 29) : ∃ S, Indep x S ∧ 10 ≤ ∑ v ∈ S, free T A v := by
  have tot := free_total hT A
  set P := avail T A with hP
  have pos : ∀ v ∈ P, 1 ≤ free T A v := fun v hv => by
    obtain ⟨h, t, ht, vt⟩ := (mem_filter.1 hv).2
    unfold free; rw [ite_eq_right h]
    exact card_pos.2 ⟨t, mem_filter.2 ⟨ht, vt⟩⟩
  have out : ∀ v, v ∉ P → free T A v = 0 := fun v hv => by
    by_contra h
    refine hv (mem_filter.2 ⟨mem_univ _, ?_⟩)
    unfold free at h; split_ifs at h with k
    · exact absurd rfl h
    · obtain ⟨t, ht⟩ := card_pos.1 (Nat.pos_of_ne_zero h)
      exact ⟨k, t, (mem_filter.1 ht).1, (mem_filter.1 ht).2⟩
  have sumP : ∑ v ∈ P, free T A v = 30 := by
    rw [sum_subset (subset_univ P) fun v _ hv => out v hv]; omega
  -- the doubled ray
  have ex : ∃ o ∈ P, free T A o ≠ 1 := by
    by_contra h; push Not at h
    rw [sum_congr rfl h] at sumP; simp at sumP; omega
  obtain ⟨o, oP, no⟩ := ex
  have cE : #(P.erase o) = 28 := by rw [card_erase_of_mem oP, h29]
  have s1 := add_sum_erase _ (free T A) oP
  have s2 : ∑ v ∈ P.erase o, 1 ≤ ∑ v ∈ P.erase o, free T A v := sum_le_sum fun v hv => pos v (mem_erase.1 hv).2
  have p0 := pos o oP
  have s3 : #(P.erase o) = ∑ v ∈ P.erase o, 1 := by simp
  have w2 : free T A o = 2 := by omega
  have w1 : ∀ v ∈ P, v ≠ o → free T A v = 1 := fun v hv ne => by
    have m : v ∈ P.erase o := mem_erase.2 ⟨ne, hv⟩
    have a := add_sum_erase _ (free T A) m
    have b : ∑ v ∈ (P.erase o).erase v, 1 ≤ ∑ v ∈ (P.erase o).erase v, free T A v := sum_le_sum fun u hu => pos u (mem_erase.1 (mem_erase.1 hu).2).2
    have d : #((P.erase o).erase v) = ∑ v ∈ (P.erase o).erase v, 1 := by simp
    rw [card_erase_of_mem m] at d
    have := pos v hv
    omega
  -- the bases without a mark
  let T' := T.filter fun t => ∀ v ∈ t, v ∉ A
  have c8 : 8 ≤ #T' := by
    have h := count_times T A
    rw [h3] at h
    have : #(T.filter fun t => ¬ ∀ v ∈ t, v ∉ A) ≤ ∑ t ∈ T, #(t ∩ A) := by
      rw [card_filter]
      refine sum_le_sum fun t _ => ?_
      split_ifs with k
      · exact Nat.zero_le _
      · push Not at k
        obtain ⟨v, a, b⟩ := k
        exact card_pos.2 ⟨v, mem_inter.2 ⟨a, b⟩⟩
    have := card_filter_add_card_filter_not (s := T) fun t => ∀ v ∈ t, v ∉ A
    change #T' + _ = _ at this
    omega
  have tP : ∀ t ∈ T', ∀ v ∈ t, v ∈ P := fun t ht v hv => by
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨mem_univ _, h2 v hv, t, h1, hv⟩
  have le : ∀ v, times T' v ≤ times T v := fun v => card_le_card fun t ht => mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 ht).1).1, (mem_filter.1 ht).2⟩
  have le' : ∀ v ∈ P, times T' v ≤ free T A v := fun v hv => by
    unfold free; rw [ite_eq_right (mem_filter.1 hv).2.1]; exact le v
  have slots : ∑ v ∈ P, times T' v = 3 * #T' := by
    rw [count_times, sum_congr rfl (g := fun _ => 3) fun t ht => by rw [inter_eq_left.2 (tP t ht)]; exact (hT t (mem_filter.1 ht).1).1]
    simp [mul_comm]
  have sl := add_sum_erase _ (times T') oP
  have c22 : 22 ≤ #((P.erase o).filter fun v => 0 < times T' v) := by
    have : ∑ v ∈ P.erase o, times T' v ≤ #((P.erase o).filter fun v => 0 < times T' v) := by
      rw [card_filter]
      refine sum_le_sum fun v hv => ?_
      have := le' v (mem_erase.1 hv).2
      rw [w1 v (mem_erase.1 hv).2 (mem_erase.1 hv).1] at this
      split_ifs <;> omega
    have := le' o oP
    omega
  -- the rays of `P`
  let y : P → E := fun v => x v
  have hy : BowTies.IsRays y := ⟨fun v => hx.1 v, fun v w n => hx.2 v w fun e => n (Subtype.ext e)⟩
  obtain ⟨S, iS, hS⟩ := one_doubled (x := y) hy (by rw [Fintype.card_coe]; exact h29) (w := fun v => free T A v) (o := ⟨o, oP⟩) w2
    (fun v hv => w1 v v.2 fun e => hv (Subtype.ext e)) (by
      refine c22.trans ?_
      rw [← card_map (Function.Embedding.subtype fun v => v ∈ P)]
      refine card_le_card fun v hv => ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 hv
      obtain ⟨ne, vP⟩ := mem_erase.1 h1
      obtain ⟨t, ht⟩ := card_pos.1 h2
      obtain ⟨t1, t2⟩ := mem_filter.1 ht
      have B := hT t (mem_filter.1 t1).1
      have c2 : #(t.erase v) = 2 := by rw [card_erase_of_mem t2, B.1]
      obtain ⟨a, b, ab, e⟩ := card_eq_two.1 c2
      have at' : a ∈ t.erase v := by rw [e]; simp
      have bt : b ∈ t.erase v := by rw [e]; simp
      obtain ⟨a1, a2⟩ := mem_erase.1 at'
      obtain ⟨b1, b2⟩ := mem_erase.1 bt
      refine mem_map.2 ⟨⟨v, vP⟩, by
        unfold covered; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun e => ne (congrArg Subtype.val e), ⟨a, tP t t1 a a2⟩, ⟨b, tP t t1 b b2⟩, B.2 v t2 a a2 a1.symm, B.2 v t2 b b2 b1.symm, B.2 a a2 b b2 ab⟩, rfl⟩)
  refine ⟨S.map (Function.Embedding.subtype fun v => v ∈ P), ?_, by rw [sum_map]; exact hS⟩
  intro a ha b hb ne
  obtain ⟨a, ha', rfl⟩ := mem_map.1 ha
  obtain ⟨b, hb', rfl⟩ := mem_map.1 hb
  exact iS a ha' b hb' fun e => ne (by rw [e])

/-- **Eleven bases, at most three marked slots, at most 29 available rays: ten are met** (all occurrences of a marked ray are marked). -/
theorem repair_29 (hx : BowTies.IsRays x) {T : Finset (Finset V)} (hT : ∀ t ∈ T, IsB x t) (c : #T = 11) (A : Finset V)
    (hA : ∑ v ∈ A, times T v ≤ 2 ∨ ∑ v ∈ A, times T v ≤ 3 ∧ #(avail T A) ≤ 29) :
    ∃ S, Indep x S ∧ Disjoint S A ∧ (∀ v ∈ S, ∃ t ∈ T, v ∈ t) ∧ 10 ≤ hits T S := by
  by_cases h : ∑ v ∈ A, times T v = 3 ∧ #(avail T A) = 29
  · exact avoid hT (fun _ => le_rfl) (weight_avail hx hT c A h.1 h.2)
  · refine repair_eleven hx hT c A ?_
    unfold avail at hA h
    rcases hA with h' | ⟨h1, h2⟩
    · exact Or.inl h'
    · by_cases k : ∑ v ∈ A, times T v ≤ 2
      · exact Or.inl k
      · refine Or.inr ⟨h1, ?_⟩
        have : ¬ #(univ.filter fun v => v ∉ A ∧ ∃ t ∈ T, v ∈ t) = 29 := fun e => h ⟨by omega, e⟩
        omega

/-- The members of the selection and the marks are not available. -/
theorem avail_le (hx : BowTies.IsRays x) {T : Finset (Finset V)} {S₀ : Finset V} (ne : S₀.Nonempty) (i₀ : Indep x S₀) (h : 0 < ∑ v ∈ marked x S₀, times (miss T S₀) v) :
    #(avail (miss T S₀) (marked x S₀)) + 2 ≤ Fintype.card V := by
  obtain ⟨m, hm⟩ : (marked x S₀).Nonempty := by
    by_contra z; rw [not_nonempty_iff_eq_empty.1 z] at h; simp at h
  obtain ⟨s, hs⟩ := ne
  have sm : s ≠ m := by
    rintro rfl
    obtain ⟨-, u, hu, o⟩ := mem_filter.1 hm
    by_cases e : u = s
    · rw [e] at o; exact hx.1 s (inner_self_eq_zero.1 o)
    · exact i₀ u hu s hs e o
  have sub : avail (miss T S₀) (marked x S₀) ⊆ (univ.erase s).erase m := fun v hv => by
    obtain ⟨-, h1, t, h2, h3⟩ := mem_filter.1 hv
    refine mem_erase.2 ⟨fun e => h1 (e ▸ hm), mem_erase.2 ⟨fun e => ?_, mem_univ _⟩⟩
    exact (mem_miss.1 h2).2 v h3 (e ▸ hs)
  have := card_le_card sub
  have pos : 2 ≤ Fintype.card V := by rw [← card_univ]; exact one_lt_card.2 ⟨s, mem_univ _, m, mem_univ _, sm⟩
  rw [card_erase_of_mem (mem_erase.2 ⟨sm.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _), card_univ] at this
  omega

/-- From a choice avoiding the marks to an extension. -/
theorem extend_from {T : Finset (Finset V)} {S₀ : Finset V} (i₀ : Indep x S₀)
    (h : ∃ S, Indep x S ∧ Disjoint S (marked x S₀) ∧ #(miss T S₀) ≤ hits (miss T S₀) S + 1) : ∃ S, S₀ ⊆ S ∧ Indep x S ∧ #(miss T S) ≤ 1 := by
  obtain ⟨S, iS, dis, hS⟩ := h
  have cross : ∀ a ∈ S₀, ∀ b ∈ S, ⟪x a, x b⟫_ℝ ≠ 0 := fun a ha b hb o => disjoint_left.1 dis hb (mem_filter.2 ⟨mem_univ _, a, ha, o⟩)
  refine ⟨S₀ ∪ S, subset_union_left, ?_, ?_⟩
  · intro a ha b hb n
    rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
    · exact i₀ a ha b hb n
    · exact cross a ha b hb
    · rw [real_inner_comm]; exact cross b hb a ha
    · exact iS a ha b hb n
  · have e : miss T (S₀ ∪ S) ⊆ (miss T S₀).filter fun t => ¬∃ v ∈ t, v ∈ S := fun t ht => by
      obtain ⟨h1, h2⟩ := mem_miss.1 ht
      refine mem_filter.2 ⟨mem_miss.2 ⟨h1, fun v hv h => h2 v hv (mem_union_left _ h)⟩, ?_⟩
      rintro ⟨v, hv, h⟩; exact h2 v hv (mem_union_right _ h)
    have := card_le_card e
    have s := card_filter_add_card_filter_not (s := miss T S₀) fun t => ∃ v ∈ t, v ∈ S
    unfold hits at hS
    omega

/-- **On at most 31 rays** any nonempty independent selection that misses eleven bases of a list and marks at most three slots of them extends to an independent selection
that misses at most one base of the list. -/
theorem extend_31 (hx : BowTies.IsRays x) (hV : Fintype.card V ≤ 31) {T : Finset (Finset V)} (hT : ∀ t ∈ T, IsB x t) (S₀ : Finset V) (ne : S₀.Nonempty) (i₀ : Indep x S₀)
    (c : #(miss T S₀) = 11) (hA : ∑ v ∈ marked x S₀, times (miss T S₀) v ≤ 3) : ∃ S, S₀ ⊆ S ∧ Indep x S ∧ #(miss T S) ≤ 1 := by
  refine extend_from i₀ ?_
  obtain ⟨S, a, b, -, e⟩ := repair_29 hx (fun t ht => hT t (mem_miss.1 ht).1) c (marked x S₀) (by
    by_cases h : ∑ v ∈ marked x S₀, times (miss T S₀) v ≤ 2
    · exact Or.inl h
    · have := avail_le (T := T) hx ne i₀ (by omega)
      exact Or.inr ⟨hA, by omega⟩)
  exact ⟨S, a, b, by omega⟩

end OneDoubledRay
