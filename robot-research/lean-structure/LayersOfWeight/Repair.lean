import LayersOfWeight.Main
import DoubleMisses.Statement
import RotatingSectors.Statement

/-!
# The three-mark repair (math-model 107zh, section 5 and the consequence on thirty rays): READ THIS
-/

open scoped InnerProductSpace
open TriangleRules Finset
open FifteenOff (Indep)
open RotatingSectors (IsB)
open DoubleMisses (miss)
open Classical

namespace LayersOfWeight

variable {V : Type} [Fintype V] {x : V → E}

/-- The number of the bases of `T` through `v`. -/
noncomputable def times (T : Finset (Finset V)) (v : V) : ℕ := #{t ∈ T | v ∈ t}

/-- The bases of `T` met by `S`. -/
noncomputable def hits (T : Finset (Finset V)) (S : Finset V) : ℕ := #{t ∈ T | ∃ v ∈ t, v ∈ S}

theorem reduce (n : ℕ) : ∀ w : V → ℕ, n ≤ ∑ v, w v → ∃ w' : V → ℕ, (∀ v, w' v ≤ w v) ∧ ∑ v, w' v = n := by
  intro w h
  induction hk : ∑ v, w v - n generalizing w with
  | zero => exact ⟨w, fun _ => le_rfl, by omega⟩
  | succ k ih =>
    obtain ⟨v, -, hv⟩ : ∃ v ∈ univ, w v ≠ 0 := exists_ne_zero_of_sum_ne_zero (s := univ) (f := w) (by omega)
    have e : ∑ u, Function.update w v (w v - 1) u + 1 = ∑ u, w u := by
      rw [← add_sum_erase _ _ (mem_univ v), ← add_sum_erase univ w (mem_univ v), Function.update_self,
        sum_congr rfl fun u hu => Function.update_of_ne (mem_erase.1 hu).1 _ _]
      omega
    obtain ⟨w', h1, h2⟩ := ih (Function.update w v (w v - 1)) (by omega) (by omega)
    refine ⟨w', fun u => (h1 u).trans ?_, h2⟩
    by_cases u' : u = v
    · rw [u', Function.update_self]; omega
    · rw [Function.update_of_ne u']

omit [Fintype V] in
theorem count_times (T : Finset (Finset V)) (S : Finset V) : ∑ v ∈ S, times T v = ∑ t ∈ T, #(t ∩ S) := by
  simp only [times, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← card_filter]; congr 1; ext v; simp [and_comm]

omit [Fintype V] in
theorem weight_hits {T : Finset (Finset V)} (hT : ∀ t ∈ T, IsB x t) {S : Finset V} (iS : Indep x S) : ∑ v ∈ S, times T v ≤ hits T S := by
  rw [count_times, hits, card_filter]
  refine sum_le_sum fun t ht => ?_
  have c : #(t ∩ S) ≤ 1 := card_le_one.2 fun u hu v hv => by
    by_contra ne
    exact iS u (mem_inter.1 hu).2 v (mem_inter.1 hv).2 ne ((hT t ht).2 u (mem_inter.1 hu).1 v (mem_inter.1 hv).1 ne)
  split_ifs with h
  · exact c
  · rw [card_eq_zero.2 (eq_empty_of_forall_notMem fun v hv => h ⟨v, (mem_inter.1 hv).1, (mem_inter.1 hv).2⟩)]

/-- The weight left by the marks. -/
noncomputable def free (T : Finset (Finset V)) (A : Finset V) (v : V) : ℕ := if v ∈ A then 0 else times T v

theorem free_total {T : Finset (Finset V)} (hT : ∀ t ∈ T, IsB x t) (A : Finset V) : ∑ v, free T A v + ∑ v ∈ A, times T v = 3 * #T := by
  have h := count_times T univ
  have h3 : ∑ t ∈ T, #(t ∩ univ) = 3 * #T := by
    rw [sum_congr rfl (g := fun _ => 3) fun t ht => by rw [inter_univ, (hT t ht).1]]; simp [mul_comm]
  rw [h3] at h
  have e : ∑ v, times T v = ∑ v, free T A v + ∑ v ∈ A, times T v := by
    have h1 : ∀ v, times T v = free T A v + if v ∈ A then times T v else 0 := fun v => by unfold free; split_ifs <;> simp
    rw [sum_congr rfl fun v _ => h1 v, sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [← e, h]

/-- An independent set for the free weight avoids the marks. -/
theorem avoid {T : Finset (Finset V)} (hT : ∀ t ∈ T, IsB x t) {A : Finset V} {w : V → ℕ} (le : ∀ v, w v ≤ free T A v) {k : ℕ}
    (h : ∃ S, Indep x S ∧ k ≤ ∑ v ∈ S, w v) : ∃ S, Indep x S ∧ Disjoint S A ∧ (∀ v ∈ S, ∃ t ∈ T, v ∈ t) ∧ k ≤ hits T S := by
  obtain ⟨S, iS, hS⟩ := h
  have i' : Indep x (S.filter fun v => 0 < free T A v) := fun a ha b hb => iS a (mem_filter.1 ha).1 b (mem_filter.1 hb).1
  have ne : ∀ v, 0 < free T A v → v ∉ A ∧ free T A v = times T v := fun v h => by
    unfold free at h ⊢; split_ifs at h ⊢ with k
    · exact absurd h (lt_irrefl _)
    · exact ⟨k, rfl⟩
  refine ⟨S.filter fun v => 0 < free T A v, i', disjoint_left.2 fun v hv hA => (ne v (mem_filter.1 hv).2).1 hA, fun v hv => ?_, ?_⟩
  · have h := ne v (mem_filter.1 hv).2
    have : 0 < times T v := by rw [← h.2]; exact (mem_filter.1 hv).2
    obtain ⟨t, ht⟩ := card_pos.1 this
    exact ⟨t, (mem_filter.1 ht).1, (mem_filter.1 ht).2⟩
  · refine (hS.trans ?_).trans (weight_hits hT i')
    rw [← sum_congr rfl fun v hv => (ne v (mem_filter.1 hv).2).2, sum_filter]
    refine sum_le_sum fun v _ => (le v).trans ?_
    split_ifs with z <;> omega

/-- **Ten bases, at most three marked slots: nine are met.** -/
theorem repair_ten (hx : BowTies.IsRays x) {T : Finset (Finset V)} (hT : ∀ t ∈ T, IsB x t) (c : #T = 10) (A : Finset V) (hA : ∑ v ∈ A, times T v ≤ 3) :
    ∃ S, Indep x S ∧ Disjoint S A ∧ (∀ v ∈ S, ∃ t ∈ T, v ∈ t) ∧ 9 ≤ hits T S := by
  have tot := free_total hT A
  obtain ⟨w, le, e⟩ := reduce 27 (free T A) (by omega)
  exact avoid hT le (weight27 hx w e)

/-- **Eleven bases**: ten are met when at most two slots are marked, or three and at most 28 rays are available. -/
theorem repair_eleven (hx : BowTies.IsRays x) {T : Finset (Finset V)} (hT : ∀ t ∈ T, IsB x t) (c : #T = 11) (A : Finset V)
    (hA : ∑ v ∈ A, times T v ≤ 2 ∨ ∑ v ∈ A, times T v ≤ 3 ∧ #{v | v ∉ A ∧ ∃ t ∈ T, v ∈ t} ≤ 28) :
    ∃ S, Indep x S ∧ Disjoint S A ∧ (∀ v ∈ S, ∃ t ∈ T, v ∈ t) ∧ 10 ≤ hits T S := by
  have tot := free_total hT A
  refine avoid hT (fun _ => le_rfl) ?_
  rcases lt_or_ge 30 (∑ v, free T A v) with h | h
  · exact weight31 hx.1 _ h
  · refine weight30 hx _ (by omega) ?_
    refine (card_le_card fun v hv => ?_).trans (hA.resolve_left (by omega)).2
    have hv := (mem_filter.1 hv).2
    unfold free at hv
    split_ifs at hv with k
    · exact absurd hv (lt_irrefl _)
    · obtain ⟨t, ht⟩ := card_pos.1 hv
      exact mem_filter.2 ⟨mem_univ _, k, t, (mem_filter.1 ht).1, (mem_filter.1 ht).2⟩

theorem mem_miss {T : Finset (Finset V)} {S t : Finset V} : t ∈ miss T S ↔ t ∈ T ∧ ∀ v ∈ t, v ∉ S := by unfold miss; simp

/-- The rays at a right angle to a member of `S`. -/
noncomputable def marked (x : V → E) (S : Finset V) : Finset V := {v | ∃ s ∈ S, ⟪x s, x v⟫_ℝ = 0}

/-- **On at most thirty rays** any nonempty independent selection that misses ten or eleven bases of a list and marks at most three slots of them extends to
an independent selection that misses at most one base of the list. -/
theorem extend (hx : BowTies.IsRays x) (hV : Fintype.card V ≤ 30) {T : Finset (Finset V)} (hT : ∀ t ∈ T, IsB x t) (S₀ : Finset V) (ne : S₀.Nonempty) (i₀ : Indep x S₀)
    (c : #(miss T S₀) = 10 ∨ #(miss T S₀) = 11) (hA : ∑ v ∈ marked x S₀, times (miss T S₀) v ≤ 3) :
    ∃ S, S₀ ⊆ S ∧ Indep x S ∧ #(miss T S) ≤ 1 := by
  have hM : ∀ t ∈ miss T S₀, IsB x t := fun t ht => hT t (mem_miss.1 ht).1
  have h : ∃ S, Indep x S ∧ Disjoint S (marked x S₀) ∧ (∀ v ∈ S, ∃ t ∈ miss T S₀, v ∈ t) ∧ #(miss T S₀) ≤ hits (miss T S₀) S + 1 := by
    rcases c with c | c
    · obtain ⟨S, a, b, d, e⟩ := repair_ten hx hM c _ hA; exact ⟨S, a, b, d, by omega⟩
    · obtain ⟨S, a, b, d, e⟩ := repair_eleven hx hM c (marked x S₀) (by
        rcases le_or_gt (∑ v ∈ marked x S₀, times (miss T S₀) v) 2 with h | h
        · exact Or.inl h
        · refine Or.inr ⟨hA, ?_⟩
          obtain ⟨m, hm⟩ : (marked x S₀).Nonempty := by
            by_contra z; rw [not_nonempty_iff_eq_empty.1 z] at h; simp at h
          obtain ⟨s, hs⟩ := ne
          have sm : s ≠ m := by
            rintro rfl
            obtain ⟨-, u, hu, o⟩ := mem_filter.1 hm
            by_cases e : u = s
            · rw [e] at o; exact hx.1 s (inner_self_eq_zero.1 o)
            · exact i₀ u hu s hs e o
          have sub : univ.filter (fun v => v ∉ marked x S₀ ∧ ∃ t ∈ miss T S₀, v ∈ t) ⊆ (univ.erase s).erase m := fun v hv => by
            obtain ⟨-, h1, t, h2, h3⟩ := mem_filter.1 hv
            refine mem_erase.2 ⟨fun e => h1 (e ▸ hm), mem_erase.2 ⟨fun e => ?_, mem_univ _⟩⟩
            exact (mem_miss.1 h2).2 v h3 (e ▸ hs)
          have := card_le_card sub
          rw [card_erase_of_mem (mem_erase.2 ⟨sm.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _), card_univ] at this
          omega)
      exact ⟨S, a, b, d, by omega⟩
  obtain ⟨S, iS, dis, -, hS⟩ := h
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

end LayersOfWeight
