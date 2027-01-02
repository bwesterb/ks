import ManyMisses.Main
import LooseFull.Statement

/-!
# At most three or four exceptional bases (math-model 064fa, section 1)
-/

open scoped InnerProductSpace
open Classical Finset TriangleRules
open TwoThreefold (bases mul mem_bases)
open OneCut (RayCritical)
open GeneratingMinimum (Exc rg mem_rg)
open TwoInteriors (TwelveBases)
open ManyMisses

namespace FewExceptional
variable {V : Type} [Fintype V] {x : V → E}

/-- **104f**, one value: `n` rays have at most `k` pairs at a right angle. -/
def PairsAt (n k : ℕ) : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ X : Finset V, #X = n → FifteenOff.ord x X ≤ 2 * k
/-- **046b** (flat) and **046g** (with rays in three or more bases), one value: a ray-critical system of 30 rays with `T` bases has at least `k` pairs at a right angle in no base. -/
def ExtraAt (T k : ℕ) : Prop := ∀ (V : Type) [Fintype V] (x : V → E), RayCritical x → Fintype.card V = 30 → #(bases (orthGraph x)) = T → 3 * T + k ≤ #(orthGraph x).edgeFinset

/-- The exceptional bases. -/
noncomputable def exceptionals (x : V → E) : Finset (Finset V) := {t ∈ bases (orthGraph x) | Exceptional x t}

theorem disjoint_exc {s t : Finset V} (hs : Exceptional x s) (ht : Exceptional x t) (n : s ≠ t) : Disjoint s t := by
  obtain ⟨F, u, rfl, h, -⟩ := exc_data hs
  obtain ⟨G, v, rfl, g, -⟩ := exc_data ht
  exact h.disj g n

/-- The rays of a list of exceptional bases. -/
theorem card_rays {K : Finset (Finset V)} (hK : ∀ t ∈ K, Exceptional x t) : #(K.biUnion id) = 3 * #K := by
  change #(K.biUnion fun s => s) = _
  rw [card_biUnion fun s hs t ht n => disjoint_exc (hK s hs) (hK t ht) n, sum_congr rfl fun t ht => (mem_bases.1 (hK t ht).1).2, sum_const, smul_eq_mul, mul_comm]

/-- **Six rays for each**: the axes and the contacts of exceptional bases are all different. -/
theorem six_each (Z : ForcedOne.OneNeeds 25) (ks : IsKS x) (n30 : Fintype.card V ≤ 30) {K : Finset (Finset V)} (hK : ∀ t ∈ K, Exceptional x t) : 6 * #K ≤ Fintype.card V := by
  have data : ∀ t : K, ∃ F u : Fin 3 → V, rg F = t.1 ∧ Exc x F u ∧ ∀ i, u i ∉ t.1 := fun t => exc_data (hK t.1 t.2)
  choose F u r e o using data
  have inj : Function.Injective fun q : (K × Fin 3) ⊕ (K × Fin 3) => Sum.elim (fun q => F q.1 q.2) (fun q => u q.1 q.2) q := by
    have ne : ∀ {s t : K}, s ≠ t → rg (F s) ≠ rg (F t) := fun {s t} n k => n (Subtype.ext (by rw [← r s, ← r t, k]))
    have mixed : ∀ (s t : K) (i j : Fin 3), F s i ≠ u t j := fun s t i j k => by
      by_cases q : s = t
      · subst q; exact o s j (by rw [← k, ← r s]; exact mem_rg _ i)
      · exact no_contact Z ks n30 (e t) (e s) (ne (Ne.symm q)) j i (by rw [k]; exact ((e t).nbr j _).2 (Or.inl rfl))
    rintro (⟨s, i⟩ | ⟨s, i⟩) (⟨t, j⟩ | ⟨t, j⟩) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · by_cases q : s = t
      · subst q; rw [(e s).injF h]
      · exact absurd (mem_rg (F s) i) (disjoint_right.1 ((e s).disj (e t) (ne q)) (by rw [h]; exact mem_rg _ j))
    · exact absurd h (mixed s t i j)
    · exact absurd h.symm (mixed t s j i)
    · by_cases q : s = t
      · subst q; rw [(e s).inj h]
      · exact absurd h (no_common Z ks n30 (e s) (e t) (ne q) i j)
  have c := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at c
  omega

/-- **Six pairs for each**: without the rays of the bases in `K` exactly the pairs at these rays are lost, at most six for each base. -/
theorem left_pairs {K : Finset (Finset V)} (hK : ∀ t ∈ K, Exceptional x t) : 2 * #(orthGraph x).edgeFinset ≤ FifteenOff.ord x (K.biUnion id)ᶜ + 12 * #K := by
  set A := K.biUnion id with hA
  have ex : ∀ b ∈ A, ∃ t ∈ K, b ∈ t := fun b hb => by obtain ⟨t, a, c⟩ := mem_biUnion.1 hb; exact ⟨t, a, c⟩
  have d3 : ∀ b ∈ A, (orthGraph x).degree b = 3 := fun b hb => by
    obtain ⟨t, tK, bt⟩ := ex b hb
    rw [← ((hK t tK).2 b bt).2, ← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext w; simp
  have out : ∀ b ∈ A, #{a ∈ Aᶜ | (orthGraph x).Adj a b} ≤ 1 := fun b hb => by
    obtain ⟨t, tK, bt⟩ := ex b hb
    obtain ⟨F, u, r, e, -⟩ := exc_data (hK t tK)
    have bt' := bt; rw [← r] at bt'
    obtain ⟨i, -, rfl⟩ := mem_image.1 bt'
    refine card_le_one.2 fun a ha a' ha' => ?_
    have key : ∀ a ∈ ({a ∈ Aᶜ | (orthGraph x).Adj a (F i)} : Finset V), a = u i := fun a ha => by
      obtain ⟨h1, h2⟩ := mem_filter.1 ha
      rcases (e.nbr i a).1 h2.symm with k | ⟨j, -, k⟩
      · exact k
      · exact absurd (mem_biUnion.2 ⟨t, tK, by rw [← k, id, ← r]; exact mem_rg F j⟩) (mem_compl.1 h1)
    rw [key a ha, key a' ha']
  have s := (orthGraph x).sum_degrees_eq_twice_card_edges
  rw [← sum_add_sum_compl A, sum_congr rfl d3, sum_const, card_rays hK, smul_eq_mul] at s
  have split : ∀ a ∈ Aᶜ, (orthGraph x).degree a = #{b ∈ Aᶜ | a ≠ b ∧ ⟪x a, x b⟫_ℝ = 0} + #{b ∈ A | (orthGraph x).Adj a b} := fun a _ => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_filter_add_card_filter_not (s := (orthGraph x).neighborFinset a) fun b => b ∈ A, add_comm]
    congr 2
    · ext b; simp only [mem_filter, SimpleGraph.mem_neighborFinset, mem_compl, orthGraph_adj]; tauto
    · ext b; simp only [mem_filter, SimpleGraph.mem_neighborFinset]; tauto
  have sw : ∑ a ∈ Aᶜ, #{b ∈ A | (orthGraph x).Adj a b} = ∑ b ∈ A, #{a ∈ Aᶜ | (orthGraph x).Adj a b} := by
    simp only [card_filter]; exact sum_comm
  rw [sum_congr rfl split, sum_add_distrib, sw] at s
  have o1 : ∑ b ∈ A, #{a ∈ Aᶜ | (orthGraph x).Adj a b} ≤ 3 * #K := by
    refine (sum_le_sum out).trans ?_; rw [sum_const, smul_eq_mul, mul_one, card_rays hK]
  unfold FifteenOff.ord
  omega

/-- **The bases that are left** have all their rays outside, and carry three pairs each. -/
theorem left_bases (ks : IsKS x) {K : Finset (Finset V)} (hK : ∀ t ∈ K, Exceptional x t) : 6 * #(bases (orthGraph x)) ≤ FifteenOff.ord x (K.biUnion id)ᶜ + 6 * #K := by
  set A := K.biUnion id with hA
  set B := bases (orthGraph x) with hB
  have KB : K ⊆ B := fun t ht => (hK t ht).1
  have inside : ∀ t ∈ B \ K, t ⊆ Aᶜ := fun t ht a at' => mem_compl.2 fun aA => by
    obtain ⟨tB, tK⟩ := mem_sdiff.1 ht
    obtain ⟨s, sK, as⟩ := mem_biUnion.1 aA
    have := SevenChoices.unique ((hK s sK).2 a as).1 tB (hK s sK).1 at' as
    exact tK (this ▸ sK)
  have low : ∀ a ∈ Aᶜ, 2 * #{t ∈ B \ K | a ∈ t} ≤ #{b ∈ Aᶜ | a ≠ b ∧ ⟪x a, x b⟫_ℝ = 0} := fun a _ => by
    have dis : ∀ t ∈ ({t ∈ B \ K | a ∈ t} : Finset (Finset V)), ∀ s ∈ ({t ∈ B \ K | a ∈ t} : Finset (Finset V)), t ≠ s → Disjoint (t.erase a) (s.erase a) := fun t ht s hs n => disjoint_left.2 fun w h1 h2 => by
      obtain ⟨t1, t2⟩ := mem_filter.1 ht; obtain ⟨s1, s2⟩ := mem_filter.1 hs
      exact n (two_bases ks (mem_sdiff.1 t1).1 (mem_sdiff.1 s1).1 (ne_of_mem_erase h1).symm t2 (mem_of_mem_erase h1) s2 (mem_of_mem_erase h2))
    have c : #(({t ∈ B \ K | a ∈ t} : Finset (Finset V)).biUnion fun t => t.erase a) = 2 * #{t ∈ B \ K | a ∈ t} := by
      rw [card_biUnion dis, sum_congr rfl fun t ht => by rw [card_erase_of_mem (mem_filter.1 ht).2, (mem_bases.1 (mem_sdiff.1 (mem_filter.1 ht).1).1).2], sum_const, smul_eq_mul, mul_comm]
    rw [← c]
    refine card_le_card fun w hw => ?_
    obtain ⟨t, ht, h⟩ := mem_biUnion.1 hw
    obtain ⟨wa, wt⟩ := mem_erase.1 h
    obtain ⟨t1, t2⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨inside t t1 wt, wa.symm, ((mem_bases.1 (mem_sdiff.1 t1).1).1 a t2 w wt wa.symm).2⟩
  have s := sum_le_sum low
  have e : ∑ a ∈ Aᶜ, #{t ∈ B \ K | a ∈ t} = 3 * #(B \ K) := by
    simp only [card_filter]
    rw [sum_comm, sum_congr rfl fun t ht => show ∑ a ∈ Aᶜ, (if a ∈ t then 1 else 0) = 3 by
      rw [← card_filter, ← (mem_bases.1 (mem_sdiff.1 ht).1).2]; congr 1; ext a; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨inside t ht h, h⟩⟩, sum_const, smul_eq_mul, mul_comm]
  rw [← mul_sum, e, card_sdiff_of_subset KB] at s
  have := card_le_card KB
  unfold FifteenOff.ord
  omega

/-- **Exceptional bases of a ray-critical system of at most 30 rays**: at most five; at most three at twelve bases; at most four at thirteen; at most four from fifteen bases on. -/
theorem few (Z : ForcedOne.OneNeeds 25) (T13 : LooseFull.ThirteenBases) (P15 : PairsAt 15 28) (P18 : PairsAt 18 36) (X12 : ExtraAt 12 26) (X13 : ExtraAt 13 21) (rc : RayCritical x) (n30 : Fintype.card V ≤ 30) :
    #(exceptionals x) ≤ 5 ∧ (#(bases (orthGraph x)) = 12 → #(exceptionals x) ≤ 3) ∧ (#(bases (orthGraph x)) = 13 → #(exceptionals x) ≤ 4) ∧ (15 ≤ #(bases (orthGraph x)) → #(exceptionals x) ≤ 4) := by
  have ks := rc.ks
  have hx : BowTies.IsRays x := ⟨ks.ne_zero, ks.not_parallel⟩
  have all : ∀ t ∈ exceptionals x, Exceptional x t := fun t ht => (mem_filter.1 ht).2
  have cW : ∀ {K : Finset (Finset V)}, (∀ t ∈ K, Exceptional x t) → #(K.biUnion id)ᶜ + 3 * #K = Fintype.card V := fun {K} hK => by
    rw [← card_rays hK, card_compl]; have := card_le_univ (K.biUnion id); omega
  have sub : ∀ j ≤ #(exceptionals x), ∃ K : Finset (Finset V), (∀ t ∈ K, Exceptional x t) ∧ #K = j := fun j hj => by
    obtain ⟨K, h1, h2⟩ := exists_subset_card_eq hj
    exact ⟨K, fun t ht => all t (h1 ht), h2⟩
  have five : #(exceptionals x) ≤ 5 := by have := six_each Z ks n30 all; omega
  refine ⟨five, fun T => ?_, fun T => ?_, fun T => ?_⟩
  · by_contra k
    obtain ⟨K, hK, c⟩ := sub 4 (by omega)
    have n : Fintype.card V = 30 := by by_contra q; have := T13 x ks (by omega); omega
    have a := cW hK
    have p := P18 V x hx _ (by omega : #(K.biUnion id)ᶜ = 18)
    have q := left_pairs hK
    have r := X12 V x rc n T
    omega
  · by_contra k
    obtain ⟨K, hK, c⟩ := sub 5 (by omega)
    have n : Fintype.card V = 30 := by have := six_each Z ks n30 hK; omega
    have a := cW hK
    have p := P15 V x hx _ (by omega : #(K.biUnion id)ᶜ = 15)
    have q := left_pairs hK
    have r := X13 V x rc n T
    omega
  · by_contra k
    obtain ⟨K, hK, c⟩ := sub 5 (by omega)
    have n : Fintype.card V = 30 := by have := six_each Z ks n30 hK; omega
    have a := cW hK
    have p := P15 V x hx _ (by omega : #(K.biUnion id)ᶜ = 15)
    have q := left_bases ks hK
    omega
end FewExceptional
