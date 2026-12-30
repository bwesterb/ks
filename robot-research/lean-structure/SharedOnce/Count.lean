import SharedOnce.Win
import TwoAverages.Main
import OddCycles.Branch

/-! # The number of contacts: identity (1) of 045c -/

open scoped InnerProductSpace
open Classical TriangleRules
open NoFourfold (Covered Shared through)
open FlatBudget TwoAverages

namespace SharedOnce

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)}

/-- The contacts at `v ∈ A`, by the opposite ray. -/
lemma card_partners (hx : BowTies.IsRays x) (hT : Turns.Bases x T) {A : Finset V} (hA : A ∈ T) {v : V} (hv : v ∈ A) :
    (partners x T A v).card = ∑ y with (orthGraph x).Adj v y ∧ y ∉ A, {B ∈ through T y | v ∉ B}.card := by
  have sep := separate_of_rays hx hT
  rw [← Finset.card_biUnion]
  · congr 1; ext B
    simp only [partners, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_through]
    constructor
    · rintro ⟨hB, d, y, yB, a⟩
      exact ⟨y, ⟨a, fun h => Finset.disjoint_left.1 d h yB⟩, ⟨hB, yB⟩, fun h => Finset.disjoint_left.1 d hv h⟩
    · rintro ⟨y, ⟨a, yA⟩, ⟨hB, yB⟩, vB⟩
      exact ⟨hB, OddCycles.apart hx hT hA hB hv vB yB yA a, y, yB, a⟩
  · intro y hy z hz n
    refine Finset.disjoint_left.2 fun B h1 h2 => n ?_
    obtain ⟨h1, vB⟩ := Finset.mem_filter.1 h1
    have h2 := (Finset.mem_filter.1 h2).1
    exact sep B (mem_through.1 h1).1 v vB y (mem_through.1 h1).2 z (mem_through.1 h2).2 (Finset.mem_filter.1 hy).2.1 (Finset.mem_filter.1 hz).2.1

/-- `1` for a shared ray. -/
noncomputable def sh (T : Finset (Finset V)) (v : V) : ℕ := if Shared T v then 1 else 0

omit [Fintype V] in
lemma card_through (hF : FlatBudget.Flat T) {v : V} (h : Covered T v) : (through T v).card = 1 + sh T v := by
  have := covered_iff.1 h; have : (through T v).card ≤ 2 := hF v
  unfold sh
  split_ifs with s <;> rw [shared_iff] at s <;> omega

omit [Fintype V] in
/-- The bases of `v` without `y`, if `v` and `y` share a base. -/
lemma card_miss (hL : FlatBudget.Linear T) {v y : V} (n : v ≠ y) {D : Finset V} (hD : D ∈ T) (vD : v ∈ D) (yD : y ∈ D) :
    {A ∈ through T v | y ∉ A}.card + 1 = (through T v).card := by
  have : {A ∈ through T v | y ∉ A} = (through T v).erase D := by
    ext A
    rw [Finset.mem_filter, Finset.mem_erase, and_comm]
    refine and_congr_left fun hA => ⟨fun h e => h (e ▸ yD), fun h yA => h ?_⟩
    exact hL.eq (mem_through.1 hA).1 hD n (mem_through.1 hA).2 yA vD yD
  rw [this, Finset.card_erase_of_mem (mem_through.2 ⟨hD, vD⟩)]
  have := Finset.card_pos.2 ⟨D, mem_through.2 ⟨hD, vD⟩⟩; omega

omit [Fintype V] in
/-- One pair of rays. -/
lemma pair_count {G : SimpleGraph V} (hL : FlatBudget.Linear T) (hF : FlatBudget.Flat T) {v y : V} (a : G.Adj v y) :
    {A ∈ through T v | y ∉ A}.card * {B ∈ through T y | v ∉ B}.card =
      (if (extraGraph G T).Adj v y then (1 + sh T v) * (1 + sh T y) else 0) + if ∃ D ∈ T, v ∈ D ∧ y ∈ D then sh T v * sh T y else 0 := by
  by_cases h : ∃ D ∈ T, v ∈ D ∧ y ∈ D
  · obtain ⟨D, hD, vD, yD⟩ := id h
    have h1 := card_miss hL a.ne hD vD yD
    have h2 := card_miss hL a.ne' hD yD vD
    rw [card_through hF ⟨D, hD, vD⟩] at h1
    rw [card_through hF ⟨D, hD, yD⟩] at h2
    rw [ite_eq_right fun e => e.1.2 D hD vD yD, ite_eq_left h, zero_add, show {A ∈ through T v | y ∉ A}.card = sh T v by omega,
      show {B ∈ through T y | v ∉ B}.card = sh T y by omega]
  · rw [ite_eq_right h, add_zero]
    push Not at h
    have g1 : {A ∈ through T v | y ∉ A} = through T v :=
      Finset.filter_true_of_mem fun A hA => h A (mem_through.1 hA).1 (mem_through.1 hA).2
    have g2 : {B ∈ through T y | v ∉ B} = through T y :=
      Finset.filter_true_of_mem fun B hB vB => h B (mem_through.1 hB).1 vB (mem_through.1 hB).2
    rw [g1, g2]
    by_cases c : Covered T v ∧ Covered T y
    · rw [ite_eq_left (show (extraGraph G T).Adj v y from ⟨⟨a, h⟩, c⟩), card_through hF c.1, card_through hF c.2]
    · rw [ite_eq_right fun e => c e.2]
      rw [covered_iff, covered_iff] at c
      rcases Nat.eq_zero_or_pos (through T v).card with e | e
      · rw [e, zero_mul]
      · rw [show (through T y).card = 0 by omega, mul_zero]

/-- The extra pairs of two shared rays, as a graph. -/
def innerGraph (G : SimpleGraph V) (T : Finset (Finset V)) : SimpleGraph V where
  Adj v u := (extraGraph G T).Adj v u ∧ Shared T v ∧ Shared T u
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun v h => (extraGraph G T).loopless.irrefl v h.1⟩

omit [Fintype V] in
lemma inner_adj {G : SimpleGraph V} {v u : V} : (innerGraph G T).Adj v u ↔ (extraGraph G T).Adj v u ∧ Shared T v ∧ Shared T u := Iff.rfl

lemma card_inner (G : SimpleGraph V) : (innerGraph G T).edgeFinset.card = numInner G T := by
  unfold numInner
  congr 1; ext e
  induction e with | h u v => simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_filter, inner_adj, Sym2.mem_iff, forall_eq_or_imp, forall_eq]

lemma sum_adj (K : SimpleGraph V) : ∑ v, ∑ y, (if K.Adj v y then 1 else 0) = 2 * K.edgeFinset.card := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext y; simp

lemma sum_ends (G : SimpleGraph V) : ∑ v, ∑ y, (if (extraGraph G T).Adj v y then sh T v else 0) = numEnds G T := by
  unfold numEnds
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold ends sh
  split_ifs with h
  · rw [← Finset.card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext y; simp
  · simp

lemma sum_mates {G : SimpleGraph V} (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : FlatBudget.Linear T) :
    ∑ v, ∑ y, (if G.Adj v y then if ∃ D ∈ T, v ∈ D ∧ y ∈ D then sh T v * sh T y else 0 else 0) = 2 * numPairs T := by
  rw [← sum_Z, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : Shared T v
  swap
  · rw [ite_eq_right hv]; refine Finset.sum_eq_zero fun y _ => ?_
    unfold sh; rw [ite_eq_right hv]; simp
  rw [ite_eq_left hv]
  unfold Z
  rw [← Finset.card_biUnion, Finset.card_eq_sum_ones, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun y => y ∈ (through T v).biUnion fun s => mt T s v), Finset.sum_eq_zero (s := Finset.univ.filter fun y => ¬_), add_zero]
  · refine Finset.sum_congr (by ext y; simp) fun y hy => ?_
    obtain ⟨s, hs, h⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨yv, ys, sy⟩ := mem_mt.1 h
    obtain ⟨sT, vs⟩ := mem_through.1 hs
    rw [ite_eq_left ((hT s sT).isClique vs ys yv.symm), ite_eq_left ⟨s, sT, vs, ys⟩]
    unfold sh; rw [ite_eq_left hv, ite_eq_left sy]
  · intro y hy
    have hy := (Finset.mem_filter.1 hy).2
    split_ifs with a b
    · unfold sh
      by_cases sy : Shared T y
      · obtain ⟨D, hD, vD, yD⟩ := b
        exact (hy (Finset.mem_biUnion.2 ⟨D, mem_through.2 ⟨hD, vD⟩, mem_mt.2 ⟨a.ne', yD, sy⟩⟩)).elim
      · rw [ite_eq_right sy, mul_zero]
    · rfl
    · rfl
  · intro s hs t ht n
    refine Finset.disjoint_left.2 fun y h1 h2 => n ?_
    obtain ⟨yv, ys, -⟩ := mem_mt.1 h1
    exact hL.eq (mem_through.1 hs).1 (mem_through.1 ht).1 yv ys (mem_through.1 hs).2 (mem_mt.1 h2).2.1 (mem_through.1 ht).2

/-- **Identity (1).** -/
theorem identity : Identity := by
  intro V _ x T hx hT hF
  have hE : IsEmbedding (orthGraph x) x := ⟨hx.ne_zero, hx.not_parallel, fun _ _ h => h.2⟩
  have hL := linear_of_embedding hE hT
  have s := sum_partners hx hT
  rw [Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun v hv => card_partners hx hT hA hv] at s
  have sw := sum_swap (T := T) (fun _ => True) fun v A => ∑ y with (orthGraph x).Adj v y ∧ y ∉ A, {B ∈ through T y | v ∉ B}.card
  simp only [Finset.filter_true] at sw
  rw [← sw] at s
  have e : ∀ v, ∑ A ∈ through T v, ∑ y with (orthGraph x).Adj v y ∧ y ∉ A, {B ∈ through T y | v ∉ B}.card =
      ∑ y, ((if (extraGraph (orthGraph x) T).Adj v y then 1 else 0) + (if (extraGraph (orthGraph x) T).Adj v y then sh T v else 0) +
        (if (extraGraph (orthGraph x) T).Adj y v then sh T y else 0) + (if (innerGraph (orthGraph x) T).Adj v y then 1 else 0) +
        if (orthGraph x).Adj v y then if ∃ D ∈ T, v ∈ D ∧ y ∈ D then sh T v * sh T y else 0 else 0) := by
    intro v
    have c : ∑ A ∈ through T v, ∑ y with (orthGraph x).Adj v y ∧ y ∉ A, {B ∈ through T y | v ∉ B}.card =
        ∑ y with (orthGraph x).Adj v y, ∑ A ∈ through T v with y ∉ A, {B ∈ through T y | v ∉ B}.card :=
      Finset.sum_comm' fun A y => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [c, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases a : (orthGraph x).Adj v y
    · rw [ite_eq_left a, ite_eq_left a, Finset.sum_const, smul_eq_mul, pair_count (G := orthGraph x) hL hF a]
      have f : (innerGraph (orthGraph x) T).Adj v y ↔ (extraGraph (orthGraph x) T).Adj v y ∧ Shared T v ∧ Shared T y := Iff.rfl
      simp only [f, SimpleGraph.adj_comm _ y v]
      unfold sh
      by_cases h1 : (extraGraph (orthGraph x) T).Adj v y <;> by_cases h2 : Shared T v <;> by_cases h3 : Shared T y <;> simp [h1, h2, h3]
    · have n : ¬(extraGraph (orthGraph x) T).Adj v y := fun h => a h.1.1
      rw [ite_eq_right a, ite_eq_right a, ite_eq_right n, ite_eq_right n, ite_eq_right fun h => n h.symm, ite_eq_right fun h => n h.1]
      simp
  rw [Finset.sum_congr rfl fun v _ => e v] at s
  simp only [Finset.sum_add_distrib] at s
  have f1 := sum_adj (extraGraph (orthGraph x) T)
  have f2 := sum_ends (T := T) (orthGraph x)
  have f3 : ∑ v, ∑ y, (if (extraGraph (orthGraph x) T).Adj y v then sh T y else 0) = numEnds (orthGraph x) T := by
    rw [Finset.sum_comm]; exact f2
  have f4 := sum_adj (innerGraph (orthGraph x) T)
  have f5 := sum_mates hT hL
  rw [card_inner] at f4
  rw [f1, f2, f3, f4, f5] at s
  unfold numExtra
  omega

end SharedOnce
