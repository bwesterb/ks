import AtMost36.Statement
import EndpointCaps.Count
import EndPrices.Main
import RuleB.Rule
import TriangleRules.RuleV

/-!
# Rules V and B for the numbers `k` (math-model 031c, "Two consequences of the frame rules")
-/

namespace AtMost36

open Classical TriangleRules
open EndPrices
open SharedWinner (basesAt Shared)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E}

/-- The extra neighbours of `v` and its shared mates outside `t`. -/
noncomputable def sideSet (G : SimpleGraph V) (t : Finset V) (v : V) : Finset V :=
  partners G v ∪ {u ∈ mates G v | IsShared G u ∧ u ∉ t}

/-- The formula `s = m + z - d + [centre]`; the subtraction is exact. -/
theorem side_exact {t : Finset V} (ht : t ∈ bases G) {v : V} (hv : v ∈ t) :
    (sideSet G t v).card + dd G t = mm G v + zz G v + if IsShared G v then 1 else 0 := by
  have h1 : (sideSet G t v).card = mm G v + ({u ∈ mates G v | IsShared G u ∧ u ∉ t} : Finset V).card := by
    unfold sideSet
    rw [Finset.card_union_of_disjoint]; · rfl
    refine Finset.disjoint_left.2 fun u h1 h2 => ?_
    simp only [partners, mates, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2.1.2 h1
  have h2 : ({u ∈ mates G v | IsShared G u ∧ u ∉ t} : Finset V).card +
      ({u ∈ t | IsShared G u}.erase v).card = zz G v := by
    unfold zz
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext u
      simp only [mates, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro (⟨h, h', -⟩ | ⟨h, h', h''⟩)
        · exact ⟨h, h'⟩
        · exact ⟨⟨adj_of ht hv h' (Ne.symm h), fun hp => (partner_iff.1 hp).2 ⟨t, ht, hv, h'⟩⟩, h''⟩
      · rintro ⟨h, h'⟩
        by_cases hu : u ∈ t
        · exact .inr ⟨h.1.ne', hu, h'⟩
        · exact .inl ⟨h, h', hu⟩
    · refine Finset.disjoint_left.2 fun u h1 h2 => ?_
      simp only [Finset.mem_filter, Finset.mem_erase] at h1 h2
      exact h1.2.2 h2.2.1
  have h3 : ({u ∈ t | IsShared G u}.erase v).card + (if IsShared G v then 1 else 0) = dd G t := by
    unfold dd
    split_ifs with h
    · exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hv, h⟩)
    · rw [Finset.erase_eq_of_notMem (by simp [h]), add_zero]
  omega

theorem card_sideSet {t : Finset V} (ht : t ∈ bases G) {v : V} (hv : v ∈ t) :
    (sideSet G t v).card = side G t v := by
  have := side_exact ht hv; unfold side; omega

/-- The side rays of Rule B are among them. -/
theorem side_sub {p q r : V} :
    TriangleRules.side G p q r ⊆ ↑(sideSet G {p, q, r} p) := by
  rintro u ⟨pu, s, hs, us, ps, h⟩
  have hs : s ∈ bases G := mem_bases.2 hs
  simp only [sideSet, partners, mates, Finset.coe_union, Finset.coe_filter, Finset.mem_univ, true_and,
    Set.mem_union, Set.mem_setOf_eq]
  by_cases hp : Partner G p u
  · exact .inl hp
  refine .inr ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, pu, hp⟩, ?_, ?_⟩
  · rw [partner_iff, not_and, not_not] at hp
    obtain ⟨s', hs', h1, h2⟩ := hp pu
    exact Finset.one_lt_card.2 ⟨s, mem_basesAt.2 ⟨hs, us⟩, s', mem_basesAt.2 ⟨hs', h2⟩, fun e => ps (e ▸ h1)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨pu.ne', (h u us).1, (h u us).2.1⟩

/-- **The formula for `u(A)`** (the inequality that is needed), for any number of bases. -/
theorem away_le (hN : NoSquare G) (hf : EndPrices.Flat G) {p q r : V}
    (pq : G.Adj p q) (pr : G.Adj p r) (qr : G.Adj q r) :
    (away G p q r).card + (kk G p + kk G q + kk G r) + 1 ≤ (bases G).card + dd G {p, q, r} := by
  have ht : ({p, q, r} : Finset V) ∈ bases G := base_of pq pr qr
  let D := basesAt (bases G) p ∪ (basesAt (bases G) q ∪ basesAt (bases G) r)
  have dd_eq : dd G {p, q, r} = (if IsShared G p then 1 else 0) + ((if IsShared G q then 1 else 0) +
      (if IsShared G r then 1 else 0)) := by
    unfold dd
    rw [Finset.card_filter, Finset.sum_insert (by simp [pq.ne, pr.ne]), Finset.sum_pair qr.ne]
  -- bases that contain one of the three
  have hD : D.card ≤ 1 + dd G {p, q, r} := by
    have sub : D ⊆ {{p, q, r}} ∪ ((basesAt (bases G) p).erase {p, q, r} ∪ ((basesAt (bases G) q).erase {p, q, r}
        ∪ (basesAt (bases G) r).erase {p, q, r})) := by
      intro s hs
      simp only [D, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hs ⊢
      tauto
    have er : ∀ v ∈ ({p, q, r} : Finset V), ((basesAt (bases G) v).erase {p, q, r}).card =
        if IsShared G v then 1 else 0 := by
      intro v hv
      have h := numBases_eq hf v
      unfold numBases at h
      rw [Finset.card_erase_of_mem (mem_basesAt.2 ⟨ht, hv⟩), h]
      split_ifs <;> rfl
    have := Finset.card_le_card sub
    have a1 := Finset.card_union_le {({p, q, r} : Finset V)} ((basesAt (bases G) p).erase {p, q, r} ∪
      ((basesAt (bases G) q).erase {p, q, r} ∪ (basesAt (bases G) r).erase {p, q, r}))
    have a2 := Finset.card_union_le ((basesAt (bases G) p).erase {p, q, r})
      ((basesAt (bases G) q).erase {p, q, r} ∪ (basesAt (bases G) r).erase {p, q, r})
    have a3 := Finset.card_union_le ((basesAt (bases G) q).erase {p, q, r}) ((basesAt (bases G) r).erase {p, q, r})
    rw [er p (by simp), er q (by simp), er r (by simp)] at *
    rw [Finset.card_singleton] at a1
    omega
  have hk : ∀ v, kk G v + numBases G v ≤ (touched G v \ D).card + D.card := fun v => by
    rw [add_comm, ← touched_flat hf hN v]
    exact Finset.card_le_card_sdiff_add_card
  have n3 : numBases G p + (numBases G q + numBases G r) = 3 + dd G {p, q, r} := by
    rw [dd_eq, numBases_eq hf, numBases_eq hf, numBases_eq hf]; split_ifs <;> rfl
  -- outside `D` every base is touched by at most one of the three
  have dis : ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → (∀ s ∈ bases G, s ∉ D → a ∉ s ∧ b ∉ s ∧ c ∉ s) →
      Disjoint (touched G a \ D) (touched G b \ D) := by
    intro a b c ab ac bc hs
    refine Finset.disjoint_left.2 fun s h1 h2 => ?_
    simp only [touched, Finset.mem_sdiff, Finset.mem_filter] at h1 h2
    obtain ⟨⟨hs', u, us, au⟩, hD⟩ := h1
    obtain ⟨⟨-, w, ws, bw⟩, -⟩ := h2
    obtain ⟨a1, a2, a3⟩ := hs s hs' hD
    by_cases huw : u = w
    · subst huw
      exact hN a b u c ab.ne (fun e => a3 (e ▸ us)) au ac bw bc
    · exact hN a w u b (fun e => a1 (e ▸ ws)) (fun e => a2 (e ▸ us)) au ab (adj_of hs' ws us (Ne.symm huw)) bw.symm
  have out : ∀ s ∈ bases G, s ∉ D → p ∉ s ∧ q ∉ s ∧ r ∉ s := by
    intro s hs h
    simp only [D, Finset.mem_union, mem_basesAt, hs, true_and, not_or] at h
    exact h
  have d1 := dis p q r pq pr qr out
  have d2 := dis p r q pr pq qr.symm fun s h h' => ⟨(out s h h').1, (out s h h').2.2, (out s h h').2.1⟩
  have d3 := dis q r p qr pq.symm pr.symm fun s h h' => ⟨(out s h h').2.1, (out s h h').2.2, (out s h h').1⟩
  have hA : Disjoint (away G p q r) (D ∪ ((touched G p \ D) ∪ ((touched G q \ D) ∪ (touched G r \ D)))) := by
    refine Finset.disjoint_left.2 fun s h1 h2 => ?_
    have h1 := (Finset.mem_filter.1 h1).2
    simp only [D, touched, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, mem_basesAt] at h2
    rcases h2 with (h2 | h2 | h2) | ⟨⟨-, u, hu, h2⟩, -⟩ | ⟨⟨-, u, hu, h2⟩, -⟩ | ⟨⟨-, u, hu, h2⟩, -⟩
    · exact (h1 _ h2.2).1 rfl
    · exact (h1 _ h2.2).2.1 rfl
    · exact (h1 _ h2.2).2.2.1 rfl
    · exact (h1 _ hu).2.2.2.1 h2
    · exact (h1 _ hu).2.2.2.2.1 h2
    · exact (h1 _ hu).2.2.2.2.2 h2
  have tot : (away G p q r ∪ (D ∪ ((touched G p \ D) ∪ ((touched G q \ D) ∪ (touched G r \ D))))).card ≤ (bases G).card := by
    refine Finset.card_le_card fun s hs => ?_
    simp only [away, D, touched, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, mem_basesAt] at hs
    unfold bases at *
    tauto
  clear_value D
  rw [Finset.card_union_of_disjoint hA, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint d3] at tot
  · have := hk p; have := hk q; have := hk r
    omega
  · exact Finset.disjoint_union_right.2 ⟨d1, d2⟩
  · refine Finset.disjoint_left.2 fun s h1 h2 => ?_
    simp only [Finset.mem_union, Finset.mem_sdiff] at h2
    tauto

theorem sum_tri (f : V → ℕ) {p q r : V} (pq : G.Adj p q) (pr : G.Adj p r) (qr : G.Adj q r) :
    ∑ v ∈ ({p, q, r} : Finset V), f v = f p + f q + f r := by
  rw [Finset.sum_insert (by simp [pq.ne, pr.ne]), Finset.sum_pair qr.ne, add_assoc]

/-- **Rule B as a degree inequality**, for any number of bases. -/
theorem ruleB_numbers (hx : IsEmbedding G x) (hF : Full G x) (hU : GraphUncolourable G (bases G))
    (hf : EndPrices.Flat G) {t : Finset V} (ht : t ∈ bases G) :
    ∑ v ∈ t, kk G v + need G t + 1 ≤ (bases G).card + dd G t := by
  have hN := noSquare_of hx
  have hU' : GraphUncolourable G (G.cliqueFinset 3) := by unfold bases at hU; convert hU
  have main : ∀ p q r (_ : G.Adj p q) (_ : G.Adj p r) (_ : G.Adj q r) (n : ℕ), t = {p, q, r} →
      n ≤ (away G p q r).card → ∑ v ∈ t, kk G v + n + 1 ≤ (bases G).card + dd G t := by
    rintro p q r pq pr qr n rfl h
    have := away_le hN hf pq pr qr
    rw [sum_tri _ pq pr qr]; omega
  have key : ∀ p q r (_ : G.Adj p q) (_ : G.Adj p r) (_ : G.Adj q r), t = {p, q, r} →
      (side G t p = 0 → TriangleRules.side G p q r = ∅) ∧
      (side G t p ≤ 1 → (TriangleRules.side G p q r).Subsingleton) := by
    rintro p q r pq pr qr rfl
    have hs := side_sub (G := G) (p := p) (q := q) (r := r)
    rw [← card_sideSet ht (by simp)]
    constructor
    · intro h
      rw [Finset.card_eq_zero.1 h] at hs
      exact Set.subset_empty_iff.1 (by simpa using hs)
    · intro h a ha b hb
      exact Finset.card_le_one.1 h a (hs ha) b (hs hb)
  unfold need
  split_ifs with h1 h2 h3
  · obtain ⟨p, hp, h⟩ := h1
    obtain ⟨q, r, pq, pr, qr, e⟩ := tri_mem (mem_bases.1 ht) hp
    exact main p q r pq pr qr 4 e ((ruleBCount G x hx hF hU' p q r pq pr qr).1 ((key p q r pq pr qr e).1 h))
  · obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.1 h2
    rw [Finset.mem_filter] at hp hq
    obtain ⟨a, b, pa, pb, ab, e⟩ := tri_mem (mem_bases.1 ht) hp.1
    obtain ⟨r, pq, pr, qr, e⟩ : ∃ r, G.Adj p q ∧ G.Adj p r ∧ G.Adj q r ∧ t = {p, q, r} := by
      have hq' := hq.1
      rw [e] at hq'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
      rcases hq' with h | h | h
      · exact absurd h.symm hne
      · subst h; exact ⟨b, pa, pb, ab, e⟩
      · subst h; exact ⟨a, pb, pa, ab.symm, by rw [e, Finset.pair_comm]⟩
    exact main p q r pq pr qr 3 e ((ruleBCount G x hx hF hU' p q r pq pr qr).2.2 ((key p q r pq pr qr e).2 hp.2)
      ((key q p r pq.symm qr pr (by rw [e, Finset.insert_comm])).2 hq.2))
  · obtain ⟨p, hp, h⟩ := h3
    obtain ⟨q, r, pq, pr, qr, e⟩ := tri_mem (mem_bases.1 ht) hp
    exact main p q r pq pr qr 2 e ((ruleBCount G x hx hF hU' p q r pq pr qr).2.1 ((key p q r pq pr qr e).2 h))
  · obtain ⟨p, q, r, pq, pr, qr, e⟩ := SimpleGraph.is3Clique_iff.1 (mem_bases.1 ht)
    exact main p q r pq pr qr 0 e (Nat.zero_le _)

/-- **Rule V at equality.**  `hk`: exactly five bases are untouched by `v`. -/
theorem ruleV_numbers (hx : IsEmbedding G x) (hF : Full G x) (hU : GraphUncolourable G (bases G))
    (hf : EndPrices.Flat G) {v c : V} (hc : IsShared G c) (hvc : v ≠ c)
    (hk : kk G v + numBases G v + 5 = (bases G).card) :
    G.Adj v c ∨ (∃ y ∈ mates G c, G.Adj v y) ∨ ∃ y ∈ mates G v, G.Adj c y := by
  have hN := noSquare_of hx
  have hU' : GraphUncolourable G (G.cliqueFinset 3) := by unfold bases at hU; convert hU
  by_contra hno
  simp only [not_or, not_exists, not_and] at hno
  obtain ⟨h1, h2, h3⟩ := hno
  rcases ruleVFull G x hx (fun a b hab ho => hF a b hab.symm ho) hU' v c hvc with h | ⟨z, q, vz, vq, zq, cz⟩
  · have h5 := touched_flat hf hN v
    have hs := numBases_eq hf c
    rw [if_pos hc] at hs
    have dis : Disjoint (touched G v) (basesAt (bases G) c) := by
      refine Finset.disjoint_left.2 fun s hs hs' => ?_
      obtain ⟨hs, u, us, vu⟩ := Finset.mem_filter.1 hs
      have cs := (mem_basesAt.1 hs').2
      by_cases e : u = c
      · exact h1 (e ▸ vu)
      · refine h2 u ?_ vu
        simp only [mates, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨adj_of hs cs us (Ne.symm e), fun hp => (partner_iff.1 hp).2 ⟨s, hs, cs, us⟩⟩
    have dis2 : Disjoint ({t ∈ G.cliqueFinset 3 | ∀ u ∈ t, u ≠ v ∧ u ≠ c ∧ ¬G.Adj v u} : Finset (Finset V))
        (touched G v ∪ basesAt (bases G) c) := by
      refine Finset.disjoint_left.2 fun s h1 h2 => ?_
      have h1 := (Finset.mem_filter.1 h1).2
      rcases Finset.mem_union.1 h2 with h2 | h2
      · obtain ⟨-, u, us, vu⟩ := Finset.mem_filter.1 h2
        exact (h1 u us).2.2 vu
      · exact (h1 c (mem_basesAt.1 h2).2).2.1 rfl
    have : ({t ∈ G.cliqueFinset 3 | ∀ u ∈ t, u ≠ v ∧ u ≠ c ∧ ¬G.Adj v u} ∪
        (touched G v ∪ basesAt (bases G) c)).card ≤ (bases G).card := by
      refine Finset.card_le_card fun s hs => ?_
      simp only [touched, Finset.mem_union, Finset.mem_filter, mem_basesAt] at hs
      unfold bases at *
      tauto
    rw [Finset.card_union_of_disjoint dis2, Finset.card_union_of_disjoint dis] at this
    unfold numBases at hs h5 hk
    have h4 : 4 ≤ ({t ∈ G.cliqueFinset 3 | ∀ u ∈ t, u ≠ v ∧ u ≠ c ∧ ¬G.Adj v u} : Finset (Finset V)).card := by
      convert h
    omega
  · refine h3 z ?_ cz
    simp only [mates, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨vz, fun hp => hp.2 ⟨q, vq, zq⟩⟩

theorem rulesTheorem : RulesTheorem := by
  intro V _ x h hf h11
  have hx := h.embedding
  have hU : GraphUncolourable (orthGraph x) (bases (orthGraph x)) := by unfold bases; convert h.uncol
  have hF := orthGraph_full x
  have five : ∀ v, kk (orthGraph x) v + (if IsShared (orthGraph x) v then 2 else 1) + 5 ≤ 11 := fun v => by
    have hN := noSquare_of hx
    have h1 := touched_flat hf hN v
    have h0 : numBases (orthGraph x) v ≤ 2 := by rcases hf v with h | h <;> omega
    rw [← h11]
    exact EndpointCaps.kk_five hx hU hf v
  refine ⟨noSquare_of hx, fun v hv => ?_, fun v hv => ?_, fun v u hvu => ?_, fun v c hc hvc hk => ?_, fun t ht => ?_⟩
  · have := five v; rw [if_pos hv] at this; omega
  · have := five v; rw [if_neg hv] at this; omega
  · have := EndPrices.pairTheorem _ x hx hU hf v u hvu; omega
  · refine ruleV_numbers hx hF hU hf hc hvc ?_
    rw [hk, numBases_eq hf, h11]; split_ifs <;> rfl
  · have := ruleB_numbers hx hF hU hf ht; omega

end AtMost36
