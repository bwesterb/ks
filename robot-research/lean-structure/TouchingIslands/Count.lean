import TouchingIslands.Graph

/-! # The local count (1): how many bases fail when the ties are completed -/

open Classical TriangleRules OneMistake

namespace TouchingIslands
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {N : Set V} {K : Finset V}

lemma mem_pairs {e : Finset V} : e ∈ pairs G K ↔ e ⊆ K ∧ e.card = 2 ∧ ∀ v ∈ e, ∀ w ∈ e, v ≠ w → G.Adj v w := by
  simp [pairs, Finset.mem_powersetCard, and_assoc]

lemma pair_mem {x y : V} (hx : x ∈ K) (hy : y ∈ K) (a : G.Adj x y) : ({x, y} : Finset V) ∈ pairs G K := by
  rw [mem_pairs]
  refine ⟨by simp [Finset.insert_subset_iff, hx, hy], Finset.card_pair a.ne, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro v (rfl | rfl) w (rfl | rfl) hne
  exacts [absurd rfl hne, a, a.symm, absurd rfl hne]

section
variable (hM : Matched G ↑K)
include hM

/-- Two joined pairs with a common member are equal. -/
lemma pairs_eq {e f : Finset V} (he : e ∈ pairs G K) (hf : f ∈ pairs G K) {v : V} (h1 : v ∈ e) (h2 : v ∈ f) : e = f := by
  rw [mem_pairs] at he hf
  have key : ∀ e : Finset V, e ⊆ K → e.card = 2 → (∀ a ∈ e, ∀ b ∈ e, a ≠ b → G.Adj a b) → v ∈ e → ∃ y ∈ K, G.Adj v y ∧ e = {v, y} := by
    intro e h1 h2 h3 h4
    obtain ⟨a, b, ab, rfl⟩ := Finset.card_eq_two.1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h4
    rcases h4 with rfl | rfl
    · exact ⟨b, h1 (by simp), h3 _ (by simp) _ (by simp) ab, rfl⟩
    · exact ⟨a, h1 (by simp), h3 _ (by simp) _ (by simp) (Ne.symm ab), Finset.pair_comm _ _⟩
  obtain ⟨y, hy, a, rfl⟩ := key e he.1 he.2.1 he.2.2 h1
  obtain ⟨z, hz, b, rfl⟩ := key f hf.1 hf.2.1 hf.2.2 h2
  rw [hM v (hf.1 h2) y hy z hz a b]

/-- **The exact count.**  `N` strict selections, `K` ties: no member of `N` is joined to a tie, ties are matched, `I` a set of ties without a
joined pair.  The number of failing bases for `N ∪ I`, plus the common bases of the joined pairs, is the number of bases without tie and
strict selection plus the multiplicities of the ties left out. -/
theorem count_exact (hT : Cliques G T) (hNK : ∀ v ∈ N, ∀ w ∈ K, ¬G.Adj v w) (hd : ∀ v ∈ N, v ∉ K) {I : Finset V} (hI : I ⊆ K)
    (hi : Indep G ↑I) :
    (failing T (N ∪ ↑I)).card + ∑ e ∈ pairs G K, common T e =
      {t ∈ T | ∀ v ∈ t, v ∉ N ∧ v ∉ K}.card + ∑ v ∈ K \ I, mult T v := by
  have e1 : ∑ v ∈ K \ I, mult T v = ∑ t ∈ T, (t ∩ (K \ I)).card := by
    unfold mult through
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.card_filter]
    congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
  have e2 : ∑ e ∈ pairs G K, common T e = ∑ t ∈ T, {e ∈ pairs G K | e ⊆ t}.card := by
    unfold common
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [e1, e2, failing, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  by_cases c0 : ∀ v ∈ t, v ∉ K
  · have a1 : t ∩ (K \ I) = ∅ := by
      ext v; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]; exact fun h => c0 v h.1 h.2.1
    have a2 : ({e ∈ pairs G K | e ⊆ t} : Finset _) = ∅ := by
      ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, mem_pairs]
      rintro ⟨⟨h1, h2, -⟩, h3⟩
      obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < e.card)
      exact c0 v (h3 hv) (h1 hv)
    rw [a1, a2]
    congr 1
    have : (∀ v ∈ t, v ∉ N ∪ (I : Set V)) ↔ ∀ v ∈ t, v ∉ N ∧ v ∉ K := by
      refine forall₂_congr fun v hv => ?_
      simp only [Set.mem_union, Finset.mem_coe, not_or]
      exact and_congr_right fun _ => ⟨fun _ => c0 v hv, fun k l => k (hI l)⟩
    split_ifs <;> tauto
  push Not at c0
  obtain ⟨k, hk, hkK⟩ := c0
  have noN : ∀ v ∈ t, v ∉ N := by
    intro v hv hvN
    exact hNK v hvN k hkK (hT t ht v hv k hk (by rintro rfl; exact hd _ hvN hkK))
  rw [ite_eq_right (c := ∀ v ∈ t, v ∉ N ∧ v ∉ K) (fun h => (h k hk).2 hkK), zero_add]
  have mt : ∀ v ∈ t, v ∉ N ∪ (I : Set V) ↔ v ∉ I := fun v hv => by simp [noN v hv]
  have goal : (if ∀ v ∈ t, v ∉ I then 1 else 0) + {e ∈ pairs G K | e ⊆ t}.card = (t ∩ (K \ I)).card := ?_
  · rw [← goal]
    congr 1
    have := forall₂_congr mt
    split_ifs <;> tauto
  by_cases c1 : ∃ l ∈ t, l ∈ K ∧ l ≠ k
  · obtain ⟨l, hl, hlK, hlk⟩ := c1
    have a := hT t ht k hk l hl (Ne.symm hlk)
    have tk : ∀ v ∈ t, v ∈ K → v = k ∨ v = l := by
      intro v hv hvK
      by_contra hn
      push Not at hn
      exact hn.2 (hM k hkK v hvK l hlK (hT t ht k hk v hv (Ne.symm hn.1)) a)
    have a2 : ({e ∈ pairs G K | e ⊆ t} : Finset _) = {{k, l}} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        have h1' := mem_pairs.1 h1
        refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by rw [h1'.2.1, Finset.card_pair (Ne.symm hlk)])
        simpa using tk v (h2 hv) (h1'.1 hv)
      · rintro rfl
        exact ⟨pair_mem hkK hlK a, by simp [Finset.insert_subset_iff, hk, hl]⟩
    rw [a2, Finset.card_singleton]
    by_cases ck : k ∈ I
    · have cl : l ∉ I := fun hl' => hi k ck l hl' a
      rw [ite_eq_right (fun h => h k hk ck)]
      rw [show t ∩ (K \ I) = {l} by
        ext v; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨fun h => (tk v h.1 h.2.1).resolve_left (by rintro rfl; exact h.2.2 ck), by rintro rfl; exact ⟨hl, hlK, cl⟩⟩]
      simp
    · by_cases cl : l ∈ I
      · rw [ite_eq_right (fun h => h l hl cl)]
        rw [show t ∩ (K \ I) = {k} by
          ext v; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton]
          exact ⟨fun h => (tk v h.1 h.2.1).resolve_right (by rintro rfl; exact h.2.2 cl), by rintro rfl; exact ⟨hk, hkK, ck⟩⟩]
        simp
      · rw [ite_eq_left (fun v hv hvI => by rcases tk v hv (hI hvI) with rfl | rfl <;> contradiction)]
        rw [show t ∩ (K \ I) = {k, l} by
          ext v; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => tk v h.1 h.2.1, by rintro (rfl | rfl); exacts [⟨hk, hkK, ck⟩, ⟨hl, hlK, cl⟩]⟩, Finset.card_pair (Ne.symm hlk)]
  · push Not at c1
    have a2 : ({e ∈ pairs G K | e ⊆ t} : Finset _) = ∅ := by
      ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, mem_pairs]
      rintro ⟨⟨h1, h2, -⟩, h3⟩
      have : e ⊆ {k} := fun v hv => Finset.mem_singleton.2 (c1 v (h3 hv) (h1 hv))
      have := Finset.card_le_card this
      simp at this; omega
    rw [a2, Finset.card_empty, add_zero]
    by_cases ck : k ∈ I
    · rw [ite_eq_right (fun h => h k hk ck), show t ∩ (K \ I) = ∅ by
        ext v; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
        rintro ⟨h1, h2, h3⟩; exact h3 (c1 v h1 h2 ▸ ck)]
      simp
    · rw [ite_eq_left (fun v hv hvI => ck (c1 v hv (hI hvI) ▸ hvI)), show t ∩ (K \ I) = {k} by
        ext v; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨fun h => c1 v h.1 h.2.1, by rintro rfl; exact ⟨hk, hkK, ck⟩⟩]
      simp

omit hM in
lemma cost_eq {x y : V} : cost T {x, y} = min (mult T x) (mult T y) - common T {x, y} := by
  unfold cost
  rw [dite_eq_left (Finset.insert_nonempty _ _)]
  congr 1
  exact Finset.inf'_insert (by simp) _ |>.trans (by simp)

omit hM in
lemma common_le_mult {e : Finset V} {v : V} (hv : v ∈ e) : common T e ≤ mult T v :=
  Finset.card_le_card fun _ ht => mem_through.2 ⟨(Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2 hv⟩

omit hM in
lemma cost_add {e : Finset V} (he : e ∈ pairs G K) :
    ∃ m ∈ e, (∀ v ∈ e, v ≠ m → cost T e + common T e = mult T v) ∧ ∀ v ∈ e, cost T e + common T e ≤ mult T v := by
  obtain ⟨x, y, xy, rfl⟩ := Finset.card_eq_two.1 (mem_pairs.1 he).2.1
  have c1 : common T {x, y} ≤ mult T x := common_le_mult (by simp)
  have c2 : common T {x, y} ≤ mult T y := common_le_mult (by simp)
  have e : cost T {x, y} + common T {x, y} = min (mult T x) (mult T y) := by rw [cost_eq]; omega
  rw [e]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases le_total (mult T x) (mult T y) with c | c
  · refine ⟨y, .inr rfl, ?_, ?_⟩
    · rintro v (rfl | rfl) hv
      · exact min_eq_left c
      · exact absurd rfl hv
    · rintro v (rfl | rfl)
      · exact min_le_left _ _
      · exact min_le_right _ _
  · refine ⟨x, .inl rfl, ?_, ?_⟩
    · rintro v (rfl | rfl) hv
      · exact absurd rfl hv
      · exact min_eq_right c
    · rintro v (rfl | rfl)
      · exact min_le_left _ _
      · exact min_le_right _ _

/-- **Formula (1).**  The least number of failing bases, over all completions of the strict selections `N` by ties without a joined pair, is
`leastFailures`. -/
theorem count_least (hT : Cliques G T) (hNK : ∀ v ∈ N, ∀ w ∈ K, ¬G.Adj v w) (hd : ∀ v ∈ N, v ∉ K) :
    IsLeast {k | ∃ I ⊆ K, Indep G ↑I ∧ k = (failing T (N ∪ ↑I)).card} (leastFailures G T N K) := by
  have dis : ∀ f : Finset V → Finset V, (∀ e, f e ⊆ e) → (↑(pairs G K) : Set (Finset V)).PairwiseDisjoint f := by
    intro f hf e he e' he' hne
    refine Finset.disjoint_left.2 fun v hv hv' => hne (pairs_eq hM he he' (hf e hv) (hf e' hv'))
  constructor
  · rcases isEmpty_or_nonempty V with hV | hV
    · have c := count_exact (T := T) hM hT hNK hd (Finset.empty_subset K) (by simp [Indep])
      have e1 : pairs G K = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by
        obtain ⟨v, -⟩ := Finset.card_pos.1 (by rw [(mem_pairs.1 he).2.1]; norm_num : 0 < e.card)
        exact hV.elim v
      have e2 : K \ ∅ = ∅ := Finset.eq_empty_of_forall_notMem fun v _ => hV.elim v
      refine ⟨∅, Finset.empty_subset K, by simp [Indep], ?_⟩
      unfold leastFailures
      rw [e1, e2, Finset.sum_empty, Finset.sum_empty] at c
      rw [e1, Finset.sum_empty]; exact c.symm
    choose! m hm1 hm2 _ using fun e he => cost_add (T := T) (e := e) he
    let I : Finset V := {k ∈ K | ∀ e ∈ pairs G K, k ∈ e → m e = k}
    have hI : I ⊆ K := Finset.filter_subset _ _
    have hi : Indep G ↑I := by
      intro v hv w hw a
      have hv := Finset.mem_filter.1 hv
      have hw := Finset.mem_filter.1 hw
      have p := pair_mem hv.1 hw.1 a
      exact a.ne ((hv.2 _ p (by simp)).symm.trans (hw.2 _ p (by simp)))
    refine ⟨I, hI, hi, ?_⟩
    have c := count_exact hM hT hNK hd hI hi
    have e1 : K \ I = (pairs G K).biUnion fun e => e.erase (m e) := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_erase, I, Finset.mem_filter, not_and, not_forall]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨e, he, hv, hne⟩ := h2 h1
        exact ⟨e, he, fun k => hne k.symm, hv⟩
      · rintro ⟨e, he, h1, h2⟩
        exact ⟨(mem_pairs.1 he).1 h2, fun _ => ⟨e, he, h2, fun k => h1 k.symm⟩⟩
    rw [e1, Finset.sum_biUnion (dis _ fun e => Finset.erase_subset _ _)] at c
    have e2 : ∀ e ∈ pairs G K, ∑ v ∈ e.erase (m e), mult T v = cost T e + common T e := by
      intro e he
      have : (e.erase (m e)).card = 1 := by rw [Finset.card_erase_of_mem (hm1 e he), (mem_pairs.1 he).2.1]
      obtain ⟨z, hz⟩ := Finset.card_eq_one.1 this
      have hz' : z ∈ e.erase (m e) := by rw [hz]; simp
      rw [hz, Finset.sum_singleton, hm2 e he z (Finset.mem_of_mem_erase hz') (Finset.ne_of_mem_erase hz')]
    rw [Finset.sum_congr rfl e2, Finset.sum_add_distrib] at c
    unfold leastFailures; omega
  · rintro k ⟨I, hI, hi, rfl⟩
    have c := count_exact hM hT hNK hd hI hi
    have e1 : ∑ e ∈ pairs G K, (cost T e + common T e) ≤ ∑ v ∈ K \ I, mult T v := by
      calc _ ≤ ∑ e ∈ pairs G K, ∑ v ∈ e \ I, mult T v := by
            refine Finset.sum_le_sum fun e he => ?_
            obtain ⟨-, -, -, h⟩ := cost_add (T := T) he
            obtain ⟨x, y, xy, rfl⟩ := Finset.card_eq_two.1 (mem_pairs.1 he).2.1
            have : ∃ v ∈ ({x, y} : Finset V), v ∉ I := by
              by_contra hn
              push Not at hn
              exact hi x (hn x (by simp)) y (hn y (by simp)) ((mem_pairs.1 he).2.2 x (by simp) y (by simp) xy)
            obtain ⟨v, hv, hvI⟩ := this
            exact (h v hv).trans (Finset.single_le_sum (f := mult T) (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.2 ⟨hv, hvI⟩))
        _ = ∑ v ∈ (pairs G K).biUnion fun e => e \ I, mult T v := (Finset.sum_biUnion (dis _ fun e => Finset.sdiff_subset)).symm
        _ ≤ _ := by
            refine Finset.sum_le_sum_of_subset fun v hv => ?_
            obtain ⟨e, he, hv⟩ := Finset.mem_biUnion.1 hv
            exact Finset.sdiff_subset_sdiff (mem_pairs.1 he).1 subset_rfl hv
    rw [Finset.sum_add_distrib] at e1
    unfold leastFailures; omega

/-- A completion with the least number of failures takes every isolated tie and exactly one member of every joined pair, one of largest
multiplicity.  (Every tie has to lie in a base.) -/
theorem least_completion (hT : Cliques G T) (hNK : ∀ v ∈ N, ∀ w ∈ K, ¬G.Adj v w) (hd : ∀ v ∈ N, v ∉ K) (hu : ∀ v ∈ K, v ∈ used T)
    {I : Finset V} (hI : I ⊆ K) (hi : Indep G ↑I) (hl : (failing T (N ∪ ↑I)).card = leastFailures G T N K) :
    (∀ v ∈ K, (∀ w ∈ K, ¬G.Adj v w) → v ∈ I) ∧ ∀ v ∈ K, ∀ w ∈ K, G.Adj v w → (v ∈ I ∧ w ∉ I ∧ mult T w ≤ mult T v) ∨
      (w ∈ I ∧ v ∉ I ∧ mult T v ≤ mult T w) := by
  have least := (count_least hM hT hNK hd).2
  have better : ∀ J : Finset V, J ⊆ K → Indep G ↑J → ∑ v ∈ K \ I, mult T v ≤ ∑ v ∈ K \ J, mult T v := by
    intro J hJ hj
    have h1 := least ⟨J, hJ, hj, rfl⟩
    have h2 := count_exact hM hT hNK hd hI hi
    have h3 := count_exact hM hT hNK hd hJ hj
    omega
  -- adding a tie that is not blocked is an improvement
  have add : ∀ v ∈ K, v ∉ I → ∃ w ∈ I, G.Adj v w := by
    intro v hv hvI
    by_contra hn
    push Not at hn
    have := better (insert v I) (Finset.insert_subset hv hI) (by
      intro a ha' b hb'
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 ha') with rfl | ha <;> rcases Finset.mem_insert.1 (Finset.mem_coe.1 hb') with rfl | hb
      · exact G.irrefl
      · exact hn b hb
      · exact fun k => hn a ha k.symm
      · exact hi a ha b hb)
    have e : K \ I = insert v (K \ insert v I) := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
      constructor
      · intro h; by_cases c : z = v
        · exact .inl c
        · exact .inr ⟨h.1, c, h.2⟩
      · rintro (rfl | h); exacts [⟨hv, hvI⟩, ⟨h.1, h.2.2⟩]
    rw [e, Finset.sum_insert (by simp)] at this
    have := mult_pos (hu v hv)
    omega
  -- exchanging the members of a pair must not improve
  have swap : ∀ v ∈ K, ∀ w ∈ K, G.Adj v w → v ∈ I → mult T w ≤ mult T v := by
    intro v hv w hw a hvI
    have hwI : w ∉ I := fun k => hi v hvI w k a
    have := better (insert w (I.erase v)) (Finset.insert_subset hw ((Finset.erase_subset _ _).trans hI)) (by
      have nb : ∀ b ∈ I.erase v, ¬G.Adj w b := fun b hb k =>
        (Finset.mem_erase.1 hb).1 (hM w hw b (hI (Finset.mem_of_mem_erase hb)) v hv k a.symm)
      intro x hx' b hb'
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx') with rfl | hx <;> rcases Finset.mem_insert.1 (Finset.mem_coe.1 hb') with rfl | hb
      · exact G.irrefl
      · exact nb b hb
      · exact fun k => nb x hx k.symm
      · exact hi x (Finset.mem_of_mem_erase hx) b (Finset.mem_of_mem_erase hb))
    have e1 : K \ I = insert w ((K \ I).erase w) := (Finset.insert_erase (Finset.mem_sdiff.2 ⟨hw, hwI⟩)).symm
    have e2 : K \ insert w (I.erase v) = insert v ((K \ I).erase w) := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      constructor
      · rintro ⟨h1, h2, h3⟩
        by_cases c : z = v
        · exact .inl c
        · exact .inr ⟨h2, h1, h3 c⟩
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨hv, a.ne, fun k => absurd rfl k⟩
        · exact ⟨h2, h1, fun _ => h3⟩
    rw [e1, e2, Finset.sum_insert (by simp), Finset.sum_insert (by simp [hvI])] at this
    omega
  refine ⟨fun v hv h => ?_, fun v hv w hw a => ?_⟩
  · by_contra hvI
    obtain ⟨w, hw, a⟩ := add v hv hvI
    exact h w (hI hw) a
  · by_cases c : v ∈ I
    · exact .inl ⟨c, fun k => hi v c w k a, swap v hv w hw a c⟩
    · obtain ⟨z, hz, b⟩ := add v hv c
      have := hM v hv z (hI hz) w hw b a
      subst this
      exact .inr ⟨hz, c, swap z hw v hv a.symm hz⟩

end
end TouchingIslands
