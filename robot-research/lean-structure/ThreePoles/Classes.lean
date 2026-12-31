import ThreePoles.Statement

/-! # Three classes: counting and exchange -/

open Classical TriangleRules OneMistake
open TouchingIslands (used mult)

namespace ThreePoles
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {L : Fin 3 → Set V}

lemma mem_covered {v : V} : v ∈ covered T ↔ v ∈ used T := by simp [covered, used]

lemma mem_unlabelled {v : V} : v ∈ unlabelled T L ↔ v ∈ used T ∧ ∀ i, v ∉ L i := by
  rw [unlabelled, Finset.mem_filter, mem_covered]

/-- Weight = number of pairs (base, member), counted by bases. -/
lemma weight_eq (D : Set V) : weight T {v ∈ covered T | v ∈ D} = ∑ t ∈ T, {v ∈ t | v ∈ D}.card := by
  unfold weight mult through
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := T) (t := {v ∈ covered T | v ∈ D}) (fun t v => v ∈ t)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
  rw [← h]
  refine Finset.sum_congr rfl fun t ht => congrArg _ ?_
  ext v
  simp only [Finset.mem_filter, mem_covered]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨⟨t, ht, h.1⟩, h.2⟩, h.1⟩⟩

lemma mem_fail {D : Set V} {t : Finset V} : t ∈ failing T D ↔ t ∈ T ∧ ∀ v ∈ t, v ∉ D := by simp [failing]

section
variable (hT : ∀ t ∈ T, G.IsNClique 3 t) (h : ThreeClasses G T L)
include hT h

lemma count_class (i : Fin 3) {t : Finset V} (ht : t ∈ T) : {v ∈ t | v ∈ L i}.card = if t ∈ failing T (L i) then 0 else 1 := by
  split_ifs with k
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun v hv => (mem_fail.1 k).2 v hv
  · refine le_antisymm (Finset.card_le_one.2 ?_) (Finset.card_pos.2 ?_)
    · intro v hv w hw
      rw [Finset.mem_filter] at hv hw
      by_contra e
      exact h.indep i v hv.2 w hw.2 ((hT t ht).isClique hv.1 hw.1 e)
    · by_contra e
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at e
      exact k (mem_fail.2 ⟨ht, fun v hv => e hv⟩)

lemma count_all {t : Finset V} (ht : t ∈ T) : ∑ i, {v ∈ t | v ∈ L i}.card + {v ∈ t | ∀ i, v ∉ L i}.card = 3 := by
  refine Eq.trans ?_ (hT t ht).card_eq
  rw [← Finset.card_biUnion]
  · rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext v
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro (⟨i, a, -⟩ | ⟨a, -⟩) <;> exact a
      · intro a
        by_cases e : ∃ i, v ∈ L i
        · exact .inl (e.imp fun i k => ⟨a, k⟩)
        · push Not at e; exact .inr ⟨a, e⟩
    · rw [Finset.disjoint_left]
      intro v hv hv'
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter] at hv hv'
      obtain ⟨i, -, k⟩ := hv
      exact hv'.2 i k
  · intro i _ j _ ij
    refine Finset.disjoint_left.2 fun v hv hv' => ij ?_
    rw [Finset.mem_filter] at hv hv'
    exact h.disjoint i j v hv.2 hv'.2

lemma class_weight (i : Fin 3) : weight T {v ∈ covered T | v ∈ L i} + 1 = T.card := by
  rw [weight_eq, Finset.sum_congr rfl fun t ht => count_class hT h i ht]
  refine (congrArg _ (h.one i).symm).trans ?_
  rw [Finset.card_eq_sum_ones T]
  have e : ∀ t ∈ T, (if t ∈ failing T (L i) then 0 else 1) + (if t ∈ failing T (L i) then 1 else 0) = 1 := fun t _ => by split_ifs <;> rfl
  rw [← Finset.sum_congr rfl e, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext t
  rw [Finset.mem_filter]
  exact ⟨fun k => ⟨(mem_fail.1 k).1, k⟩, fun k => k.2⟩

lemma rest_weight : weight T (unlabelled T L) = 3 := by
  have a : weight T (unlabelled T L) = ∑ t ∈ T, {v ∈ t | ∀ i, v ∉ L i}.card := by
    simpa only [unlabelled, Set.mem_ofPred_eq] using weight_eq (T := T) {v | ∀ i, v ∉ L i}
  have b := Finset.sum_congr rfl fun t ht => count_all hT h (t := t) ht
  rw [Finset.sum_add_distrib, Finset.sum_comm, ← a, Finset.sum_const, smul_eq_mul, Fin.sum_univ_three, ← weight_eq, ← weight_eq, ← weight_eq] at b
  have c0 := class_weight hT h 0
  have c1 := class_weight hT h 1
  have c2 := class_weight hT h 2
  omega

omit hT in
lemma full_bases : T.card ≤ {t ∈ T | ∀ i, ∃ v ∈ t, v ∈ L i}.card + 3 := by
  have sub : T ⊆ {t ∈ T | ∀ i, ∃ v ∈ t, v ∈ L i} ∪ Finset.univ.biUnion fun i => failing T (L i) := by
    intro t ht
    by_cases e : ∀ i, ∃ v ∈ t, v ∈ L i
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ht, e⟩)
    · push Not at e
      obtain ⟨i, hi⟩ := e
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, mem_fail.2 ⟨ht, hi⟩⟩)
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine Finset.card_biUnion_le.trans ?_
  simp [h.one]

omit hT in
lemma exists_colouring : ∃ f : V → Fin 3, (∀ i, ∀ v ∈ L i, f v = i) ∧
    ∀ v ∈ covered T, ∀ w ∈ covered T, v ∉ unlabelled T L → w ∉ unlabelled T L → G.Adj v w → f v ≠ f w := by
  let f : V → Fin 3 := fun v => if k : ∃ i, v ∈ L i then k.choose else 0
  have hf : ∀ i, ∀ v ∈ L i, f v = i := fun i v hv => by
    have k : ∃ i, v ∈ L i := ⟨i, hv⟩
    simp only [f, dite_eq_left k]
    exact h.disjoint _ _ v k.choose_spec hv
  have lab : ∀ v ∈ covered T, v ∉ unlabelled T L → ∃ i, v ∈ L i := fun v hv k => by
    by_contra e
    push Not at e
    exact k (mem_unlabelled.2 ⟨mem_covered.1 hv, e⟩)
  refine ⟨f, hf, fun v hv w hw kv kw a e => ?_⟩
  obtain ⟨i, hi⟩ := lab v hv kv
  obtain ⟨j, hj⟩ := lab w hw kw
  rw [hf i v hi, hf j w hj] at e
  subst e
  exact h.indep i v hi w hj a

lemma rest_kinds : (∃ a, unlabelled T L = {a} ∧ mult T a = 3) ∨ (∃ a b, a ≠ b ∧ unlabelled T L = {a, b} ∧ mult T a = 2 ∧ mult T b = 1) ∨
    ((unlabelled T L).card = 3 ∧ ∀ v ∈ unlabelled T L, mult T v = 1) := by
  have w := rest_weight hT h
  have pos : ∀ v ∈ unlabelled T L, 1 ≤ mult T v := fun v hv => TouchingIslands.mult_pos (mem_unlabelled.1 hv).1
  have le : (unlabelled T L).card ≤ 3 := by
    rw [← w, Finset.card_eq_sum_ones]; exact Finset.sum_le_sum pos
  unfold weight at w
  generalize unlabelled T L = U at *
  interval_cases k : U.card
  · rw [Finset.card_eq_zero] at k; subst k; simp at w
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 k
    exact .inl ⟨a, rfl, by simpa using w⟩
  · obtain ⟨a, b, ab, rfl⟩ := Finset.card_eq_two.1 k
    rw [Finset.sum_pair ab] at w
    have ha := pos a (by simp)
    have hb := pos b (by simp)
    rcases (by omega : mult T a = 2 ∧ mult T b = 1 ∨ mult T b = 2 ∧ mult T a = 1) with e | e
    · exact .inr (.inl ⟨a, b, ab, rfl, e⟩)
    · exact .inr (.inl ⟨b, a, ab.symm, Finset.pair_comm a b, e⟩)
  · refine .inr (.inr ⟨rfl, fun v hv => ?_⟩)
    have e : ∑ v ∈ U, 1 = ∑ v ∈ U, mult T v := by rw [w, ← k, Finset.card_eq_sum_ones]
    exact ((Finset.sum_eq_sum_iff_of_le pos).1 e v hv).symm

/-- **The pattern of 085**, for three classes in any graph and any list of triangles, colourable or not. -/
theorem pattern : Pattern G T L where
  class_weight := class_weight hT h
  rest_weight := rest_weight hT h
  rest_card := by
    rw [← rest_weight hT h, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun v hv => TouchingIslands.mult_pos (mem_unlabelled.1 hv).1
  colouring := exists_colouring h
  full := full_bases h
  kinds := rest_kinds hT h

/-- **In an uncolourable list every unlabelled ray sees all three labels.** -/
theorem sees_all (hU : GraphUncolourable G T) : SeesAll G T L := by
  intro v hv i
  obtain ⟨⟨t, ht, hvt⟩, hn⟩ := mem_unlabelled.1 hv
  by_contra e
  push Not at e
  obtain ⟨F, hF⟩ := Finset.card_eq_one.1 (h.one i)
  -- every base through `v` misses the class, so it is `F`
  have only : ∀ s ∈ T, v ∈ s → s ∈ failing T (L i) := fun s hs hvs => mem_fail.2 ⟨hs, fun w hw hwi =>
    e w hwi ((hT s hs).isClique hvs hw (by rintro rfl; exact hn i hwi))⟩
  obtain ⟨s, hs, k⟩ := hU (insert v (L i)) (by
    rintro a (rfl | ha) b (rfl | hb)
    · exact G.irrefl
    · exact e b hb
    · exact fun k => e a ha k.symm
    · exact h.indep i a ha b hb)
  have sF : s ∈ failing T (L i) := mem_fail.2 ⟨hs, fun w hw hwi => k w hw (Set.mem_insert_of_mem _ hwi)⟩
  have tF := only t ht hvt
  rw [hF, Finset.mem_singleton] at sF tF
  exact k v (by rw [sF, ← tF]; exact hvt) (Set.mem_insert _ _)

/-- **Blockers in disjoint bases.**  Needs that two joined vertices have at most one common neighbour (no four-cycle), true for rays. -/
theorem disjoint_blockers (hU : GraphUncolourable G T) (hR : NoRing G) : DisjointBlockers G T L := by
  intro i F hF a ha
  obtain ⟨FT, Fn⟩ := mem_fail.1 hF
  obtain ⟨F', hF'⟩ := Finset.card_eq_one.1 (h.one i)
  have uniq : ∀ s ∈ failing T (L i), s = F := fun s hs => by
    rw [hF', Finset.mem_singleton] at hs hF; rw [hs, hF]
  by_contra e
  push Not at e
  have S : TouchingIslands.Sys G T := ⟨hT, hR, hU⟩
  -- a neighbour `y` of `a` in the class lies only in bases through `a`
  have thru : ∀ y ∈ L i, G.Adj a y → ∀ t ∈ T, y ∈ t → a ∈ t := by
    intro y hy ay t ht hyt
    by_contra hat
    refine e y hy ay t ht hyt (Finset.disjoint_left.2 fun b hbt hbF => ?_)
    have ab : a ≠ b := by rintro rfl; exact hat hbt
    have by' : b ≠ y := by rintro rfl; exact Fn b hbF hy
    -- `a, b` in `F`, and `y` joined to both: `y` is the third ray of `F`
    obtain ⟨c, hc, hc'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b}) (t := F) (by
      rw [(hT F FT).card_eq, Finset.card_pair ab]; norm_num)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc'
    have yc : y = c := S.unique ab ay ((hT t ht).isClique hyt hbt by'.symm) (S.adj FT hbF hc (Ne.symm hc'.2)) (S.adj FT hc ha hc'.1)
    subst yc
    exact Fn y hc hy
  obtain ⟨s, hs, k⟩ := hU (insert a {w | w ∈ L i ∧ ¬G.Adj a w}) (by
    rintro u (rfl | hu) w (rfl | hw)
    · exact G.irrefl
    · exact hw.2
    · exact fun k => hu.2 k.symm
    · exact h.indep i u hu.1 w hw.1)
  have as : a ∉ s := fun k' => k a k' (Set.mem_insert _ _)
  refine as ((uniq s (mem_fail.2 ⟨hs, fun w hw hwi => ?_⟩)) ▸ ha)
  by_cases aw : G.Adj a w
  · exact as (thru w hwi aw s hs hw)
  · exact k w hw (Set.mem_insert_of_mem _ ⟨hwi, aw⟩)

end

/-- **The converse, for graphs**: in an uncolourable list of triangles, delete covered vertices `D` of total weight three (or less); if the rest has a
proper three-colouring, its colour classes are three classes in the sense above.  So "each deleted ray sees all three labels" is automatic, and the
graph-level consequence of 085 is only this: a set of weight three can be deleted so that the rest is three-colourable. -/
theorem classes_of_colouring (hT : ∀ t ∈ T, G.IsNClique 3 t) (hU : GraphUncolourable G T) {D : Finset V} (hD : D ⊆ covered T) (hw : weight T D ≤ 3)
    {f : V → Fin 3} (hf : ∀ v ∈ covered T \ D, ∀ w ∈ covered T \ D, G.Adj v w → f v ≠ f w) :
    ThreeClasses G T (fun i => {v | v ∈ covered T \ D ∧ f v = i}) ∧ SeesAll G T (fun i => {v | v ∈ covered T \ D ∧ f v = i}) := by
  set L : Fin 3 → Set V := fun i => {v | v ∈ covered T \ D ∧ f v = i} with hL
  have ind : ∀ i, Indep G (L i) := fun i v hv w hw a => hf v hv.1 w hw.1 a (hv.2.trans hw.2.symm)
  -- a base without a member in class `i` has a member in `D`, or two members in another class, which is impossible
  have cnt : ∀ t ∈ T, ({i | t ∈ failing T (L i)} : Finset (Fin 3)).card ≤ {v ∈ t | v ∈ D}.card := by
    intro t ht
    have one : ({v ∈ t | v ∉ D}.image f).card = {v ∈ t | v ∉ D}.card := Finset.card_image_of_injOn (by
      intro v hv w hw e
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hv hw
      by_contra vw
      exact hf v (Finset.mem_sdiff.2 ⟨mem_covered.2 ⟨t, ht, hv.1⟩, hv.2⟩) w (Finset.mem_sdiff.2 ⟨mem_covered.2 ⟨t, ht, hw.1⟩, hw.2⟩)
        ((hT t ht).isClique hv.1 hw.1 vw) e)
    have dis : Disjoint ({i | t ∈ failing T (L i)} : Finset (Fin 3)) ({v ∈ t | v ∉ D}.image f) := by
      rw [Finset.disjoint_left]
      intro i hi hi'
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi'
      rw [Finset.mem_filter] at hv
      exact (mem_fail.1 (Finset.mem_filter.1 hi).2).2 v hv.1 ⟨Finset.mem_sdiff.2 ⟨mem_covered.2 ⟨t, ht, hv.1⟩, hv.2⟩, rfl⟩
    have a := Finset.card_le_univ (({i | t ∈ failing T (L i)} : Finset (Fin 3)) ∪ {v ∈ t | v ∉ D}.image f)
    rw [Finset.card_union_of_disjoint dis, one, Fintype.card_fin] at a
    have b := Finset.card_filter_add_card_filter_not (s := t) (fun v => v ∈ D)
    rw [(hT t ht).card_eq] at b
    omega
  have tot : ∑ i, (failing T (L i)).card ≤ 3 := by
    have e : ∑ t ∈ T, {v ∈ t | v ∈ D}.card = weight T D := by
      have := weight_eq (T := T) (D : Set V)
      simp only [Finset.mem_coe] at this
      rw [← this]
      congr 1
      ext v
      rw [Finset.mem_filter]
      exact ⟨fun k => k.2, fun k => ⟨hD k, k⟩⟩
    refine le_trans ?_ (e.le.trans hw)
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum cnt)
    have k := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := T) (t := (Finset.univ : Finset (Fin 3)))
      (fun t i => t ∈ failing T (L i))
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at k
    rw [k]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    ext t
    rw [Finset.mem_filter]
    exact ⟨fun k => ⟨(mem_fail.1 k).1, k⟩, fun k => k.2⟩
  have pos : ∀ i, 1 ≤ (failing T (L i)).card := fun i => Finset.card_pos.2 (failing_nonempty hU (ind i))
  have h : ThreeClasses G T L := ⟨fun i v hv => mem_covered.1 (Finset.mem_sdiff.1 hv.1).1, ind, fun i j v hi hj => hi.2.symm.trans hj.2, fun i => by
    rw [Fin.sum_univ_three] at tot
    have := pos 0; have := pos 1; have := pos 2
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega⟩
  exact ⟨h, sees_all hT h hU⟩

end ThreePoles
