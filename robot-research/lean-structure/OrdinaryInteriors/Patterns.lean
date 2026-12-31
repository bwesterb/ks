import OrdinaryInteriors.Main
import OrdinaryInteriors.Lists
import FlatFits.Loose

/-!
# The graph of bases and the excluded arrangements (math-model 056av, the text after the theorem)

* `one_remains`, `three_remain`: when a vertex of degree three and its neighbours are deleted, one edge remains, and three through order 29;
* `twenty_excluded`: twenty lines of `flat12.txt`;  `one_of_33`: one of the 33 others is left, if the list is complete;
* `two_trees_excluded`: the two tree shapes on 30 rays;
* `branch_sizes`: the shapes if no edge remains (no computer).
-/

set_option maxRecDepth 100000

open Classical
open TriangleRules hiding sg sg_sq sg_ne
open TwoThreefold CommonMate
open FlatFits (baseGraph NoShortRing)

namespace OrdinaryInteriors

/-! ### 1. The graph of bases of a graph without a ring of four -/

section
variable {V : Type} [Fintype V] {G : SimpleGraph V}

local notation "𝔹" => baseGraph (bases G)

theorem two_bases {v : V} (h : mul G v = 2) : ∃ b c : {t // t ∈ bases G}, b ≠ c ∧ v ∈ b.1 ∧ v ∈ c.1 := by
  obtain ⟨b, c, n, e⟩ := Finset.card_eq_two.1 h
  have hb : b ∈ (bases G).filter fun t => v ∈ t := by rw [e]; simp
  have hc : c ∈ (bases G).filter fun t => v ∈ t := by rw [e]; simp
  obtain ⟨hb, vb⟩ := Finset.mem_filter.1 hb
  obtain ⟨hc, vc⟩ := Finset.mem_filter.1 hc
  exact ⟨⟨b, hb⟩, ⟨c, hc⟩, fun k => n (congrArg Subtype.val k), vb, vc⟩

theorem two_le {v : V} {b c : {t // t ∈ bases G}} (n : b ≠ c) (hb : v ∈ b.1) (hc : v ∈ c.1) : 2 ≤ mul G v := by
  rw [← Finset.card_pair (show b.1 ≠ c.1 from fun k => n (Subtype.ext k))]
  refine Finset.card_le_card fun t ht => ?_
  rcases Finset.mem_insert.1 ht with rfl | ht
  · exact Finset.mem_filter.2 ⟨b.2, hb⟩
  · rw [Finset.mem_singleton.1 ht]; exact Finset.mem_filter.2 ⟨c.2, hc⟩

theorem mem_left {B : Type} [Fintype B] {H : SimpleGraph B} {a : B} {e : Sym2 B} : e ∈ left H a ↔ e ∈ H.edgeFinset ∧ ∀ b ∈ e, b ≠ a ∧ ¬H.Adj a b := by
  unfold left; rw [Finset.mem_filter]

/-- The rays shared by a base are at least as many as its neighbours. -/
theorem degree_le_shared (flat : ∀ v, mul G v ≤ 2) (a : {t // t ∈ bases G}) : (𝔹).degree a ≤ (a.1.filter fun v => mul G v = 2).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have key : ∀ b ∈ (𝔹).neighborFinset a, ∃ v, v ∈ a.1 ∧ v ∈ b.1 := fun b hb => ((𝔹).mem_neighborFinset a b |>.1 hb).2
  obtain ⟨v₀, -⟩ := Finset.card_pos.1 (show 0 < a.1.card by rw [(mem_bases.1 a.2).2]; norm_num)
  have : Nonempty V := ⟨v₀⟩
  choose! f fa fb using key
  refine Finset.card_le_card_of_injOn f (fun b hb => ?_) fun b hb c hc e => ?_
  · have n := ((𝔹).mem_neighborFinset a b |>.1 hb).1
    exact Finset.mem_filter.2 ⟨fa b hb, le_antisymm (flat _) (two_le n (fa b hb) (fb b hb))⟩
  · have nb := ((𝔹).mem_neighborFinset a b |>.1 hb).1
    have nc := ((𝔹).mem_neighborFinset a c |>.1 hc).1
    by_contra n
    have sub : ({a.1, b.1, c.1} : Finset (Finset V)) ⊆ (bases G).filter fun t => f b ∈ t := fun t ht => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      exacts [Finset.mem_filter.2 ⟨a.2, fa b hb⟩, Finset.mem_filter.2 ⟨b.2, fb b hb⟩, Finset.mem_filter.2 ⟨c.2, by rw [e]; exact fb c hc⟩]
    have h3 := Finset.card_le_card sub
    rw [Finset.card_eq_three.2 ⟨a.1, b.1, c.1, fun k => nb (Subtype.ext k), fun k => nc (Subtype.ext k), fun k => n (Subtype.ext k), rfl⟩] at h3
    exact absurd (h3.trans (flat (f b))) (by norm_num)

/-- A base of degree three consists of three ordinary rays. -/
theorem ordinary_of_three (flat : ∀ v, mul G v ≤ 2) {a : {t // t ∈ bases G}} (h : (𝔹).degree a = 3) : ∀ v ∈ a.1, mul G v = 2 := by
  have k := degree_le_shared flat a
  rw [h, ← (mem_bases.1 a.2).2] at k
  have := Finset.eq_of_subset_of_card_le (Finset.filter_subset (fun v => mul G v = 2) a.1) k
  intro v hv
  rw [← this] at hv
  exact (Finset.mem_filter.1 hv).2

/-- **"The two bases containing the ordinary ray from the theorem are both disjoint from the chosen basis"**: different ordinary rays outside give different remaining edges. -/
theorem outside_le_left (sq : NoSquare G) (a : {t // t ∈ bases G}) : (outside G a.1).card ≤ (left 𝔹 a).card := by
  have key : ∀ v ∈ outside G a.1, ∃ e : Sym2 {t // t ∈ bases G}, ¬e.IsDiag ∧ ∀ b ∈ e, v ∈ b.1 := fun v hv => by
    obtain ⟨b, c, n, hb, hc⟩ := two_bases (mem_outside.1 hv).1
    refine ⟨s(b, c), by simpa using n, fun d hd => ?_⟩
    rcases Sym2.mem_iff.1 hd with rfl | rfl <;> assumption
  have : Nonempty (Sym2 {t // t ∈ bases G}) := ⟨s(a, a)⟩
  choose! f fd fm using key
  refine Finset.card_le_card_of_injOn f (fun v hv => ?_) fun v hv w hw e => ?_
  · have hv : v ∈ outside G a.1 := hv
    obtain ⟨-, no⟩ := mem_outside.1 hv
    have d := fd v hv
    have m := fm v hv
    refine mem_left.2 ⟨?_, fun b hb => ⟨?_, ?_⟩⟩
    · revert d m
      generalize f v = e
      induction e with | _ b c
      intro d m
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact ⟨by simpa using d, v, m b (Sym2.mem_mk_left b c), m c (Sym2.mem_mk_right b c)⟩
    · rintro rfl
      obtain ⟨u, hu, n, -⟩ := third b.2 v v
      exact no u hu ((mem_bases.1 b.2).1 u hu v (m b hb) n)
    · rintro ⟨-, u, hu, hb'⟩
      by_cases n : u = v
      · subst n
        obtain ⟨w, hw, n, -⟩ := third a.2 u u
        exact no w hw ((mem_bases.1 a.2).1 w hw u hu n)
      · exact no u hu ((mem_bases.1 b.2).1 u hb' v (m b hb) n)
  · have hv : v ∈ outside G a.1 := hv
    have hw : w ∈ outside G a.1 := hw
    have d := fd v hv
    have m := fm v hv
    have m' := fm w hw
    rw [← e] at m'
    revert d m m'
    generalize f v = e
    induction e with | _ b c
    intro d m m'
    by_contra n
    exact d (by simpa using Subtype.ext (base_eq sq b.2 c.2 n (m b (Sym2.mem_mk_left b c)) (m' b (Sym2.mem_mk_left b c)) (m c (Sym2.mem_mk_right b c))
      (m' c (Sym2.mem_mk_right b c))))

/-- The edges of the graph of bases are the ordinary rays. -/
theorem edges_eq (sq : NoSquare G) (flat : ∀ v, mul G v ≤ 2) : (𝔹).edgeFinset.card = (Finset.univ.filter fun v => mul G v = 2).card := by
  symm
  have key : ∀ v, mul G v = 2 → ∃ e : Sym2 {t // t ∈ bases G}, ¬e.IsDiag ∧ ∀ b ∈ e, v ∈ b.1 := fun v hv => by
    obtain ⟨b, c, n, hb, hc⟩ := two_bases hv
    refine ⟨s(b, c), by simpa using n, fun d hd => ?_⟩
    rcases Sym2.mem_iff.1 hd with rfl | rfl <;> assumption
  choose f fd fm using key
  refine Finset.card_bij (fun v hv => f v (Finset.mem_filter.1 hv).2) (fun v hv => ?_) (fun v hv w hw e => ?_) fun e he => ?_
  · have d := fd v (Finset.mem_filter.1 hv).2
    have m := fm v (Finset.mem_filter.1 hv).2
    revert d m
    generalize f v _ = e
    induction e with | _ b c
    intro d m
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨by simpa using d, v, m b (Sym2.mem_mk_left b c), m c (Sym2.mem_mk_right b c)⟩
  · have d := fd v (Finset.mem_filter.1 hv).2
    have m := fm v (Finset.mem_filter.1 hv).2
    have m' := fm w (Finset.mem_filter.1 hw).2
    rw [← e] at m'
    revert d m m'
    generalize f v _ = e
    induction e with | _ b c
    intro d m m'
    by_contra n
    exact d (by simpa using Subtype.ext (base_eq sq b.2 c.2 n (m b (Sym2.mem_mk_left b c)) (m' b (Sym2.mem_mk_left b c)) (m c (Sym2.mem_mk_right b c))
      (m' c (Sym2.mem_mk_right b c))))
  · induction e with | _ b c
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    obtain ⟨n, v, vb, vc⟩ := he
    have m2 : mul G v = 2 := le_antisymm (flat v) (two_le n vb vc)
    refine ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, m2⟩, ?_⟩
    have d := fd v m2
    have m := fm v m2
    revert d m
    generalize f v _ = e
    induction e with | _ b' c'
    intro d m
    have only : ∀ d : {t // t ∈ bases G}, v ∈ d.1 → d = b ∨ d = c := fun d hd => by
      by_contra k
      push Not at k
      have sub : ({d.1, b.1, c.1} : Finset (Finset V)) ⊆ (bases G).filter fun t => v ∈ t := fun t ht => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        exacts [Finset.mem_filter.2 ⟨d.2, hd⟩, Finset.mem_filter.2 ⟨b.2, vb⟩, Finset.mem_filter.2 ⟨c.2, vc⟩]
      have h3 := Finset.card_le_card sub
      rw [Finset.card_eq_three.2 ⟨d.1, b.1, c.1, fun q => k.1 (Subtype.ext q), fun q => k.2 (Subtype.ext q), fun q => n (Subtype.ext q), rfl⟩] at h3
      exact absurd (h3.trans (flat v)) (by norm_num)
    have d : b' ≠ c' := by simpa using d
    rw [Sym2.eq_iff]
    rcases only b' (m b' (Sym2.mem_mk_left b' c')) with rfl | rfl <;> rcases only c' (m c' (Sym2.mem_mk_right b' c')) with rfl | rfl
    exacts [absurd rfl d, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, absurd rfl d]

end

/-! ### 2. An edge must remain -/

theorem one_remains (Q : Searches) (A : Earlier) : OneRemains := fun x h a h3 =>
  (one Q A x h a.1 a.2 (ordinary_of_three h.flat h3)).trans (outside_le_left (noSquare h.ks) a)

theorem three_remain (Q : Searches) (A : Earlier) : ThreeRemain := fun x h h29 a h3 =>
  (three Q A x h h29 a.1 a.2 (ordinary_of_three h.flat h3)).trans (outside_le_left (noSquare h.ks) a)

/-! ### 3. The excluded arrangements -/

/-- A system arranged as such a list is a flat system, and has a base of three ordinary rays with at most `m` ordinary rays nonorthogonal to it. -/
theorem falls {V : Type} [Fintype V] {x : V → E} (hK : IsKS x) (h30 : Fintype.card V ≤ 30) {n m : ℕ} {L : List (Finset (Fin n))} (F : Falls L m) (h : Arranged x n L) :
    FlatSystem x ∧ ∃ t ∈ bases (orthGraph x), (∀ v ∈ t, mul (orthGraph x) v = 2) ∧ (outside (orthGraph x) t).card ≤ m := by
  obtain ⟨nd, h12, h2, t, ht, t2, hm⟩ := F
  have hcount : ∀ i, (L.toFinset.filter fun t => i ∈ t).card = count L i := fun i => by
    rw [show (L.toFinset.filter fun t => i ∈ t) = (L.filter fun t => decide (i ∈ t)).toFinset by ext s; simp, List.toFinset_card_of_nodup (nd.filter _)]; rfl
  obtain ⟨e, he⟩ := h
  have me : ∀ i, mul (orthGraph x) (e i) = count L i := fun i => by
    rw [← hcount]
    unfold mul SixResidual.times
    rw [he, Finset.filter_map, Finset.card_map]
    congr 1; ext s
    simp [Function.comp]
  have mem : ∀ {s}, s ∈ L → s.map e ∈ bases (orthGraph x) := fun {s} hs => by
    rw [he]; exact Finset.mem_map.2 ⟨s, List.mem_toFinset.2 hs, rfl⟩
  have cov : ∀ v, mul (orthGraph x) v ≠ 0 → ∃ i, e i = v := fun v hv => by
    obtain ⟨s, hs⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hv)
    obtain ⟨hs, vs⟩ := Finset.mem_filter.1 hs
    rw [he] at hs
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hs
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 vs
    exact ⟨i, hi⟩
  refine ⟨⟨hK, h30, by rw [he, Finset.card_map, List.toFinset_card_of_nodup nd, h12], fun v => ?_⟩, t.map e, mem ht, fun v hv => ?_, le_trans ?_ hm⟩
  · by_cases k : mul (orthGraph x) v = 0
    · omega
    · obtain ⟨i, rfl⟩ := cov v k; rw [me]; exact h2 i
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hv; rw [me]; exact t2 i hi
  · refine le_trans ?_ (List.toFinset_card_le (off L t))
    rw [← Finset.card_map e]
    refine Finset.card_le_card fun v hv => ?_
    obtain ⟨m2, no⟩ := mem_outside.1 hv
    obtain ⟨i, rfl⟩ := cov v (by omega)
    refine Finset.mem_map.2 ⟨i, List.mem_toFinset.2 (List.mem_filter.2 ⟨List.mem_finRange i, ?_⟩), rfl⟩
    have key : ∀ s ∈ L, i ∈ s → ∀ u ∈ s, u ∉ t := fun s hs is u us ut => ?_
    · unfold lone
      rw [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true]
      refine ⟨(me i).symm.trans m2, fun s hs => ?_⟩
      by_cases k : i ∈ s
      · simp only [k, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq]; exact key s hs k
      · simp [k]
    by_cases k : u = i
    · subst k
      obtain ⟨w, hw, q, -⟩ := third (mem ht) (e u) (e u)
      exact no w hw ((mem_bases.1 (mem ht)).1 w hw _ (Finset.mem_map_of_mem e ut) q)
    · exact no (e u) (Finset.mem_map_of_mem e ut) ((mem_bases.1 (mem hs)).1 _ (Finset.mem_map_of_mem e us) _ (Finset.mem_map_of_mem e is) fun q => k (e.injective q))

/-- **Twenty lines of `flat12.txt` are excluded.** -/
theorem twenty_excluded (Q : Searches) (A : Earlier) : TwentyExcluded := fun x hK h29 i hi hA => by
  have F : ∃ m ≤ 2, Falls (line i) m := by
    rcases List.mem_append.1 hi with hi | hi
    · rcases List.mem_append.1 hi with hi | hi
      · exact ⟨0, by norm_num, fall0 i hi⟩
      · exact ⟨1, by norm_num, (fall1 i hi).1⟩
    · exact ⟨2, le_rfl, (fall2 i hi).1⟩
  obtain ⟨m, m2, F⟩ := F
  obtain ⟨S, t, ht, t2, k⟩ := falls hK (by omega) F hA
  have := three Q A x S h29 t ht t2
  omega

/-- **The two tree shapes on 30 rays are excluded.** -/
theorem two_trees_excluded (Q : Searches) (A : Earlier) : TwoTreesExcluded := fun x hK h30 L hL hA => by
  obtain ⟨S, t, ht, t2, k⟩ := falls hK h30 (trees_fall L hL) hA
  have := one Q A x S t ht t2
  omega

/-! ### 4. The shapes if no edge remains -/

/-- For any finite graph without a ring of three: if no edge remains, every edge has exactly one end among the neighbours of `a`, so the degrees of the neighbours sum to the number of edges. -/
theorem edges_sum {B : Type} [Fintype B] {H : SimpleGraph B} (h3 : ∀ a b c, H.Adj a b → H.Adj b c → ¬H.Adj a c) {a : B} (h : left H a = ∅) :
    (∀ e ∈ H.edgeFinset, ∃! b, b ∈ e ∧ H.Adj a b) ∧ ∑ b ∈ H.neighborFinset a, H.degree b = H.edgeFinset.card := by
  have key : ∀ e ∈ H.edgeFinset, ∃! b, b ∈ e ∧ H.Adj a b := fun e he => by
    have k : e ∉ left H a := by rw [h]; exact Finset.notMem_empty _
    induction e with | _ b c
    have bc : H.Adj b c := by rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    have : H.Adj a b ∨ H.Adj a c := by
      by_contra n
      push Not at n
      refine k (mem_left.2 ⟨he, fun d hd => ?_⟩)
      rcases Sym2.mem_iff.1 hd with rfl | rfl
      · exact ⟨fun q => n.2 (q ▸ bc), n.1⟩
      · exact ⟨fun q => n.1 (q ▸ bc.symm), n.2⟩
    rcases this with ab | ac
    · refine ⟨b, ⟨Sym2.mem_mk_left b c, ab⟩, fun d hd => ?_⟩
      rcases Sym2.mem_iff.1 hd.1 with rfl | rfl
      · rfl
      · exact absurd hd.2 (h3 a b d ab bc)
    · refine ⟨c, ⟨Sym2.mem_mk_right b c, ac⟩, fun d hd => ?_⟩
      rcases Sym2.mem_iff.1 hd.1 with rfl | rfl
      · exact absurd hd.2 (h3 a c d ac bc.symm)
      · rfl
  refine ⟨key, ?_⟩
  have : H.edgeFinset = (H.neighborFinset a).biUnion fun b => H.incidenceFinset b := by
    ext e
    simp only [Finset.mem_biUnion, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_incidenceFinset]
    constructor
    · intro he
      obtain ⟨b, ⟨hb, ab⟩, -⟩ := key e he
      exact ⟨b, ab, SimpleGraph.mem_edgeFinset.1 he, hb⟩
    · rintro ⟨b, -, h, -⟩; exact SimpleGraph.mem_edgeFinset.2 h
  rw [this, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun b _ => (H.card_incidenceFinset_eq_degree b).symm
  · intro b hb c hc n
    refine Finset.disjoint_left.2 fun e h1 h2 => ?_
    rw [SimpleGraph.mem_incidenceFinset] at h1 h2
    exact n ((key e (SimpleGraph.mem_edgeFinset.2 h1.1)).unique ⟨h1.2, (H.mem_neighborFinset a b).1 hb⟩ ⟨h2.2, (H.mem_neighborFinset a c).1 hc⟩)

/-- The graph of bases of a flat system in space has no ring of three or four. -/
theorem no_short_ring {V : Type} [Fintype V] {x : V → E} (hx : BowTies.IsRays x) (flat : ∀ v, mul (orthGraph x) v ≤ 2) : NoShortRing (baseGraph (bases (orthGraph x))) := by
  have F : FlatFits.Flat (bases (orthGraph x)) := by
    intro v s hs t ht u hu vs vt vu
    by_contra h
    push Not at h
    have sub : ({s, t, u} : Finset (Finset V)) ⊆ (bases (orthGraph x)).filter fun t => v ∈ t := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> simp [*]
    have := Finset.card_le_card sub
    rw [Finset.card_eq_three.2 ⟨s, t, u, h.1, h.2.1, h.2.2, rfl⟩] at this
    exact absurd (this.trans (flat v)) (by norm_num)
  have P : FlatFits.Places x (bases (orthGraph x)) := ⟨hx.ne_zero, hx.not_parallel, fun t ht => ⟨(mem_bases.1 ht).2, fun v _ => hx.ne_zero v,
    fun v hv w hw n => ((mem_bases.1 ht).1 v hv w hw n).2⟩⟩
  exact P.noShortRing F

/-- **One of 33 patterns is left**, if the list of 53 is complete. -/
theorem one_of_33 (Q : Searches) (A : Earlier) (C : ListComplete) : OneOf33 := by
  intro V _ x h h29 flat
  have sq := noSquare h.ks
  have lin : FlatFits.Linear (bases (orthGraph x)) := ⟨fun t ht => (mem_bases.1 ht).2, fun s hs t ht n u v us ut vs vt => by
    by_contra q; exact n (base_eq sq hs ht q us vs ut vt)⟩
  obtain ⟨L, hL, hA⟩ := C (bases (orthGraph x)) h29 h.twelve lin (fun v => ⟨h.one_le v, flat v⟩) (no_short_ring ⟨h.ks.ne_zero, h.ks.not_parallel⟩ flat)
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hL
  have e : line (j + 1) = flat12[j] := by unfold line; rw [Nat.add_sub_cancel, List.getD_eq_getElem]
  have m : j + 1 ∈ lines0 ++ lines1 ++ lines2 ++ remaining := all_lines.mem_iff.2 (List.mem_range'_1.2 ⟨by omega, by rw [flat12_length] at hj; omega⟩)
  have hA : Arranged x 29 (line (j + 1)) := by rw [e]; exact hA
  rcases List.mem_append.1 m with m | m
  · exact absurd hA (twenty_excluded Q A x h.ks h29.le _ m)
  · exact ⟨_, m, hA⟩

/-- The same with 056ag instead of the hypothesis that the family is flat. -/
theorem one_of_33_critical (Q : Searches) (A : Earlier) (C : ListComplete) (F : FlatTwelve.Flat) {V : Type} [Fintype V] {x : V → E} (h : Twelve x) (h29 : Fintype.card V = 29) :
    ∃ i ∈ remaining, Arranged x 29 (line i) :=
  one_of_33 Q A C x h h29 fun v => by rcases (F x h h29).1 v with k | k <;> omega

/-- Three things in the order of their numbers. -/
theorem sort_three {B : Type} (f : B → ℕ) {b c d : B} (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : ∃ p q r, ({p, q, r} : Finset B) = {b, c, d} ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
    f p + f q + f r = f b + f c + f d ∧ f q ≤ f p ∧ f r ≤ f q := by
  rcases le_total (f b) (f c) with h1 | h1 <;> rcases le_total (f c) (f d) with h2 | h2 <;> rcases le_total (f b) (f d) with h3 | h3
  · exact ⟨d, c, b, by ext; simp; tauto, cd.symm, bd.symm, bc.symm, by omega, h2, h1⟩
  · exact ⟨d, c, b, by ext; simp; tauto, cd.symm, bd.symm, bc.symm, by omega, h2, h1⟩
  · exact ⟨c, d, b, by ext; simp; tauto, cd, bc.symm, bd.symm, by omega, h2, h3⟩
  · exact ⟨c, b, d, by ext; simp; tauto, bc.symm, cd, bd, by omega, h1, h3⟩
  · exact ⟨d, b, c, by ext; simp; tauto, bd.symm, cd.symm, bc, by omega, h3, h1⟩
  · exact ⟨b, d, c, by ext; simp; tauto, bd, bc, cd.symm, by omega, h3, h2⟩
  · exact ⟨b, c, d, rfl, bc, bd, cd, rfl, h1, h2⟩
  · exact ⟨b, c, d, rfl, bc, bd, cd, rfl, h1, h2⟩

/-- **The branch sizes of the text.** -/
theorem branch_sizes : BranchSizes := by
  intro V _ x hx h12 h2 H a h3 h0
  have sq : NoSquare (orthGraph x) := fun a b c d ac bd h1 h2 h3 h4 => BowTies.no_ring_of_four hx ac bd h1.2 h2.2 h3.2 h4.2
  have flat := fun v => (h2 v).2
  have R : NoShortRing H := no_short_ring hx flat
  obtain ⟨k1, k2⟩ := edges_sum R.three h0
  refine ⟨R, k1, ?_⟩
  rw [edges_eq sq flat] at k2
  have ord : (Finset.univ.filter fun v => mul (orthGraph x) v = 2).card + Fintype.card V = 36 := by
    have a := ThreeWings.sum_mul (orthGraph x)
    have b : ∑ v, mul (orthGraph x) v = Fintype.card V + (Finset.univ.filter fun v => mul (orthGraph x) v = 2).card := by
      rw [Finset.card_filter, ← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      have := h2 v
      split_ifs <;> omega
    rw [h12] at a; omega
  have up : ∀ b, H.degree b ≤ 3 := fun b => (degree_le_shared flat b).trans ((Finset.card_filter_le _ _).trans (mem_bases.1 b.2).2.le)
  have lo : ∀ b, H.Adj a b → 1 ≤ H.degree b := fun b hb => (H.degree_pos_iff_exists_adj b).2 ⟨a, hb.symm⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at h3
  obtain ⟨b, c, d, bc, bd, cd, e⟩ := Finset.card_eq_three.1 h3
  have ab : ∀ z ∈ ({b, c, d} : Finset _), 1 ≤ H.degree z := fun z hz => lo z ((H.mem_neighborFinset a z).1 (e ▸ hz))
  have l1 := ab b (by simp); have l2 := ab c (by simp); have l3 := ab d (by simp)
  have u1 := up b; have u2 := up c; have u3 := up d
  have s : H.degree b + H.degree c + H.degree d + Fintype.card V = 36 := by
    rw [← ord, ← k2, e, Finset.sum_insert (by simp [bc, bd]), Finset.sum_insert (by simp [cd]), Finset.sum_singleton]; ring
  obtain ⟨p, q, r, h, n1, n2, n3, i1, i2, i3⟩ := sort_three (fun z => H.degree z) bc bd cd
  have w3 : r ∈ ({b, c, d} : Finset _) := by have := Finset.ext_iff.1 h r; simpa using this
  have y1 := up p
  have y3 := ab r w3
  refine ⟨p, q, r, e.trans (by ext z; have := Finset.ext_iff.1 h z; simpa using this.symm), n1, n2, n3, ?_, ?_⟩ <;> intro h <;> simp only [Prod.mk.injEq] <;> omega

end OrdinaryInteriors
