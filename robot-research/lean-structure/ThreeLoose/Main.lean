import ThreeLoose.Structure

/-!
# Three loose bases, rays with three right angles, seven bases: main theorems

Definitions: `Statement.lean`.  General forms: `General.lean`.  Controls: `Examples.lean`.
-/

open scoped InnerProductSpace
open Classical TriangleRules BowTies

namespace ThreeLoose

/-! ### 1. The score lemma -/

/-- **Score lemma, combinatorial form.**  Finitely many loose bases (three in the text), at most one
right angle between two of them; in each a special ray `g j` without a right angle to another loose
base.  If the blocked rays `K j` stop the colouring, the scores add up to at least 1. -/
theorem score_lemma {J : Type*} [Fintype J] {K : J → Finset (Fin 3)}
    {R : J → Fin 3 → J → Fin 3 → Prop} (hR : OnePair R) (g : J → Fin 3)
    (hg : ∀ j k b, j ≠ k → ¬R j (g j) k b) (hs : Stopped K R) : 1 ≤ ∑ j, score (K j) (g j) := by
  simp only [score_eq]
  exact score_general hR g hg hs

/-- The special rays exist if there are at most three loose bases. -/
theorem special_ray {J : Type*} [Fintype J] (hJ : Fintype.card J ≤ 3)
    {R : J → Fin 3 → J → Fin 3 → Prop} (hR : OnePair R) :
    ∃ g : J → Fin 3, ∀ j k b, j ≠ k → ¬R j (g j) k b := by
  choose g hg using exists_free hJ hR
  exact ⟨g, hg⟩

/-- **Score lemma in space.**  `x` a Kochen-Specker system, `L j` finitely many loose bases of it,
no two with a common ray, `g j` a ray of `L j` without a right angle to the others.  For every colouring `c` of the
other rays the scores add up to at least 1. -/
theorem score_lemma_space {V : Type} {x : V → E} (h : IsKS x) {J : Type} [Fintype J]
    {L : J → Fin 3 → V} (hL : ∀ j, IsLoose x (L j)) (hA : ∀ j k, j ≠ k → Apart (L j) (L k))
    (g : J → Fin 3) (hg : ∀ j k b, j ≠ k → ¬Orth x (L j (g j)) (L k b)) {c : Set V}
    (hc : IsColouring x (core L) c) : 1 ≤ ∑ j, score (blocked x c (L j)) (g j) :=
  score_lemma (between_onePair h.isRays (fun j => (hL j).base) hA) g hg (stopped_of_isKS h hL hc)

/-- **One base scores a third.**  Three loose bases of a system; for any way of averaging over
colourings of the other rays (weights `w`), one of the three has average score at least 1/3. -/
theorem one_scores_a_third {V : Type} {x : V → E} (h : IsKS x) {L : Fin 3 → Fin 3 → V}
    (hL : ∀ j, IsLoose x (L j)) (hA : ∀ j k, j ≠ k → Apart (L j) (L k))
    (g : Fin 3 → Fin 3) (hg : ∀ j k b, j ≠ k → ¬Orth x (L j (g j)) (L k b))
    {C : Type} [Fintype C] {c : C → Set V} (hc : ∀ i, IsColouring x (core L) (c i))
    {w : C → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    ∃ j, 1 / 3 ≤ ∑ i, w i * (score (blocked x (c i) (L j)) (g j) : ℝ) := by
  by_contra hn
  push Not at hn
  have h1 : ∑ j, ∑ i, w i * (score (blocked x (c i) (L j)) (g j) : ℝ) < 1 := by
    have := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin 3)))
      Finset.univ_nonempty fun j _ => hn j
    rw [Finset.sum_const] at this
    simpa using this
  rw [Finset.sum_comm] at h1
  have h2 : ∑ i, w i ≤ ∑ i, ∑ j, w i * (score (blocked x (c i) (L j)) (g j) : ℝ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum]
    have := score_lemma_space h hL hA g hg (hc i)
    have : (1 : ℝ) ≤ ∑ j, (score (blocked x (c i) (L j)) (g j) : ℝ) := by exact_mod_cast this
    nlinarith [hw i]
  linarith

/-! ### 2. Rays with three right angles -/

/-- **No ring of low vertices.**  In a critical graph, a cycle of vertices of degree 3 that lie in one triangle each
is a triangle. -/
theorem no_low_ring {V : Type} [Fintype V] {G : SimpleGraph V} (h : Critical G) {u : V}
    {p : G.Walk u u} (hp : p.IsCycle) (hl : ∀ v ∈ p.support, Low G v) :
    p.length = 3 ∧ ∃ t ∈ G.cliqueFinset 3, ∀ v, v ∈ p.support ↔ v ∈ t := by
  obtain ⟨f, hf, ha, hs⟩ := cycle_fun hp
  have h3 : p.length = 3 :=
    no_ring_fun h hp.three_le_length hf ha fun i => hl _ ((hs _).2 ⟨i, rfl⟩)
  refine ⟨h3, ?_⟩
  revert f
  rw [h3]
  intro f hf ha hs
  refine ⟨{f 0, f 1, f 2}, tri_of_adj (ha 0) (ha 2).symm (ha 1), fun v => ?_⟩
  rw [hs]
  constructor
  · rintro ⟨i, rfl⟩
    have : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases this i with rfl | rfl | rfl <;> simp
  · intro hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩]

/-- In a system of rays, a ray in a base with exactly three right angles is low: "in only one base"
follows, because there is no ring of four. -/
theorem low_of_degree {V : Type} [Fintype V] {x : V → E} (hx : IsRays x) {v a b : V}
    (va : (orthGraph x).Adj v a) (vb : (orthGraph x).Adj v b) (ab : (orthGraph x).Adj a b)
    (hd : (orthGraph x).degree v = 3) : Low (orthGraph x) v := by
  refine ⟨⟨{v, a, b}, ⟨tri_of_adj va vb ab, by simp⟩, ?_⟩, hd⟩
  rintro t ⟨ht, hvt⟩
  have ht := SimpleGraph.mem_cliqueFinset_iff.1 ht
  by_contra hne
  -- a mate of `v` in `t` is not a mate in `{v, a, b}`
  have sep : ∀ c d, (orthGraph x).Adj v c → (orthGraph x).Adj v d → (orthGraph x).Adj c d →
      t = {v, c, d} → c ≠ a ∧ c ≠ b := by
    intro c d vc vd cd et
    constructor
    · rintro rfl
      by_cases e : d = b
      · exact hne (by rw [et, e])
      · exact no_ring_of_four hx vc.ne e vd.2 (Orth.symm cd.2) ab.2 (Orth.symm vb.2)
    · rintro rfl
      by_cases e : d = a
      · exact hne (by rw [et, e, Finset.pair_comm])
      · exact no_ring_of_four hx vc.ne e vd.2 (Orth.symm cd.2) (Orth.symm ab.2) (Orth.symm va.2)
  obtain ⟨c, d, vc, vd, cd, et⟩ := tri_mem ht hvt
  have s1 := sep c d vc vd cd et
  have s2 := sep d c vd vc cd.symm (by rw [et, Finset.pair_comm d c])
  have hsub : ({a, b, c, d} : Finset V) ⊆ (orthGraph x).neighborFinset v := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [SimpleGraph.mem_neighborFinset]
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have h4 : ({a, b, c, d} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair cd.ne]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨s1.2.symm, s2.2.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ab.ne, s1.1.symm, s2.1.symm⟩
  have := Finset.card_le_card hsub
  rw [h4, SimpleGraph.card_neighborFinset_eq_degree, hd] at this
  omega

/-- **Rays with three right angles never close a ring, except inside a base**: smallest systems. -/
theorem no_ring_of_degree_three {V : Type} [Fintype V] {x : V → E} (h : IsSmallestKS x) {u : V}
    {p : (orthGraph x).Walk u u} (hp : p.IsCycle)
    (hd : ∀ v ∈ p.support, (orthGraph x).degree v = 3) :
    p.length = 3 ∧ ∃ t ∈ (orthGraph x).cliqueFinset 3, ∀ v, v ∈ p.support ↔ v ∈ t := by
  refine no_low_ring h.critical hp fun v hv => ?_
  obtain ⟨a, b, va, vb, ab⟩ := h.critical.in_triangle v
  exact low_of_degree h.ks.isRays va vb ab (hd v hv)

/-- **The count.**  A critical graph with `n` vertices and `T` triangles has `E ≥ (4 n - 7 T + 1) / 3`
extra pairs. -/
theorem extra_pairs {V : Type} [Fintype V] {G : SimpleGraph V} (h : Critical G) :
    4 * Fintype.card V + 1 ≤ 3 * numExtra G + 7 * (G.cliqueFinset 3).card := extra_count h

/-- **14 extra right angles**: 29 rays and 11 bases.  (30 rays: 15 with 11 bases, 13 with 12.) -/
theorem fourteen {V : Type} [Fintype V] {x : V → E} (h : IsSmallestKS x) :
    (Fintype.card V = 29 → ((orthGraph x).cliqueFinset 3).card = 11 → 14 ≤ numExtra (orthGraph x)) ∧
    (Fintype.card V = 30 → ((orthGraph x).cliqueFinset 3).card = 11 → 15 ≤ numExtra (orthGraph x)) ∧
    (Fintype.card V = 30 → ((orthGraph x).cliqueFinset 3).card = 12 → 13 ≤ numExtra (orthGraph x)) := by
  have := extra_count h.critical
  refine ⟨?_, ?_, ?_⟩ <;> intro h1 h2 <;> omega

/-- **The shared ray of a bow-tie has a neighbour outside the bow-tie.**  `G` critical, two triangles
`c, a, a'` and `c, b, b'` whose arms are in no other triangle. -/
theorem bowtie_centre {V : Type} [Fintype V] {G : SimpleGraph V} (h : Critical G) {c a a' b b' : V}
    (ca : G.Adj c a) (ca' : G.Adj c a') (aa : G.Adj a a') (cb : G.Adj c b) (cb' : G.Adj c b')
    (bb : G.Adj b b') (la : Loose G a) (la' : Loose G a') (lb : Loose G b) (lb' : Loose G b') :
    ∃ y, G.Adj c y ∧ y ≠ a ∧ y ≠ a' ∧ y ≠ b ∧ y ≠ b' := by
  by_contra hn
  push Not at hn
  have hA : G.IsNClique 3 {c, a, a'} := SimpleGraph.is3Clique_iff.2 ⟨c, a, a', ca, ca', aa, rfl⟩
  have hB : G.IsNClique 3 {c, b, b'} := SimpleGraph.is3Clique_iff.2 ⟨c, b, b', cb, cb', bb, rfl⟩
  have key := h.no_piece (U := {c}) (Y := ∅) ⟨?_, by simp, ?_, by simp⟩
  · simp at key
  · simp
  · simp only [Set.union_empty, Set.mem_singleton_iff, exists_eq_right]
    rintro _ rfl z cz t ht hzt
    by_cases h1 : z = a
    · subst h1; rw [Loose.priv la t _ ht hA hzt (by simp)]; simp
    by_cases h2 : z = a'
    · subst h2; rw [Loose.priv la' t _ ht hA hzt (by simp)]; simp
    by_cases h3 : z = b
    · subst h3; rw [Loose.priv lb t _ ht hB hzt (by simp)]; simp
    · have h4 := hn z cz h1 h2 h3
      subst h4; rw [Loose.priv lb' t _ ht hB hzt (by simp)]; simp

/-! ### 3. Three loose bases and four bow-ties -/

/-- **At most 43 extra right angles** in a system that consists of three loose bases and four
bow-ties (any system, not only a smallest one). -/
theorem at_most_43 {V : Type} [Fintype V] {x : V → E} (h : IsKS x) {L : Fin 3 → Fin 3 → V}
    {W : Fin 4 → Fin 5 → V} (hP : Pieces x L W) : numExtra (orthGraph x) ≤ 43 := by
  obtain ⟨g, hg⟩ := special_ray (by simp) (between_onePair h.isRays hP.base hP.apart_LL)
  have h1 := between_le h hP fun j => ⟨g j, fun k b hjk => hg j k b hjk⟩
  have h2 := extra_le_between h.isRays hP
  have e1 : Nat.choose 4 2 = 6 := by decide
  have e2 : Nat.choose 3 2 = 3 := by decide
  rw [e1, e2] at h1
  omega

/-- **29 rays, 11 bases, exactly three loose ones**: a smallest system of this kind has between 14
and 43 extra right angles.  That it consists of three loose bases and four bow-ties is proved, not
assumed (`pieces_of_count`). -/
theorem between_14_and_43 {V : Type} [Fintype V] {x : V → E} (h : IsSmallestKS x)
    (hn : Fintype.card V = 29) (hT : ((orthGraph x).cliqueFinset 3).card = 11)
    (hl : (Exchange.loose ((orthGraph x).cliqueFinset 3)).card = 3) :
    14 ≤ numExtra (orthGraph x) ∧ numExtra (orthGraph x) ≤ 43 := by
  refine ⟨(fourteen h).1 hn hT, ?_⟩
  obtain ⟨b, L, W, hP, hb⟩ := pieces_of_count h hl (by omega)
  obtain rfl : b = 4 := by omega
  exact at_most_43 h.ks hP

/-! ### 4. Seven bases -/

/-- A forced 0 with bases `F`: `v` and the rays of `F` are at least as many as the price. -/
theorem price_le {V : Type} {x : V → E} (hx : IsRays x) {N : ℕ} (hN : ZeroNeeds N)
    {F : Finset (Finset V)} (hF : ∀ t ∈ F, (orthGraph x).IsNClique 3 t) {v : V}
    (hf : Forces x F v) : N ≤ (insert v (F.biUnion id)).card := by
  set S := insert v (F.biUnion id) with hS
  have h1 := hN {a // a ∈ S} (fun a => x a.1) ⟨v, Finset.mem_insert_self _ _⟩
    ⟨fun a => hx.ne_zero _, fun a b hab r => hx.not_parallel _ _ (fun e => hab (Subtype.ext e)) r⟩ ?_
  · simpa using h1
  · intro c hc hv
    obtain ⟨t, ht, hn⟩ := hf {a | ∃ h : a ∈ S, (⟨a, h⟩ : {a // a ∈ S}) ∈ c} ⟨_, hv⟩ (by
      rintro a ⟨ha, hac⟩ b ⟨hb, hbc⟩ hab o
      exact hc.not_orth _ hac _ hbc (fun e => hab (congrArg Subtype.val e)) o)
    have hq := hF t ht
    obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := Finset.card_eq_three.1 hq.card_eq
    have hB := isBase_of_clique hq ab ad bd
    have hmem : ∀ i, ![a, b, d] i ∈ ({a, b, d} : Finset V) := by intro i; fin_cases i <;> simp
    have hSm : ∀ i, ![a, b, d] i ∈ S := fun i =>
      Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨_, ht, hmem i⟩)
    obtain ⟨i, hi⟩ := hc.meets (fun i => ⟨![a, b, d] i, hSm i⟩) (fun i j hij => hB i j hij)
      (fun _ => trivial)
    exact hn _ (hmem i) ⟨hSm i, hi⟩

/-- **Seven bases.**  If a forced 0 needs 20 rays (hypothesis `ZeroNeeds 20`; the ray itself is
counted), then it needs seven bases: six bases and `v` have at most 19 rays. -/
theorem seven_bases {V : Type} {x : V → E} (hx : IsRays x) (h20 : ZeroNeeds 20)
    {F : Finset (Finset V)} (hF : ∀ t ∈ F, (orthGraph x).IsNClique 3 t) {v : V}
    (hf : Forces x F v) : 7 ≤ F.card := by
  have h1 := price_le hx h20 hF hf
  have h2 := Finset.card_insert_le v (F.biUnion id)
  have h3 : (F.biUnion id).card ≤ F.card * 3 :=
    Finset.card_biUnion_le_card_mul _ _ _ fun t ht => (hF t ht).card_eq.le
  omega

/-- In a system the bases that miss `v` force `v` to 0 (round 32, section 1). -/
theorem forces_of_isKS {V : Type} [Fintype V] {x : V → E} (h : IsKS x) (v : V) :
    Forces x (((orthGraph x).cliqueFinset 3).filter fun t => v ∉ t) v := by
  intro c hv hc
  obtain ⟨t, ht, hn⟩ := h.uncol c fun a ha b hb e => hc a ha b hb e.1 e.2
  exact ⟨t, Finset.mem_filter.2 ⟨ht, fun hvt => hn v hvt hv⟩, hn⟩

/-- So, under the same hypothesis, a ray of a system with `T` bases lies in at most `T - 7` of them:
with 11 bases in at most four, with 12 in at most five. -/
theorem at_most_T_sub_seven {V : Type} [Fintype V] {x : V → E} (h : IsKS x) (h20 : ZeroNeeds 20)
    (v : V) : (((orthGraph x).cliqueFinset 3).filter fun t => v ∈ t).card + 7 ≤
      ((orthGraph x).cliqueFinset 3).card := by
  have h1 := seven_bases h.isRays h20 (fun t ht =>
    SimpleGraph.mem_cliqueFinset_iff.1 (Finset.mem_filter.1 ht).1) (forces_of_isKS h v)
  have h2 := Finset.card_filter_add_card_filter_not (s := (orthGraph x).cliqueFinset 3)
    (fun t => v ∈ t)
  omega

end ThreeLoose
