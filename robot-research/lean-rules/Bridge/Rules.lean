import Bridge.Graph
import Ring.Main

/-!
# Rule 1' and the ring test for a `SmallestSystem`

`toRing G`: the graph `G` on a finite type `V`, numbered `0..card V - 1`, as a `Ring.Graph`.
`rule1'`: rule 1' (check-L1, `Ring.rule_one_prime`) for `SimpleGraph`s.
`SmallestSystem.rule1'`, `rule1'K`, `ring_passes`, `ring_passes_toRing`.
-/

open scoped InnerProductSpace
open Classical Matrix

namespace TriangleRules

variable {V : Type} [Fintype V]

/-- The number of a vertex. -/
noncomputable def num (v : V) : ℕ := (Fintype.equivFin V v).val

theorem num_lt (v : V) : num v < Fintype.card V := (Fintype.equivFin V v).isLt

theorem num_inj {v w : V} (h : num v = num w) : v = w :=
  (Fintype.equivFin V).injective (Fin.ext h)

/-- The vertex with number `i` (`d` for numbers out of range). -/
noncomputable def ray (d : V) (i : ℕ) : V :=
  if h : i < Fintype.card V then (Fintype.equivFin V).symm ⟨i, h⟩ else d

theorem ray_num (d v : V) : ray d (num v) = v := by
  simp [ray, num]

theorem num_ray (d : V) {i : ℕ} (h : i < Fintype.card V) : num (ray d i) = i := by
  simp [ray, num, h]

/-- `G` as a graph of check-L1: vertices `0..card V - 1`, all pairs `(num v, num w)` with `v`,
`w` joined. -/
noncomputable def toRing (G : SimpleGraph V) : Ring.Graph :=
  ⟨Fintype.card V,
    ((Finset.univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2).toList.map
      fun p => (num p.1, num p.2)⟩

theorem toRing_n (G : SimpleGraph V) : (toRing G).n = Fintype.card V := rfl

theorem mem_toRing_edges (G : SimpleGraph V) (i j : ℕ) :
    (i, j) ∈ (toRing G).edges ↔ ∃ v w, G.Adj v w ∧ num v = i ∧ num w = j := by
  simp only [toRing, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
    true_and, Prod.exists, Prod.mk.injEq]

theorem toRing_adj_num (G : SimpleGraph V) {v w : V} (h : G.Adj v w) :
    (toRing G).Adj (num v) (num w) :=
  Or.inl ((mem_toRing_edges G _ _).2 ⟨v, w, h, rfl, rfl⟩)

theorem toRing_adj (G : SimpleGraph V) (d : V) {i j : ℕ} (h : (toRing G).Adj i j) :
    i < Fintype.card V ∧ j < Fintype.card V ∧ G.Adj (ray d i) (ray d j) := by
  rcases h with h | h
  · obtain ⟨v, w, hvw, rfl, rfl⟩ := (mem_toRing_edges G _ _).1 h
    exact ⟨num_lt v, num_lt w, by rw [ray_num, ray_num]; exact hvw⟩
  · obtain ⟨v, w, hvw, rfl, rfl⟩ := (mem_toRing_edges G _ _).1 h
    exact ⟨num_lt w, num_lt v, by rw [ray_num, ray_num]; exact hvw.symm⟩

theorem toRing_embedding {G : SimpleGraph V} {x : V → E} (hx : IsEmbedding G x) (d : V) :
    Ring.IsEmbedding (toRing G) (fun i => coords (x (ray d i))) := by
  refine isEmbedding_of_map hx.ne_zero hx.not_parallel (toRing G) (ray d) ?_ ?_
  · intro i hi j hj e
    rw [← num_ray d hi, ← num_ray d hj, e]
  · rintro ⟨i, j⟩ he
    exact hx.orth _ _ (toRing_adj G d (Or.inl he)).2.2

/-- The triangle of `G` of a triple of numbers. -/
noncomputable def tri (d : V) (t : ℕ × ℕ × ℕ) : Finset V := {ray d t.1, ray d t.2.1, ray d t.2.2}

theorem tri_mem_clique (G : SimpleGraph V) (d : V) {t : ℕ × ℕ × ℕ} (h : t ∈ (toRing G).triangles) :
    tri d t ∈ G.cliqueFinset 3 := by
  obtain ⟨_, _, _, _, _, a, b, c⟩ := Ring.mem_triangles h
  exact tri_of_adj (toRing_adj G d a).2.2 (toRing_adj G d c).2.2 (toRing_adj G d b).2.2

theorem tri_inj (G : SimpleGraph V) (d : V) {t t' : ℕ × ℕ × ℕ} (h : t ∈ (toRing G).triangles)
    (h' : t' ∈ (toRing G).triangles) (e : tri d t = tri d t') : t = t' := by
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := Ring.mem_triangles h
  obtain ⟨b1, b2, b3, b4, b5, -⟩ := Ring.mem_triangles h'
  rw [toRing_n] at a1 a2 a3 b1 b2 b3
  have key : ∀ s s' : ℕ × ℕ × ℕ, s'.1 < Fintype.card V → s'.2.1 < Fintype.card V →
      s'.2.2 < Fintype.card V → tri d s = tri d s' → ∀ i < Fintype.card V,
      ray d i ∈ tri d s → i = s'.1 ∨ i = s'.2.1 ∨ i = s'.2.2 := by
    intro s s' c1 c2 c3 es i hi hm
    rw [es] at hm
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with g | g | g
    · left; rw [← num_ray d hi, g, num_ray d c1]
    · right; left; rw [← num_ray d hi, g, num_ray d c2]
    · right; right; rw [← num_ray d hi, g, num_ray d c3]
  have k1 := key t t' b1 b2 b3 e _ a1 (by simp [tri])
  have k2 := key t t' b1 b2 b3 e _ a2 (by simp [tri])
  have k3 := key t t' b1 b2 b3 e _ a3 (by simp [tri])
  have l1 := key t' t a1 a2 a3 e.symm _ b1 (by simp [tri])
  have l2 := key t' t a1 a2 a3 e.symm _ b2 (by simp [tri])
  have l3 := key t' t a1 a2 a3 e.symm _ b3 (by simp [tri])
  obtain ⟨i, j, k⟩ := t
  obtain ⟨i', j', k'⟩ := t'
  simp only at a4 a5 b4 b5 k1 k2 k3 l1 l2 l3
  have : i = i' ∧ j = j' ∧ k = k' := by omega
  obtain ⟨rfl, rfl, rfl⟩ := this
  rfl

theorem toRing_not_colourable {G : SimpleGraph V}
    (hU : GraphUncolourable G (G.cliqueFinset 3)) : ¬Ring.Colourable (toRing G) := by
  rintro ⟨f, hf⟩
  let c : Set V := {v | f (num v) = true}
  have hc : ∀ v ∈ c, ∀ w ∈ c, ¬G.Adj v w := by
    intro v hv w hw vw
    exact hf.edge (num v, num w) ((mem_toRing_edges G _ _).2 ⟨v, w, vw, rfl, rfl⟩) ⟨hv, hw⟩
  obtain ⟨t, htT, hnot⟩ := hU c hc
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at htT
  obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := htT
  have hcase : ∀ a b d : V, G.Adj a b → G.Adj a d → G.Adj b d → a ∉ c → b ∉ c → d ∉ c →
      num a < num b → num b < num d → False := by
    intro a b d hab had hbd ha hb hd l1 l2
    have hm : (num a, num b, num d) ∈ (toRing G).triangles := by
      simp only [Ring.Graph.triangles, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨num_lt a, num_lt b, num_lt d⟩, l1, l2, toRing_adj_num G hab, toRing_adj_num G hbd,
        toRing_adj_num G had⟩
    rcases hf.tri _ hm with g | g | g
    · exact ha g.1
    · exact hb g.2.1
    · exact hd g.2.2
  have na : a ∉ c := hnot a (by simp)
  have nb : b ∉ c := hnot b (by simp)
  have nd : d ∉ c := hnot d (by simp)
  have e1 : num a ≠ num b := fun e => hab.ne (num_inj e)
  have e2 : num a ≠ num d := fun e => had.ne (num_inj e)
  have e3 : num b ≠ num d := fun e => hbd.ne (num_inj e)
  rcases lt_or_gt_of_ne e1 with o1 | o1 <;> rcases lt_or_gt_of_ne e2 with o2 | o2 <;>
    rcases lt_or_gt_of_ne e3 with o3 | o3
  · exact hcase a b d hab had hbd na nb nd o1 o3
  · exact hcase a d b had hab hbd.symm na nd nb o2 o3
  · omega
  · exact hcase d a b had.symm hbd.symm hab nd na nb o2 o1
  · exact hcase b a d hab.symm hbd had nb na nd o1 o2
  · omega
  · exact hcase b d a hbd hab.symm had.symm nb nd na o3 o2
  · exact hcase d b a hbd.symm had.symm hab.symm nd nb na o3 o1

/-- **Rule 1' for graphs** (from `Ring.rule_one_prime` of check-L1).  `x` embeds `G` (pairs may
be left out), `G` has no colouring with all its triangles as bases, `r` lies in at most two
triangles.  Then at least five triangles contain no neighbour of `r`. -/
theorem rule1' (G : SimpleGraph V) (x : V → E) (hx : IsEmbedding G x)
    (hU : GraphUncolourable G (G.cliqueFinset 3)) (r : V)
    (hr : {t ∈ G.cliqueFinset 3 | r ∈ t}.card ≤ 2) :
    5 ≤ {t ∈ G.cliqueFinset 3 | ∀ v ∈ t, ¬G.Adj r v}.card := by
  have hat : ((toRing G).trianglesAt (num r)).card ≤ 2 := by
    refine le_trans (Finset.card_le_card_of_injOn (tri r) ?_ ?_) hr
    · intro t ht
      have ht' := Finset.mem_coe.1 ht
      simp only [Ring.Graph.trianglesAt, Finset.mem_filter] at ht'
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨tri_mem_clique G r ht'.1, ?_⟩)
      simp only [tri, Finset.mem_insert, Finset.mem_singleton]
      rcases ht'.2 with e | e | e
      · left; rw [e, ray_num]
      · right; left; rw [e, ray_num]
      · right; right; rw [e, ray_num]
    · intro t ht t' ht' e
      exact tri_inj G r (Finset.mem_filter.1 (Finset.mem_coe.1 ht)).1
        (Finset.mem_filter.1 (Finset.mem_coe.1 ht')).1 e
  have h5 := Ring.rule_one_prime ⟨_, toRing_embedding hx r⟩ (toRing_not_colourable hU)
    (r := num r) (num_lt r) hat
  refine le_trans h5 (Finset.card_le_card_of_injOn (tri r) ?_ ?_)
  · intro t ht
    have ht' := Finset.mem_coe.1 ht
    simp only [Ring.Graph.trianglesAway, Finset.mem_filter] at ht'
    obtain ⟨c1, c2, c3, -⟩ := Ring.mem_triangles ht'.1
    rw [toRing_n] at c1 c2 c3
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨tri_mem_clique G r ht'.1, ?_⟩)
    have key : ∀ i, i < Fintype.card V → ¬(toRing G).Near (num r) i → ¬G.Adj r (ray r i) := by
      intro i hi hn ha
      apply hn
      right
      have := toRing_adj_num G ha
      rwa [num_ray r hi] at this
    intro v hv
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact key _ c1 ht'.2.1
    · exact key _ c2 ht'.2.2.1
    · exact key _ c3 ht'.2.2.2
  · intro t ht t' ht' e
    exact tri_inj G r (Finset.mem_filter.1 (Finset.mem_coe.1 ht)).1
      (Finset.mem_filter.1 (Finset.mem_coe.1 ht')).1 e

namespace SmallestSystem

variable {n : ℕ} {G : SimpleGraph V} {x : V → E}

/-- **Rule 1'** for a smallest system: a ray in at most two bases has at least five bases
without a neighbour of it. -/
theorem rule1' (S : SmallestSystem n V G x) (r : V)
    (hr : {t ∈ G.cliqueFinset 3 | r ∈ t}.card ≤ 2) :
    5 ≤ {t ∈ G.cliqueFinset 3 | ∀ v ∈ t, ¬G.Adj r v}.card :=
  TriangleRules.rule1' G x S.emb S.uncol r hr

/-- **Rule 1' on a partial graph** `K ≤ G`: bases of `G`, neighbours counted in `K`. -/
theorem rule1'K (S : SmallestSystem n V G x) {K : SimpleGraph V}
    (hK : ∀ v w, K.Adj v w → G.Adj v w) (r : V)
    (hr : {t ∈ G.cliqueFinset 3 | r ∈ t}.card ≤ 2) :
    5 ≤ {t ∈ G.cliqueFinset 3 | ∀ v ∈ t, ¬K.Adj r v}.card := by
  refine (S.rule1' r hr).trans (Finset.card_le_card ?_)
  intro t ht
  simp only [Finset.mem_filter] at ht ⊢
  exact ⟨ht.1, fun v hv hk => ht.2 v hv (hK _ _ hk)⟩

/-- **Every partial graph of a smallest system is embeddable in the sense of check-L1.**
`H` a graph on `0..H.n-1` with a list of edges, `g` a numbering: different numbers below `H.n`
are different rays, every edge of `H` is a pair of `G` (not every pair of `G` need be an edge). -/
theorem embeddable (S : SmallestSystem n V G x) (H : Ring.Graph) (g : ℕ → V)
    (hg : ∀ i < H.n, ∀ j < H.n, g i = g j → i = j)
    (he : ∀ e ∈ H.edges, G.Adj (g e.1) (g e.2)) : Ring.Embeddable H :=
  ⟨_, isEmbedding_of_map S.emb.ne_zero S.emb.not_parallel H g hg
    (fun e h => S.emb.orth _ _ (he e h))⟩

/-- **The ring test passes on every partial graph of a smallest system**, at every centre `r`
and every two neighbours `a ≠ b` of `r` in the partial graph. -/
theorem ring_passes (S : SmallestSystem n V G x) (H : Ring.Graph) (g : ℕ → V)
    (hg : ∀ i < H.n, ∀ j < H.n, g i = g j → i = j)
    (he : ∀ e ∈ H.edges, G.Adj (g e.1) (g e.2)) {r a b : ℕ}
    (hr : r < H.n) (ha : a < H.n) (hb : b < H.n) (hab : a ≠ b)
    (hra : H.Adj r a) (hrb : H.Adj r b) : Ring.RingPasses H r a b :=
  Ring.ring_sound (S.embeddable H g hg he) hr ha hb hab hra hrb

/-- The ring test on the full graph itself, numbered by `num`. -/
theorem ring_passes_toRing (S : SmallestSystem n V G x) {r a b : V} (hab : a ≠ b)
    (hra : G.Adj r a) (hrb : G.Adj r b) :
    Ring.RingPasses (toRing G) (num r) (num a) (num b) :=
  Ring.ring_sound ⟨_, toRing_embedding S.emb r⟩ (num_lt r) (num_lt a) (num_lt b)
    (fun e => hab (num_inj e)) (toRing_adj_num G hra) (toRing_adj_num G hrb)

/-- Rule 1' in the words of check-L1, for a partial graph `H` of a smallest system that has no
colouring: a vertex in at most two triangles of `H` has five triangles of `H` away from it. -/
theorem rule1'_ring (S : SmallestSystem n V G x) (H : Ring.Graph) (g : ℕ → V)
    (hg : ∀ i < H.n, ∀ j < H.n, g i = g j → i = j)
    (he : ∀ e ∈ H.edges, G.Adj (g e.1) (g e.2)) (hno : ¬Ring.Colourable H) {r : ℕ}
    (hr : r < H.n) (ht : (H.trianglesAt r).card ≤ 2) : 5 ≤ (H.trianglesAway r).card :=
  Ring.rule_one_prime (S.embeddable H g hg he) hno hr ht

end SmallestSystem

end TriangleRules
