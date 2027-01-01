import NineOff.Main

/-! # A ray with ten bases off it has two shared or extra neighbours (098, section 1) -/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul Together mem_bases triangle third close base_eq NoSquare)
open CommonMate (extraDeg Extra)
open TwoHighStars (sharedMates Interiors)
open OneCut (RayCritical)

namespace NineOff

variable {V : Type} [Fintype V] {x : V → E}

/-- **098, section 1**: `z(x) + e(x) ≥ 2`. -/
theorem spread (Z : PrescribedZero) (h : IsKS x) (h30 : Fintype.card V ≤ 30) {q : V} (hq : mul (orthGraph x) q + 10 = numB x) (h3 : 3 ≤ mul (orthGraph x) q) :
    2 ≤ sharedMates (orthGraph x) q + extraDeg (orthGraph x) q := by
  by_contra hn
  set G := orthGraph x with hG
  -- the rays in bases off `q`
  let K : V → Prop := fun v => ∃ t ∈ bases G, q ∉ t ∧ v ∈ t
  have Kq : ¬K q := fun ⟨t, _, h1, h2⟩ => h1 h2
  -- the mates of `q` in no other base
  let P := Finset.univ.filter fun v => G.Adj q v ∧ Together G q v ∧ mul G v ≤ 1
  have split : P.card + sharedMates G q + extraDeg G q = G.degree q := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, sharedMates, extraDeg]
    have e : G.neighborFinset q = Finset.univ.filter fun v => G.Adj q v := by ext v; simp
    rw [e, Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases a : G.Adj q v
    · by_cases t : Together G q v
      · by_cases m : mul G v ≤ 1
        · have : ¬2 ≤ mul G v := by omega
          simp [a, t, m, this, Extra]
        · have : 2 ≤ mul G v := by omega
          simp [a, t, m, this, Extra]
      · simp [a, t, Extra]
    · simp [a, Extra]
  have dg : 2 * mul G q + extraDeg G q ≤ G.degree q := degree_ge h q
  have hq' : mul G q + 10 = numB x := hq
  have h3' : 3 ≤ mul G q := h3
  have PK : ∀ v ∈ P, ¬K v := by
    rintro v hv ⟨t, ht, qt, vt⟩
    obtain ⟨-, a, ⟨s, hs, qs, vs⟩, m⟩ := Finset.mem_filter.1 hv
    rw [mul_eq, Finset.card_le_one] at m
    have := m s (Finset.mem_filter.2 ⟨hs, vs⟩) t (Finset.mem_filter.2 ⟨ht, vt⟩)
    exact qt (this ▸ qs)
  have cU : Fintype.card {v // K v} ≤ 25 := by
    rw [Fintype.card_subtype]
    have d : Disjoint (Finset.univ.filter K) (insert q P) := by
      rw [Finset.disjoint_left]
      intro v hv hv'
      rcases Finset.mem_insert.1 hv' with rfl | hv'
      · exact Kq (Finset.mem_filter.1 hv).2
      · exact PK v hv' (Finset.mem_filter.1 hv).2
    have c := Finset.card_le_univ (Finset.univ.filter K ∪ insert q P)
    have qP : q ∉ P := fun hp => (Finset.mem_filter.1 hp).2.1.ne rfl
    rw [Finset.card_union_of_disjoint d, Finset.card_insert_of_notMem qP] at c
    have : (Finset.univ.filter K).card ≤ 25 := by omega
    convert this
  let y : {v // K v} → E := fun v => x v
  have hy : BowTies.IsRays y := ⟨fun v => h.ne_zero v, fun v w n => h.not_parallel v w fun e => n (Subtype.ext e)⟩
  have ady : ∀ v w, (orthGraph y).Adj v w ↔ G.Adj v.1 w.1 := by
    intro v w
    rw [hG, orthGraph_adj, orthGraph_adj]
    exact and_congr_left' ⟨fun n e => n (Subtype.ext e), fun n e => n (congrArg _ e)⟩
  have by' : numB y ≤ 10 := by
    have c1 : ((bases G).filter fun t => q ∉ t).card + mul G q = numB x := count_one q
    have c10 : ((bases G).filter fun t => q ∉ t).card ≤ 10 := by omega
    refine le_trans ?_ c10
    refine Finset.card_le_card_of_injOn (fun t => t.map (Function.Embedding.subtype K)) ?_ ?_
    · intro t ht
      obtain ⟨t1, t2⟩ := mem_bases.1 ht
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_bases.2 ⟨?_, by rw [Finset.card_map, t2]⟩, ?_⟩)
      · intro v hv w hw n
        obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 hv
        obtain ⟨w', hw', rfl⟩ := Finset.mem_map.1 hw
        exact (ady v' w').1 (t1 v' hv' w' hw' fun e => n (by rw [e]))
      · intro hq'
        obtain ⟨v', -, e⟩ := Finset.mem_map.1 hq'
        exact Kq (e ▸ v'.2)
    · intro s _ t _ e
      exact Finset.map_injective _ e
  -- the neighbours of `q` among these rays: at most one
  have one : ∀ v w, K v → K w → G.Adj q v → G.Adj q w → v = w := by
    intro v w kv kw av aw
    have cls : ∀ v, K v → G.Adj q v → v ∈ (Finset.univ.filter fun v => G.Adj q v ∧ Together G q v ∧ 2 ≤ mul G v) ∪ Finset.univ.filter fun v => Extra G q v := by
      intro v kv av
      by_cases t : Together G q v
      · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, av, t, ?_⟩)
        by_contra m
        exact PK v (Finset.mem_filter.2 ⟨Finset.mem_univ _, av, t, by omega⟩) kv
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, av, t⟩)
    have c := Finset.card_union_le (Finset.univ.filter fun v => G.Adj q v ∧ Together G q v ∧ 2 ≤ mul G v) (Finset.univ.filter fun v => Extra G q v)
    refine Finset.card_le_one.1 (le_trans c ?_) v (cls v kv av) w (cls w kw aw)
    change sharedMates G q + extraDeg G q ≤ 1
    omega
  -- a base off `q` exists, so there is a ray to prescribe
  have c1 : ((bases G).filter fun t => q ∉ t).card + mul G q = numB x := count_one q
  have c0 : 0 < ((bases G).filter fun t => q ∉ t).card := by omega
  obtain ⟨t0, ht0⟩ := Finset.card_pos.1 c0
  obtain ⟨t01, t02⟩ := Finset.mem_filter.1 ht0
  obtain ⟨d, hd, -, -⟩ := third t01 q q
  have pick : ∃ u : {v // K v}, ∀ w, K w → G.Adj q w → w = u.1 := by
    by_cases z : ∃ u, K u ∧ G.Adj q u
    · obtain ⟨u, ku, au⟩ := z; exact ⟨⟨u, ku⟩, fun w kw aw => one w u kw ku aw au⟩
    · exact ⟨⟨d, t0, t01, t02, hd⟩, fun w kw aw => absurd ⟨w, kw, aw⟩ z⟩
  obtain ⟨u, hu⟩ := pick
  obtain ⟨c, c2, c3, c4⟩ := Z y hy cU by' u
  -- add `q`
  have cq : ∀ (v : V) (k : K v), (⟨v, k⟩ : {v // K v}) ∈ c → ¬G.Adj q v := by
    intro v k hv a
    have := hu v k a
    exact c4 (by rwa [show u = ⟨v, k⟩ from Subtype.ext this.symm])
  obtain ⟨a, b, e, ab, ae, be, o1, o2, o3, n1, n2, n3⟩ := h.uncolourable {v | v = q ∨ ∃ k : K v, (⟨v, k⟩ : {v // K v}) ∈ c} (by
    rintro v hv w hw n o
    have ad : G.Adj v w := orthGraph_adj.2 ⟨n, o⟩
    rcases hv with rfl | ⟨kv, hv⟩ <;> rcases hw with rfl | ⟨kw, hw⟩
    · exact n rfl
    · exact cq w kw hw ad
    · exact cq v kv hv ad.symm
    · exact c2 _ hv _ hw ((ady _ _).2 ad))
  have hb : ({a, b, e} : Finset V) ∈ bases G := triangle (orthGraph_adj.2 ⟨ab, o1⟩) (orthGraph_adj.2 ⟨ae, o2⟩) (orthGraph_adj.2 ⟨be, o3⟩)
  have qn : q ∉ ({a, b, e} : Finset V) := by
    intro hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with e' | e' | e'
    exacts [n1 (Or.inl e'.symm), n2 (Or.inl e'.symm), n3 (Or.inl e'.symm)]
  have ka : K a := ⟨_, hb, qn, by simp⟩
  have kb : K b := ⟨_, hb, qn, by simp⟩
  have ke : K e := ⟨_, hb, qn, by simp⟩
  have hb' := triangle (G := orthGraph y) (a := ⟨a, ka⟩) (b := ⟨b, kb⟩) (c := ⟨e, ke⟩)
    ((ady _ _).2 (orthGraph_adj.2 ⟨ab, o1⟩)) ((ady _ _).2 (orthGraph_adj.2 ⟨ae, o2⟩)) ((ady _ _).2 (orthGraph_adj.2 ⟨be, o3⟩))
  obtain ⟨v, hv, hv'⟩ := c3 _ hb'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  exacts [n1 (Or.inr ⟨ka, hv'⟩), n2 (Or.inr ⟨kb, hv'⟩), n3 (Or.inr ⟨ke, hv'⟩)]

end NineOff
