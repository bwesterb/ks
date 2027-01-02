import GeneratingMinimum.Statement

/-! # Two exceptional bases (math-model 097k, section 1)

`noContact` from 093; `oneException` from 093 and 091m, part 1. -/

open Classical Finset TriangleRules
open scoped InnerProductSpace
open TwoThreefold (bases mul mem_bases)
open LooseFull (Flat)

namespace GeneratingMinimum

variable {V : Type} [Fintype V] {x : V → E} {F u G v : Fin 3 → V}

theorem no_ks (ks : IsKS x) {c : Set V} (ind : ∀ a ∈ c, ∀ b ∈ c, ¬(orthGraph x).Adj a b) (all : ∀ t ∈ bases (orthGraph x), ∃ w ∈ t, w ∈ c) : False := by
  obtain ⟨a, b, d, ab, ad, bd, h1, h2, h3, n1, n2, n3⟩ := ks.uncolourable c fun v hv w hw n e => ind v hv w hw ⟨n, e⟩
  obtain ⟨w, hw, wc⟩ := all {a, b, d} (SimpleGraph.mem_cliqueFinset_iff.2 (SimpleGraph.is3Clique_triple_iff.2 ⟨⟨ab, h1⟩, ⟨ad, h2⟩, ⟨bd, h3⟩⟩))
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl | rfl <;> contradiction

theorem Exc.injF (h : Exc x F u) : Function.Injective F := fun i j e => by by_contra n; exact (h.base i j n).ne e

theorem Exc.mem (h : Exc x F u) : rg F ∈ bases (orthGraph x) := mem_bases.2 ⟨fun a ha b hb ab => by
  obtain ⟨i, -, rfl⟩ := mem_image.1 ha; obtain ⟨j, -, rfl⟩ := mem_image.1 hb
  exact h.base i j fun e => ab (by rw [e]), by rw [rg, card_image_of_injective _ h.injF]; rfl⟩

theorem mem_rg (F : Fin 3 → V) (i : Fin 3) : F i ∈ rg F := mem_image_of_mem F (mem_univ i)

/-- The only base with a ray of `F` is `F`. -/
theorem Exc.only (h : Exc x F u) {t : Finset V} (ht : t ∈ bases (orthGraph x)) {w : V} (wt : w ∈ t) (wF : w ∈ rg F) : t = rg F := by
  obtain ⟨i, -, rfl⟩ := mem_image.1 wF
  exact SevenChoices.unique (h.priv i) ht h.mem wt (mem_rg F i)

theorem Exc.disj (h : Exc x F u) (g : Exc x G v) (n : rg F ≠ rg G) : Disjoint (rg F) (rg G) := disjoint_left.2 fun _ a b => n (h.only g.mem b a).symm

theorem Exc.cardF (h : Exc x F u) : #(rg F) = 3 := (mem_bases.1 h.mem).2

/-- **Putting the two bases back**: a colouring of the rest in which a contact of each is zero. -/
theorem put_back (ks : IsKS x) (h : Exc x F u) (g : Exc x G v) {c : Set V} (ind : ∀ a ∈ c, ∀ b ∈ c, ¬(orthGraph x).Adj a b) (off : ∀ w ∈ c, w ∉ rg F ∧ w ∉ rg G)
    (hit : ∀ t ∈ bases (orthGraph x), t ≠ rg F → t ≠ rg G → ∃ w ∈ t, w ∈ c) {a b : Fin 3} (ua : u a ∉ c) (vb : v b ∉ c) (ab : ¬(orthGraph x).Adj (F a) (G b)) : False := by
  have fc : ∀ w ∈ c, ¬(orthGraph x).Adj (F a) w := fun w hw k => by
    rcases (h.nbr a w).1 k with rfl | ⟨j, -, rfl⟩; exacts [ua hw, (off _ hw).1 (mem_rg F j)]
  have gc : ∀ w ∈ c, ¬(orthGraph x).Adj (G b) w := fun w hw k => by
    rcases (g.nbr b w).1 k with rfl | ⟨j, -, rfl⟩; exacts [vb hw, (off _ hw).2 (mem_rg G j)]
  have all : ∀ t ∈ bases (orthGraph x), ∃ w ∈ t, w ∈ insert (F a) (insert (G b) c) := fun t ht => by
    by_cases e1 : t = rg F
    · exact ⟨F a, e1 ▸ mem_rg F a, Or.inl rfl⟩
    by_cases e2 : t = rg G
    · exact ⟨G b, e2 ▸ mem_rg G b, Or.inr (Or.inl rfl)⟩
    obtain ⟨w, wt, wc⟩ := hit t ht e1 e2
    exact ⟨w, wt, Or.inr (Or.inr wc)⟩
  refine no_ks ks (c := insert (F a) (insert (G b) c)) ?_ all
  rintro p (rfl | rfl | hp) q (rfl | rfl | hq) k
  exacts [k.ne rfl, ab k, fc q hq k, ab k.symm, k.ne rfl, gc q hq k, fc p hp k.symm, gc p hp k.symm, ind p hp q hq k]

/-- The rays outside both bases. -/
abbrev Rest (F G : Fin 3 → V) : Type := {w : V // w ∉ rg F ∧ w ∉ rg G}

theorem rest_card (fl : Flat x) (h : Exc x F u) (g : Exc x G v) (n : rg F ≠ rg G) : Fintype.card (Rest F G) = 23 := by
  have a := card_filter_add_card_filter_not (s := (univ : Finset V)) fun w => w ∉ rg F ∧ w ∉ rg G
  have b : ({w | ¬(w ∉ rg F ∧ w ∉ rg G)} : Finset V) = rg F ∪ rg G := by ext w; simp only [mem_filter, mem_univ, true_and, mem_union]; tauto
  rw [b, card_union_of_disjoint (h.disj g n), h.cardF, g.cardF, card_univ, fl.order] at a
  rw [Fintype.card_subtype]; omega

theorem adj_rest (a b : Rest F G) : (orthGraph fun w : Rest F G => x w).Adj a b ↔ (orthGraph x).Adj a b :=
  ⟨fun k => ⟨fun e => k.1 (Subtype.ext e), k.2⟩, fun k => ⟨fun e => k.1 (congrArg Subtype.val e), k.2⟩⟩

theorem rest_rays (fl : Flat x) : Cutting.IsRays fun w : Rest F G => x w := ⟨fun _ => fl.ks.ne_zero _, fun _ _ n => fl.ks.not_parallel _ _ fun e => n (Subtype.ext e)⟩

/-- A colouring of the rest as a set of rays of the family. -/
theorem lift (h : Exc x F u) (g : Exc x G v) {c : Set (Rest F G)} (ind : ∀ a ∈ c, ∀ b ∈ c, ¬(orthGraph fun w : Rest F G => x w).Adj a b)
    (hit : ∀ t ∈ bases (orthGraph fun w : Rest F G => x w), ∃ w ∈ t, w ∈ c) :
    (∀ a ∈ Subtype.val '' c, ∀ b ∈ Subtype.val '' c, ¬(orthGraph x).Adj a b) ∧ (∀ w ∈ Subtype.val '' c, w ∉ rg F ∧ w ∉ rg G) ∧
      ∀ t ∈ bases (orthGraph x), t ≠ rg F → t ≠ rg G → ∃ w ∈ t, w ∈ Subtype.val '' c := by
  refine ⟨?_, ?_, fun t ht n1 n2 => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ k; exact ind a ha b hb ((adj_rest a b).2 k)
  · rintro _ ⟨a, -, rfl⟩; exact a.2
  · have inY : ∀ w ∈ t, w ∉ rg F ∧ w ∉ rg G := fun w hw => ⟨fun k => n1 (h.only ht hw k), fun k => n2 (g.only ht hw k)⟩
    obtain ⟨w, hw, wc⟩ := hit (t.subtype fun w => w ∉ rg F ∧ w ∉ rg G) (mem_bases.2 ⟨fun a ha b hb ab => (adj_rest a b).2 ((mem_bases.1 ht).1 a (mem_subtype.1 ha) b (mem_subtype.1 hb) fun e => ab (Subtype.ext e)), by
      rw [card_subtype, filter_true_of_mem inY]; exact (mem_bases.1 ht).2⟩)
    exact ⟨w, mem_subtype.1 hw, w, wc, rfl⟩

/-- **093**: the rest has a colouring in which a given ray is zero. -/
theorem with_zero (Z : ForcedOne.OneNeeds 25) (fl : Flat x) (h : Exc x F u) (g : Exc x G v) (n : rg F ≠ rg G) (w : V) :
    ∃ c : Set V, (∀ a ∈ c, ∀ b ∈ c, ¬(orthGraph x).Adj a b) ∧ (∀ w ∈ c, w ∉ rg F ∧ w ∉ rg G) ∧ (∀ t ∈ bases (orthGraph x), t ≠ rg F → t ≠ rg G → ∃ w ∈ t, w ∈ c) ∧ w ∉ c := by
  have c23 := rest_card fl h g n
  have key : ∀ y : Rest F G, ∃ c : Set (Rest F G), BowTies.IsColouring (fun w : Rest F G => x w) Set.univ c ∧ y ∉ c := fun y => by
    by_contra k; push Not at k
    have := Z (Rest F G) (fun w => x w) y ⟨(rest_rays fl).ne_zero, (rest_rays fl).not_parallel⟩ k; omega
  have fin : ∀ y : Rest F G, (y.1 = w ∨ w ∈ rg F ∨ w ∈ rg G) → ∃ c : Set V, (∀ a ∈ c, ∀ b ∈ c, ¬(orthGraph x).Adj a b) ∧ (∀ w ∈ c, w ∉ rg F ∧ w ∉ rg G) ∧
      (∀ t ∈ bases (orthGraph x), t ≠ rg F → t ≠ rg G → ∃ w ∈ t, w ∈ c) ∧ w ∉ c := fun y hy => by
    obtain ⟨c, hc, yc⟩ := key y
    obtain ⟨a1, a2, a3⟩ := lift h g (c := c) (fun a ha b hb k => hc.not_orth a ha b hb k.1 k.2) fun t ht => by
      obtain ⟨d1, d2⟩ := mem_bases.1 ht
      obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := card_eq_three.1 d2
      have o1 := (d1 a (by simp) b (by simp) ab).2; have o2 := (d1 a (by simp) d (by simp) ad).2; have o3 := (d1 b (by simp) d (by simp) bd).2
      obtain ⟨i, hi⟩ := hc.meets ![a, b, d] (fun i j ij => by
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | exact o1 | exact o2 | exact o3 | exact (real_inner_comm _ _).trans o1 | exact (real_inner_comm _ _).trans o2 | exact (real_inner_comm _ _).trans o3) fun _ => trivial
      exact ⟨_, by fin_cases i <;> simp, hi⟩
    refine ⟨_, a1, a2, a3, ?_⟩
    intro k
    rcases hy with e | e | e
    · obtain ⟨z, zc, ez⟩ := k
      exact yc (by rw [Subtype.ext (e.trans ez.symm)]; exact zc)
    · exact (a2 w k).1 e
    · exact (a2 w k).2 e
  by_cases hw : w ∉ rg F ∧ w ∉ rg G
  · exact fin ⟨w, hw⟩ (Or.inl rfl)
  · obtain ⟨y⟩ := Fintype.card_pos_iff.1 (show 0 < Fintype.card (Rest F G) by omega)
    exact fin y (Or.inr (by tauto))

theorem alone091 : ∀ a b : Fin 23, GeneratingClasses.adj091 22 a = true → GeneratingClasses.adj091 22 b = true → GeneratingClasses.adj091 a b = true → False := by decide +kernel

/-- **091m**: the rest has a colouring in which a given ray of a base is one. -/
theorem with_one (N : GeneratingClasses.NinetyOne) (fl : Flat x) (h : Exc x F u) (g : Exc x G v) (n : rg F ≠ rg G) {t : Finset V} (ht : t ∈ bases (orthGraph x)) (n1 : t ≠ rg F) (n2 : t ≠ rg G) {w : V} (wt : w ∈ t) :
    ∃ c : Set V, (∀ a ∈ c, ∀ b ∈ c, ¬(orthGraph x).Adj a b) ∧ (∀ w ∈ c, w ∉ rg F ∧ w ∉ rg G) ∧ (∀ t ∈ bases (orthGraph x), t ≠ rg F → t ≠ rg G → ∃ w ∈ t, w ∈ c) ∧ w ∈ c := by
  have inY : ∀ w ∈ t, w ∉ rg F ∧ w ∉ rg G := fun w hw => ⟨fun k => n1 (h.only ht hw k), fun k => n2 (g.only ht hw k)⟩
  by_contra no
  obtain ⟨e, e1, e2⟩ := N (Rest F G) (fun w => x w) ⟨w, inY w wt⟩ (rest_rays fl) (rest_card fl h g n).le (fun L hL => by
      have sub : L.map ⟨fun t => t.map (Function.Embedding.subtype _), map_injective _⟩ ⊆ (((bases (orthGraph x)).erase (rg F)).erase (rg G)).erase t := fun s hs => by
        obtain ⟨r, hr, rfl⟩ := mem_map.1 hs
        obtain ⟨a, b⟩ := hL r hr
        have a1 : ∀ p ∈ r, ∀ q ∈ r, p ≠ q → (orthGraph fun w : Rest F G => x w).Adj p q := fun p hp q hq pq => SimpleGraph.IsNClique.isClique a (mem_coe.2 hp) (mem_coe.2 hq) pq
        have a2 : #r = 3 := SimpleGraph.IsNClique.card_eq a
        have rb : r.map (Function.Embedding.subtype _) ∈ bases (orthGraph x) := mem_bases.2 ⟨fun p hp q hq pq => by
          obtain ⟨p', hp', rfl⟩ := mem_map.1 hp; obtain ⟨q', hq', rfl⟩ := mem_map.1 hq
          exact (adj_rest p' q').1 (a1 p' hp' q' hq' fun k => pq (by rw [k])), by rw [card_map]; exact a2⟩
        obtain ⟨z, hz⟩ := card_pos.1 (show 0 < #r by omega)
        have zm : z.1 ∈ r.map (Function.Embedding.subtype _) := mem_map_of_mem _ hz
        refine mem_erase.2 ⟨fun k => b ?_, mem_erase.2 ⟨fun k => z.2.2 ((Finset.ext_iff.1 k _).1 zm), mem_erase.2 ⟨fun k => z.2.1 ((Finset.ext_iff.1 k _).1 zm), rb⟩⟩⟩
        obtain ⟨w', hw', k'⟩ := mem_map.1 (show w ∈ r.map (Function.Embedding.subtype _) by rw [show r.map (Function.Embedding.subtype _) = t from k]; exact wt)
        have : w' = ⟨w, inY w wt⟩ := Subtype.ext k'
        exact this ▸ hw'
      have := card_le_card sub
      rw [card_map, card_erase_of_mem (mem_erase.2 ⟨n2, mem_erase.2 ⟨n1, ht⟩⟩), card_erase_of_mem (mem_erase.2 ⟨n.symm, g.mem⟩), card_erase_of_mem h.mem, fl.thirteen] at this
      omega) fun c hc wc => no (by
    obtain ⟨a1, a2, a3⟩ := lift h g (c := c) hc.indep fun t ht => by
      obtain ⟨d1, d2⟩ := mem_bases.1 ht
      obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := card_eq_three.1 d2
      rcases hc.meets a trivial b trivial d trivial ⟨d1 a (by simp) b (by simp) ab, d1 a (by simp) d (by simp) ad, d1 b (by simp) d (by simp) bd⟩ with k | k | k
      exacts [⟨a, by simp, k⟩, ⟨b, by simp, k⟩, ⟨d, by simp, k⟩]
    exact ⟨_, a1, a2, a3, _, wc, rfl⟩)
  -- in the graph of 091 the forced zero is in no base
  obtain ⟨p, hp, q, hq, pq⟩ := one_lt_card.1 (show 1 < #(t.erase w) by rw [card_erase_of_mem wt, (mem_bases.1 ht).2]; omega)
  obtain ⟨pw, pt⟩ := mem_erase.1 hp; obtain ⟨qw, qt⟩ := mem_erase.1 hq
  have d := (mem_bases.1 ht).1
  have tr : ∀ (a b : V) (ha : a ∉ rg F ∧ a ∉ rg G) (hb : b ∉ rg F ∧ b ∉ rg G), (orthGraph x).Adj a b → GeneratingClasses.adj091 (e.symm ⟨a, ha⟩) (e.symm ⟨b, hb⟩) = true := fun a b ha hb k => by
    rw [← e2, e.apply_symm_apply, e.apply_symm_apply, adj_rest]; exact k
  have e3 : e.symm ⟨w, inY w wt⟩ = 22 := by rw [← e1, e.symm_apply_apply]
  have r1 := tr w p (inY w wt) (inY p pt) (d w wt p pt pw.symm); have r2 := tr w q (inY w wt) (inY q qt) (d w wt q qt qw.symm)
  rw [e3] at r1 r2
  exact alone091 _ _ r1 r2 (tr p q (inY p pt) (inY q qt) (d p pt q qt pq))

/-- **First step.** -/
theorem noContact (Z : ForcedOne.OneNeeds 25) : NoContact := by
  intro V _ x fl F u G v h g n a b k
  have ne : a + 1 ≠ a := (by decide : ∀ a : Fin 3, a + 1 ≠ a) a
  have d := h.disj g n
  have noF : ∀ i, G b ≠ F i := fun i e => disjoint_left.1 d (mem_rg F i) (e ▸ mem_rg G b)
  have con : ∀ i, (orthGraph x).Adj (F i) (G b) → G b = u i := fun i q => ((h.nbr i _).1 q).resolve_right (by rintro ⟨j, -, e⟩; exact noF j e.symm)
  have vb : v b = F a := by
    rcases (g.nbr b (F a)).1 k.symm with e | ⟨j, -, e⟩
    · exact e.symm
    · exact absurd (e ▸ mem_rg G j) (disjoint_left.1 d (mem_rg F a))
  obtain ⟨c, c1, c2, c3, c4⟩ := with_zero Z fl h g n (u (a + 1))
  exact put_back fl.ks h g c1 c2 c3 c4 (by rw [vb]; exact fun q => (c2 _ q).1 (mem_rg F a)) fun q => ne (h.inj ((con _ q).symm.trans (con _ k)))

/-- Three shared pairwise compatible contacts are in six bases. -/
theorem six_bases (h : Exc x F u) (s : ∀ i, mul (orthGraph x) (u i) = 2) (i : ∀ i j, ¬(orthGraph x).Adj (u i) (u j)) : #{t ∈ bases (orthGraph x) | ∃ a ∈ t, a ∈ univ.image u} = 6 := by
  rw [OptimalMiss.met_eq fun a ha b hb => by
    obtain ⟨i', -, rfl⟩ := mem_image.1 ha; obtain ⟨j', -, rfl⟩ := mem_image.1 hb; exact i i' j', sum_image fun a _ b _ e => h.inj e, sum_congr rfl fun j _ => s j]; rfl

/-- **Last step.** -/
theorem oneException (Z : ForcedOne.OneNeeds 25) (N : GeneratingClasses.NinetyOne) : OneException := by
  intro V _ x fl F u G v h g su sv iu iv
  by_contra n
  have nc := noContact Z V x fl F u G v h g n
  have uF : ∀ i, u i ∉ rg F := fun i k => by
    have := h.priv; obtain ⟨j, -, e⟩ := mem_image.1 k; have := this j; rw [e, su i] at this; omega
  have uG : ∀ i, u i ∉ rg G := fun i k => by
    have := g.priv; obtain ⟨j, -, e⟩ := mem_image.1 k; have := this j; rw [e, su i] at this; omega
  have vF : ∀ i, v i ∉ rg F := fun i k => by
    have := h.priv; obtain ⟨j, -, e⟩ := mem_image.1 k; have := this j; rw [e, sv i] at this; omega
  have vG : ∀ i, v i ∉ rg G := fun i k => by
    have := g.priv; obtain ⟨j, -, e⟩ := mem_image.1 k; have := this j; rw [e, sv i] at this; omega
  have dis : ∀ a b, u a ≠ v b := fun a b e => by
    obtain ⟨c, c1, c2, c3, c4⟩ := with_zero Z fl h g n (u a)
    exact put_back fl.ks h g c1 c2 c3 c4 (e ▸ c4) (nc a b)
  have hu := six_bases h su iu; have hv := six_bases g sv iv
  have sub : ({t ∈ bases (orthGraph x) | ∃ a ∈ t, a ∈ univ.image u} : Finset _) ∪ ({t ∈ bases (orthGraph x) | ∃ a ∈ t, a ∈ univ.image v} : Finset _) ⊆ ((bases (orthGraph x)).erase (rg F)).erase (rg G) := fun t ht => by
    rcases mem_union.1 ht with k | k <;> obtain ⟨tb, a, at', ai⟩ := mem_filter.1 k <;> obtain ⟨i, -, rfl⟩ := mem_image.1 ai
    · exact mem_erase.2 ⟨fun e => uG i (e ▸ at'), mem_erase.2 ⟨fun e => uF i (e ▸ at'), tb⟩⟩
    · exact mem_erase.2 ⟨fun e => vG i (e ▸ at'), mem_erase.2 ⟨fun e => vF i (e ▸ at'), tb⟩⟩
  have c11 := card_le_card sub
  rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm n, g.mem⟩), card_erase_of_mem h.mem, fl.thirteen] at c11
  have ci := card_union_add_card_inter ({t ∈ bases (orthGraph x) | ∃ a ∈ t, a ∈ univ.image u} : Finset _) ({t ∈ bases (orthGraph x) | ∃ a ∈ t, a ∈ univ.image v} : Finset _)
  rw [hu, hv] at ci
  obtain ⟨t, ht⟩ := card_pos.1 (show 0 < #(({t ∈ bases (orthGraph x) | ∃ a ∈ t, a ∈ univ.image u} : Finset _) ∩ ({t ∈ bases (orthGraph x) | ∃ a ∈ t, a ∈ univ.image v} : Finset _)) by omega)
  obtain ⟨k1, k2⟩ := mem_inter.1 ht
  obtain ⟨tb, _, ut, h1⟩ := mem_filter.1 k1; obtain ⟨-, _, vt, h2⟩ := mem_filter.1 k2
  obtain ⟨a, -, rfl⟩ := mem_image.1 h1; obtain ⟨b, -, rfl⟩ := mem_image.1 h2
  obtain ⟨d, c3⟩ := mem_bases.1 tb
  obtain ⟨w, hw⟩ := card_pos.1 (show 0 < #((t.erase (u a)).erase (v b)) by rw [card_erase_of_mem (mem_erase.2 ⟨(dis a b).symm, vt⟩), card_erase_of_mem ut]; omega)
  simp only [mem_erase] at hw
  obtain ⟨c, c1, c2, c3, c4⟩ := with_one N fl h g n tb (fun e => uF a (e ▸ ut)) (fun e => uG a (e ▸ ut)) hw.2.2
  exact put_back fl.ks h g c1 c2 c3 (fun q => c1 w c4 _ q (d w hw.2.2 _ ut hw.2.1)) (fun q => c1 w c4 _ q (d w hw.2.2 _ vt hw.1)) (nc a b)

end GeneratingMinimum
