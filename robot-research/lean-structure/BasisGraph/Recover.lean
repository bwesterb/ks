import BasisGraph.Statement

/-! # Recovering the structure from the graph of bases (section 1) -/

open Finset
open scoped Classical

namespace BasisGraph

variable {B R : Type*} [Fintype B] [Fintype R] {t : B → Finset R}

theorem mem_star {r : R} {b : B} : b ∈ star t r ↔ r ∈ t b := by simp [star]

/-- **Three bases that meet pairwise have a common ray.** -/
theorem triangle (h : Str t) {a b c : B} (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) {p q r : R} (pa : p ∈ t a) (pb : p ∈ t b) (qb : q ∈ t b) (qc : q ∈ t c)
    (rc : r ∈ t c) (ra : r ∈ t a) : p ∈ t c := by
  by_contra pc
  have pq : p ≠ q := fun e => pc (e ▸ qc)
  have pr : p ≠ r := fun e => pc (e ▸ rc)
  have qa : q ∉ t a := fun k => pq (h.once a b ab p q pa pb k qb)
  have qr : q ≠ r := fun e => qa (e ▸ ra)
  obtain ⟨z, hz, n⟩ : ∃ z ∈ t a, z ∉ ({p, r} : Finset R) := by
    by_contra k; push Not at k
    have := card_le_card (show t a ⊆ {p, r} from fun z hz => k z hz)
    rw [h.three] at this; have := card_le_two (a := p) (b := r); omega
  simp only [mem_insert, mem_singleton, not_or] at n
  rcases h.square p q r z ⟨pq, b, pb, qb⟩ ⟨qr, c, qc, rc⟩ ⟨Ne.symm n.2, a, ra, hz⟩ ⟨n.1, a, hz, pa⟩ with e | e
  · exact pr e
  · exact qa (e ▸ hz)

/-- **A four-cycle of `H` lies in one clique**: its bases have a common ray. -/
theorem four (h : Str t) {a b c d : B} (ab : (H t).Adj a b) (bc : (H t).Adj b c) (cd : (H t).Adj c d) (da : (H t).Adj d a) (ac : a ≠ c) (bd : b ≠ d) :
    ∃ r, r ∈ t a ∧ r ∈ t b ∧ r ∈ t c ∧ r ∈ t d := by
  obtain ⟨n1, p, pa, pb⟩ := ab
  obtain ⟨n2, q, qb, qc⟩ := bc
  obtain ⟨n3, r, rc, rd⟩ := cd
  obtain ⟨n4, s, sd, sa⟩ := da
  by_cases e1 : p = q
  · subst e1; exact ⟨p, pa, pb, qc, triangle h ac n3 n4 pa qc rc rd sd sa⟩
  by_cases e2 : q = r
  · subst e2; exact ⟨q, triangle h bd n4 n1 qb rd sd sa pa pb, qb, qc, rd⟩
  by_cases e3 : r = s
  · subst e3; exact ⟨r, sa, triangle h ac.symm n1 n2 rc sa pa pb qb qc, rc, rd⟩
  by_cases e4 : s = p
  · subst e4; exact ⟨s, sa, pb, triangle h bd.symm n2 n3 sd pb qb qc rc rd, sd⟩
  rcases h.square p q r s ⟨e1, b, pb, qb⟩ ⟨e2, c, qc, rc⟩ ⟨e3, d, rd, sd⟩ ⟨e4, a, sa, pa⟩ with e | e
  · subst e; exact ⟨p, pa, pb, rc, rd⟩
  · subst e; exact ⟨q, sa, qb, qc, sd⟩

/-- A clique with two bases has a common ray. -/
theorem clique_ray (h : Str t) {C : Finset B} (hC : (H t).IsClique (C : Set B)) {a b : B} (ha : a ∈ C) (hb : b ∈ C) (ab : a ≠ b) {r : R} (ra : r ∈ t a) (rb : r ∈ t b) :
    C ⊆ star t r := by
  intro c hc; rw [mem_star]
  by_cases ca : c = a
  · rwa [ca]
  by_cases cb : c = b
  · rwa [cb]
  obtain ⟨-, q, qb, qc⟩ := hC hb hc (Ne.symm cb)
  obtain ⟨-, s, sc, sa⟩ := hC hc ha ca
  exact triangle h ab (Ne.symm cb) ca ra rb qb qc sc sa

theorem star_clique (r : R) : (H t).IsClique (star t r : Set B) := fun _ ha _ hb ab => ⟨ab, r, mem_star.1 ha, mem_star.1 hb⟩

/-- **The maximal cliques with at least two bases are the stars of the shared rays.** -/
theorem big_iff (h : Str t) (C : Finset B) : Big (H t) C ↔ ∃ r, 2 ≤ #(star t r) ∧ star t r = C := by
  constructor
  · rintro ⟨c2, hC, mC⟩
    obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.1 c2
    obtain ⟨-, r, ra, rb⟩ := hC ha hb ab
    have s := clique_ray h hC ha hb ab ra rb
    have e : star t r = C := Subset.antisymm (mC (star_clique r) s) s
    exact ⟨r, by rw [e]; exact c2, e⟩
  · rintro ⟨r, c2, rfl⟩
    refine ⟨c2, star_clique r, fun D hD sub => ?_⟩
    obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.1 c2
    exact clique_ray h hD (sub ha) (sub hb) ab (mem_star.1 ha) (mem_star.1 hb)

theorem star_inj (h : Str t) {r s : R} (c2 : 2 ≤ #(star t r)) (e : star t r = star t s) : r = s := by
  obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.1 c2
  exact h.once a b ab r s (mem_star.1 ha) (mem_star.1 hb) (mem_star.1 (e ▸ ha)) (mem_star.1 (e ▸ hb))

theorem star_pos (h : Str t) (r : R) : 1 ≤ #(star t r) := by obtain ⟨b, hb⟩ := h.cover r; exact card_pos.2 ⟨b, mem_star.2 hb⟩

/-- How many rays have the star `C`, from the graph alone. -/
noncomputable def mult (K : SimpleGraph B) (C : Finset B) : ℕ :=
  if 2 ≤ #C then (if Big K C then 1 else 0) else ∑ b ∈ C, (3 - #{D : Finset B | Big K D ∧ b ∈ D})

theorem shared_at (h : Str t) (b : B) : #{r ∈ t b | 2 ≤ #(star t r)} = #{D : Finset B | Big (H t) D ∧ b ∈ D} := by
  refine card_bij (fun r _ => star t r) (fun r hr => ?_) (fun r hr s hs e => ?_) (fun D hD => ?_)
  · rw [mem_filter] at hr; rw [mem_filter]
    exact ⟨mem_univ _, (big_iff h _).2 ⟨r, hr.2, rfl⟩, mem_star.2 hr.1⟩
  · exact star_inj h (mem_filter.1 hr).2 e
  · obtain ⟨-, k, bD⟩ := mem_filter.1 hD
    obtain ⟨r, c2, rfl⟩ := (big_iff h _).1 k
    exact ⟨r, mem_filter.2 ⟨mem_star.1 bD, c2⟩, rfl⟩

theorem priv_eq (h : Str t) (b : B) : priv t b = {r ∈ t b | ¬2 ≤ #(star t r)} := by
  ext r; simp only [priv, mem_filter, and_congr_right_iff]
  intro hr
  have := star_pos h r
  constructor
  · intro e; rw [e]; simp
  · intro k; obtain ⟨c, hc⟩ := card_eq_one.1 (show #(star t r) = 1 by omega)
    have := mem_star.2 hr; rw [hc, mem_singleton] at this; rw [hc, this]

/-- The number of private rays of a base, from the graph. -/
theorem priv_card (h : Str t) (b : B) : #(priv t b) + #{D : Finset B | Big (H t) D ∧ b ∈ D} = 3 := by
  rw [priv_eq h, ← shared_at h, add_comm, card_filter_add_card_filter_not, h.three]

/-- **The graph determines how many rays lie in exactly the bases of `C`.** -/
theorem fibre (h : Str t) (C : Finset B) : #{r : R | star t r = C} = mult (H t) C := by
  unfold mult
  by_cases c2 : 2 ≤ #C
  · rw [if_pos c2]
    by_cases k : Big (H t) C
    · rw [if_pos k]
      obtain ⟨r, c2, rfl⟩ := (big_iff h _).1 k
      refine card_eq_one.2 ⟨r, ?_⟩
      ext s; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun e => (star_inj h c2 e.symm).symm, fun e => by rw [e]⟩
    · rw [if_neg k, card_eq_zero, filter_eq_empty_iff]
      intro r _ e; exact k ((big_iff h _).2 ⟨r, by rw [e]; exact c2, e⟩)
  · rw [if_neg c2]
    rcases Nat.lt_or_ge (#C) 1 with c | c
    · have : C = ∅ := card_eq_zero.1 (by omega)
      subst this; rw [sum_empty, card_eq_zero, filter_eq_empty_iff]
      intro r _ e; have := star_pos h r; rw [e] at this; simp at this
    · obtain ⟨b, rfl⟩ := card_eq_one.1 (show #C = 1 by omega)
      rw [sum_singleton]
      have : ({r : R | star t r = {b}} : Finset R) = priv t b := by
        ext r; simp only [priv, mem_filter, mem_univ, true_and]
        exact ⟨fun e => ⟨mem_star.1 (e ▸ mem_singleton_self b), e⟩, fun e => e.2⟩
      rw [this]; have := priv_card h b; omega

variable {B' R' : Type*} [Fintype B'] [Fintype R'] {t' : B' → Finset R'}

theorem map_back {K : SimpleGraph B} {K' : SimpleGraph B'} (φ : K ≃g K') (D : Finset B') : (D.map φ.toEquiv.symm.toEmbedding).map φ.toEquiv.toEmbedding = D := by
  ext x; simp only [mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [Equiv.apply_symm_apply]
  · intro hx; exact ⟨_, ⟨x, hx, rfl⟩, Equiv.apply_symm_apply _ _⟩

theorem big_iso {K : SimpleGraph B} {K' : SimpleGraph B'} (φ : K ≃g K') (C : Finset B) : Big K' (C.map φ.toEquiv.toEmbedding) ↔ Big K C := by
  have cl : ∀ D : Finset B, K'.IsClique (D.map φ.toEquiv.toEmbedding : Set B') ↔ K.IsClique (D : Set B) := fun D => by
    constructor
    · intro k a ha b hb ab
      exact φ.map_adj_iff.1 (k (mem_coe.2 (mem_map_of_mem _ ha)) (mem_coe.2 (mem_map_of_mem _ hb)) (fun e => ab (φ.toEquiv.injective e)))
    · intro k a ha b hb ab
      obtain ⟨a, ha', rfl⟩ := mem_map.1 (mem_coe.1 ha); obtain ⟨b, hb', rfl⟩ := mem_map.1 (mem_coe.1 hb)
      exact φ.map_adj_iff.2 (k (mem_coe.2 ha') (mem_coe.2 hb') (fun e => ab (by rw [e])))
  unfold Big; rw [card_map]
  refine and_congr_right fun _ => ⟨fun ⟨k, m⟩ => ⟨(cl C).1 k, fun D hD s => ?_⟩, fun ⟨k, m⟩ => ⟨(cl C).2 k, fun D hD s => ?_⟩⟩
  · exact map_subset_map.1 (m ((cl D).2 hD) (map_subset_map.2 s))
  · have e : (D.map φ.toEquiv.symm.toEmbedding).map φ.toEquiv.toEmbedding = D := map_back φ _
    rw [← e] at hD s ⊢
    exact map_subset_map.2 (m ((cl _).1 hD) (map_subset_map.1 s))

theorem mult_iso {K : SimpleGraph B} {K' : SimpleGraph B'} (φ : K ≃g K') (C : Finset B) : mult K' (C.map φ.toEquiv.toEmbedding) = mult K C := by
  unfold mult
  rw [card_map, sum_map]
  simp only [big_iso φ]
  have : ∀ b, #{D : Finset B' | Big K' D ∧ φ.toEquiv.toEmbedding b ∈ D} = #{D : Finset B | Big K D ∧ b ∈ D} := fun b => by
    symm
    refine card_bij (fun D _ => D.map φ.toEquiv.toEmbedding) (fun D hD => ?_) (fun D _ D' _ e => map_injective _ e) (fun D hD => ?_)
    · rw [mem_filter] at hD ⊢; exact ⟨mem_univ _, (big_iso φ D).2 hD.2.1, mem_map_of_mem _ hD.2.2⟩
    · have e : (D.map φ.toEquiv.symm.toEmbedding).map φ.toEquiv.toEmbedding = D := map_back φ _
      refine ⟨D.map φ.toEquiv.symm.toEmbedding, ?_, e⟩
      rw [mem_filter] at hD ⊢; rw [← e] at hD
      exact ⟨mem_univ _, (big_iso φ _).1 hD.2.1, (mem_map' _).1 hD.2.2⟩
  simp only [this]

/-- **The graph of bases determines the structure up to isomorphism.**  Every isomorphism of the graphs of bases comes from a bijection of the rays. -/
theorem recover (h : Str t) (h' : Str t') (φ : H t ≃g H t') : ∃ ψ : R ≃ R', ∀ b r, ψ r ∈ t' (φ b) ↔ r ∈ t b := by
  have e : ∀ C : Finset B', Nonempty ({r : R // (star t r).map φ.toEquiv.toEmbedding = C} ≃ {r : R' // star t' r = C}) := fun C => by
    have eC : (C.map φ.toEquiv.symm.toEmbedding).map φ.toEquiv.toEmbedding = C := map_back φ _
    refine Fintype.card_eq.1 ?_
    rw [Fintype.card_subtype, Fintype.card_subtype, fibre h', ← eC, mult_iso φ, ← fibre h]
    congr 1; ext r; simp only [mem_filter, mem_univ, true_and]; exact (map_injective _).eq_iff
  let ψ := Equiv.ofFiberEquiv (fun C => (e C).some)
  have k : ∀ r, star t' (ψ r) = (star t r).map φ.toEquiv.toEmbedding := fun r => Equiv.ofFiberEquiv_map _ r
  refine ⟨ψ, fun b r => ?_⟩
  rw [← mem_star (t := t'), k, ← mem_star (t := t)]; exact mem_map' φ.toEquiv.toEmbedding

/-- The shared rays and the big cliques. -/
theorem big_image (h : Str t) : ({C : Finset B | Big (H t) C} : Finset (Finset B)) = ({r : R | 2 ≤ #(star t r)} : Finset R).image (star t) := by
  ext C; simp only [mem_filter, mem_univ, true_and, mem_image]; exact big_iff h C

theorem star_injOn (h : Str t) : Set.InjOn (star t) (({r : R | 2 ≤ #(star t r)} : Finset R) : Set R) := fun _ hr _ _ e => star_inj h (mem_filter.1 (mem_coe.1 hr)).2 e

/-- **The number `c`**: `3T - N` is the sum of `|C| - 1` over the maximal cliques with at least two bases. -/
theorem c_eq (h : Str t) : 3 * Fintype.card B = Fintype.card R + ∑ C : Finset B with Big (H t) C, (#C - 1) := by
  have h1 : ∑ r : R, #(star t r) = 3 * Fintype.card B := by
    have : ∑ r : R, #(star t r) = ∑ b : B, #(t b) := by
      have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset R)) (t := (univ : Finset B)) (fun r b => r ∈ t b)
      simpa [bipartiteAbove, bipartiteBelow, star] using this
    rw [this, sum_congr rfl fun b _ => h.three b, sum_const, card_univ, smul_eq_mul, mul_comm]
  have h2 : ∑ r : R, #(star t r) = ∑ r : R, (1 + (#(star t r) - 1)) := sum_congr rfl fun r _ => by have := star_pos h r; omega
  have h3 : ∑ r : R, (#(star t r) - 1) = ∑ r : R with 2 ≤ #(star t r), (#(star t r) - 1) :=
    (sum_filter_of_ne fun r _ k => by omega).symm
  rw [← h1, h2, sum_add_distrib, h3, big_image h, sum_image (star_injOn h)]; simp

end BasisGraph
