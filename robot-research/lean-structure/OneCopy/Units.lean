import OneCopy.Geometry

/-! # Units and marked pairs (049zze, section 4; 049zzf, section 1) -/

open TriangleRules BowTies BalancedCuts
open scoped Classical

namespace OneCopy

variable {F M Q : Finset Ray} {k : ℕ}

theorem Units.mono {k' : ℕ} (h : Units F M k) (hk : k ≤ k') : Units F M k' := by
  obtain ⟨P, hP, a, b, h1, h2, h3⟩ := h
  exact ⟨P, hP, a, b, h1, h2, by omega⟩

/-- The pairs have twice as many rays. -/
theorem pairs_card {P : Finset Ray} {a b : Ray → Ray} (h1 : ∀ p ∈ P, Base rep p (a p) (b p) ∧ a p ∈ M ∧ b p ∈ M) (h2 : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → a p ≠ a q ∧ a p ≠ b q ∧ b p ≠ b q) :
    (P.image a ∪ P.image b).card = 2 * P.card ∧ P.image a ∪ P.image b ⊆ M := by
  have ia : Set.InjOn a P := fun p hp q hq e => by by_contra n; exact (h2 p hp q hq n).1 e
  have ib : Set.InjOn b P := fun p hp q hq e => by by_contra n; exact (h2 p hp q hq n).2.2 e
  constructor
  · rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn ia, Finset.card_image_of_injOn ib, two_mul]
    refine Finset.disjoint_left.2 fun r hr hs => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨q, hq, e⟩ := Finset.mem_image.1 hs
    by_cases pq : p = q
    · subst pq; exact perp_ne (h1 p hp).1.2.2 e.symm
    · exact (h2 p hp q hq pq).2.1 e.symm
  · refine Finset.union_subset ?_ ?_ <;> intro r hr <;> obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
    exacts [(h1 p hp).2.1, (h1 p hp).2.2]

/-- At most twice as many rays as units. -/
theorem Units.card_le (h : Units F M k) : M.card ≤ 2 * k := by
  obtain ⟨P, hP, a, b, h1, h2, h3⟩ := h
  obtain ⟨e, s⟩ := pairs_card h1 h2
  have := Finset.card_le_card s
  omega

/-- **Splitting**: if every pair is on one side, the units are divided. -/
theorem Units.split (h : Units F M k) {K : Finset Ray} (hK : K ⊆ M) (hs : ∀ p ∈ F, ∀ x ∈ M, ∀ y ∈ M, Base rep p x y → x ∈ K → y ∈ K) : ∃ k1 k2, k1 + k2 ≤ k ∧ Units F K k1 ∧ Units F (M \ K) k2 := by
  obtain ⟨P, hP, a, b, h1, h2, h3⟩ := h
  have n1 : ∀ p ∈ P.filter fun p => a p ∈ K, Base rep p (a p) (b p) ∧ a p ∈ K ∧ b p ∈ K := fun p hp => by
    obtain ⟨hp, k⟩ := Finset.mem_filter.1 hp
    obtain ⟨B, m1, m2⟩ := h1 p hp
    exact ⟨B, k, hs p (hP hp) _ m1 _ m2 B k⟩
  have n2 : ∀ p ∈ P.filter fun p => a p ∉ K, Base rep p (a p) (b p) ∧ a p ∈ M \ K ∧ b p ∈ M \ K := fun p hp => by
    obtain ⟨hp, k⟩ := Finset.mem_filter.1 hp
    obtain ⟨B, m1, m2⟩ := h1 p hp
    exact ⟨B, Finset.mem_sdiff.2 ⟨m1, k⟩, Finset.mem_sdiff.2 ⟨m2, fun k' => k (hs p (hP hp) _ m2 _ m1 B.swap k')⟩⟩
  have d1 := fun p (hp : p ∈ P.filter fun p => a p ∈ K) q (hq : q ∈ P.filter fun p => a p ∈ K) => h2 p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1
  have d2 := fun p (hp : p ∈ P.filter fun p => a p ∉ K) q (hq : q ∈ P.filter fun p => a p ∉ K) => h2 p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1
  have c1 := pairs_card n1 d1
  have c2 := pairs_card n2 d2
  have e1 := Finset.card_le_card c1.2
  have e2 := Finset.card_le_card c2.2
  have s1 := Finset.card_filter_add_card_filter_not (s := P) (p := fun p => a p ∈ K)
  have s2 := Finset.card_sdiff_add_card_eq_card hK
  refine ⟨K.card - (P.filter fun p => a p ∈ K).card, (M \ K).card - (P.filter fun p => a p ∉ K).card, by omega, ⟨_, (Finset.filter_subset _ _).trans hP, a, b, n1, d1, by omega⟩, ⟨_, (Finset.filter_subset _ _).trans hP, a, b, n2, d2, by omega⟩⟩

/-- **Deleting a ray** costs nothing: the other member of its pair becomes a single ray. -/
theorem Units.erase (h : Units F M k) (m : Ray) (hm : m ∈ M) : Units F (M.erase m) k := by
  obtain ⟨P, hP, a, b, h1, h2, h3⟩ := h
  have hc := Finset.card_erase_of_mem hm
  have hpos : 0 < M.card := Finset.card_pos.2 ⟨m, hm⟩
  by_cases k0 : ∃ p ∈ P, a p = m ∨ b p = m
  · obtain ⟨p, hp, e⟩ := k0
    have hd := Finset.card_erase_of_mem hp
    have hp0 : 0 < P.card := Finset.card_pos.2 ⟨p, hp⟩
    refine ⟨P.erase p, (Finset.erase_subset _ _).trans hP, a, b, fun q hq => ?_, fun q hq r hr => h2 q (Finset.mem_of_mem_erase hq) r (Finset.mem_of_mem_erase hr), by omega⟩
    obtain ⟨qp, hq⟩ := Finset.mem_erase.1 hq
    obtain ⟨B, m1, m2⟩ := h1 q hq
    have n := h2 q hq p hp qp
    have n' := h2 p hp q hq (Ne.symm qp)
    refine ⟨B, Finset.mem_erase.2 ⟨?_, m1⟩, Finset.mem_erase.2 ⟨?_, m2⟩⟩ <;> rcases e with e | e <;> rw [← e]
    exacts [n.1, n.2.1, n'.2.1.symm, n.2.2]
  · push Not at k0
    refine ⟨P, hP, a, b, fun q hq => ?_, h2, by omega⟩
    obtain ⟨B, m1, m2⟩ := h1 q hq
    exact ⟨B, Finset.mem_erase.2 ⟨(k0 q hq).1, m1⟩, Finset.mem_erase.2 ⟨(k0 q hq).2, m2⟩⟩

/-- **Minimising outside `Q`**: a family without a colouring contains one in which every ray outside `Q` is in a base and has degree at least three. -/
theorem minimise (hU : Units F M k) (hd : Disjoint Q M) (hc : ¬Colourable (Q ∪ M)) :
    ∃ N ⊆ M, Units F N k ∧ ¬Colourable (Q ∪ N) ∧ (∀ v ∈ N, Covered rep (Q ∪ N) v) ∧ ∀ v ∈ N, ¬LowDegree rep (Q ∪ N) v := by
  induction hn : M.card using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    have step : ∀ m ∈ M, ¬Colourable (Q ∪ M.erase m) → ∃ N ⊆ M, Units F N k ∧ ¬Colourable (Q ∪ N) ∧ (∀ v ∈ N, Covered rep (Q ∪ N) v) ∧ ∀ v ∈ N, ¬LowDegree rep (Q ∪ N) v := fun m hm h => by
      obtain ⟨N, h1, h2⟩ := ih _ (hn ▸ Finset.card_erase_lt_of_mem hm) (hU.erase m hm) (hd.mono_right (Finset.erase_subset _ _)) h rfl
      exact ⟨N, h1.trans (Finset.erase_subset _ _), h2⟩
    have un : ∀ m ∈ M, Q ∪ M.erase m = (Q ∪ M).erase m := fun m hm => by rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (Finset.disjoint_right.1 hd hm)]
    by_cases k1 : ∀ v ∈ M, Covered rep (Q ∪ M) v
    · by_cases k2 : ∀ v ∈ M, ¬LowDegree rep (Q ∪ M) v
      · exact ⟨M, subset_rfl, hU, hc, k1, k2⟩
      · push Not at k2
        obtain ⟨m, hm, u, w, hl⟩ := k2
        refine step m hm fun ⟨c, h⟩ => hc ?_
        rw [un m hm] at h
        obtain ⟨a, ha, b, hb, B⟩ := k1 m hm
        have ab := perp_ne B.2.2
        have hn : ∀ w' ∈ (Q ∪ M).erase m, Orth rep m w' → w' = a ∨ w' = b := by
          intro v hv o
          have e1 := hl a ha B.1
          have e2 := hl b hb B.2.1
          have e3 := hl v (Finset.mem_of_mem_erase hv) o
          rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl <;> rcases e3 with rfl | rfl <;> simp_all
        obtain ⟨c', h', -⟩ := restore rep_rays (Finset.notMem_erase m _) B (Finset.mem_erase.2 ⟨(perp_ne B.1).symm, ha⟩) (Finset.mem_erase.2 ⟨(perp_ne B.2.1).symm, hb⟩) hn h
        rw [Finset.insert_erase (Finset.mem_union_right _ hm)] at h'
        exact ⟨c', h'⟩
    · push Not at k1
      obtain ⟨m, hm, hl⟩ := k1
      refine step m hm fun ⟨c, h⟩ => hc ⟨c, extend (Finset.union_subset_union_right (Finset.erase_subset _ _)) (fun v hv nv => ?_) rep_rays h⟩
      rw [un m hm] at nv
      have : v = m := by by_contra k; exact nv (Finset.mem_erase.2 ⟨k, hv⟩)
      exact this ▸ hl

/-! ### Marked pairs -/

theorem PairAt.swap {p x y : Ray} (h : PairAt Q p x y) : PairAt Q p y x := ⟨h.base.swap, h.right, h.left⟩

/-- No base has two members of the closed set `Q`. -/
theorem no_two (hQ : Closed Q) {m a b : Ray} (hm : m ∉ Q) (B : Base rep m a b) : ¬(a ∈ Q ∧ b ∈ Q) := fun h => hm (hQ m a h.1 b h.2 B)

/-- Two rays with the same two neighbours are equal; the ring of four. -/
theorem no_ring {a b c d : Ray} (ac : a ≠ c) (bd : b ≠ d) (h1 : Orth rep a b) (h2 : Orth rep b c) (h3 : Orth rep c d) (h4 : Orth rep d a) : False := no_ring_of_four rep_rays ac bd h1 h2 h3 h4

/-- The possible sets with at most two units: the pairs are explicit. -/
theorem Units.two (h : Units F M k) (hk : k ≤ 2) (hd : Disjoint Q M) :
    M.card ≤ k ∨ (∃ p ∈ F, ∃ x y, PairAt Q p x y ∧ x ∈ M ∧ y ∈ M ∧ (M = {x, y} ∨ k = 2 ∧ ∃ z, z ≠ x ∧ z ≠ y ∧ M = {x, y, z})) ∨
      k = 2 ∧ ∃ p ∈ F, ∃ q ∈ F, p ≠ q ∧ ∃ x y u v, PairAt Q p x y ∧ PairAt Q q u v ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ M = {x, y, u, v} := by
  obtain ⟨P, hP, a, b, h1, h2, h3⟩ := h
  obtain ⟨e, s⟩ := pairs_card h1 h2
  have le := Finset.card_le_card s
  have out : ∀ m ∈ M, m ∉ Q := fun m hm => Finset.disjoint_right.1 hd hm
  have pr : ∀ p ∈ P, PairAt Q p (a p) (b p) := fun p hp => ⟨(h1 p hp).1, out _ (h1 p hp).2.1, out _ (h1 p hp).2.2⟩
  have : P.card = 0 ∨ P.card = 1 ∨ P.card = 2 := by omega
  rcases this with c | c | c
  · exact Or.inl (by omega)
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 c
    have hp : p ∈ ({p} : Finset Ray) := by simp
    obtain ⟨B, m1, m2⟩ := h1 p hp
    have s : {a p, b p} ⊆ M := Finset.insert_subset m1 (by simpa using m2)
    have c2 := Finset.card_pair (perp_ne B.2.2)
    refine Or.inr (Or.inl ⟨p, hP hp, a p, b p, pr p hp, m1, m2, ?_⟩)
    by_cases l : M.card ≤ 2
    · exact Or.inl (Finset.eq_of_subset_of_card_le s (by omega)).symm
    · have : (M \ {a p, b p}).card = 1 := by have := Finset.card_sdiff_add_card_eq_card s; omega
      obtain ⟨z, hz⟩ := Finset.card_eq_one.1 this
      have zm : z ∈ M \ {a p, b p} := by rw [hz]; simp
      obtain ⟨-, zn⟩ := Finset.mem_sdiff.1 zm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at zn
      refine Or.inr ⟨by omega, z, zn.1, zn.2, ?_⟩
      rw [← Finset.sdiff_union_of_subset s, hz]
      ext r; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  · obtain ⟨p, q, pq, rfl⟩ := Finset.card_eq_two.1 c
    have hp : p ∈ ({p, q} : Finset Ray) := by simp
    have hq : q ∈ ({p, q} : Finset Ray) := by simp
    have n := h2 p hp q hq pq
    have n' := h2 q hq p hp pq.symm
    refine Or.inr (Or.inr ⟨by omega, p, hP hp, q, hP hq, pq, a p, b p, a q, b q, pr p hp, pr q hq, n.1, n.2.1, n'.2.1.symm, n.2.2, ?_⟩)
    rw [← Finset.eq_of_subset_of_card_le s (by omega)]
    ext r; simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

end OneCopy
