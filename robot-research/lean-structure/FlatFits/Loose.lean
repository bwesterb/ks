import FlatFits.System
import FlatFits.Eight

/-!
# How many loose bases can a flat system have?  (math-model 022, "Consequences")
-/

open scoped InnerProductSpace
open TriangleRules SimpleGraph Finset

namespace FlatFits

variable {V : Type*}

/-- Three pairwise orthogonal nonzero vectors: whatever is orthogonal to two is a multiple of the
third. -/
theorem third_line {a b c w : E} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : ⟪a, b⟫_ℝ = 0)
    (hac : ⟪a, c⟫_ℝ = 0) (hbc : ⟪b, c⟫_ℝ = 0) (h1 : ⟪w, a⟫_ℝ = 0) (h2 : ⟪w, b⟫_ℝ = 0) :
    ∃ t : ℝ, w = t • c := by
  obtain ⟨f, ⟨l, hl, a0, a1, a2⟩, ⟨m, hm, b0, b1, b2⟩, ⟨k, hk, c0, c1, c2⟩⟩ :=
    exists_turn ha hb hc hab hac hbc
  rw [← f.inner_map_map, inner_eq, a0, a1, a2] at h1
  rw [← f.inner_map_map, inner_eq, b0, b1, b2] at h2
  have w0 : f w 0 = 0 := (mul_eq_zero.1 (show l * f w 0 = 0 by linear_combination h1)).resolve_left hl
  have w1 : f w 1 = 0 := (mul_eq_zero.1 (show m * f w 1 = 0 by linear_combination h2)).resolve_left hm
  refine ⟨f w 2 / k, f.injective ?_⟩
  rw [map_smul]
  exact ext3 (by simp [w0, c0]) (by simp [w1, c1])
    (by simp only [PiLp.smul_apply, smul_eq_mul]; rw [c2]; field_simp)

theorem onLine_self (u : E) : OnLine u (u 0) (u 1) (u 2) := ⟨1, one_ne_zero, by simp, by simp, by simp⟩

/-- No ring of four right angles (own short proof; also `BowTies.no_ring_of_four`). -/
theorem Places.no_four {x : V → E} {T : Finset (Finset V)} (h : Places x T) {a b c d : V}
    (hac : a ≠ c) (hbd : b ≠ d) (h1 : ⟪x a, x b⟫_ℝ = 0) (h2 : ⟪x c, x b⟫_ℝ = 0)
    (h3 : ⟪x a, x d⟫_ℝ = 0) (h4 : ⟪x c, x d⟫_ℝ = 0) : False := by
  obtain ⟨l, hl, b0, b1, b2⟩ := OnLine.cross (onLine_self (x a)) (onLine_self (x c)) (h.ne_zero a)
    (h.not_parallel a c hac) (h.ne_zero b) (by rw [real_inner_comm]; exact h1)
    (by rw [real_inner_comm]; exact h2) rfl rfl rfl
  obtain ⟨m, hm, d0, d1, d2⟩ := OnLine.cross (onLine_self (x a)) (onLine_self (x c)) (h.ne_zero a)
    (h.not_parallel a c hac) (h.ne_zero d) (by rw [real_inner_comm]; exact h3)
    (by rw [real_inner_comm]; exact h4) rfl rfl rfl
  refine h.not_parallel b d hbd (m / l) (ext3 ?_ ?_ ?_) <;>
    simp only [PiLp.smul_apply, smul_eq_mul]
  · rw [d0, b0]; field_simp
  · rw [d1, b1]; field_simp
  · rw [d2, b2]; field_simp

theorem Flat.not_three {T : Finset (Finset V)} (hT : Flat T) {v : V} {s t u : {t // t ∈ T}}
    (h1 : v ∈ s.1) (h2 : v ∈ t.1) (h3 : v ∈ u.1) (st : s ≠ t) (su : s ≠ u) (tu : t ≠ u) : False := by
  rcases hT v _ s.2 _ t.2 _ u.2 h1 h2 h3 with e | e | e
  · exact st (Subtype.ext e)
  · exact su (Subtype.ext e)
  · exact tu (Subtype.ext e)

open Classical in
/-- In a base, a ray orthogonal to two of its rays is the third. -/
theorem Places.third {x : V → E} {T : Finset (Finset V)} (h : Places x T) {t : Finset V} (ht : t ∈ T)
    {u v w : V} (hu : u ∈ t) (hv : v ∈ t) (huv : u ≠ v) (h1 : ⟪x w, x u⟫_ℝ = 0)
    (h2 : ⟪x w, x v⟫_ℝ = 0) : w ∈ t ∧ t = {u, v, w} := by
  obtain ⟨hc, -, ho⟩ := h.bases t ht
  obtain ⟨z, hz⟩ : ((t.erase u).erase v).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_erase.2 ⟨huv.symm, hv⟩), card_erase_of_mem hu, hc]
    norm_num
  simp only [mem_erase] at hz
  have hwz : w = z := by
    by_contra hne
    obtain ⟨r, hr⟩ := third_line (h.ne_zero u) (h.ne_zero v) (h.ne_zero z) (ho u hu v hv huv)
      (ho u hu z hz.2.2 hz.2.1.symm) (ho v hv z hz.2.2 hz.1.symm) h1 h2
    exact h.not_parallel z w (Ne.symm hne) r hr
  subst hwz
  refine ⟨hz.2.2, (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    exacts [hu, hv, hz.2.2]
  · rw [hc, card_insert_of_notMem (by simp [huv, hz.2.1.symm]), card_pair hz.1.symm]

/-- Two bases that share two rays are equal. -/
theorem Places.share {x : V → E} {T : Finset (Finset V)} (h : Places x T) {s t : Finset V}
    (hs : s ∈ T) (ht : t ∈ T) {u v : V} (huv : u ≠ v) (us : u ∈ s) (vs : v ∈ s) (ut : u ∈ t)
    (vt : v ∈ t) : s = t := by
  classical
  obtain ⟨hc, -, ho⟩ := h.bases s hs
  obtain ⟨z, hz⟩ : ((s.erase u).erase v).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_erase.2 ⟨huv.symm, vs⟩), card_erase_of_mem us, hc]
    norm_num
  simp only [mem_erase] at hz
  have k1 := ho z hz.2.2 u us hz.2.1
  have k2 := ho z hz.2.2 v vs hz.1
  rw [(h.third hs us vs huv k1 k2).2, (h.third ht ut vt huv k1 k2).2]

/-- The graph of bases of a flat system in space has no ring of three or four. -/
theorem Places.noShortRing {x : V → E} {T : Finset (Finset V)} (h : Places x T) (hT : Flat T) :
    NoShortRing (baseGraph T) where
  three a b c h1 h2 h3 := by
    obtain ⟨ab, u, ua, ub⟩ := h1
    obtain ⟨bc, v, vb, vc⟩ := h2
    obtain ⟨ac, w, wa, wc⟩ := h3
    have uv : u ≠ v := by rintro rfl; exact hT.not_three ua ub vc ab ac bc
    have uw : u ≠ w := by rintro rfl; exact hT.not_three ua ub wc ab ac bc
    have vw : v ≠ w := by rintro rfl; exact hT.not_three wa vb vc ab ac bc
    have va := (h.third a.2 ua wa uw ((h.bases _ b.2).2.2 v vb u ub uv.symm)
      ((h.bases _ c.2).2.2 v vc w wc vw)).1
    exact hT.not_three va vb vc ab ac bc
  four a b ab c d h1 h2 h3 h4 := by
    by_contra cd
    obtain ⟨ac, p, pa, pc⟩ := h1
    obtain ⟨bc, q, qb, qc⟩ := h2
    obtain ⟨ad, r, ra, rd⟩ := h3
    obtain ⟨bd, s, sb, sd⟩ := h4
    have pq : p ≠ q := by rintro rfl; exact hT.not_three pa qb pc ab ac bc
    have pr : p ≠ r := by rintro rfl; exact hT.not_three pa pc rd ac ad cd
    have qs : q ≠ s := by rintro rfl; exact hT.not_three qb qc sd bc bd cd
    have rs : r ≠ s := by rintro rfl; exact hT.not_three ra sb rd ab ad bd
    have ps : p ≠ s := by rintro rfl; exact hT.not_three pa sb pc ab ac bc
    have qr : q ≠ r := by rintro rfl; exact hT.not_three ra qb qc ab ac bc
    exact h.no_four ps qr ((h.bases _ c.2).2.2 p pc q qc pq) ((h.bases _ b.2).2.2 s sb q qb qs.symm)
      ((h.bases _ a.2).2.2 p pa r ra pr) ((h.bases _ d.2).2.2 s sd r rd rs.symm)

open Classical in
/-- Every base has at most three neighbours. -/
theorem Places.degree_le {x : V → E} {T : Finset (Finset V)} (h : Places x T) (hT : Flat T)
    (t : {t // t ∈ T}) : (baseGraph T).degree t ≤ 3 := by
  rw [← card_neighborFinset_eq_degree, ← (h.bases t.1 t.2).1]
  have hr : ∀ s : {t // t ∈ T}, ∃ v, (baseGraph T).Adj t s → v ∈ t.1 ∧ v ∈ s.1 := by
    intro s
    by_cases hs : (baseGraph T).Adj t s
    · exact hs.2.imp fun v hv _ => hv
    · have : 0 < t.1.card := by rw [(h.bases t.1 t.2).1]; norm_num
      exact ⟨(card_pos.1 this).choose, fun k => absurd k hs⟩
  choose r hr using hr
  refine card_le_card_of_injOn r (fun s hs => ?_) fun s hs s' hs' e => ?_
  · simp only [mem_coe, mem_neighborFinset] at hs
    exact (hr s hs).1
  · simp only [mem_coe, mem_neighborFinset] at hs hs'
    by_contra hne
    exact hT.not_three (hr s hs).1 (hr s hs).2 (e ▸ (hr s' hs').2) hs.1 hs'.1 hne

open Classical in
/-- **Counting shared rays.**  `3·(bases) ≤ (rays) + (edges of the graph of bases)`; equality if
every ray lies in a base. -/
theorem Places.count [Fintype V] {x : V → E} {T : Finset (Finset V)} (h : Places x T) (hT : Flat T) :
    3 * T.card ≤ Fintype.card V + (baseGraph T).edgeFinset.card := by
  let m : V → ℕ := fun v => (T.filter fun t => v ∈ t).card
  let W : Finset V := univ.filter fun v => 1 < m v
  have h1 : ∑ v, m v = 3 * T.card := by
    have : ∑ v, m v = ∑ t ∈ T, t.card := by
      simp only [m, card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_filter, card_eq_sum_ones]
      exact sum_congr (by ext; simp) fun _ _ => rfl
    rw [this, sum_congr rfl fun t ht => (h.bases t ht).1, sum_const, smul_eq_mul, mul_comm]
  have h2 : ∀ v, m v ≤ 1 + if 1 < m v then 1 else 0 := by
    intro v
    have : m v ≤ 2 := by
      by_contra hc
      obtain ⟨s, t, u, hs, ht, hu, st, su, tu⟩ := two_lt_card_iff.1 (not_le.1 hc)
      simp only [mem_filter] at hs ht hu
      rcases hT v s hs.1 t ht.1 u hu.1 hs.2 ht.2 hu.2 with e | e | e
      exacts [st e, su e, tu e]
    split_ifs <;> omega
  have h3 : ∑ v, m v ≤ Fintype.card V + W.card := by
    refine (sum_le_sum fun v _ => h2 v).trans_eq ?_
    rw [sum_add_distrib, ← card_filter]; simp [W]
  have h4 : W.card ≤ (baseGraph T).edgeFinset.card := by
    have hr : ∀ v : {v // v ∈ W}, ∃ e : Sym2 {t // t ∈ T},
        e ∈ (baseGraph T).edgeSet ∧ ∀ t ∈ e, v.1 ∈ t.1 := by
      rintro ⟨v, hv⟩
      obtain ⟨s, hs, t, ht, st⟩ := one_lt_card.1 (mem_filter.1 hv).2
      rw [mem_filter] at hs ht
      exact ⟨s(⟨s, hs.1⟩, ⟨t, ht.1⟩), ⟨fun q => st (congrArg Subtype.val q), v, hs.2, ht.2⟩,
        by simp [hs.2, ht.2]⟩
    choose r hr using hr
    rw [← card_attach]
    refine card_le_card_of_injOn r (fun v _ => by simpa using (hr v).1) fun v _ v' _ e => ?_
    have a1 := hr v
    have a2 := hr v'
    rw [← e] at a2
    generalize r v = d at a1 a2
    induction d with
    | _ s t =>
      by_contra hne
      exact a1.1.1 (Subtype.ext (h.share s.2 t.2 (fun q => hne (Subtype.ext q)) (a1.2 s (by simp))
        (a2.2 s (by simp)) (a1.2 t (by simp)) (a2.2 t (by simp))))
  omega

open Classical in
/-- The bases that are not loose are the vertices of the graph of bases with an edge. -/
theorem card_support (T : Finset (Finset V)) :
    Fintype.card (baseGraph T).support + (loose T).card = T.card := by
  have h1 : Fintype.card (baseGraph T).support = (T.filter fun t => t ∉ loose T).card := by
    rw [← Set.toFinset_card]
    refine card_bij (fun t _ => t.1) (fun t ht => ?_) (fun t _ t' _ e => Subtype.ext e) fun t ht => ?_
    · rw [Set.mem_toFinset, mem_support] at ht
      obtain ⟨s, hs, v, h1, h2⟩ := ht
      refine mem_filter.2 ⟨t.2, fun k => ?_⟩
      exact disjoint_left.1 ((mem_filter.1 k).2 s.1 s.2 fun q => hs (Subtype.ext q.symm)) h2 h1
    · rw [mem_filter] at ht
      have : ∃ s ∈ T, s ≠ t ∧ ¬Disjoint s t := by
        by_contra hc
        push Not at hc
        exact ht.2 (mem_filter.2 ⟨ht.1, hc⟩)
      obtain ⟨s, hs, hne, hd⟩ := this
      obtain ⟨v, h1, h2⟩ := not_disjoint_iff.1 hd
      refine ⟨⟨t, ht.1⟩, ?_, rfl⟩
      rw [Set.mem_toFinset, mem_support]
      exact ⟨⟨s, hs⟩, fun q => hne (congrArg Subtype.val q).symm, v, h2, h1⟩
  have h2 : (T.filter fun t => t ∈ loose T) = loose T := by
    ext t; simp only [mem_filter, loose]; tauto
  rw [h1, ← card_filter_add_card_filter_not (s := T) (fun t => t ∈ loose T), h2, add_comm]

/-- **Few loose bases, first bound.**  A flat system of `T` bases on `n` rays with
`3T - n ≥ 10` has at least 9 bases that are not loose. -/
theorem loose_le_of_ten [Fintype V] {x : V → E} {T : Finset (Finset V)} (h : Places x T) (hT : Flat T)
    (hn : Fintype.card V + 10 ≤ 3 * T.card) : (loose T).card + 9 ≤ T.card := by
  classical
  by_contra hc
  have h1 := card_support T
  have h2 := h.count hT
  have h3 := (baseGraph T).card_edgeFinset_induce_support
  refine no_flat_system hT (Or.inl ?_) x h
  refine IsContained.trans (eight_ten ((baseGraph T).induce (baseGraph T).support)
    ((h.noShortRing hT).induce _) (fun w => ?_) (by omega) (by omega)) ⟨Copy.induce _ _⟩
  exact ((Copy.induce (baseGraph T) (baseGraph T).support).degree_le w).trans (h.degree_le hT _)

/-- **Few loose bases, second bound.**  With `3T - n ≥ 12` at least 10 bases are not loose. -/
theorem loose_le_of_twelve [Fintype V] {x : V → E} {T : Finset (Finset V)} (h : Places x T)
    (hT : Flat T) (hn : Fintype.card V + 12 ≤ 3 * T.card) : (loose T).card + 10 ≤ T.card := by
  classical
  by_contra hc
  have h1 := card_support T
  have h2 := h.count hT
  have h3 := (baseGraph T).card_edgeFinset_induce_support
  refine no_flat_system hT (Or.inl ?_) x h
  refine IsContained.trans (nine_twelve ((baseGraph T).induce (baseGraph T).support)
    ((h.noShortRing hT).induce _) (fun w => ?_) (by omega) (by omega)) ⟨Copy.induce _ _⟩
  exact ((Copy.induce (baseGraph T) (baseGraph T).support).degree_le w).trans (h.degree_le hT _)

/-- **At most four loose bases** (math-model 022): 29 rays with 13 bases, 29 or 30 rays with 14. -/
theorem loose_le_four [Fintype V] {x : V → E} {T : Finset (Finset V)} (h : Places x T) (hT : Flat T)
    (hn : (Fintype.card V = 29 ∧ T.card = 13) ∨ (Fintype.card V = 29 ∧ T.card = 14) ∨
      (Fintype.card V = 30 ∧ T.card = 14)) : (loose T).card ≤ 4 := by
  rcases hn with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · have := loose_le_of_ten h hT (by omega); omega
  · have := loose_le_of_twelve h hT (by omega); omega
  · have := loose_le_of_twelve h hT (by omega); omega

end FlatFits
