import SelectionCode.Flat

/-!
# Short relations of a flat list with girth five (082b, section 4)

`square_bound`: `(2e)² ≤ s² (s - 1)` for `s` bases with `e` common rays, by counting pairs: any two of the bases have at most one common neighbour, and none if they meet.
-/

namespace SelectionCode

open Classical Module TriangleRules

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)}

omit [Fintype V] in
lemma flat_three (hF : FlatBudget.Flat T) {v : V} {r s t : Finset V} (hr : r ∈ T) (hs : s ∈ T) (ht : t ∈ T) (vr : v ∈ r) (vs : v ∈ s) (vt : v ∈ t) (rs : r ≠ s) (st : s ≠ t) (rt : r ≠ t) :
    False := by
  have h : 2 < (NoFourfold.through T v).card := Finset.two_lt_card.2 ⟨r, by simp [NoFourfold.through, *], s, by simp [NoFourfold.through, *], t, by simp [NoFourfold.through, *], rs, rt, st⟩
  have := hF v
  omega

/-- The rays in an odd number of the bases `S`. -/
noncomputable def bd (S : Finset (Finset V)) : Finset V := {v | Odds S v}
/-- The rays in two of the bases `S`. -/
noncomputable def both (S : Finset (Finset V)) : Finset V := {v | {t ∈ S | v ∈ t}.card = 2}

lemma count_le (hF : FlatBudget.Flat T) {S : Finset (Finset V)} (hS : S ⊆ T) (v : V) : {t ∈ S | v ∈ t}.card ≤ 2 := by
  refine le_trans (Finset.card_le_card fun t ht => ?_) (hF v)
  rw [Finset.mem_filter] at ht
  simp [NoFourfold.through, hS ht.1, ht.2]

/-- `3 s = |boundary| + 2 e`. -/
lemma bd_count (hT : Tri G T) (hF : FlatBudget.Flat T) {S : Finset (Finset V)} (hS : S ⊆ T) : (bd S).card + 2 * (both S).card = 3 * S.card := by
  have h : ∑ t ∈ S, t.card = ∑ v, {t ∈ S | v ∈ t}.card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => by simp
  rw [Finset.sum_congr rfl fun t ht => (hT t (hS ht)).card_eq, Finset.sum_const, smul_eq_mul] at h
  rw [mul_comm 3, h, bd, both, Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := count_le hF hS v
  unfold Odds
  generalize {t ∈ S | v ∈ t}.card = m at *
  interval_cases m <;> simp <;> decide

/-- **Counting pairs**: the square bound for the number of common rays of `s` bases. -/
theorem square_bound (hF : FlatBudget.Flat T) (hg : Girth5 T) {S : Finset (Finset V)} (hS : S ⊆ T) : (2 * (both S).card) ^ 2 + S.card ^ 2 ≤ S.card ^ 3 := by
  -- the other base at a common ray
  have ot : ∀ (t : Finset V) (v : V), ∃ s, t ∈ S → v ∈ t → v ∈ both S → s ∈ S ∧ s ≠ t ∧ v ∈ s := by
    intro t v
    by_cases h : t ∈ S ∧ v ∈ t ∧ v ∈ both S
    · obtain ⟨h1, h2, h3⟩ := h
      have c : {t ∈ S | v ∈ t}.card = 2 := (Finset.mem_filter.1 h3).2
      obtain ⟨s, hs, st⟩ := Finset.exists_mem_ne (by omega : 1 < {t ∈ S | v ∈ t}.card) t
      rw [Finset.mem_filter] at hs
      exact ⟨s, fun _ _ _ => ⟨hs.1, st, hs.2⟩⟩
    · exact ⟨∅, fun h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim⟩
  choose o ho using ot
  let D : Finset V → Finset V := fun t => {v ∈ t | v ∈ both S}
  have hD : ∀ {t v}, v ∈ D t ↔ v ∈ t ∧ v ∈ both S := fun {t v} => Finset.mem_filter
  have sumD : ∑ t ∈ S, (D t).card = 2 * (both S).card := by
    have : ∀ t ∈ S, (D t).card = ∑ v ∈ both S, if v ∈ t then 1 else 0 := fun t _ => by
      rw [← Finset.card_filter]; congr 1; ext v; rw [hD, Finset.mem_filter]; tauto
    rw [Finset.sum_congr rfl this, Finset.sum_comm, Finset.sum_congr rfl (g := fun _ => 2), Finset.sum_const, smul_eq_mul, mul_comm]
    intro v hv
    rw [← Finset.card_filter]; exact (Finset.mem_filter.1 hv).2
  -- pairs of common rays of a base go to pairs of bases
  have sq : ∑ t ∈ S, (D t).card ^ 2 ≤ S.offDiag.card := by
    have e : ∑ t ∈ S, (D t).card ^ 2 = (S.sigma fun t => D t ×ˢ D t).card := by rw [Finset.card_sigma]; exact Finset.sum_congr rfl fun t _ => by rw [Finset.card_product, sq]
    rw [e]
    have flat : ∀ {v : V} {r s t : Finset V}, r ∈ S → s ∈ S → t ∈ S → v ∈ r → v ∈ s → v ∈ t → r ≠ s → s ≠ t → r ≠ t → False := fun h1 h2 h3 => flat_three hF (hS h1) (hS h2) (hS h3)
    have lin : ∀ {s t : Finset V} {a b : V}, s ∈ S → t ∈ S → a ∈ s → b ∈ s → a ∈ t → b ∈ t → s ≠ t → a = b := fun h1 h2 a1 b1 a2 b2 n => hg.linear _ (hS h1) _ (hS h2) _ a1 _ b1 a2 b2 n
    refine Finset.card_le_card_of_injOn (fun q : (_ : Finset V) × V × V => if q.2.1 = q.2.2 then (q.1, o q.1 q.2.1) else (o q.1 q.2.1, o q.1 q.2.2)) ?_ ?_
    · rintro ⟨t, a, b⟩ h
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_product, hD] at h
      obtain ⟨tS, ⟨a1, a2⟩, b1, b2⟩ := h
      obtain ⟨p1, p2, p3⟩ := ho t a tS a1 a2
      obtain ⟨q1, q2, q3⟩ := ho t b tS b1 b2
      rw [Finset.mem_coe]
      by_cases ab : a = b
      · simp only [ab, if_true, Finset.mem_offDiag]; exact ⟨tS, q1, q2.symm⟩
      · simp only [ab, if_false, Finset.mem_offDiag]
        exact ⟨p1, q1, fun e => ab (lin tS p1 a1 b1 p3 (e ▸ q3) p2.symm)⟩
    · rintro ⟨t, a, b⟩ h ⟨t', a', b'⟩ h' e
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_product, hD] at h h'
      obtain ⟨tS, ⟨a1, a2⟩, b1, b2⟩ := h
      obtain ⟨tS', ⟨a1', a2'⟩, b1', b2'⟩ := h'
      obtain ⟨p1, p2, p3⟩ := ho t a tS a1 a2
      obtain ⟨q1, q2, q3⟩ := ho t b tS b1 b2
      obtain ⟨p1', p2', p3'⟩ := ho t' a' tS' a1' a2'
      obtain ⟨q1', q2', q3'⟩ := ho t' b' tS' b1' b2'
      -- a triangle of bases
      have tri : ∀ {r s u : Finset V} {a b c : V}, r ∈ S → s ∈ S → u ∈ S → a ∈ r → a ∈ s → b ∈ s → b ∈ u → c ∈ u → c ∈ r → r ≠ s → s ≠ u → u ≠ r → False := by
        intro r s u a b c hr hs hu a1 a2 b1 b2 c1 c2 n1 n2 n3
        have := hg.three r (hS hr) s (hS hs) u (hS hu) a b c a1 a2 b1 b2 c1 c2 n1 n2 n3
        subst this
        exact flat hr hs hu a1 a2 b2 n1 n2 n3.symm
      by_cases ab : a = b <;> by_cases ab' : a' = b' <;> simp only [ab, ab', if_true, if_false, Prod.mk.injEq] at e
      · subst ab; subst ab'
        obtain ⟨rfl, e2⟩ := e
        have := lin tS p1 a1 a1' p3 (e2 ▸ p3') p2.symm
        subst this; rfl
      · subst ab
        obtain ⟨e1, e2⟩ := e
        exact (tri tS' tS p1 a1' (e1 ▸ p3') a1 p3 (e2 ▸ q3') b1' (by rw [e1]; exact p2'.symm) p2.symm (by rw [e2]; exact q2')).elim
      · subst ab'
        obtain ⟨e1, e2⟩ := e
        exact (tri tS tS' p1' a1 (e1 ▸ p3) a1' p3' (e2 ▸ q3) b1 (by rw [← e1]; exact p2.symm) p2'.symm (by rw [← e2]; exact q2)).elim
      · obtain ⟨e1, e2⟩ := e
        rw [← e1] at p1' p2' p3'
        rw [← e2] at q1' q2' q3'
        by_cases tt : t = t'
        · subst tt
          have h1 := lin tS p1 a1 a1' p3 p3' p2.symm
          have h2 := lin tS q1 b1 b1' q3 q3' q2.symm
          subst h1; subst h2; rfl
        · have n1 : a ≠ a' := fun h => flat tS p1 tS' a1 p3 (h ▸ a1') p2.symm p2' tt
          have n2 : b' ≠ b := fun h => flat tS q1 tS' b1 q3 (h ▸ b1') q2.symm q2' tt
          rcases hg.four t (hS tS) _ (hS p1) t' (hS tS') _ (hS q1) a a' b' b a1 p3 p3' a1' b1' q3' q3 b1 n1 ab' n2 (Ne.symm ab) with h | h
          · exact (flat tS p1 tS' a1 p3 (h ▸ b1') p2.symm p2' tt).elim
          · exact (flat tS p1 tS' (h ▸ b1) p3' a1' p2.symm p2' tt).elim
  have cs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℕ)) fun t => (D t).card
  simp only [one_mul, one_pow, Finset.sum_const, smul_eq_mul, mul_one, sumD] at cs
  rw [Finset.offDiag_card] at sq
  have : S.card ≤ S.card * S.card := Nat.le_mul_self _
  have h2 : ∑ t ∈ S, (D t).card ^ 2 + S.card ≤ S.card * S.card := by omega
  nlinarith

lemma both_shared {S : Finset (Finset V)} (hS : S ⊆ T) : both S ⊆ shared T := fun v hv => by
  have := (Finset.mem_filter.1 hv).2
  simp only [shared, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← this]
  exact Finset.card_le_card fun t ht => by rw [Finset.mem_filter] at ht; exact Finset.mem_filter.2 ⟨hS ht.1, ht.2⟩

/-- **At most seven shared rays: a relation with at most four rays comes from one or two bases.** -/
theorem short_card (hT : Tri G T) (hF : FlatBudget.Flat T) (hg : Girth5 T) (h7 : (shared T).card ≤ 7) {S : Finset (Finset V)} (hS : S ⊆ T) (h4 : (bd S).card ≤ 4) : S.card ≤ 2 := by
  have h1 := bd_count hT hF hS
  have h2 := square_bound hF hg hS
  have h3 := (Finset.card_le_card (both_shared hS)).trans h7
  generalize S.card = s at *
  generalize (both S).card = e at *
  generalize (bd S).card = b at *
  by_contra h
  have : s ≤ 6 := by omega
  interval_cases s <;> interval_cases e <;> omega

omit [Fintype V] in
lemma filter_pair {s t : Finset V} (st : s ≠ t) (v : V) : ({u ∈ ({s, t} : Finset (Finset V)) | v ∈ u}).card = (if v ∈ s then 1 else 0) + if v ∈ t then 1 else 0 := by
  rw [Finset.card_filter, Finset.sum_pair st]

/-- **The short relations**: the three rays of a base, or the four other rays of two bases with a common ray. -/
theorem short_relation (hT : Tri G T) (hF : FlatBudget.Flat T) (hg : Girth5 T) (h7 : (shared T).card ≤ 7) {S : Finset (Finset V)} (hS : S ⊆ T) (hne : S.Nonempty) (h4 : (bd S).card ≤ 4) :
    (∃ t ∈ T, bd S = t) ∨ ∃ s ∈ T, ∃ t ∈ T, s ≠ t ∧ ∃ x, x ∈ s ∧ x ∈ t ∧ bd S = (s ∪ t).erase x ∧ (bd S).card = 4 := by
  have h2 := short_card hT hF hg h7 hS h4
  have h0 := hne.card_pos
  have h1 := bd_count hT hF hS
  obtain h | h : S.card = 1 ∨ S.card = 2 := by omega
  · obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 h
    refine Or.inl ⟨t, hS (by simp), ?_⟩
    ext v; simp only [bd, Odds, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_filter, Finset.sum_singleton]
    by_cases hv : v ∈ t <;> simp [hv]
  · obtain ⟨s, t, st, rfl⟩ := Finset.card_eq_two.1 h
    have sT : s ∈ T := hS (by simp)
    have tT : t ∈ T := hS (by simp)
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < (both ({s, t} : Finset (Finset V))).card by omega)
    have hb : ∀ v, v ∈ both ({s, t} : Finset (Finset V)) ↔ v ∈ s ∧ v ∈ t := fun v => by
      simp only [both, Finset.mem_filter, Finset.mem_univ, true_and, filter_pair st]
      by_cases a : v ∈ s <;> by_cases b : v ∈ t <;> simp [a, b]
    obtain ⟨xs, xt⟩ := (hb x).1 hx
    have one : both ({s, t} : Finset (Finset V)) = {x} := by
      ext v; rw [hb, Finset.mem_singleton]
      exact ⟨fun h => hg.linear s sT t tT v h.1 x xs h.2 xt st, fun h => h ▸ ⟨xs, xt⟩⟩
    rw [one, Finset.card_singleton, h] at h1
    refine Or.inr ⟨s, sT, t, tT, st, x, xs, xt, ?_, by omega⟩
    ext v
    have : v ∈ s ∧ v ∈ t ↔ v = x := by rw [← hb, one, Finset.mem_singleton]
    simp only [bd, Odds, Finset.mem_filter, Finset.mem_univ, true_and, filter_pair st, Finset.mem_erase, Finset.mem_union]
    by_cases a : v ∈ s <;> by_cases b : v ∈ t <;> simp [a, b] at this ⊢ <;> first | exact this | (rw [iff_false_right (not_not.2 this)]; decide)

/-- The bases with coefficient one. -/
noncomputable def supp (f : {t // t ∈ T} → F2) : Finset (Finset V) := {t ∈ T | ∃ h : t ∈ T, f ⟨t, h⟩ = 1}

omit [Fintype V] in
lemma comb_supp (f : {t // t ∈ T} → F2) (v : V) : comb T f v = if Odds (supp f) v then 1 else 0 := by
  rw [← sum_odd]
  change ∑ t : {t // t ∈ T}, f t * row t.1 v = _
  rw [supp, Finset.sum_filter, ← Finset.sum_attach T, Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun t _ => ?_
  rcases f2_cases (f t) with h0 | h1
  · rw [h0, zero_mul, if_neg]; rintro ⟨h', e⟩; rw [h0] at e; exact absurd e (by decide)
  · rw [h1, one_mul, if_pos ⟨t.2, h1⟩]

/-- The rays where a word is one. -/
noncomputable def on (g : V → F2) : Finset V := {v | g v = 1}

/-- A combination of bases is the boundary of a list of bases. -/
lemma exists_bd {g : V → F2} (hg : g ∈ LinearMap.range (comb T)) : ∃ S ⊆ T, on g = bd S ∧ (g ≠ 0 → S.Nonempty) := by
  obtain ⟨f, rfl⟩ := hg
  refine ⟨supp f, Finset.filter_subset _ _, ?_, fun h => ?_⟩
  · ext v
    simp only [on, bd, Finset.mem_filter, Finset.mem_univ, true_and, comb_supp]
    by_cases h : Odds (supp f) v <;> simp [h]
  · by_contra n
    rw [Finset.not_nonempty_iff_eq_empty] at n
    exact h (funext fun v => by rw [comb_supp, n]; simp [Odds])

lemma on_nonempty {g : V → F2} (h : g ≠ 0) : (on g).Nonempty := by
  by_contra n
  rw [Finset.not_nonempty_iff_eq_empty] at n
  refine h (funext fun v => ?_)
  rcases f2_cases (g v) with h0 | h1
  · exact h0
  · exact absurd (n ▸ (by simp [on, h1] : v ∈ on g)) (Finset.notMem_empty v)

/-- **The bases are independent.** -/
theorem independent_of_girth (hT : Tri G T) (hF : FlatBudget.Flat T) (hg : Girth5 T) (h7 : (shared T).card ≤ 7) : Independent T := by
  rw [independent_iff, injective_iff_map_eq_zero]
  intro f hf
  by_contra n
  have hs : supp f ⊆ T := Finset.filter_subset _ _
  have ne : (supp f).Nonempty := by
    by_contra c
    rw [Finset.not_nonempty_iff_eq_empty] at c
    refine n (funext fun t => ?_)
    rcases f2_cases (f t) with h0 | h1
    · exact h0
    · have m : t.1 ∈ supp f := Finset.mem_filter.2 ⟨t.2, t.2, h1⟩
      rw [c] at m; exact absurd m (Finset.notMem_empty _)
  have b0 : bd (supp f) = ∅ := by
    ext v
    have := congrFun hf v
    rw [comb_supp] at this
    simp only [bd, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro h; rw [if_pos h] at this; exact one_ne_zero this
  rcases short_relation hT hF hg h7 hs ne (by rw [b0]; simp) with ⟨t, ht, e⟩ | ⟨s, -, t, -, -, x, -, -, -, e⟩
  · have := (hT t ht).card_eq; rw [← e, b0] at this; simp at this
  · rw [b0] at e; simp at e

/-- **The multigraph `K` is connected.** -/
theorem connected_of_girth (hT : Tri G T) (hF : FlatBudget.Flat T) (hg : Girth5 T) (h7 : (shared T).card ≤ 7) (hc : ∀ v, 1 ≤ (thr T v).card) : comps T ∅ = 1 := by
  have := dim_comps hF hc
  have := dim_code_independent (independent_of_girth hT hF hg h7)
  omega

/-! ### Two-dimensional spaces of relations -/

/-- Two different nonzero members of a space of dimension at least two. -/
lemma two_dim (D : Submodule F2 (V → F2)) (h : 2 ≤ finrank F2 D) : ∃ g₁ ∈ D, ∃ g₂ ∈ D, g₁ ≠ 0 ∧ g₂ ≠ 0 ∧ g₁ + g₂ ≠ 0 := by
  obtain ⟨g, hg, g0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := D) (fun e => by rw [e, finrank_bot] at h; omega)
  have : ¬D ≤ Submodule.span F2 {g} := fun le => by
    have h1 := Submodule.finrank_mono le
    have h2 : finrank F2 (Submodule.span F2 {g}) ≤ 1 := by simpa using finrank_span_le_card (R := F2) ({g} : Set (V → F2))
    omega
  obtain ⟨g', hg', n⟩ := Set.not_subset.1 this
  refine ⟨g, hg, g', hg', g0, fun e => n (e ▸ Submodule.zero_mem _), fun e => n ?_⟩
  have z : ∀ a b : F2, a + b = 0 → b = a := by decide
  rw [show g' = g from funext fun v => z _ _ (congrFun e v)]
  exact Submodule.mem_span_singleton_self g

/-- `|on g₁| + |on g₂| + |on (g₁ + g₂)| = 2 |on g₁ ∪ on g₂|`. -/
lemma on_add (g₁ g₂ : V → F2) : (on g₁).card + (on g₂).card + (on (g₁ + g₂)).card = 2 * (on g₁ ∪ on g₂).card := by
  have : on g₁ ∪ on g₂ = ({v | g₁ v = 1 ∨ g₂ v = 1} : Finset V) := by ext v; simp [on]
  rw [this]
  simp only [on, Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Pi.add_apply]
  rcases f2_cases (g₁ v) with h | h <;> rcases f2_cases (g₂ v) with h' | h' <;> rw [h, h'] <;> simp <;> decide

end SelectionCode
