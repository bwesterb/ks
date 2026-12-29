import ThreeLoose.Space
import Exchange.Main

/-! # The structure is forced by the count: 2 n = 5 T + (loose bases) -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies

namespace ThreeLoose

variable {V : Type} [Fintype V]

omit [Fintype V] in
theorem mem_loose {T : Finset (Finset V)} {t : Finset V} :
    t ∈ Exchange.loose T ↔ t ∈ T ∧ ∀ s ∈ T, s ≠ t → Disjoint s t := by
  unfold Exchange.loose; exact Finset.mem_filter

section Count
variable {T : Finset (Finset V)}

/-- The members of `T` through `v`. -/
noncomputable def thr (T : Finset (Finset V)) (v : V) : Finset (Finset V) := T.filter fun t => v ∈ t

/-- The vertices in more than one member of `T`. -/
noncomputable def shared (T : Finset (Finset V)) : Finset V := Finset.univ.filter fun v => 2 ≤ (thr T v).card

/-- Triples that cover all vertices, with `2 n = 5 T + l`, `l` the number of loose ones: a vertex is
in at most two triples, and a triple that is not loose has exactly one shared vertex. -/
theorem count_tight (h3 : ∀ t ∈ T, t.card = 3) (hc : ∀ v, ∃ t ∈ T, v ∈ t)
    (he : 5 * T.card + (Exchange.loose T).card ≤ 2 * Fintype.card V) :
    (∀ v ∈ shared T, (thr T v).card = 2) ∧
      (∀ t ∈ T, t ∉ Exchange.loose T → ∀ v ∈ t, ∀ w ∈ t, v ∈ shared T → w ∈ shared T → v = w) ∧
      (Exchange.loose T).card + 2 * (shared T).card = T.card := by
  set N := T.filter fun t => t ∉ Exchange.loose T with hN
  have hLN : (Exchange.loose T).card + N.card = T.card := by
    have := Finset.card_filter_add_card_filter_not (s := T) (fun t => t ∈ Exchange.loose T)
    rwa [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (fun t ht => (mem_loose.1 ht).1)] at this
  have hpos : ∀ v, 1 ≤ (thr T v).card := fun v => by
    obtain ⟨t, ht, hv⟩ := hc v
    exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hv⟩⟩
  have hsum : ∑ v, (thr T v).card = 3 * T.card := by
    have h2 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (Finset.univ : Finset V))
      (t := T) (fun v t => v ∈ t)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h2
    rw [show ∑ v, (thr T v).card = ∑ v, (T.filter fun t => v ∈ t).card from rfl, h2, mul_comm,
      ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [show (Finset.univ.filter fun v => v ∈ t) = t by ext; simp]
    exact h3 t ht
  -- a triple that is not loose has a shared vertex
  have hsh : ∀ t ∈ N, 1 ≤ (t.filter fun v => v ∈ shared T).card := by
    intro t ht
    obtain ⟨htT, hn⟩ := Finset.mem_filter.1 ht
    have : ∃ s ∈ T, s ≠ t ∧ ¬Disjoint s t := by
      by_contra hno
      push Not at hno
      exact hn (mem_loose.2 ⟨htT, hno⟩)
    obtain ⟨s, hs, hst, hd⟩ := this
    obtain ⟨v, hvs, hvt⟩ := Finset.not_disjoint_iff.1 hd
    refine Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨hvt, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩⟩
    exact Finset.one_lt_card.2 ⟨s, Finset.mem_filter.2 ⟨hs, hvs⟩, t, Finset.mem_filter.2 ⟨htT, hvt⟩, hst⟩
  have hinc : ∑ t ∈ N, (t.filter fun v => v ∈ shared T).card ≤ ∑ v ∈ shared T, (thr T v).card := by
    have h2 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := shared T)
      (t := N) (fun v t => v ∈ t)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h2
    have h4 : ∀ t ∈ N, (t.filter fun v => v ∈ shared T).card =
        ((shared T).filter fun v => v ∈ t).card := fun t _ => by
      congr 1; ext v; simp only [Finset.mem_filter]; exact and_comm
    rw [Finset.sum_congr rfl h4, ← h2]
    exact Finset.sum_le_sum fun v _ => Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  have hs1 : ∑ v ∈ shared T, (thr T v).card + (Fintype.card V - (shared T).card) ≤ 3 * T.card := by
    rw [← hsum, ← Finset.sum_add_sum_compl (shared T), ← Finset.card_compl]
    refine Nat.add_le_add_left ?_ _
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun v _ => hpos v
  have hs2 : 2 * (shared T).card ≤ ∑ v ∈ shared T, (thr T v).card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v hv => (Finset.mem_filter.1 hv).2
  have hN1 : N.card ≤ ∑ t ∈ N, (t.filter fun v => v ∈ shared T).card := by
    rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum hsh
  have hSV := Finset.card_le_univ (shared T)
  have e1 : ∑ v ∈ shared T, (thr T v).card = ∑ v ∈ shared T, 2 := by
    rw [Finset.sum_const, smul_eq_mul]; omega
  have e2 : ∑ t ∈ N, 1 = ∑ t ∈ N, (t.filter fun v => v ∈ shared T).card := by
    rw [← Finset.card_eq_sum_ones]; omega
  refine ⟨fun v hv => ?_, fun t ht hl v hv w hw sv sw => ?_, by omega⟩
  · exact ((Finset.sum_eq_sum_iff_of_le (s := shared T) (f := fun _ => 2)
      (fun v hv => (Finset.mem_filter.1 hv).2)).1 e1.symm v hv).symm
  · have := (Finset.sum_eq_sum_iff_of_le hsh).1 e2 t (Finset.mem_filter.2 ⟨ht, hl⟩)
    exact Finset.card_le_one.1 this.ge v (Finset.mem_filter.2 ⟨hv, sv⟩) w (Finset.mem_filter.2 ⟨hw, sw⟩)

end Count

variable {x : V → E}

omit [Fintype V] in
theorem isBase_of_clique {a b c : V} (h : (orthGraph x).IsNClique 3 {a, b, c}) (ab : a ≠ b)
    (ac : a ≠ c) (bc : b ≠ c) : IsBase x ![a, b, c] := by
  have o : ∀ p ∈ ({a, b, c} : Finset V), ∀ q ∈ ({a, b, c} : Finset V), p ≠ q → Orth x p q :=
    fun p hp q hq hpq => (h.isClique hp hq hpq).2
  have h1 := o a (by simp) b (by simp) ab
  have h2 := o a (by simp) c (by simp) ac
  have h3 := o b (by simp) c (by simp) bc
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | assumption | (apply Orth.symm; assumption)

omit [Fintype V] in
theorem clique_of_isBase (hx : IsRays x) {T : Fin 3 → V} (hT : IsBase x T) :
    (orthGraph x).IsNClique 3 {T 0, T 1, T 2} := by
  have a : ∀ i j, i ≠ j → (orthGraph x).Adj (T i) (T j) := fun i j hij =>
    ⟨hx.ne_of_orth (hT i j hij), hT i j hij⟩
  exact SimpleGraph.is3Clique_iff.2 ⟨_, _, _, a 0 1 (by decide), a 0 2 (by decide), a 1 2 (by decide), rfl⟩

/-- **The structure.**  A smallest system with `n` rays, `T` bases and `l` loose bases, where
`2 n = 5 T + l` (the least number of loose bases that is possible), consists of `l` loose bases and
`(T - l) / 2` bow-ties. -/
theorem pieces_of_count (h : IsSmallestKS x) {l : ℕ}
    (hl : (Exchange.loose ((orthGraph x).cliqueFinset 3)).card = l)
    (he : 5 * ((orthGraph x).cliqueFinset 3).card + l ≤ 2 * Fintype.card V) :
    ∃ (b : ℕ) (L : Fin l → Fin 3 → V) (W : Fin b → Fin 5 → V), Pieces x L W ∧
      l + 2 * b = ((orthGraph x).cliqueFinset 3).card := by
  have hx := h.ks.isRays
  have cl : ∀ {t}, t ∈ (orthGraph x).cliqueFinset 3 ↔ (orthGraph x).IsNClique 3 t :=
    SimpleGraph.mem_cliqueFinset_iff
  set T := (orthGraph x).cliqueFinset 3 with hTdef
  have h3 : ∀ t ∈ T, t.card = 3 := fun t ht => (cl.1 ht).card_eq
  have hc : ∀ v, ∃ t ∈ T, v ∈ t := fun v => by
    obtain ⟨a, b, qa, qb, ab⟩ := h.critical.in_triangle v
    exact ⟨{v, a, b}, tri_of_adj qa qb ab, by simp⟩
  obtain ⟨two, one, tot⟩ := count_tight h3 hc (by rw [hl]; exact he)
  -- the loose bases
  have eL : ∃ e : Fin l ≃ Exchange.loose T, True := ⟨(Finset.equivFinOfCardEq hl).symm, trivial⟩
  obtain ⟨eL, -⟩ := eL
  have hLv : ∀ t : Exchange.loose T, ∃ f : Fin 3 → V, IsBase x f ∧ ∀ v, v ∈ t.1 ↔ ∃ a, v = f a := by
    rintro ⟨t, ht⟩
    have hq := cl.1 (mem_loose.1 ht).1
    obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := Finset.card_eq_three.1 hq.card_eq
    refine ⟨![a, b, c], isBase_of_clique hq ab ac bc, fun v => ?_⟩
    simp [Fin.exists_fin_succ]
  choose fL fLb fLm using hLv
  -- the bow-ties
  obtain ⟨eS, -⟩ : ∃ e : Fin (shared T).card ≃ shared T, True :=
    ⟨(Finset.equivFinOfCardEq rfl).symm, trivial⟩
  have hWv : ∀ c : shared T, ∃ (f : Fin 5 → V) (t : Fin 2 → Finset V), IsBowTie x f ∧ f 0 = c.1 ∧
      (∀ h, t h ∈ T ∧ ∀ v, v ∈ t h ↔ ∃ a, InHalf h a ∧ v = f a) ∧
      ∀ s ∈ T, c.1 ∈ s → ∃ h, s = t h := by
    rintro ⟨c, hcS⟩
    obtain ⟨t, s, hts, e⟩ := Finset.card_eq_two.1 (two c hcS)
    have ht : t ∈ T ∧ c ∈ t := Finset.mem_filter.1 (show t ∈ thr T c by rw [e]; simp)
    have hs : s ∈ T ∧ c ∈ s := Finset.mem_filter.1 (show s ∈ thr T c by rw [e]; simp)
    obtain ⟨a, a', h1, h2, h3', et⟩ := tri_mem (cl.1 ht.1) ht.2
    obtain ⟨b, b', k1, k2, k3, es⟩ := tri_mem (cl.1 hs.1) hs.2
    have tl : t ∉ Exchange.loose T := fun hh =>
      Finset.disjoint_left.1 ((mem_loose.1 hh).2 s hs.1 hts.symm) hs.2 ht.2
    -- only the centre is in both
    have only : ∀ z, z ∈ t → z ∈ s → z = c := by
      intro z hzt hzs
      refine one t ht.1 tl z hzt c ht.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩) hcS
      exact Finset.one_lt_card.2 ⟨t, Finset.mem_filter.2 ⟨ht.1, hzt⟩, s,
        Finset.mem_filter.2 ⟨hs.1, hzs⟩, hts⟩
    have ne : ∀ z ∈ t, ∀ w ∈ s, z ≠ c → z ≠ w := fun z hz w hw hzc hzw =>
      hzc (only z hz (hzw ▸ hw))
    have aT : a ∈ t := by rw [et]; simp
    have aT' : a' ∈ t := by rw [et]; simp
    have bS : b ∈ s := by rw [es]; simp
    have bS' : b' ∈ s := by rw [es]; simp
    refine ⟨![c, a, a', b, b'], ![t, s], ⟨?_, ?_, ?_⟩, rfl, ?_, ?_⟩
    · have n1 := h1.ne
      have n2 := h2.ne
      have n3 := h3'.ne
      have n4 := k1.ne
      have n5 := k2.ne
      have n6 := k3.ne
      have m1 := ne a aT b bS n1.symm
      have m2 := ne a aT b' bS' n1.symm
      have m3 := ne a' aT' b bS n2.symm
      have m4 := ne a' aT' b' bS' n2.symm
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | (exfalso; revert hij; assumption)
        | (exfalso; revert hij; apply Ne.symm; assumption)
    · exact isBase_of_clique (et ▸ cl.1 ht.1) h1.ne h2.ne h3'.ne
    · exact isBase_of_clique (es ▸ cl.1 hs.1) k1.ne k2.ne k3.ne
    · intro k
      fin_cases k
      · refine ⟨ht.1, fun v => ?_⟩
        show v ∈ t ↔ _
        rw [et]
        simp [Fin.exists_fin_succ, InHalf]
      · refine ⟨hs.1, fun v => ?_⟩
        show v ∈ s ↔ _
        rw [es]
        simp [Fin.exists_fin_succ, InHalf]
    · intro r hr hcr
      have : r ∈ thr T c := Finset.mem_filter.2 ⟨hr, hcr⟩
      rw [e, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  choose fW tW fWb fW0 fWt fWa using hWv
  -- a base is loose or half of a bow-tie
  have split : ∀ t ∈ T, (∃ j, t = (eL j).1) ∨ ∃ i k, t = tW (eS i) k := by
    intro t ht
    by_cases hh : t ∈ Exchange.loose T
    · exact Or.inl ⟨eL.symm ⟨t, hh⟩, by simp⟩
    · have : ∃ s ∈ T, s ≠ t ∧ ¬Disjoint s t := by
        by_contra hno
        push Not at hno
        exact hh (mem_loose.2 ⟨ht, hno⟩)
      obtain ⟨s, hs, hst, hd⟩ := this
      obtain ⟨v, hvs, hvt⟩ := Finset.not_disjoint_iff.1 hd
      have hv : v ∈ shared T := Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.one_lt_card.2
        ⟨s, Finset.mem_filter.2 ⟨hs, hvs⟩, t, Finset.mem_filter.2 ⟨ht, hvt⟩, hst⟩⟩
      obtain ⟨k, hk⟩ := fWa ⟨v, hv⟩ t ht hvt
      exact Or.inr ⟨eS.symm ⟨v, hv⟩, k, by simpa using hk⟩
  -- the two halves are not loose
  have nl : ∀ c k, tW c k ∉ Exchange.loose T := by
    intro c k hh
    have h2 := two c.1 c.2
    obtain ⟨s, hs, hst⟩ := Finset.exists_mem_ne (by omega : 1 < (thr T c.1).card) (tW c k)
    have hs' := Finset.mem_filter.1 hs
    exact Finset.disjoint_left.1 ((mem_loose.1 hh).2 s hs'.1 hst) hs'.2
      (((fWt c k).2 _).2 ⟨0, Or.inl rfl, (fW0 c).symm⟩)
  have disj : ∀ (j : Fin l) (t), t ∈ T → t ≠ (eL j).1 → ∀ v ∈ (eL j).1, v ∉ t := fun j t ht hne v hv hvt =>
    Finset.disjoint_left.1 ((mem_loose.1 (eL j).2).2 t ht hne) hvt hv
  have inW : ∀ c a, ∃ k, fW c a ∈ tW c k := fun c a => by
    obtain ⟨k, hk⟩ := exists_half a
    exact ⟨k, ((fWt c k).2 _).2 ⟨a, hk, rfl⟩⟩
  refine ⟨(shared T).card, fun j => fL (eL j), fun i => fW (eS i),
    ⟨fun j => fLb _, fun i => fWb _, ?_, ?_, ?_, ?_, ?_⟩, by rw [← hl]; exact tot⟩
  · intro j k hjk a a' e
    refine disj j (eL k).1 (mem_loose.1 (eL k).2).1
      (fun e' => hjk (eL.injective (Subtype.ext e')).symm) (fL (eL j) a) ((fLm _ _).2 ⟨a, rfl⟩)
      ((fLm _ _).2 ⟨a', e⟩)
  · intro j i a a' e
    obtain ⟨k, hk⟩ := inW (eS i) a'
    refine disj j (tW (eS i) k) (fWt _ k).1 (fun e' => nl (eS i) k (e' ▸ (eL j).2)) (fL (eL j) a)
      ((fLm _ _).2 ⟨a, rfl⟩) (by rw [e]; exact hk)
  · intro i j hij a a' e
    obtain ⟨k, hk⟩ := inW (eS i) a
    obtain ⟨k', hk'⟩ := inW (eS j) a'
    have c1 : (eS i).1 ∈ tW (eS i) k := ((fWt _ k).2 _).2 ⟨0, Or.inl rfl, (fW0 _).symm⟩
    have c2 : (eS j).1 ∈ tW (eS j) k' := ((fWt _ k').2 _).2 ⟨0, Or.inl rfl, (fW0 _).symm⟩
    apply hij
    apply eS.injective
    apply Subtype.ext
    by_cases ht : tW (eS i) k = tW (eS j) k'
    · exact one _ (fWt _ k).1 (nl _ k) _ c1 _ (ht ▸ c2) (eS i).2 (eS j).2
    · have hz : fW (eS i) a ∈ shared T := Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Finset.one_lt_card.2 ⟨_, Finset.mem_filter.2 ⟨(fWt _ k).1, hk⟩, _,
          Finset.mem_filter.2 ⟨(fWt _ k').1, by rw [e]; exact hk'⟩, ht⟩⟩
      have e1 := one _ (fWt _ k).1 (nl _ k) _ hk _ c1 hz (eS i).2
      have e2 := one _ (fWt _ k').1 (nl _ k') _ hk' _ c2 (e ▸ hz) (eS j).2
      rw [← e1, ← e2, e]
  · intro v
    obtain ⟨t, ht, hv⟩ := hc v
    rcases split t ht with ⟨j, rfl⟩ | ⟨i, k, rfl⟩
    · obtain ⟨a, ha⟩ := (fLm _ _).1 hv
      exact Or.inl ⟨j, a, ha⟩
    · obtain ⟨a, -, ha⟩ := ((fWt _ k).2 _).1 hv
      exact Or.inr ⟨i, a, ha⟩
  · intro B hB
    have hm : ∀ a, B a ∈ ({B 0, B 1, B 2} : Finset V) := by
      intro a; fin_cases a <;> simp
    rcases split _ (cl.2 (clique_of_isBase hx hB)) with ⟨j, e⟩ | ⟨i, k, e⟩
    · exact Or.inl ⟨j, fun a => (fLm _ _).1 (e ▸ hm a)⟩
    · exact Or.inr ⟨i, k, fun a => ((fWt _ k).2 _).1 (e ▸ hm a)⟩

end ThreeLoose
