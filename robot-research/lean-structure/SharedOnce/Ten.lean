import SharedDegree.Main

/-!
# Ten vertices of degree two and three without short cycles

A graph on ten vertices, six of degree three and four of degree two, without triangles and four-cycles, has a perfect matching.
Pure graph theory; the graph is given by its adjacency on a finite set `C`.
-/

open Classical SharedDegree

namespace SharedOnce
variable {W : Type} {H : SimpleGraph W} {C : Finset W}

/-- The neighbours in `C`. -/
noncomputable def nb (H : SimpleGraph W) (C : Finset W) (a : W) : Finset W := C.filter fun b => H.Adj a b

lemma mem_nb {a b : W} : b ∈ nb H C a ↔ b ∈ C ∧ H.Adj a b := Finset.mem_filter

/-- No triangle and no four-cycle in `C`. -/
structure Thin (H : SimpleGraph W) (C : Finset W) : Prop where
  three : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, H.Adj a b → H.Adj b c → H.Adj c a → False
  four : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, ∀ d ∈ C, a ≠ c → b ≠ d → H.Adj a b → H.Adj b c → H.Adj c d → H.Adj d a → False

/-- **The ball of radius two**: `1 + ∑ deg b` over the neighbours `b` of `a`, in every set closed under neighbours. -/
lemma ball (h : Thin H C) {D : Finset W} (hD : D ⊆ C) (cl : ∀ b ∈ D, nb H C b ⊆ D) {a : W} (ha : a ∈ D) :
    1 + ∑ b ∈ nb H C a, (nb H C b).card ≤ D.card := by
  have aC := hD ha
  have e : ∀ b ∈ nb H C a, (nb H C b).card = ((nb H C b).erase a).card + 1 := fun b hb => by
    rw [Finset.card_erase_add_one (mem_nb.2 ⟨aC, (mem_nb.1 hb).2.symm⟩)]
  have dj : Disjoint (nb H C a) ((nb H C a).biUnion fun b => (nb H C b).erase a) := by
    rw [Finset.disjoint_left]
    intro c hc h'
    obtain ⟨b, hb, hc'⟩ := Finset.mem_biUnion.1 h'
    have hc' := mem_nb.1 (Finset.mem_of_mem_erase hc')
    exact h.three a aC b (mem_nb.1 hb).1 c hc'.1 (mem_nb.1 hb).2 hc'.2 (mem_nb.1 hc).2.symm
  have c1 : ((nb H C a).biUnion fun b => (nb H C b).erase a).card = ∑ b ∈ nb H C a, ((nb H C b).erase a).card := by
    refine Finset.card_biUnion fun b hb c hc n => Finset.disjoint_left.2 fun d h1 h2 => ?_
    obtain ⟨da, h1⟩ := Finset.mem_erase.1 h1
    have h2 := Finset.mem_of_mem_erase h2
    have hb := mem_nb.1 hb; have hc := mem_nb.1 hc; have h1 := mem_nb.1 h1; have h2 := mem_nb.1 h2
    exact h.four a aC b hb.1 d h1.1 c hc.1 da.symm n hb.2 h1.2 h2.2.symm hc.2.symm
  have na : a ∉ nb H C a ∪ (nb H C a).biUnion fun b => (nb H C b).erase a := by
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase, mem_nb]
    rintro (h | ⟨b, -, h, -⟩)
    · exact H.loopless.irrefl a h.2
    · exact h rfl
  have sub : insert a (nb H C a ∪ (nb H C a).biUnion fun b => (nb H C b).erase a) ⊆ D := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase] at hz
    rcases hz with rfl | hz | ⟨b, hb, -, hz⟩
    · exact ha
    · exact cl a ha hz
    · exact cl b (cl a ha hb) hz
  have := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem na, Finset.card_union_of_disjoint dj, c1] at this
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  omega

/-- A factor-critical part has one or at least five vertices. -/
lemma part_card (h : Thin H C) {D : Finset W} (hD : D ⊆ C) (od : Odd D.card) (cr : ∀ d ∈ D, Matchable H (D.erase d)) :
    D.card = 1 ∨ 5 ≤ D.card := by
  by_contra hc
  obtain ⟨k, hk⟩ := od
  have h3 : D.card = 3 := by omega
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := Finset.card_eq_three.1 h3
  have adj : ∀ a b c : W, a ≠ b → a ≠ c → b ≠ c → Matchable H (({a, b, c} : Finset W).erase a) → H.Adj b c := by
    intro a b c ab ac bc ⟨m, hm⟩
    obtain ⟨h1, h2, -⟩ := hm b (by simp [ab.symm])
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1.2 with e | e | e
    · exact absurd e h1.1
    · exact absurd e.symm h2.ne
    · rwa [e] at h2
  have h1 := adj a b c ab ac bc (cr a (by simp))
  have h2 := adj b a c ab.symm bc ac (by have := cr b (by simp); rwa [Finset.insert_comm] at this)
  have h3 := adj c a b ac.symm bc.symm ab (by
    have := cr c (by simp); rwa [show ({a, b, c} : Finset W) = {c, a, b} by ext; simp; tauto] at this)
  exact h.three a (hD (by simp)) b (hD (by simp)) c (hD (by simp)) h3 h1 h2.symm

/-- **Ten vertices**: a perfect matching. -/
theorem ten_matchable (h : Thin H C) (h10 : C.card = 10) (d23 : ∀ a ∈ C, (nb H C a).card = 2 ∨ (nb H C a).card = 3)
    (d3 : (C.filter fun a => (nb H C a).card = 3).card = 6) : Matchable H C := by
  obtain ⟨S, P, hP⟩ := exists_decomposition H C
  by_contra hm
  have lt : S.card < P.card := by
    by_contra hle; exact hm (hP.matchable (not_lt.1 hle))
  have par := card_parts hP.toParts hP.cover
  have tot : C.card = S.card + ∑ D ∈ P, D.card := by
    have e : C \ S = P.biUnion id := by
      ext a
      rw [Finset.mem_sdiff, Finset.mem_biUnion]
      exact ⟨fun h => hP.cover a h.1 h.2, fun ⟨D, hD, ha⟩ => Finset.mem_sdiff.1 ((hP.part D hD).1 ha)⟩
    have := Finset.card_sdiff_add_card_eq_card hP.sub
    have c := Finset.card_biUnion (s := P) (t := id) fun D hD D' hD' n =>
      Finset.disjoint_left.2 fun a h1 h2 => n (hP.disj D hD D' hD' a h1 h2)
    simp only [id] at c
    rw [e] at this
    change (P.biUnion id).card = _ at c
    omega
  have sub : ∀ D ∈ P, D ⊆ C := fun D hD a ha => (Finset.mem_sdiff.1 ((hP.part D hD).1 ha)).1
  have sz : ∀ D ∈ P, D.card = 1 ∨ 5 ≤ D.card := fun D hD => part_card h (sub D hD) (hP.part D hD).2 (hP.critical D hD)
  have pos : ∀ D ∈ P, 1 ≤ D.card := fun D hD => by rcases sz D hD with h | h <;> omega
  have deg2 : ∀ a ∈ C, 2 ≤ (nb H C a).card := fun a ha => by rcases d23 a ha with h | h <;> omega
  have deg3 : ∀ a ∈ C, (nb H C a).card ≤ 3 := fun a ha => by rcases d23 a ha with h | h <;> omega
  -- the parts with one vertex and the others
  have split := Finset.sum_filter_add_sum_filter_not P (fun D => D.card = 1) (fun D => D.card)
  have splitc := Finset.card_filter_add_card_filter_not (s := P) (fun D => D.card = 1)
  have s1 : ∑ D ∈ P with D.card = 1, D.card = (P.filter fun D => D.card = 1).card := by
    rw [Finset.card_eq_sum_ones]; exact Finset.sum_congr rfl fun D hD => (Finset.mem_filter.1 hD).2
  have s5 : 5 * (P.filter fun D => ¬D.card = 1).card ≤ ∑ D ∈ P with ¬D.card = 1, D.card := by
    rw [mul_comm, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun D hD => (sz D (Finset.mem_filter.1 hD).1).resolve_left (Finset.mem_filter.1 hD).2
  -- a part with one vertex: all neighbours in `S`
  have inS : ∀ D ∈ P, D.card = 1 → ∃ a ∈ C, D = {a} ∧ nb H C a ⊆ S := by
    intro D hD h1
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
    refine ⟨a, sub _ hD (by simp), rfl, fun b hb => ?_⟩
    obtain ⟨bC, ab⟩ := mem_nb.1 hb
    by_contra bS
    have := hP.closed _ hD a (by simp) b (Finset.mem_sdiff.2 ⟨bC, bS⟩) ab
    exact ab.ne (Finset.mem_singleton.1 this).symm
  have small : S.card ≤ 1 → (P.filter fun D => D.card = 1).card = 0 := by
    intro hS
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro D hD h1
    obtain ⟨a, ha, -, hs⟩ := inS D hD h1
    have := deg2 a ha; have := Finset.card_le_card hs; omega
  have four : S.card ≤ 4 := by omega
  rcases Nat.eq_zero_or_pos S.card with h0 | h0
  · -- `S` empty: a part with a vertex of degree three has seven vertices, another part five
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < (C.filter fun a => (nb H C a).card = 3).card by omega)
    obtain ⟨aC, a3⟩ := Finset.mem_filter.1 ha
    have S0 := Finset.card_eq_zero.1 h0
    obtain ⟨D, hD, aD⟩ := hP.cover a aC (by simp [S0])
    have big := ball h (sub D hD) (fun b hb c hc => hP.closed D hD b hb c (by rw [S0, Finset.sdiff_empty]; exact (mem_nb.1 hc).1) (mem_nb.1 hc).2) aD
    have := Finset.card_nsmul_le_sum (nb H C a) (fun b => (nb H C b).card) 2 fun b hb => deg2 b (mem_nb.1 hb).1
    rw [a3, smul_eq_mul] at this
    have e := Finset.add_sum_erase P (fun D => D.card) hD
    have c := Finset.card_nsmul_le_sum (P.erase D) (fun D => D.card) 5 fun D' hD' => by
      have hD' := Finset.mem_of_mem_erase hD'
      refine (sz D' hD').resolve_left fun h1 => ?_
      have := small (by omega)
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
      exact this hD' h1
    rw [Finset.card_erase_of_mem hD, smul_eq_mul] at c
    omega
  by_cases h1 : S.card = 1
  · have := small (by omega); omega
  by_cases h2 : S.card = 2
  · -- two vertices with both neighbours in `S`: a four-cycle
    have : 1 < (P.filter fun D => D.card = 1).card := by omega
    obtain ⟨D, hD, D', hD', n⟩ := Finset.one_lt_card.1 this
    obtain ⟨hD, c1⟩ := Finset.mem_filter.1 hD
    obtain ⟨hD', c2⟩ := Finset.mem_filter.1 hD'
    obtain ⟨a, aC, rfl, ha⟩ := inS D hD c1
    obtain ⟨b, bC, rfl, hb⟩ := inS D' hD' c2
    have ea := Finset.eq_of_subset_of_card_le ha (by rw [h2]; exact deg2 a aC)
    have eb := Finset.eq_of_subset_of_card_le hb (by rw [h2]; exact deg2 b bC)
    obtain ⟨s, t, st, rfl⟩ := Finset.card_eq_two.1 h2
    have as := mem_nb.1 (show s ∈ nb H C a by rw [ea]; simp)
    have at' := mem_nb.1 (show t ∈ nb H C a by rw [ea]; simp)
    have bs := mem_nb.1 (show s ∈ nb H C b by rw [eb]; simp)
    have bt := mem_nb.1 (show t ∈ nb H C b by rw [eb]; simp)
    exact h.four a aC s as.1 b bC t at'.1 (fun e => n (by rw [e])) st as.2 bs.2.symm bt.2 at'.2.symm
  · -- all parts are single vertices, `S` meets every edge: 26 ≤ 6·4
    have none : (P.filter fun D => ¬D.card = 1).card = 0 := by omega
    have all : ∀ a ∈ C, a ∉ S → nb H C a ⊆ S := by
      intro a aC aS
      obtain ⟨D, hD, aD⟩ := hP.cover a aC aS
      have c1 : D.card = 1 := by
        by_contra hc
        exact Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 none) hD hc
      obtain ⟨b, -, rfl, hb⟩ := inS D hD c1
      rwa [Finset.mem_singleton.1 aD]
    have sum : ∑ a ∈ C, (nb H C a).card = 26 := by
      have e := Finset.sum_filter_add_sum_filter_not C (fun a => (nb H C a).card = 3) (fun a => (nb H C a).card)
      have c := Finset.card_filter_add_card_filter_not (s := C) (fun a => (nb H C a).card = 3)
      rw [Finset.sum_congr rfl fun a ha => (Finset.mem_filter.1 ha).2, Finset.sum_const, d3,
        Finset.sum_congr rfl fun a ha => (d23 a (Finset.mem_filter.1 ha).1).resolve_right (Finset.mem_filter.1 ha).2, Finset.sum_const,
        smul_eq_mul, smul_eq_mul] at e
      omega
    have inn : ∑ a ∈ C \ S, (nb H C a).card ≤ ∑ s ∈ S, (nb H C s).card := by
      have sw := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := C \ S) (t := S) H.Adj
      refine (Finset.sum_le_sum fun a ha => ?_).trans (sw.le.trans (Finset.sum_le_sum fun s hs => ?_))
      · obtain ⟨aC, aS⟩ := Finset.mem_sdiff.1 ha
        exact Finset.card_le_card fun b hb => Finset.mem_filter.2 ⟨all a aC aS hb, (mem_nb.1 hb).2⟩
      · exact Finset.card_le_card fun b hb => mem_nb.2 ⟨(Finset.mem_sdiff.1 (Finset.mem_filter.1 hb).1).1, (Finset.mem_filter.1 hb).2.symm⟩
    have up := Finset.sum_le_card_nsmul S (fun s => (nb H C s).card) 3 fun s hs => deg3 s (hP.sub hs)
    rw [smul_eq_mul] at up
    have := Finset.sum_sdiff hP.sub (f := fun a => (nb H C a).card)
    omega

end SharedOnce
