import InteriorChoice.Statement
import StarFilling.Octants
import SixUntouched.Reduce
import LooseFull.Family

/-! # The theorem of 107j -/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul triangle)
open OneCut (RayCritical)
open LooseFull (base_adj base_card base_eq mem_of_two Thin)
open StarFilling (Octant Axes)

namespace InteriorChoice

variable {V : Type} [Fintype V] {x : V → E} {S F : Finset V}

theorem thin (h : IsKS x) : Thin (orthGraph x) := fun _ _ _ _ n a b c d => LooseFull.one_normal h n a b c d

theorem adj_iff {a b : V} (n : a ≠ b) : (orthGraph x).Adj a b ↔ ⟪x a, x b⟫_ℝ = 0 := ⟨fun h => h.2, fun h => ⟨n, h⟩⟩

theorem Family.covered (h : Family x) (v : V) : mul (orthGraph x) v = 1 ∨ mul (orthGraph x) v = 2 := by
  obtain ⟨t, ht, vt⟩ := SixUntouched.covered_of h.crit v
  have : 0 < mul (orthGraph x) v := by rw [LooseFull.mul_eq]; exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, vt⟩⟩
  have := h.le_two v; omega

theorem Family.flat (h : Family x) : LooseFull.Flat x := ⟨h.crit.ks, h.order, h.thirteen, h.covered⟩

/-- Every other base has exactly one member. -/
theorem Choice.one (c : Choice x S F) {t : Finset V} (ht : t ∈ bases (orthGraph x)) {u v : V} (hu : u ∈ S) (hv : v ∈ S) (ut : u ∈ t) (vt : v ∈ t) : u = v := by
  by_contra n; exact c.indep u hu v hv (base_adj ht ut vt n)

/-- Five members in two bases, two in one. -/
theorem Choice.five (c : Choice x S F) (h : Family x) : (S.filter fun s => mul (orthGraph x) s = 2).card = 5 ∧ (S.filter fun s => mul (orthGraph x) s = 1).card = 2 := by
  have e : ((bases (orthGraph x)).erase F) = S.biUnion fun v => (bases (orthGraph x)).filter fun t => v ∈ t := by
    ext t; simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨n, ht⟩
      obtain ⟨v, vS, vt⟩ := c.meets t ht n
      exact ⟨v, vS, ht, vt⟩
    · rintro ⟨v, vS, ht, vt⟩
      exact ⟨fun k => c.misses v vS (k ▸ vt), ht⟩
  have s : ((bases (orthGraph x)).erase F).card = ∑ v ∈ S, mul (orthGraph x) v := by
    rw [e, Finset.card_biUnion fun u hu v hv n => ?_]
    · rfl
    · exact Finset.disjoint_left.2 fun t h1 h2 => n (c.one (Finset.mem_filter.1 h1).1 hu hv (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2)
  rw [Finset.card_erase_of_mem c.base, h.thirteen] at s
  have s' : ∑ v ∈ S, mul (orthGraph x) v = ∑ v ∈ S, (1 + if mul (orthGraph x) v = 2 then 1 else 0) := Finset.sum_congr rfl fun v _ => by rcases h.covered v with k | k <;> simp [k]
  rw [s', Finset.sum_add_distrib, ← Finset.card_eq_sum_ones, ← Finset.card_filter, c.seven] at s
  have p := Finset.card_filter_add_card_filter_not (s := S) (fun v => mul (orthGraph x) v = 2)
  have e2 : (S.filter fun v => ¬mul (orthGraph x) v = 2) = S.filter fun v => mul (orthGraph x) v = 1 := Finset.filter_congr fun v _ => by have := h.covered v; omega
  rw [e2, c.seven] at p
  omega

/-- The frame of a base: an axis and the two others. -/
theorem axes (h : IsKS x) {e f g : V} (hF : {e, f, g} ∈ bases (orthGraph x)) (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g) : Axes x e f g :=
  ⟨⟨h.ne_zero, h.not_parallel⟩, (base_adj hF (by simp) (by simp) ef).2, (base_adj hF (by simp) (by simp) eg).2, (base_adj hF (by simp) (by simp) fg).2⟩

/-- **Both signs occur on sides in each plane**, from the octants of 064p. -/
theorem signs (h : IsKS x) (c : Choice x S F) (b : ∀ s ∈ S, ∃ a ∈ F, (orthGraph x).Adj a s) {e f g : V} (hF : F = {e, f, g}) (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g) {r : ℝ}
    (hr : r = 1 ∨ r = -1) : ∃ s ∈ S, ∃ t ∈ sides x F, s ∈ t ∧ (orthGraph x).Adj e s ∧ 0 < r * (⟪x s, x f⟫_ℝ * ⟪x s, x g⟫_ℝ) := by
  by_contra no
  push Not at no
  have A := axes h (hF ▸ c.base) ef eg fg
  have r2 : r ^ 2 = 1 := by rcases hr with rfl | rfl <;> norm_num
  have one2 : (1 : ℝ) ^ 2 = 1 := by norm_num
  have sym : ∀ {a b : V}, ⟪x a, x b⟫_ℝ = 0 → ⟪x b, x a⟫_ℝ = 0 := fun k => by rw [real_inner_comm]; exact k
  obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, hu, hv, hw⟩ := h.uncolourable (Octant x e f g 1 r) (StarFilling.octant_free A one2 r2)
  have t : ({u, v, w} : Finset V) ∈ bases (orthGraph x) := SimpleGraph.mem_cliqueFinset_iff.2 (SimpleGraph.is3Clique_triple_iff.2 ⟨⟨uv, o1⟩, ⟨uw, o2⟩, ⟨vw, o3⟩⟩)
  have B : Exchange.IsBase x {u, v, w} := SimpleGraph.mem_cliqueFinset_iff.1 t
  have hit : ¬StarFilling.Hits (Octant x e f g 1 r) {u, v, w} := by
    rintro ⟨a, ha, k⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    exacts [hu k, hv k, hw k]
  generalize ({u, v, w} : Finset V) = t₀ at t B hit
  have pf : ∀ a ∈ t₀, ⟪x a, x f⟫_ℝ ≠ 0 := fun a ha k => hit (StarFilling.octant_side A one2 r2 B ha k)
  have pg : ∀ a ∈ t₀, ⟪x a, x g⟫_ℝ ≠ 0 := fun a ha k => hit (by rw [Octant.swap]; exact StarFilling.octant_side A.swap r2 one2 B ha k)
  have dis : Disjoint t₀ F := by
    rw [Finset.disjoint_left]; intro a ha aF
    rw [hF] at aF
    simp only [Finset.mem_insert, Finset.mem_singleton] at aF
    rcases aF with rfl | rfl | rfl
    exacts [pf _ ha A.ef, pg _ ha A.fg, pf _ ha (sym A.fg)]
  have nF : t₀ ≠ F := fun k => by
    rw [k, Finset.disjoint_self_iff_empty, hF] at dis
    exact Finset.insert_ne_empty _ _ dis
  obtain ⟨s, sS, st⟩ := c.meets t₀ t nF
  obtain ⟨a, aF, as⟩ := b s sS
  rw [hF] at aF
  simp only [Finset.mem_insert, Finset.mem_singleton] at aF
  rcases aF with rfl | rfl | rfl
  · have k := no s sS t₀ (Finset.mem_filter.2 ⟨t, dis⟩) st as
    have n : r * (⟪x s, x f⟫_ℝ * ⟪x s, x g⟫_ℝ) ≠ 0 := mul_ne_zero (by rcases hr with rfl | rfl <;> norm_num) (mul_ne_zero (pf s st) (pg s st))
    exact hit (StarFilling.octant_opposite A one2 r2 B st (sym as.2) (by rw [one_mul]; exact lt_of_le_of_ne k n))
  · exact pf s st (sym as.2)
  · exact pg s st (sym as.2)

/-- A ray outside `F` in a coordinate plane blocks one axis only. -/
theorem one_axis (h : IsKS x) (hF : F ∈ bases (orthGraph x)) {a b v : V} (aF : a ∈ F) (bF : b ∈ F) (vF : v ∉ F) (av : (orthGraph x).Adj a v) (bv : (orthGraph x).Adj b v) : a = b := by
  by_contra n; exact vF (mem_of_two (thin h) hF aF bF n av bv)

/-- **A side with a blocker has two interiors.** -/
theorem side_rule (h : IsKS x) (hF : F ∈ bases (orthGraph x)) {t : Finset V} (ht : t ∈ bases (orthGraph x)) (d : Disjoint t F) {a s v : V} (aF : a ∈ F) (st : s ∈ t) (vt : v ∈ t) (n : s ≠ v)
    (as : (orthGraph x).Adj a s) : v ∈ interiors x F := by
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun b bF k => ?_⟩
  have bt : b ∉ t := fun q => Finset.disjoint_left.1 d q bF
  have bv : (orthGraph x).Adj b v := ⟨fun q => bt (q ▸ vt), k⟩
  have sv := base_adj ht st vt n
  by_cases ab : a = b
  · subst ab; exact bt (mem_of_two (thin h) ht st vt n as.symm bv.symm)
  · -- `a`, `b`, `v`, `s` would be a square
    have := thin h a v b s (fun q => Finset.disjoint_left.1 d (q ▸ vt) aF) (base_adj hF aF bF ab) as bv.symm sv.symm
    exact bt (this ▸ st)

/-- **A plane ray that is no axis and no blocker is in old pairs only, and in one base.**  ("No other unselected plane ray would occur in a basis.") -/
theorem mate_rule (h : Family x) (c : Choice x S F) (bl : ∀ s ∈ S, ∃ a ∈ F, (orthGraph x).Adj a s) {m : V} (hm : m ∈ matesOf x S F) :
    (∀ t ∈ bases (orthGraph x), m ∈ t → t ∈ old x F) ∧ mul (orthGraph x) m = 1 := by
  have hK := h.crit.ks
  obtain ⟨-, mF, mS, a, aF, am⟩ := Finset.mem_filter.1 hm
  have H : ∀ t ∈ bases (orthGraph x), m ∈ t → t ∈ old x F := fun t ht mt => by
    have nF : t ≠ F := fun k => mF (k ▸ mt)
    refine Finset.mem_filter.2 ⟨ht, nF, fun d => ?_⟩
    obtain ⟨s, sS, st⟩ := c.meets t ht nF
    obtain ⟨b, bF, bs⟩ := bl s sS
    exact (Finset.mem_filter.1 (side_rule hK c.base ht d bF st mt (fun k => mS (k ▸ sS)) bs)).2 a aF am.2
  refine ⟨H, (h.covered m).resolve_right fun m2 => ?_⟩
  have ax : ∀ t ∈ bases (orthGraph x), m ∈ t → a ∈ t := fun t ht mt => by
    obtain ⟨-, -, d⟩ := Finset.mem_filter.1 (H t ht mt)
    rw [Finset.not_disjoint_iff] at d
    obtain ⟨b, bt, bF⟩ := d
    exact one_axis hK c.base aF bF mF am (base_adj ht bt mt fun k => mF (k ▸ bF)) ▸ bt
  rw [LooseFull.mul_eq] at m2
  obtain ⟨A, B, AB, e⟩ := Finset.card_eq_two.1 m2
  have mA := Finset.mem_filter.1 (e ▸ Finset.mem_insert_self A {B})
  have mB := Finset.mem_filter.1 (e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B))
  exact AB (base_eq (thin hK) mA.1 mB.1 am.ne (ax A mA.1 mA.2) mA.2 (ax B mB.1 mB.2) mB.2)

theorem eq_triple {t : Finset V} (hB : t ∈ bases (orthGraph x)) {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t) : t = {a, b, c} := by
  symm
  refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  · rw [base_card hB, Finset.card_eq_three.2 ⟨a, b, c, ab, ac, bc, rfl⟩]

/-- The third ray of a base. -/
theorem third {t : Finset V} (hB : t ∈ bases (orthGraph x)) {a b : V} (ab : a ≠ b) : ∃ m ∈ t, m ≠ a ∧ m ≠ b := by
  obtain ⟨m, hm, hne⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b}) (t := t) (by rw [Finset.card_pair ab, base_card hB]; norm_num)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
  exact ⟨m, hm, hne⟩

/-- **An old pair**: an axis, a blocker and its mate. -/
theorem old_rule (h : Family x) (c : Choice x S F) (bl : ∀ s ∈ S, ∃ a ∈ F, (orthGraph x).Adj a s) {t : Finset V} (ht : t ∈ old x F) :
    ∃ a ∈ F, ∃ s ∈ S, ∃ m ∈ matesOf x S F, t = {a, s, m} ∧ (orthGraph x).Adj a s ∧ mul (orthGraph x) m = 1 := by
  have hK := h.crit.ks
  obtain ⟨hB, tF, nd⟩ := Finset.mem_filter.1 ht
  rw [Finset.not_disjoint_iff] at nd
  obtain ⟨a, at', aF⟩ := nd
  obtain ⟨s, sS, st⟩ := c.meets t hB tF
  have as' : a ≠ s := fun k => c.misses s sS (k ▸ aF)
  obtain ⟨m, hm, ma, ms⟩ := third hB as'
  have am := base_adj hB at' hm ma.symm
  have mM : m ∈ matesOf x S F := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun k => tF (base_eq (thin hK) hB c.base ma.symm at' hm aF k), fun k => ms (c.one hB k sS hm st), a, aF, am⟩
  exact ⟨a, aF, s, sS, m, mM, eq_triple hB as' ma.symm ms.symm at' st hm, base_adj hB at' st as', (mate_rule h c bl mM).2⟩

/-- An interior is no axis. -/
theorem not_axis (hF : F ∈ bases (orthGraph x)) {v : V} (hv : v ∈ interiors x F) : v ∉ F := fun k => by
  obtain ⟨a, aF, n⟩ := Finset.exists_mem_ne (by rw [base_card hF]; norm_num : 1 < F.card) v
  exact (Finset.mem_filter.1 hv).2 a aF (base_adj hF aF k n).2

/-- **The counts of section 2.** -/
theorem counts (h : Family x) (c : Choice x S F) (bl : ∀ s ∈ S, ∃ a ∈ F, (orthGraph x).Adj a s) :
    (old x F).card = (F.filter fun a => mul (orthGraph x) a = 2).card ∧ (matesOf x S F).card = (old x F).card := by
  have hK := h.crit.ks
  constructor
  · have e : old x F = (F.filter fun a => mul (orthGraph x) a = 2).biUnion fun a => ((bases (orthGraph x)).filter fun t => a ∈ t).erase F := by
      ext t; simp only [old, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_erase, Finset.not_disjoint_iff]
      constructor
      · rintro ⟨hB, n, a, at', aF⟩
        refine ⟨a, ⟨aF, le_antisymm (h.le_two a) ?_⟩, n, hB, at'⟩
        rw [LooseFull.mul_eq]
        exact Finset.one_lt_card.2 ⟨t, Finset.mem_filter.2 ⟨hB, at'⟩, F, Finset.mem_filter.2 ⟨c.base, aF⟩, n⟩
      · rintro ⟨a, ⟨aF, -⟩, n, hB, at'⟩
        exact ⟨hB, n, a, at', aF⟩
    rw [e, Finset.card_biUnion fun a ha b hb n => ?_]
    · rw [Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun a ha => ?_
      obtain ⟨aF, a2⟩ := Finset.mem_filter.1 ha
      rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨c.base, aF⟩), ← LooseFull.mul_eq, a2]
    · refine Finset.disjoint_left.2 fun t h1 h2 => ?_
      obtain ⟨n1, h1⟩ := Finset.mem_erase.1 h1
      obtain ⟨-, h2⟩ := Finset.mem_erase.1 h2
      obtain ⟨hB, a1⟩ := Finset.mem_filter.1 h1
      exact n1 (base_eq (thin hK) hB c.base n a1 (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 hb).1)
  · have ex : ∀ m ∈ matesOf x S F, ∃ t ∈ old x F, m ∈ t := fun m hm => by
      obtain ⟨t, ht, mt⟩ := SixUntouched.covered_of h.crit m
      exact ⟨t, (mate_rule h c bl hm).1 t ht mt, mt⟩
    choose! T hT using ex
    refine Finset.card_bij (fun m _ => T m) (fun m hm => (hT m hm).1) (fun m hm m' hm' k => ?_) fun t ht => ?_
    · obtain ⟨a, aF, s, sS, n, -, e, -⟩ := old_rule h c bl (hT m hm).1
      have q : ∀ p, p ∈ matesOf x S F → p ∈ T m → p = n := fun p hp pt => by
        rw [e] at pt
        simp only [Finset.mem_insert, Finset.mem_singleton] at pt
        obtain ⟨-, pF, pS, -⟩ := Finset.mem_filter.1 hp
        rcases pt with rfl | rfl | rfl
        exacts [absurd aF pF, absurd sS pS, rfl]
      exact (q m hm (hT m hm).2).trans (q m' hm' (by have := (hT m' hm').2; rwa [← k] at this)).symm
    · obtain ⟨a, aF, s, sS, m, hm, e, -, m1⟩ := old_rule h c bl ht
      refine ⟨m, hm, ?_⟩
      have mt : m ∈ t := e ▸ by simp
      rw [LooseFull.mul_eq] at m1
      exact Finset.card_le_one.1 m1.le _ (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (hT m hm).1).1, (hT m hm).2⟩) _ (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ht).1, mt⟩)

/-- The four kinds of rays. -/
theorem kinds (h : IsKS x) (c : Choice x S F) (bl : ∀ s ∈ S, ∃ a ∈ F, (orthGraph x).Adj a s) (P : V → Prop) :
    (Finset.univ.filter P).card = (F.filter P).card + (S.filter P).card + ((matesOf x S F).filter P).card + ((interiors x F).filter P).card := by
  have d1 : Disjoint F S := Finset.disjoint_left.2 fun v a b => c.misses v b a
  have d2 : Disjoint (F ∪ S) (matesOf x S F) := Finset.disjoint_left.2 fun v a b => by
    obtain ⟨-, n1, n2, -⟩ := Finset.mem_filter.1 b
    exact (Finset.mem_union.1 a).elim n1 n2
  have d3 : Disjoint (F ∪ S ∪ matesOf x S F) (interiors x F) := Finset.disjoint_left.2 fun v a b => by
    rcases Finset.mem_union.1 a with a | a
    · rcases Finset.mem_union.1 a with a | a
      · exact not_axis c.base b a
      · obtain ⟨e, eF, es⟩ := bl v a
        exact (Finset.mem_filter.1 b).2 e eF es.2
    · obtain ⟨-, -, -, e, eF, es⟩ := Finset.mem_filter.1 a
      exact (Finset.mem_filter.1 b).2 e eF es.2
  have all : (Finset.univ : Finset V) = F ∪ S ∪ matesOf x S F ∪ interiors x F := by
    symm; rw [Finset.eq_univ_iff_forall]; intro v
    simp only [Finset.mem_union]
    by_cases vF : v ∈ F; · exact Or.inl (Or.inl (Or.inl vF))
    by_cases vS : v ∈ S; · exact Or.inl (Or.inl (Or.inr vS))
    by_cases k : ∃ a ∈ F, (orthGraph x).Adj a v
    · exact Or.inl (Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, vF, vS, k⟩))
    · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a aF q => k ⟨a, aF, fun r => vF (r ▸ aF), q⟩⟩)
  rw [all, Finset.filter_union, Finset.filter_union, Finset.filter_union, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · exact Finset.disjoint_filter_filter d1
  · rw [← Finset.filter_union]; exact Finset.disjoint_filter_filter d2
  · rw [← Finset.filter_union, ← Finset.filter_union]; exact Finset.disjoint_filter_filter d3

/-- **Sections 1 and 2**: if all seven are blockers, everything in `Input` holds. -/
theorem input (h : Family x) (c : Choice x S F) (bl : ∀ s ∈ S, ∃ a ∈ F, (orthGraph x).Adj a s) : Input x S F := by
  have hK := h.crit.ks
  have f5 := c.five h
  obtain ⟨c1, c2⟩ := counts h c bl
  have k1 := kinds hK c bl fun _ => True
  have k2 := kinds hK c bl fun v => mul (orthGraph x) v = 2
  simp only [Finset.filter_true] at k1
  rw [Finset.card_univ, h.order, base_card c.base, c.seven] at k1
  have m0 : (matesOf x S F).filter (fun v => mul (orthGraph x) v = 2) = ∅ := Finset.filter_eq_empty_iff.2 fun v hv => by have := (mate_rule h c bl hv).2; omega
  have t10 : (Finset.univ.filter fun v => mul (orthGraph x) v = 2).card = 10 := by convert h.flat.ten
  have k2' : 10 = (F.filter fun v => mul (orthGraph x) v = 2).card + 5 + ((matesOf x S F).filter fun v => mul (orthGraph x) v = 2).card + ((interiors x F).filter fun v => mul (orthGraph x) v = 2).card := by
    rw [← t10, ← f5.1]; convert k2
  rw [m0, Finset.card_empty] at k2'
  have le : (old x F).card ≤ 3 := by rw [c1, ← base_card c.base]; exact Finset.card_filter_le _ _
  refine ⟨h, c, bl, f5, fun t ht => old_rule h c bl ht, fun t ht => ?_, fun e f g hF ef eg fg r hr => signs hK c bl hF ef eg fg hr, le, by omega, by omega, by omega⟩
  obtain ⟨hB, d⟩ := Finset.mem_filter.1 ht
  have nF : t ≠ F := fun k => by
    rw [k, Finset.disjoint_self_iff_empty] at d
    have := base_card c.base; rw [d] at this; simp at this
  obtain ⟨s, sS, st⟩ := c.meets t hB nF
  obtain ⟨a, aF, as⟩ := bl s sS
  obtain ⟨y, yt, ys⟩ := Finset.exists_mem_ne (by rw [base_card hB]; norm_num : 1 < t.card) s
  obtain ⟨z, zt, zs, zy⟩ := third hB ys.symm
  exact ⟨s, sS, y, side_rule hK c.base hB d aF st yt ys.symm as, z, side_rule hK c.base hB d aF st zt zs.symm as, eq_triple hB ys.symm zs.symm zy.symm st yt zt, ys.symm, zs.symm, zy.symm⟩

/-- **The theorem of 107j**, from the run. -/
theorem hasInterior (R : Run) : HasInterior := by
  intro V _ x h S F c
  by_contra no
  push Not at no
  refine R x S F (input h c fun s sS => ?_)
  obtain ⟨a, aF, k⟩ := no s sS
  exact ⟨a, aF, fun q => c.misses s sS (q ▸ aF), k⟩

/-- **"Conversely"**: with every ray in one or two bases, criticality follows from 087g. -/
theorem family_of_flat (H : LooseFull.ThirteenBases) (h : LooseFull.Flat x) : Family x := ⟨h.critical H, h.order, h.thirteen, fun v => by have := h.once_or_twice v; omega⟩

theorem edgeRule : EdgeRule := by
  intro V _ x h e f g s y z hF hB sy sz yz ef eg fg es int sf sg
  have A := axes h hF ef eg fg
  obtain ⟨k₁, k₂, k₃, h1, h2, h3, i⟩ := A.inner
  have sym : ∀ {a b : V}, ⟪x a, x b⟫_ℝ = 0 → ⟪x b, x a⟫_ℝ = 0 := fun k => by rw [real_inner_comm]; exact k
  have i1 := (base_adj hB (by simp) (by simp) sy).2; have i2 := (base_adj hB (by simp) (by simp) sz).2; have i3 := (base_adj hB (by simp) (by simp) yz).2
  rw [i] at i1 i2 i3
  have s1 := sym es.2
  have inF : s ∉ ({e, f, g} : Finset V) := fun k => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at k
    rcases k with k | k | k
    exacts [es.ne k.symm, sf k, sg k]
  have s2 : ⟪x s, x f⟫_ℝ ≠ 0 := fun k => ef (one_axis h hF (by simp) (by simp) inF es ⟨sf.symm, sym k⟩)
  have s3 : ⟪x s, x g⟫_ℝ ≠ 0 := fun k => eg (one_axis h hF (by simp) (by simp) inF es ⟨sg.symm, sym k⟩)
  have c : ∀ a ∈ ({e, f, g} : Finset V), ⟪x y, x a⟫_ℝ ≠ 0 ∧ ⟪x z, x a⟫_ℝ ≠ 0 := fun a ha => ⟨fun k => (int a ha).1 (sym k), fun k => (int a ha).2 (sym k)⟩
  have ye := (c e (by simp)).1; have yf := (c f (by simp)).1; have yg := (c g (by simp)).1
  have ze := (c e (by simp)).2; have zf := (c f (by simp)).2; have zg := (c g (by simp)).2
  rw [s1] at i1 i2
  generalize ⟪x s, x f⟫_ℝ = p at *; generalize ⟪x s, x g⟫_ℝ = q at *
  generalize ⟪x y, x e⟫_ℝ = y₁ at *; generalize ⟪x y, x f⟫_ℝ = y₂ at *; generalize ⟪x y, x g⟫_ℝ = y₃ at *
  generalize ⟪x z, x e⟫_ℝ = z₁ at *; generalize ⟪x z, x f⟫_ℝ = z₂ at *; generalize ⟪x z, x g⟫_ℝ = z₃ at *
  have neg : ∀ u w : ℝ, k₁ * (0 * 0) + k₂ * (p * u) + k₃ * (q * w) = 0 → w ≠ 0 → (p * q) * (u * w) < 0 := fun u w hu hw => by
    have t : 0 < k₃ * (q * w) ^ 2 := by positivity
    have t' : k₂ * (p * q * (u * w)) = -(k₃ * (q * w) ^ 2) := by linear_combination (q * w) * hu
    by_contra k; push Not at k
    have := mul_nonneg h2.le k; linarith
  have n1 := neg y₂ y₃ (by linarith) yg
  have n2 := neg z₂ z₃ (by linarith) zg
  have bc : 0 < (y₂ * z₂) * (y₃ * z₃) := by
    have t := mul_pos_of_neg_of_neg n1 n2
    have t' : (p * q * (y₂ * y₃)) * (p * q * (z₂ * z₃)) = (p * q) ^ 2 * ((y₂ * z₂) * (y₃ * z₃)) := by ring
    rw [t'] at t
    by_contra k; push Not at k
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (p * q)) k; linarith
  refine ⟨n1, n2, ?_, ?_⟩
  · have t : 0 < k₂ * (y₂ * z₂) ^ 2 := by positivity
    have t2 := mul_pos h3 bc
    have t' : k₁ * ((y₁ * y₂) * (z₁ * z₂)) = -(k₂ * (y₂ * z₂) ^ 2) - k₃ * ((y₂ * z₂) * (y₃ * z₃)) := by linear_combination (y₂ * z₂) * i3
    by_contra k; push Not at k
    have := mul_nonneg h1.le k; linarith
  · have t : 0 < k₃ * (y₃ * z₃) ^ 2 := by positivity
    have t2 := mul_pos h2 bc
    have t' : k₁ * ((y₁ * y₃) * (z₁ * z₃)) = -(k₃ * (y₃ * z₃) ^ 2) - k₂ * ((y₂ * z₂) * (y₃ * z₃)) := by linear_combination (y₃ * z₃) * i3
    by_contra k; push Not at k
    have := mul_nonneg h1.le k; linarith

theorem pairRule : PairRule := by
  intro V _ x h F hF s s' y n a b
  refine ⟨fun hy e eF ⟨h1, h2⟩ => n (thin h e y s s' (fun k => not_axis hF hy (k ▸ eF)) h1 h2 a.symm b.symm), fun y' a' b' => thin h s s' y y' n a a' b b'⟩

end InteriorChoice
