import SecondSphere.Three

/-! # Seven untouched bases, all groups of two bases (052h, section 5) -/

open Classical TriangleRules OddHoles TwoHoles

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace SecondSphere
variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V} {B : Finset V}

/-- The ends of free edges that are joined to an alternative of `T1`, while the other end is joined to one of `T2`. -/
noncomputable def ends (G : SimpleGraph V) (x M1 : V) (T1 : Finset V) (M2 : V) (T2 : Finset V) : Finset V :=
  {m | m ∈ second G x ∧ Free G x m ∧ (∃ z ∈ T1, z ≠ M1 ∧ G.Adj m z) ∧ ∃ m' ∈ second G x, Free G x m' ∧ G.Adj m m' ∧ ∃ z ∈ T2, z ≠ M2 ∧ G.Adj m' z}

/-- One edge excludes at most one of the four combinations. -/
lemma Sys.ends_card (H : Sys G) {M1 M2 : V} {T1 T2 : Finset V} (h1 : Mark G x M1 T1) (h2 : Mark G x M2 T2)
    (all : ∀ z1 ∈ T1, z1 ≠ M1 → ∀ z2 ∈ T2, z2 ≠ M2 → ∃ m m', m ∈ second G x ∧ m' ∈ second G x ∧ G.Adj m m' ∧ Free G x m ∧ Free G x m' ∧ G.Adj m z1 ∧ G.Adj m' z2) :
    4 ≤ (ends G x M1 T1 M2 T2).card := by
  have h : ∀ p : V × V, ∃ m, p ∈ T1.erase M1 ×ˢ T2.erase M2 → ∃ m', m ∈ second G x ∧ m' ∈ second G x ∧ G.Adj m m' ∧ Free G x m ∧ Free G x m' ∧ G.Adj m p.1 ∧ G.Adj m' p.2 := by
    intro p
    by_cases hp : p ∈ T1.erase M1 ×ˢ T2.erase M2
    · have := hp
      simp only [Finset.mem_product, Finset.mem_erase] at this
      obtain ⟨m, m', k⟩ := all p.1 this.1.2 this.1.1 p.2 this.2.2 this.2.1
      exact ⟨m, fun _ => ⟨m', k⟩⟩
    · exact ⟨p.1, fun h => absurd h hp⟩
  choose f hf using h
  have c4 : (T1.erase M1 ×ˢ T2.erase M2).card = 4 := by
    rw [Finset.card_product, Finset.card_erase_of_mem h1.mem, Finset.card_erase_of_mem h2.mem, (mem_bases.1 (mem_unt.1 h1.un).1).card_eq, (mem_bases.1 (mem_unt.1 h2.un).1).card_eq]
  rw [← c4]
  refine Finset.card_le_card_of_injOn f (fun p hp => ?_) fun p hp q hq e => ?_
  · obtain ⟨m', s, s', a, f1, f2, b1, b2⟩ := hf p hp
    have hp := Finset.mem_coe.1 hp
    simp only [Finset.mem_product, Finset.mem_erase] at hp
    simp only [ends, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact ⟨s, f1, ⟨p.1, hp.1.2, hp.1.1, b1⟩, m', s', f2, a, p.2, hp.2.2, hp.2.1, b2⟩
  · obtain ⟨m', s, s', a, f1, f2, b1, b2⟩ := hf p hp
    obtain ⟨n', t, t', c, g1, g2, d1, d2⟩ := hf q hq
    have hp := Finset.mem_coe.1 hp
    have hq := Finset.mem_coe.1 hq
    simp only [Finset.mem_product, Finset.mem_erase] at hp hq
    rw [← e] at c d1
    obtain rfl := matching H.h4 H.nr s s' t' a c
    refine Prod.ext ?_ ?_
    · by_contra ne; exact f1 T1 ⟨h1.un, s, H.two h1.un hp.1.2 hq.1.2 ne b1 d1⟩
    · by_contra ne; exact f2 T2 ⟨h2.un, s', H.two h2.un hp.2.2 hq.2.2 ne b2 d2⟩

/-- The two kinds of ends are different. -/
lemma Sys.ends_disj (H : Sys G) {M1 M2 : V} {T1 T2 : Finset V} (h1 : Mark G x M1 T1) (h2 : Mark G x M2 T2) : Disjoint (ends G x M1 T1 M2 T2) (ends G x M2 T2 M1 T1) := by
  refine Finset.disjoint_left.2 fun m h h' => ?_
  simp only [ends, Finset.mem_filter, Finset.mem_univ, true_and] at h h'
  obtain ⟨s, -, -, m', s', -, a, z2, zT, zM, b⟩ := h
  obtain ⟨-, -, ⟨z2', zT', zM', c⟩, -⟩ := h'
  have f := (H.rest h2 zT zM).1
  have f' := (H.rest h2 zT' zM').1
  by_cases e : z2 = z2'
  · subst e; exact H.no_third s s' a f c.symm b.symm
  · exact sf s f (H.sq a.symm c.symm b (unt_adj h2.un zT' zT (Ne.symm e)) (sf s' f'))

section
variable (H : Sys G) (K : Spec G x B) (r0 : ∀ t ∈ unt G x, t ∉ Rem G x B)
include H K r0

/-- Without remaining bases every mark belongs to a group. -/
lemma group_of {M : V} {T : Finset V} (h : Mark G x M T) (TB : T ≠ B) : ∃ b ∈ B, G.Adj M b := by
  have := r0 T h.un
  rw [mem_Rem] at this; push Not at this
  obtain ⟨m, hm, b, bB, a⟩ := this h.un TB
  exact ⟨b, bB, H.mark hm h ▸ a⟩

/-- **The marks of a group of two bases at a choice `y` are different, and `y` lies in neither base.** -/
lemma Sys.two_marks {y : V} (yB : y ∈ B) (yf : y ∈ fr G x) (g : (grp G x B y).card = 2) : ∃ T1 M1 T2 M2, Mark G x M1 T1 ∧ Mark G x M2 T2 ∧ M1 ≠ M2 ∧ T1 ≠ B ∧ T2 ≠ B ∧
    G.Adj M1 y ∧ G.Adj M2 y ∧ y ∉ T1 ∧ y ∉ T2 ∧ grp G x B y = {T1, T2} := by
  obtain ⟨T2, M2, hM2, T2B, a2, y2⟩ := H.grp_pos K yB yf
  have gT2 : T2 ∈ grp G x B y := mem_grp.2 ⟨hM2.un, T2B, M2, hM2, a2⟩
  have : ¬∀ t ∈ grp G x B y, Mark G x M2 t := fun h =>
    H.cover K (C := x) yB a2 h (fun e => (mem_second.1 hM2.s).1 e.symm) (mem_fr.1 yf).2.1 fun T hT => absurd hT (r0 T (mem_Rem.1 hT).1)
  push Not at this
  obtain ⟨T1, gT1, nM⟩ := this
  obtain ⟨uT1, T1B, M1, hM1, a1⟩ := mem_grp.1 gT1
  have MM : M1 ≠ M2 := fun e => nM (e ▸ hM1)
  have TT : T1 ≠ T2 := fun e => MM (H.mark hM1 (e ▸ hM2))
  have eq : grp G x B y = {T1, T2} := (Finset.eq_of_subset_of_card_le (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption) (by rw [Finset.card_pair TT]; omega)).symm
  refine ⟨T1, M1, T2, M2, hM1, hM2, MM, T1B, T2B, a1, a2, fun y1 => ?_, y2, eq⟩
  -- if `y` covers `T1`, one replacement in `T2` is enough
  obtain ⟨z, -, -, zT, -, zM, -⟩ := hM2.others
  have fz := H.rest hM2 zT zM
  obtain ⟨T, m, hm, d, w, hw, a⟩ := H.star K {y, z} (by simp [yf, fz.1]) (ind2 fun a => y2 (H.two hM2.un hM2.mem zT zM.symm a2.symm a)) (c := M2) (by simp [a2, fz.2])
    (.inl ⟨y, by simp, yB⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hw d
  have TB : T ≠ B := fun e => d.1 (e ▸ yB)
  have ny : ¬G.Adj m y := fun h => by
    have : T ∈ grp G x B y := mem_grp.2 ⟨hm.un, TB, m, hm, h⟩
    rw [eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    exacts [d.1 y1, d.2 zT]
  obtain rfl : w = z := hw.resolve_left fun e => ny (e ▸ a.symm)
  obtain ⟨b, bB, c⟩ := group_of H K r0 hm TB
  exact H.other K (K.nB hM2 T2B) (K.nB hm TB) a2 c yB bB (fun e => ny (e ▸ c)) fz.2 a.symm

/-- **Four free edges**: each combination of alternatives in the two bases blocks both ends of one. -/
lemma Sys.four_edges {y M1 M2 : V} {T1 T2 : Finset V} (yB : y ∈ B) (yf : y ∈ fr G x) (h1 : Mark G x M1 T1) (h2 : Mark G x M2 T2) (MM : M1 ≠ M2) (T1B : T1 ≠ B) (T2B : T2 ≠ B)
    (a1 : G.Adj M1 y) (a2 : G.Adj M2 y) (y1 : y ∉ T1) (y2 : y ∉ T2) (eq : grp G x B y = {T1, T2}) {z1 z2 : V} (zT1 : z1 ∈ T1) (zM1 : z1 ≠ M1) (zT2 : z2 ∈ T2) (zM2 : z2 ≠ M2) :
    ∃ m m', m ∈ second G x ∧ m' ∈ second G x ∧ G.Adj m m' ∧ Free G x m ∧ Free G x m' ∧ G.Adj m z1 ∧ G.Adj m' z2 := by
  have f1 := H.rest h1 zT1 zM1
  have f2 := H.rest h2 zT2 zM2
  have yz1 : y ≠ z1 := fun e => y1 (e ▸ zT1)
  have yz2 : y ≠ z2 := fun e => y2 (e ▸ zT2)
  have n1 : ¬G.Adj y z1 := fun a => y1 (H.two h1.un h1.mem zT1 zM1.symm a1.symm a)
  have n2 : ¬G.Adj y z2 := fun a => y2 (H.two h2.un h2.mem zT2 zM2.symm a2.symm a)
  have n12 : ¬G.Adj z1 z2 := fun a => H.pent f1.2 a f2.2.symm a2 a1.symm (sf h1.s f2.1) MM (sf h2.s f1.1).symm yz1.symm yz2.symm
  -- an end of a blocked edge is no mark
  have fr1 : ∀ {M1 M2 T1 T2 z1 z2 m m'}, Mark G x M1 T1 → Mark G x M2 T2 → M1 ≠ M2 → T1 ≠ B → T2 ≠ B → G.Adj M1 y → G.Adj M2 y → y ∉ T1 → y ∉ T2 → grp G x B y = {T1, T2} →
      z1 ∈ T1 → z1 ≠ M1 → z2 ∈ T2 → z2 ≠ M2 → m ∈ second G x → m' ∈ second G x → G.Adj m m' → G.Adj m z1 → G.Adj m' z2 → Free G x m := by
    intro M1 M2 T1 T2 z1 z2 m m' h1 h2 MM T1B T2B a1 a2 y1 y2 eq zT1 zM1 zT2 zM2 sm sm' e b1 b2 T hm
    have f1 := H.rest h1 zT1 zM1
    have f2 := H.rest h2 zT2 zM2
    have yz1 : y ≠ z1 := fun e => y1 (e ▸ zT1)
    have yz2 : y ≠ z2 := fun e => y2 (e ▸ zT2)
    have key : G.Adj m y → m = M1 := fun a => by by_contra ne; exact yz1 (H.sq a a1 b1 f1.2 ne)
    by_cases TB : T = B
    · subst TB
      have : m = M1 := key (unt_adj hm.un hm.mem yB (sf hm.s yf))
      exact K.nB h1 T1B (this ▸ hm.mem)
    · obtain ⟨b, bB, c⟩ := group_of H K r0 hm TB
      by_cases by' : b = y
      · subst by'
        obtain rfl := key c
        exact H.pent e.symm c a2.symm f2.2 b2.symm (sf sm' yf) (fun e' => H.no_third sm sm' e yf c.symm (e' ▸ a2.symm)) MM (sf sm f2.1) yz2
      · exact H.other K (K.nB h1 T1B) (K.nB hm TB) a1 c yB bB by' f1.2 b1
  rcases K.rep {y, z1, z2} (by simp [yf, f1.1, f2.1]) (ind3 n1 n2 n12) (.inl ⟨y, by simp, yB⟩) with ⟨m, m', sm, sm', e, ⟨z, hz, a⟩, ⟨z', hz', b⟩⟩ | ⟨T, m, hm, d, z, hz, a⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz hz'
    have c1 : ∀ z z', z = y ∨ z = z1 → z' = y ∨ z' = z1 → G.Adj z m → G.Adj z' m' → False := by
      intro z z' h h' a b
      have k : ∀ z, z = y ∨ z = z1 → z ∈ fr G x ∧ G.Adj M1 z := by rintro z (rfl | rfl); exacts [⟨yf, a1⟩, f1]
      exact H.no_edge sm sm' e (k z h).1 (k z' h').1 a b (k z h).2 (k z' h').2
    have c2 : ∀ z z', z = y ∨ z = z2 → z' = y ∨ z' = z2 → G.Adj z m → G.Adj z' m' → False := by
      intro z z' h h' a b
      have k : ∀ z, z = y ∨ z = z2 → z ∈ fr G x ∧ G.Adj M2 z := by rintro z (rfl | rfl); exacts [⟨yf, a2⟩, f2]
      exact H.no_edge sm sm' e (k z h).1 (k z' h').1 a b (k z h).2 (k z' h').2
    have eq' : grp G x B y = {T2, T1} := by rw [eq, Finset.pair_comm]
    have good : ∀ {m m'}, m ∈ second G x → m' ∈ second G x → G.Adj m m' → G.Adj z1 m → G.Adj z2 m' →
        ∃ m m', m ∈ second G x ∧ m' ∈ second G x ∧ G.Adj m m' ∧ Free G x m ∧ Free G x m' ∧ G.Adj m z1 ∧ G.Adj m' z2 := fun {m m'} sm sm' e a b =>
      ⟨m, m', sm, sm', e, fr1 h1 h2 MM T1B T2B a1 a2 y1 y2 eq zT1 zM1 zT2 zM2 sm sm' e a.symm b.symm,
        fr1 h2 h1 MM.symm T2B T1B a2 a1 y2 y1 eq' zT2 zM2 zT1 zM1 sm' sm e.symm b.symm a.symm, a.symm, b.symm⟩
    rcases hz with h | h | h <;> rcases hz' with h' | h' | h'
    · exact (c1 z z' (.inl h) (.inl h') a b).elim
    · exact (c1 z z' (.inl h) (.inr h') a b).elim
    · exact (c2 z z' (.inl h) (.inr h') a b).elim
    · exact (c1 z z' (.inr h) (.inl h') a b).elim
    · exact (c1 z z' (.inr h) (.inr h') a b).elim
    · subst h h'; exact good sm sm' e a b
    · exact (c2 z z' (.inr h) (.inl h') a b).elim
    · subst h h'; exact good sm' sm e.symm b a
    · exact (c2 z z' (.inr h) (.inr h') a b).elim
  · exfalso
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hz d
    have TB : T ≠ B := fun e => d.1 (e ▸ yB)
    have ny : ¬G.Adj m y := fun h => by
      have : T ∈ grp G x B y := mem_grp.2 ⟨hm.un, TB, m, hm, h⟩
      rw [eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      exacts [d.2.1 zT1, d.2.2 zT2]
    obtain ⟨b, bB, c⟩ := group_of H K r0 hm TB
    have by' : b ≠ y := fun e => ny (e ▸ c)
    rcases hz with rfl | rfl | rfl
    · exact ny a.symm
    · exact H.other K (K.nB h1 T1B) (K.nB hm TB) a1 c yB bB by' f1.2 a.symm
    · exact H.other K (K.nB h2 T2B) (K.nB hm TB) a2 c yB bB by' f2.2 a.symm

/-- **All groups of two bases** (section 5): at least 32 vertices. -/
theorem Sys.seven_pairs (g : ∀ b ∈ B, (grp G x B b).card = 2) (hD : (unt G x).card = 7) {y y' b0 : V} (hB : B = {y, y', b0}) (yy : y ≠ y') (yb : y ≠ b0) (yb' : y' ≠ b0)
    (yf : y ∈ fr G x) (yf' : y' ∈ fr G x) : 32 ≤ Fintype.card V ∧ 9 ≤ (nb G x).card + k G x := by
  have yB : y ∈ B := by simp [hB]
  have yB' : y' ∈ B := by simp [hB]
  have m0 : b0 ∈ B := by simp [hB]
  obtain ⟨T1, M1, T2, M2, h1, h2, MM, T1B, T2B, a1, a2, y1, y2, eq⟩ := H.two_marks K r0 yB yf (g y yB)
  obtain ⟨T1', M1', T2', M2', h1', h2', MM', T1B', T2B', a1', a2', -, -, -⟩ := H.two_marks K r0 yB' yf' (g y' yB')
  have eq' : grp G x B y = {T2, T1} := by rw [eq, Finset.pair_comm]
  have e1 := H.ends_card h1 h2 fun z1 zT1 zM1 z2 zT2 zM2 => H.four_edges K r0 yB yf h1 h2 MM T1B T2B a1 a2 y1 y2 eq zT1 zM1 zT2 zM2
  have e2 := H.ends_card h2 h1 fun z2 zT2 zM2 z1 zT1 zM1 => H.four_edges K r0 yB yf h2 h1 MM.symm T2B T1B a2 a1 y2 y1 eq' zT2 zM2 zT1 zM1
  have e3 := Finset.card_union_of_disjoint (H.ends_disj h1 h2)
  have hE : ∀ m ∈ ends G x M1 T1 M2 T2 ∪ ends G x M2 T2 M1 T1, m ∈ second G x ∧ Free G x m := fun m hm => by
    simp only [ends, Finset.mem_union, Finset.mem_filter] at hm; rcases hm with h | h <;> exact ⟨h.2.1, h.2.2.1⟩
  -- the first ends are not joined to each other: the partner of one is of the other kind
  have kk : (ends G x M1 T1 M2 T2).card ≤ k G x := by
    refine H.le_k _ (fun m hm => ?_) fun m hm m' hm' a => ?_
    · simp only [ends, Finset.mem_filter] at hm
      obtain ⟨-, s, -, -, m', s', -, a, -⟩ := hm
      exact ⟨s, m', s', a⟩
    · refine Finset.disjoint_left.1 (H.ends_disj h1 h2) hm' ?_
      simp only [ends, Finset.mem_filter, Finset.mem_univ, true_and] at hm hm' ⊢
      obtain ⟨s, f, z, m1, s1, f1, a1, z1⟩ := hm
      obtain rfl := matching H.h4 H.nr s s1 hm'.1 a1 a
      exact ⟨s1, f1, z1, m, s, f, a.symm, z⟩
  have cr : ∀ {M M' T}, Mark G x M T → T ≠ B → G.Adj M y → G.Adj M' y' → M ≠ M' := fun h tB a a' e => yy (H.uniq K (K.nB h tB) a (e ▸ a') yB yB')
  have c4 : ({M1, M2, M1', M2'} : Finset V).card = 4 := by
    simp [Finset.card_insert_of_notMem, MM, MM', cr h1 T1B a1 a1', cr h1 T1B a1 a2', cr h2 T2B a2 a1', cr h2 T2B a2 a2']
  have m4 : ∀ m ∈ ({M1, M2, M1', M2'} : Finset V), (∃ t, Mark G x m t) ∧ m ∉ B ∧ ∃ y ∈ B, y ∈ fr G x ∧ G.Adj m y := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; rintro m (rfl | rfl | rfl | rfl)
    exacts [⟨⟨_, h1⟩, K.nB h1 T1B, y, yB, yf, a1⟩, ⟨⟨_, h2⟩, K.nB h2 T2B, y, yB, yf, a2⟩, ⟨⟨_, h1'⟩, K.nB h1' T1B', y', yB', yf', a1'⟩, ⟨⟨_, h2'⟩, K.nB h2' T2B', y', yB', yf', a2'⟩]
  -- a base of the group of `b` does not contain `b`, if `b` is a choice
  have notin : ∀ b ∈ B, b ∈ fr G x → ∀ t ∈ grp G x B b, b ∉ t := fun b hb bf t ht => by
    obtain ⟨S1, N1, S2, N2, -, -, -, -, -, -, -, n1, n2, e⟩ := H.two_marks K r0 hb bf (g b hb)
    rw [e] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  have dB : ∀ {M t}, Mark G x M t → t ≠ B → Dis G x B t := fun {M t} h tB z zf zB zt => by
    exact notin z zB zf t (mem_grp.2 ⟨h.un, tB, M, h, (H.rest h zt (sf h.s zf).symm).2⟩) zt
  have dis : ∀ s ∈ unt G x, ∀ t ∈ unt G x, s ≠ t → Dis G x s t := fun s hs t ht ne => by
    by_cases sB : s = B
    · subst sB; obtain ⟨M, h⟩ := K.mkd t ht ne.symm; exact dB h ne.symm
    by_cases tB : t = B
    · subst tB; obtain ⟨M, h⟩ := K.mkd s hs ne; exact (dB h ne).symm
    obtain ⟨M, h⟩ := K.mkd s hs sB
    obtain ⟨N, k⟩ := K.mkd t ht tB
    obtain ⟨b, bB, a⟩ := group_of H K r0 h sB
    obtain ⟨c, cB, d⟩ := group_of H K r0 k tB
    by_cases bc : b = c
    · subst bc
      intro z zf zs zt
      have p := (H.rest h zs (sf h.s zf).symm).2
      have q := (H.rest k zt (sf k.s zf).symm).2
      by_cases MN : M = N
      · subst MN; exact ne (H.same hs ht (sf h.s zf) h.mem zs k.mem zt)
      · obtain rfl := H.sq p q a d MN
        exact notin z bB zf s (mem_grp.2 ⟨hs, sB, M, h, a⟩) zs
    · exact H.dis_grp K h k sB tB bB cB bc a d
  have fc := H.fr_card (B := B) (unt G x) (fun _ h => h) dis
  rcases s_or_f K.un m0 with hs | hf
  · have mb : Mark G x b0 B := ⟨K.un, hs, m0⟩
    have c5 : (insert b0 ({M1, M2, M1', M2'} : Finset V)).card = 5 := by rw [Finset.card_insert_of_notMem (fun h => (m4 b0 h).2.1 m0), c4]
    have tot := H.all_card K.un (insert b0 {M1, M2, M1', M2'}) (insert b0 {M1, M2, M1', M2'}) _
      (fun m hm => by
        rcases Finset.mem_insert.1 hm with rfl | hm
        · exact ⟨hs, y, yB, yf, unt_adj K.un m0 yB yb.symm⟩
        · obtain ⟨⟨t, h⟩, -, k⟩ := m4 m hm; exact ⟨h.s, k⟩)
      (fun m hm => by
        rcases Finset.mem_insert.1 hm with rfl | hm
        · exact ⟨_, mb⟩
        · exact (m4 m hm).1) hE
    have nn := H.nb_card K.un (insert b0 {M1, M2, M1', M2'}) (fun m hm => by
        rcases Finset.mem_insert.1 hm with rfl | hm
        · exact ⟨hs, y, yB, yf, unt_adj K.un m0 yB yb.symm⟩
        · obtain ⟨⟨t, h⟩, -, k⟩ := m4 m hm; exact ⟨h.s, k⟩)
    rw [c5] at tot nn
    constructor <;> omega
  · have fB : ∀ b ∈ B, b ∈ fr G x := by
      rw [hB]; simp only [Finset.mem_insert, Finset.mem_singleton]; rintro b (rfl | rfl | rfl); exacts [yf, yf', hf]
    have tot := H.all_card K.un {M1, M2, M1', M2'} {M1, M2, M1', M2'} _
      (fun m hm => by obtain ⟨⟨t, h⟩, -, k⟩ := m4 m hm; exact ⟨h.s, k⟩) (fun m hm => (m4 m hm).1) hE
    rw [c4] at tot
    have := fc.2 K.un fB
    -- one mark of the third group
    obtain ⟨T3, M3, h3, T3B, a3, -⟩ := H.grp_pos K m0 hf
    have n3 : M3 ∉ ({M1, M2, M1', M2'} : Finset V) := by
      have u := fun {c} (cB : c ∈ B) (a : G.Adj M3 c) => H.uniq K (K.nB h3 T3B) a3 a m0 cB
      simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl | rfl | rfl)
      exacts [yb (u yB a1).symm, yb (u yB a2).symm, yb' (u yB' a1').symm, yb' (u yB' a2').symm]
    have nn := H.nb_card K.un (insert M3 {M1, M2, M1', M2'}) (fun m hm => by
        rcases Finset.mem_insert.1 hm with rfl | hm
        · exact ⟨h3.s, b0, m0, hf, a3⟩
        · obtain ⟨⟨t, h⟩, -, k⟩ := m4 m hm; exact ⟨h.s, k⟩)
    rw [Finset.card_insert_of_notMem n3, c4] at nn
    constructor <;> omega

end

end SecondSphere
