import SecondSphere.Statement

/-! # Paths, marks, and the selection lemma (052h, section 1) -/

open Classical TriangleRules OddHoles TwoHoles

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace SecondSphere
variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V}

/-- The standing assumptions on the graph: no four-cycle, no pentagon. -/
structure Sys (G : SimpleGraph V) : Prop where
  h4 : NoFourCycle G
  nr : ∀ c, ¬Ring G c

lemma Sys.sq (H : Sys G) {a b c d : V} (ac : G.Adj a c) (bc : G.Adj b c) (ad : G.Adj a d) (bd : G.Adj b d) (ab : a ≠ b) : c = d :=
  H.h4 a b ab c d ac bc ad bd

/-- No pentagon. -/
lemma Sys.pent (H : Sys G) {a b c d e : V} (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e) (h5 : G.Adj e a)
    (n1 : a ≠ c) (n2 : a ≠ d) (n3 : b ≠ d) (n4 : b ≠ e) (n5 : c ≠ e) : False := by
  refine H.nr ![a, b, c, d, e] ⟨?_, fun l => ?_⟩
  · rw [← List.nodup_ofFn]
    simp only [List.ofFn_succ, List.ofFn_zero]
    simp [h1.ne, h2.ne, h3.ne, h4.ne, h5.ne', n1, n2, n3, n4, n5]
  · fin_cases l
    exacts [h1, h2, h3, h4, h5]

/-- The vertices at distance at least three from `x`. -/
noncomputable def fr (G : SimpleGraph V) (x : V) : Finset V := {u | u ≠ x ∧ ¬G.Adj x u ∧ ∀ p, G.Adj x p → ¬G.Adj p u}

lemma mem_fr {u : V} : u ∈ fr G x ↔ u ≠ x ∧ ¬G.Adj x u ∧ ∀ p, G.Adj x p → ¬G.Adj p u := by simp [fr]

/-- `m` is the **mark** of the untouched base `t`. -/
structure Mark (G : SimpleGraph V) (x m : V) (t : Finset V) : Prop where
  un : t ∈ unt G x
  s : m ∈ second G x
  mem : m ∈ t

lemma mem_unt {t : Finset V} : t ∈ unt G x ↔ t ∈ bases G ∧ ∀ u ∈ t, u ≠ x ∧ ¬G.Adj x u := by simp [unt]

lemma sf {m z : V} (hm : m ∈ second G x) (hz : z ∈ fr G x) : m ≠ z := by
  rintro rfl
  obtain ⟨-, -, p, h1, h2⟩ := mem_second.1 hm
  exact (mem_fr.1 hz).2.2 p h1 h2

lemma s_or_f {t : Finset V} (ht : t ∈ unt G x) {u : V} (hu : u ∈ t) : u ∈ second G x ∨ u ∈ fr G x := by
  have h := (mem_unt.1 ht).2 u hu
  by_cases e : ∃ p, G.Adj x p ∧ G.Adj p u
  · exact .inl (mem_second.2 ⟨h.1, h.2, e⟩)
  · push Not at e; exact .inr (mem_fr.2 ⟨h.1, h.2, e⟩)

lemma unt_adj {t : Finset V} (ht : t ∈ unt G x) {u v : V} (hu : u ∈ t) (hv : v ∈ t) (e : u ≠ v) : G.Adj u v := adj_of (mem_unt.1 ht).1 hu hv e

lemma Sys.two (H : Sys G) {t : Finset V} (ht : t ∈ unt G x) {v a b : V} (ha : a ∈ t) (hb : b ∈ t) (hab : a ≠ b)
    (va : G.Adj v a) (vb : G.Adj v b) : v ∈ t := mem_of_two H.h4 (mem_unt.1 ht).1 ha hb hab va vb

lemma Sys.same (H : Sys G) {s t : Finset V} (hs : s ∈ unt G x) (ht : t ∈ unt G x) {a b : V} (hab : a ≠ b)
    (as : a ∈ s) (bs : b ∈ s) (at' : a ∈ t) (bt : b ∈ t) : s = t := base_unique H.h4 (mem_unt.1 hs).1 (mem_unt.1 ht).1 hab as bs at' bt

lemma Sys.mark (H : Sys G) {m m' : V} {t : Finset V} (h : Mark G x m t) (h' : Mark G x m' t) : m = m' :=
  Finset.card_le_one.1 (second_once H.h4 H.nr (mem_unt.1 h.un).1 fun u hu => ((mem_unt.1 h.un).2 u hu).2) m (Finset.mem_filter.2 ⟨h.mem, h.s⟩) m'
    (Finset.mem_filter.2 ⟨h'.mem, h'.s⟩)

/-- The other members of a marked base are farther away and joined to the mark. -/
lemma Sys.rest (H : Sys G) {m u : V} {t : Finset V} (h : Mark G x m t) (hu : u ∈ t) (e : u ≠ m) : u ∈ fr G x ∧ G.Adj m u :=
  ⟨(s_or_f h.un hu).resolve_left fun hs => e (H.mark ⟨h.un, hs, hu⟩ h), unt_adj h.un h.mem hu e.symm⟩

/-- The two other members. -/
lemma Mark.others {m : V} {t : Finset V} (h : Mark G x m t) : ∃ u v, u ≠ v ∧ u ∈ t ∧ v ∈ t ∧ u ≠ m ∧ v ≠ m ∧ ∀ w ∈ t, w = m ∨ w = u ∨ w = v := by
  have hc : (t.erase m).card = 2 := by rw [Finset.card_erase_of_mem h.mem, (mem_bases.1 (mem_unt.1 h.un).1).card_eq]
  obtain ⟨u, v, uv, e⟩ := Finset.card_eq_two.1 hc
  have hu := Finset.mem_erase.1 (show u ∈ t.erase m by rw [e]; simp)
  have hv := Finset.mem_erase.1 (show v ∈ t.erase m by rw [e]; simp)
  refine ⟨u, v, uv, hu.2, hv.2, hu.1, hv.1, fun w hw => ?_⟩
  by_cases hm : w = m
  · exact .inl hm
  · have : w ∈ t.erase m := Finset.mem_erase.2 ⟨hm, hw⟩
    rw [e] at this; right; simpa using this

/-- A farther vertex is not joined to both ends of an edge of the second sphere. -/
lemma Sys.no_third (H : Sys G) {m m' y : V} (hm : m ∈ second G x) (hm' : m' ∈ second G x) (e : G.Adj m m') (hy : y ∈ fr G x)
    (a : G.Adj y m) (b : G.Adj y m') : False := by
  obtain ⟨p, xp, pm, pm'⟩ := parent H.nr hm hm' e
  obtain rfl := H.sq a.symm b.symm pm.symm pm'.symm e.ne
  exact (mem_fr.1 hy).2.1 xp

/-- **One step cannot block both ends of an edge**: the two ends of an edge of the second sphere have no farther neighbours `y, y'` with a common neighbour. -/
lemma Sys.no_edge (H : Sys G) {m m' y y' c : V} (hm : m ∈ second G x) (hm' : m' ∈ second G x) (e : G.Adj m m') (hy : y ∈ fr G x) (hy' : y' ∈ fr G x)
    (a : G.Adj y m) (b : G.Adj y' m') (cy : G.Adj c y) (cy' : G.Adj c y') : False := by
  by_cases yy : y = y'
  · subst yy; exact H.no_third hm hm' e hy a b
  by_cases c1 : c = m
  · subst c1; exact H.no_third hm hm' e hy' cy'.symm b
  by_cases c2 : c = m'
  · subst c2; exact H.no_third hm hm' e hy a cy.symm
  exact H.pent cy a e b.symm cy'.symm c1 c2 (sf hm' hy).symm yy (sf hm hy')

/-- **Three steps exclude two**: on a path `m, a, b, m'` with `m, m'` in the second sphere and `a, b` farther away, `m` and `m'` have no common neighbour. -/
lemma Sys.path3 (H : Sys G) {m m' a b c : V} (hm : m ∈ second G x) (hm' : m' ∈ second G x) (ha : a ∈ fr G x) (hb : b ∈ fr G x) (mm : m ≠ m')
    (h1 : G.Adj m a) (h2 : G.Adj a b) (h3 : G.Adj b m') (n1 : ¬G.Adj m b) (n2 : ¬G.Adj m' a) (cm : G.Adj c m) (cm' : G.Adj c m') : False :=
  H.pent cm h1 h2 h3 cm'.symm (fun e => n2 (e ▸ cm'.symm)) (fun e => n1 (e ▸ cm.symm)) (sf hm hb) mm (sf hm' ha).symm

/-- `m` marks no untouched base. -/
def Free (G : SimpleGraph V) (x m : V) : Prop := ∀ t, ¬Mark G x m t

/-- **The selection lemma.**  Take `x`, a set `Y` of farther vertices without edges between them, and from the second sphere all that is not joined to `Y` (from an
edge only one end).  As there is no colouring, something fails: both ends of an edge are joined to `Y`; or an untouched base contains no member of `Y` and
its mark, if there is one, is joined to `Y`; or both ends of an edge are the marks of bases without a member of `Y`. -/
theorem Sys.repair (H : Sys G) (un : GraphUncolourable G (bases G)) (Y : Finset V) (hY : ∀ y ∈ Y, y ∈ fr G x) (ind : ∀ y ∈ Y, ∀ y' ∈ Y, ¬G.Adj y y') :
    (∃ m m', m ∈ second G x ∧ m' ∈ second G x ∧ G.Adj m m' ∧ (∃ y ∈ Y, G.Adj y m) ∧ ∃ y ∈ Y, G.Adj y m') ∨
    (∃ t ∈ unt G x, (∀ y ∈ Y, y ∉ t) ∧ ∀ m ∈ t, m ∈ second G x → ∃ y ∈ Y, G.Adj y m) ∨
    ∃ m m' t t', Mark G x m t ∧ Mark G x m' t' ∧ G.Adj m m' ∧ ∀ y ∈ Y, y ∉ t ∧ y ∉ t' ∧ ¬G.Adj y m ∧ ¬G.Adj y m' := by
  by_contra hno
  push Not at hno
  obtain ⟨no1, no2, no3⟩ := hno
  let good : V → Prop := fun u => ∃ t, Mark G x u t ∧ ∀ y ∈ Y, y ∉ t
  let key : V → ℕ := fun u => (if good u then 0 else Fintype.card V) + (Fintype.equivFin V u).val
  have kinj : ∀ u w, key u = key w → u = w := by
    intro u w e
    have hu := (Fintype.equivFin V u).2; have hw := (Fintype.equivFin V w).2
    simp only [key] at e
    refine (Fintype.equivFin V).injective (Fin.ext ?_)
    split_ifs at e <;> omega
  have kpref : ∀ u w, good u → ¬good w → key u < key w := by
    intro u w h1 h2
    have hu := (Fintype.equivFin V u).2
    simp only [key]; rw [if_pos h1, if_neg h2]; omega
  obtain ⟨t, ht, hmiss⟩ := un ({x} ∪ {u | u ∈ Y} ∪ {u | u ∈ second G x ∧ (∀ y ∈ Y, ¬G.Adj y u) ∧ ∀ w ∈ second G x, G.Adj u w → (∃ y ∈ Y, G.Adj y w) ∨ key u < key w}) (by
    rintro u ((rfl | hu) | ⟨hu, hu', hu''⟩) w ((rfl | hw) | ⟨hw, hw', hw''⟩) a
    · exact G.loopless.irrefl _ a
    · exact (mem_fr.1 (hY w hw)).2.1 a
    · exact (mem_second.1 hw).2.1 a
    · exact (mem_fr.1 (hY u hu)).2.1 a.symm
    · exact ind u hu w hw a
    · exact hw' u hu a
    · exact (mem_second.1 hu).2.1 a.symm
    · exact hu' w hw a.symm
    · rcases hu'' w hw a with ⟨y, h1, h2⟩ | h
      · exact hw' y h1 h2
      rcases hw'' u hu a.symm with ⟨y, h1, h2⟩ | h'
      · exact hu' y h1 h2
      · omega)
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq, not_or] at hmiss
  by_cases h1 : ∃ p ∈ t, G.Adj x p
  · obtain ⟨p, hp, vp⟩ := h1
    have hc : ((t.erase p)).card = 2 := by rw [Finset.card_erase_of_mem hp, (mem_bases.1 ht).card_eq]
    obtain ⟨u, w, uw, e⟩ := Finset.card_eq_two.1 hc
    have hu := Finset.mem_erase.1 (show u ∈ t.erase p by rw [e]; simp)
    have hw := Finset.mem_erase.1 (show w ∈ t.erase p by rw [e]; simp)
    have sec : ∀ y ∈ t, y ≠ p → y ∈ second G x := fun y hy yp =>
      mem_second.2 ⟨(hmiss y hy).1.1, fun a => (hmiss x (mem_of_two H.h4 ht hp hy yp.symm vp a)).1.1 rfl, p, vp, adj_of ht hp hy yp.symm⟩
    have a := adj_of ht hu.2 hw.2 uw
    have su := sec u hu.2 hu.1
    have sw := sec w hw.2 hw.1
    -- the lower of two unblocked ends is taken
    have take : ∀ u w, u ∈ t → u ∈ second G x → w ∈ second G x → G.Adj u w → (∀ y ∈ Y, ¬G.Adj y u) → ¬((∃ y ∈ Y, G.Adj y w) ∨ key u < key w) := by
      intro u w ut su sw a f h
      exact (hmiss u ut).2 ⟨su, f, fun w' sw' a' => matching H.h4 H.nr su sw sw' a a' ▸ h⟩
    by_cases fu : ∀ y ∈ Y, ¬G.Adj y u
    · have h1 := take u w hu.2 su sw a fu
      push Not at h1
      have h2 := take w u hw.2 sw su a.symm h1.1
      push Not at h2
      exact uw (kinj _ _ (le_antisymm h2.2 h1.2))
    · push Not at fu
      exact take w u hw.2 sw su a.symm (no1 u w su sw a fu) (.inl fu)
  · push Not at h1
    have tu : t ∈ unt G x := mem_unt.2 ⟨ht, fun u hu => ⟨(hmiss u hu).1.1, h1 u hu⟩⟩
    have tY : ∀ y ∈ Y, y ∉ t := fun y hy yt => (hmiss y yt).1.2 hy
    obtain ⟨m, mt, ms, fm⟩ := no2 t tu tY
    have h := (hmiss m mt).2
    simp only [ms, true_and, not_and, not_forall, not_or, not_exists] at h
    obtain ⟨w, sw, a, fw, hk⟩ := h fm
    have gm : good m := ⟨t, ⟨tu, ms, mt⟩, tY⟩
    have gw : good w := by by_contra g; exact hk (kpref m w gm g)
    obtain ⟨t', mt', tY'⟩ := gw
    obtain ⟨y, hy, h⟩ := no3 m w t t' ⟨tu, ms, mt⟩ mt' a
    exact fw y hy (h (tY y hy) (tY' y hy) (fm y hy))

end SecondSphere
