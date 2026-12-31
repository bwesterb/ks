import EightOutsiders.Reduce
import BowTies.Main

/-! # Eight outsiders require at most two omissions: proofs -/

open Classical
open scoped InnerProductSpace
open TriangleRules

namespace EightOutsiders

lemma Good.mono {s t : ℕ} {adj mr : ℕ → ℕ → Prop} (h : Good s adj mr) (hst : s ≤ t) : Good t adj mr := by
  obtain ⟨S, h1, h2⟩ := h
  exact ⟨S, h1.trans hst, h2⟩

lemma tab_zero {r : ℕ → ℕ → Prop} : Tab r 0 := by intro i j _ h; rw [bit_eq] at h; simp at h

lemma known_zero {r : ℕ → ℕ → Prop} {M : ℕ} : Known r M 0 := by intro i j h; simp at h

/-- Number of vertices of a table. -/
lemma bit_lt {A i j : ℕ} (hA : A < 2 ^ 64) (h : bit A i j = true) : i < 8 := by
  by_contra hc
  rw [bit_eq, Nat.testBit_lt_two_pow (lt_of_lt_of_le hA (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
  cases h

section
variable {V : Type} {G : SimpleGraph V} {Q : Set V}

/-- Three outsiders that are pairwise joined. -/
def Tri (G : SimpleGraph V) (Q : Set V) (a b c : ↥Qᶜ) : Prop := oadj G Q a b ∧ oadj G Q a c ∧ oadj G Q b c

lemma oadj.symm {a b : ↥Qᶜ} (h : oadj G Q a b) : oadj G Q b a := SimpleGraph.Adj.symm h
lemma oadj.ne {a b : ↥Qᶜ} (h : oadj G Q a b) : a ≠ b := fun e => SimpleGraph.Adj.ne h (congrArg Subtype.val e)
lemma Tri.rot {a b c : ↥Qᶜ} (h : Tri G Q a b c) : Tri G Q b c a := ⟨h.2.2, h.1.symm, h.2.1.symm⟩
lemma Tri.swap {a b c : ↥Qᶜ} (h : Tri G Q a b c) : Tri G Q b a c := ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Two triangles do not share an edge. -/
lemma share (h4 : NoFourCycle G) {a b c d : ↥Qᶜ} (h : Tri G Q a b c) (h' : Tri G Q a b d) : c = d := by
  by_contra hne
  exact h4 a c b d (SimpleGraph.Adj.ne h.1) (fun e => hne (Subtype.ext e)) h.2.1 h.2.2.symm h'.2.2 h'.2.1.symm

variable [Fintype ↥Qᶜ]

/-- No triangle of outsiders: no omission is needed. -/
theorem no_triangle (h4 : NoFourCycle G) (h1 : OneNeighbour G Q) (h8 : Fintype.card ↥Qᶜ ≤ 8) (ht : ∀ a b c, ¬Tri G Q a b c) :
    Suffice G Q 0 := by
  by_cases hm : ∃ a b, mrel G Q a b
  · obtain ⟨a, b, ab⟩ := hm
    have nab : a ≠ b := oadj.ne ab.1
    by_cases hm2 : ∃ c d, mrel G Q c d ∧ c ≠ a ∧ c ≠ b
    · obtain ⟨c, d, cd, ca, cb⟩ := hm2
      have ncd : c ≠ d := oadj.ne cd.1
      have da : d ≠ a := by rintro rfl; exact cb (mrel_fun h4 h1 (mrel_symm cd) ab)
      have db : d ≠ b := by rintro rfl; exact ca (mrel_fun h4 h1 (mrel_symm cd) (mrel_symm ab))
      obtain ⟨e, he, e8, el⟩ := numbering h8 [a, b, c, d] (by simp [nab, ncd, ca.symm, cb.symm, da.symm, db.symm])
      have e0 : e a = 0 := el 0 (by simp)
      have e1 : e b = 1 := el 1 (by simp)
      have e2 : e c = 2 := el 2 (by simp)
      have e3 : e d = 3 := el 3 (by simp)
      have H := sem h4 h1 he e8 (st := 0) (fun u v w uv uw vw => absurd ⟨uv, uw, vw⟩ (ht u v w))
      have m1 : push e (mrel G Q) 0 1 := ⟨a, b, e0, e1, ab⟩
      have m2 : push e (mrel G Q) 2 3 := ⟨c, d, e2, e3, cd⟩
      have T : ∀ r : ℕ → ℕ → Prop, (∀ i j, r i j → r j i) → r 0 1 → r 2 3 → Tab r (add (add 0 0 1) 2 3) := fun r hr h h' =>
        (tab_zero.add hr (by norm_num) (by norm_num) h).add hr (by norm_num) (by norm_num) h'
      refine suffice_of_good h1 he e8 (root_sound H (T _ H.symm (H.madj _ _ m1) (H.madj _ _ m2)) tab_zero (T _ H.msymm m1 m2) ?_ tree_none)
      intro i j hi hij
      have hi4 : i < 4 := by
        by_contra hc
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 15 < 2 ^ 4) (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hi
        cases hi
      interval_cases i
      · rw [H.mfun _ _ _ hij m1]; decide
      · rw [H.mfun _ _ _ hij (H.msymm _ _ m1)]; decide
      · rw [H.mfun _ _ _ hij m2]; decide
      · rw [H.mfun _ _ _ hij (H.msymm _ _ m2)]; decide
    · obtain ⟨e, he, e8, el⟩ := numbering h8 [a, b] (by simp [nab])
      have e0 : e a = 0 := el 0 (by simp)
      have e1 : e b = 1 := el 1 (by simp)
      have H := sem h4 h1 he e8 (st := 0) (fun u v w uv uw vw => absurd ⟨uv, uw, vw⟩ (ht u v w))
      have m1 : push e (mrel G Q) 0 1 := ⟨a, b, e0, e1, ab⟩
      have T : ∀ r : ℕ → ℕ → Prop, (∀ i j, r i j → r j i) → r 0 1 → Tab r (add 0 0 1) := fun r hr h =>
        tab_zero.add hr (by norm_num) (by norm_num) h
      refine suffice_of_good h1 he e8 (root_sound H (T _ H.symm (H.madj _ _ m1)) tab_zero (T _ H.msymm m1) ?_ tree_one)
      rintro i j - hij
      obtain ⟨c, d, rfl, rfl, cd⟩ := hij
      by_cases ca : c = a
      · subst ca; rw [mrel_fun h4 h1 cd ab, e0, e1]; decide
      · have cb : c = b := by by_contra hcb; exact hm2 ⟨c, d, cd, ca, hcb⟩
        subst cb; rw [mrel_fun h4 h1 cd (mrel_symm ab), e0, e1]; decide
  · obtain ⟨e, he, e8, -⟩ := numbering h8 [] List.nodup_nil
    refine suffice_of_good h1 he e8 ⟨0, by decide, fun K _ _ => ⟨fun _ => False, by simp, by simp, ?_, ?_⟩⟩
    · rintro _ _ _ ⟨a, b, rfl, rfl, ab⟩ ⟨a', c, ha, rfl, ac⟩ ⟨b', c', hb, hc, bc⟩
      obtain rfl := he ha; obtain rfl := he hb; obtain rfl := he hc
      exact absurd ⟨ab, ac, bc⟩ (ht _ _ _)
    · rintro _ _ ⟨u, w, rfl, rfl, h⟩; exact absurd ⟨u, w, h⟩ hm

lemma tab_tri {r : ℕ → ℕ → Prop} (hr : ∀ i j, r i j → r j i) {A i j k : ℕ} (hA : Tab r A) (hi : i < 8) (hj : j < 8) (hk : k < 8)
    (h1 : r i j) (h2 : r i k) (h3 : r j k) : Tab r (add (add (add A i j) i k) j k) :=
  ((hA.add hr hi hj h1).add hr hi hk h2).add hr hj hk h3

/-- Just one triangle: one omission suffices. -/
theorem one_triangle (h4 : NoFourCycle G) (h1 : OneNeighbour G Q) (h8 : Fintype.card ↥Qᶜ ≤ 8) {a b c : ↥Qᶜ} (h : Tri G Q a b c)
    (ht : ∀ u v w, Tri G Q u v w → u = a ∨ u = b ∨ u = c) : Suffice G Q 1 := by
  obtain ⟨e, he, e8, el⟩ := numbering h8 [a, b, c] (by simp [h.1.ne, h.2.1.ne, h.2.2.ne])
  have e0 : e a = 0 := el 0 (by simp)
  have e1 : e b = 1 := el 1 (by simp)
  have e2 : e c = 2 := el 2 (by simp)
  have H := sem h4 h1 he e8 (st := 3) (fun u v w uv uw vw => by
    rcases ht u v w ⟨uv, uw, vw⟩ with rfl | rfl | rfl <;> omega)
  exact suffice_of_good h1 he e8 (root_sound H (A := add (add (add 0 0 1) 0 2) 1 2)
    (tab_tri H.symm tab_zero (by norm_num) (by norm_num) (by norm_num) ⟨a, b, e0, e1, h.1⟩ ⟨a, c, e0, e2, h.2.1⟩ ⟨b, c, e1, e2, h.2.2⟩)
    tab_zero tab_zero known_zero tree_single)

/-- Two triangles without common vertex. -/
theorem disjoint_triangles (h4 : NoFourCycle G) (h1 : OneNeighbour G Q) (h8 : Fintype.card ↥Qᶜ ≤ 8) {a b c p q r : ↥Qᶜ} (h : Tri G Q a b c)
    (h' : Tri G Q p q r) (hn : [a, b, c, p, q, r].Nodup) : Suffice G Q 2 := by
  obtain ⟨e, he, e8, el⟩ := numbering h8 _ hn
  have e0 : e a = 0 := el 0 (by simp)
  have e1 : e b = 1 := el 1 (by simp)
  have e2 : e c = 2 := el 2 (by simp)
  have e3 : e p = 3 := el 3 (by simp)
  have e4 : e q = 4 := el 4 (by simp)
  have e5 : e r = 5 := el 5 (by simp)
  have H := sem h4 h1 he e8 (st := 8) (fun u _ _ _ _ _ => e8 u)
  exact suffice_of_good h1 he e8 (root_sound H (A := add (add (add (add (add (add 0 0 1) 0 2) 1 2) 3 4) 3 5) 4 5)
    (tab_tri H.symm (tab_tri H.symm tab_zero (by norm_num) (by norm_num) (by norm_num)
      ⟨a, b, e0, e1, h.1⟩ ⟨a, c, e0, e2, h.2.1⟩ ⟨b, c, e1, e2, h.2.2⟩) (by norm_num) (by norm_num) (by norm_num)
      ⟨p, q, e3, e4, h'.1⟩ ⟨p, r, e3, e5, h'.2.1⟩ ⟨q, r, e4, e5, h'.2.2⟩)
    tab_zero tab_zero known_zero tree_disjoint)

/-- Two triangles `z a b` and `z c d`: two omissions suffice, and one if there are no other outsiders. -/
theorem joined_triangles (h4 : NoFourCycle G) (h1 : OneNeighbour G Q) (h8 : Fintype.card ↥Qᶜ ≤ 8) {z a b c d : ↥Qᶜ} (h : Tri G Q z a b)
    (h' : Tri G Q z c d) (hn : [z, a, b, c, d].Nodup) : Suffice G Q 2 ∧ (Fintype.card ↥Qᶜ ≤ 5 → Suffice G Q 1) := by
  have key : ∀ e : ↥Qᶜ → ℕ, (∀ i (h : i < [z, a, b, c, d].length), e [z, a, b, c, d][i] = i) →
      ∀ r : ℕ → ℕ → Prop, (∀ i j, r i j → r j i) → (∀ u w, oadj G Q u w → r (e u) (e w)) →
      Tab r (add (add (add (add (add (add 0 0 1) 0 2) 1 2) 0 3) 0 4) 3 4) := by
    intro e el r hr hp
    have e0 : e z = 0 := el 0 (by simp)
    have e1 : e a = 1 := el 1 (by simp)
    have e2 : e b = 2 := el 2 (by simp)
    have e3 : e c = 3 := el 3 (by simp)
    have e4 : e d = 4 := el 4 (by simp)
    refine tab_tri hr (tab_tri hr tab_zero (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
    · have := hp _ _ h.1; rwa [e0, e1] at this
    · have := hp _ _ h.2.1; rwa [e0, e2] at this
    · have := hp _ _ h.2.2; rwa [e1, e2] at this
    · have := hp _ _ h'.1; rwa [e0, e3] at this
    · have := hp _ _ h'.2.1; rwa [e0, e4] at this
    · have := hp _ _ h'.2.2; rwa [e3, e4] at this
  constructor
  · obtain ⟨e, he, e8, el⟩ := numbering h8 _ hn
    have H := sem h4 h1 he e8 (st := 8) (fun u _ _ _ _ _ => e8 u)
    exact suffice_of_good h1 he e8 (root_sound H (key e el _ H.symm fun u w h => ⟨u, w, rfl, rfl, h⟩) tab_zero tab_zero known_zero tree_shared)
  · intro h5
    obtain ⟨e, he, e5, el⟩ := numbering h5 _ hn
    have e8 : ∀ v, e v < 8 := fun v => (e5 v).trans (by norm_num)
    have H := sem h4 h1 he e8 (st := 8) (fun u _ _ _ _ _ => e8 u)
    refine suffice_of_good h1 he e8 (root_sound H (key e el _ H.symm fun u w h => ⟨u, w, rfl, rfl, h⟩) ?_ tab_zero known_zero tree_five)
    intro i j hj hb
    have hi := bit_lt (by norm_num) hb
    have : ∀ i < 8, ∀ j < 8, bit 9205322320307085536 i j = true → 5 ≤ i ∨ 5 ≤ j := by decide
    rintro ⟨u, w, rfl, rfl, -⟩
    have := this _ hi _ hj hb
    have := e5 u; have := e5 w; omega

/-- All cases together. -/
theorem all_cases (h4 : NoFourCycle G) (h1 : OneNeighbour G Q) (h8 : Fintype.card ↥Qᶜ ≤ 8) :
    Suffice G Q 2 ∧ (Fintype.card ↥Qᶜ ≤ 5 → Suffice G Q 1) ∧ (Fintype.card ↥Qᶜ ≤ 2 → Suffice G Q 0) := by
  have mono : ∀ {s t : ℕ}, s ≤ t → Suffice G Q s → Suffice G Q t := fun hst ⟨S, a, b, c⟩ => ⟨S, a, b.trans (by exact_mod_cast hst), c⟩
  by_cases ht : ∃ a b c, Tri G Q a b c
  swap
  · push Not at ht
    have := no_triangle h4 h1 h8 ht
    exact ⟨mono (by norm_num) this, fun _ => mono (by norm_num) this, fun _ => this⟩
  obtain ⟨a, b, c, h⟩ := ht
  have card : ∀ l : List ↥Qᶜ, l.Nodup → l.length ≤ Fintype.card ↥Qᶜ := fun l hl => by
    rw [← List.toFinset_card_of_nodup hl]; exact Finset.card_le_univ _
  have h3 := card [a, b, c] (by simp [h.1.ne, h.2.1.ne, h.2.2.ne])
  suffices hs : Suffice G Q 2 ∧ (Fintype.card ↥Qᶜ ≤ 5 → Suffice G Q 1) from
    ⟨hs.1, hs.2, fun h2 => by simp only [List.length_cons, List.length_nil] at h3; omega⟩
  by_cases ho : ∀ u v w, Tri G Q u v w → u = a ∨ u = b ∨ u = c
  · have := one_triangle h4 h1 h8 h ho
    exact ⟨mono (by norm_num) this, fun _ => this⟩
  push Not at ho
  obtain ⟨p, q, r, h', pa, pb, pc⟩ := ho
  -- a triangle `p q z` that meets `z x y` in `z`
  have join : ∀ {z x y p q}, Tri G Q z x y → Tri G Q p q z → p ≠ z → p ≠ x → p ≠ y →
      Suffice G Q 2 ∧ (Fintype.card ↥Qᶜ ≤ 5 → Suffice G Q 1) := by
    intro z x y p q hz hp pz px py
    have qx : q ≠ x := by rintro rfl; exact py (share h4 hp.rot hz.swap)
    have qy : q ≠ y := by
      rintro rfl
      exact px (share h4 hp.rot hz.rot.rot)
    refine joined_triangles h4 h1 h8 hz (hp.rot.rot) ?_
    simp [hz.1.ne, hz.2.1.ne, hz.2.2.ne, pz.symm, px.symm, py.symm, hp.2.2.ne.symm, qx.symm, qy.symm, hp.1.ne]
  by_cases hq : q = a ∨ q = b ∨ q = c
  · have h'' : Tri G Q p r q := ⟨h'.2.1, h'.1, h'.2.2.symm⟩
    rcases hq with rfl | rfl | rfl
    · exact join h h'' pa pb pc
    · exact join h.rot h'' pb pc pa
    · exact join h.rot.rot h'' pc pa pb
  by_cases hr : r = a ∨ r = b ∨ r = c
  · rcases hr with rfl | rfl | rfl
    · exact join h h' pa pb pc
    · exact join h.rot h' pb pc pa
    · exact join h.rot.rot h' pc pa pb
  push Not at hq hr
  have hn : [a, b, c, p, q, r].Nodup := by
    simp [h.1.ne, h.2.1.ne, h.2.2.ne, pa.symm, pb.symm, pc.symm, hq.1.symm, hq.2.1.symm, hq.2.2.symm, hr.1.symm, hr.2.1.symm, hr.2.2.symm,
      h'.1.ne, h'.2.1.ne, h'.2.2.ne]
  refine ⟨disjoint_triangles h4 h1 h8 h h' hn, fun h5 => ?_⟩
  have := card _ hn
  simp only [List.length_cons, List.length_nil] at this; omega

end

theorem main : Theorem := by
  intro V G Q h4 h1
  have key : ∀ n : ℕ, Qᶜ.encard ≤ n → ∃ _ : Fintype ↥Qᶜ, Fintype.card ↥Qᶜ ≤ n := by
    intro n hn
    have hf : Qᶜ.Finite := Set.finite_of_encard_le_coe hn
    refine ⟨hf.fintype, ?_⟩
    letI := hf.fintype
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card] at hn
    exact_mod_cast hn
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨_, hc⟩ := key 8 h; exact (all_cases h4 h1 hc).1
  · obtain ⟨_, hc⟩ := key 5 h; exact (all_cases h4 h1 (hc.trans (by norm_num))).2.1 hc
  · obtain ⟨_, hc⟩ := key 2 h; exact (all_cases h4 h1 (hc.trans (by norm_num))).2.2 hc

theorem consequence : Consequence := by
  intro V G Q h4 h1 hu
  have key : ∀ s n : ℕ, (Qᶜ.encard ≤ n → Suffice G Q s) → CanOmit G Q s → ((n + 1 : ℕ) : ℕ∞) ≤ Qᶜ.encard := by
    intro s n h hc
    by_contra hlt
    rw [not_le, Nat.cast_add, Nat.cast_one, ENat.lt_coe_add_one_iff] at hlt
    obtain ⟨S, hS, hs, hE⟩ := h hlt
    obtain ⟨c, hc, hd⟩ := hc S hS hs
    obtain ⟨d, hd, -⟩ := hE c hc hd
    exact hu d hd
  obtain ⟨m1, m2, m3⟩ := main V G Q h4 h1
  exact ⟨key 2 8 m1, key 1 5 m2, key 0 2 m3⟩

section
variable {V : Type} {x : V → E}

/-- Different rays in space: no four-cycle. -/
theorem noFourCycle_rays (hx : BowTies.IsRays x) : NoFourCycle (orthGraph x) := fun _ _ _ _ ac bd h1 h2 h3 h4 =>
  BowTies.no_ring_of_four hx ac bd h1.2 h2.2 h3.2 h4.2

theorem oneNeighbour_closed {Q : Set V} (h : ClosedPerp x Q) : OneNeighbour (orthGraph x) Q := by
  intro v hv a ha b hb va vb
  by_contra hne
  exact hv (h a ha b hb hne v va.2 vb.2)

/-- "No colouring" agrees with `IsKS`. -/
theorem uncolourable_of_isKS (h : IsKS x) : Uncolourable (orthGraph x) := by
  intro c hc
  obtain ⟨u, v, w, uv, uw, vw, h1, h2, h3, hu, hv, hw⟩ := h.uncolourable c
    (fun v hv w hw hne h0 => hc.edge v trivial w trivial ⟨hne, h0⟩ ⟨hv, hw⟩)
  obtain ⟨z, ⟨rfl | rfl | rfl, hz⟩, -⟩ := hc.triangle u trivial v trivial w trivial ⟨uv, h1⟩ ⟨uw, h2⟩ ⟨vw, h3⟩
  exacts [hu hz, hv hz, hw hz]

end

theorem forRays : ForRays := fun V x Q hx hQ =>
  ⟨main V _ Q (noFourCycle_rays hx) (oneNeighbour_closed hQ),
    fun hk => consequence V _ Q (noFourCycle_rays hx) (oneNeighbour_closed hQ) (uncolourable_of_isKS hk)⟩

end EightOutsiders
