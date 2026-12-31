import Pentagons.Discharge

/-! # Every vertex in at most two triangles: the upper bound (6) -/

open Classical Finset OddHoles

namespace Pentagons
variable {V : Type} {G : SimpleGraph V} [Fintype V]

/-- `S` consists of three shared vertices `b, c, d`; `b, c` and `c, d` are mates, `b, d` are not joined. -/
def IsPath (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ b c d, S = {b, c, d} ∧ b ≠ d ∧ Shared G b ∧ Shared G c ∧ Shared G d ∧ Mate G b c ∧ Mate G c d ∧ ¬G.Adj b d

/-- The paths of three shared mates. -/
noncomputable def paths (G : SimpleGraph V) : Finset (Finset V) := {S | IsPath G S}

/-- The shared vertices. -/
noncomputable def sh (G : SimpleGraph V) : Finset V := {x | Shared G x}

lemma mem_sh {x : V} : x ∈ sh G ↔ Shared G x := by simp [sh]

lemma on_mate {a b : V} (h : a ≠ b) (k : (on G a b).card ≠ 0) : Mate G a b := by
  obtain ⟨t, ht⟩ := card_pos.1 (Nat.pos_of_ne_zero k)
  simp only [on, mem_filter] at ht
  exact mate_iff.2 ⟨h, t, ht.1, ht.2.1, ht.2.2⟩

/-- Two mates that are not joined are in different triangles. -/
lemma shared_of {a b c : V} (h1 : Mate G a b) (h2 : Mate G b c) (hne : a ≠ c) (h : ¬G.Adj a c) : Shared G b := by
  obtain ⟨-, s, hs, as, bs⟩ := mate_iff.1 h1
  obtain ⟨-, t, ht, bt, ct⟩ := mate_iff.1 h2
  refine one_lt_card.2 ⟨s, mem_filter.2 ⟨hs, bs⟩, t, mem_filter.2 ⟨ht, bt⟩, ?_⟩
  rintro rfl
  exact h (tri_adj hs as ct hne)

/-- Three mates of a vertex in at most two triangles: two of them are joined. -/
lemma three_mates (h2 : ∀ x, rr G x ≤ 2) {v a b c : V} (ha : Mate G v a) (hb : Mate G v b) (hc : Mate G v c) (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) : G.Adj a b ∨ G.Adj a c ∨ G.Adj b c := by
  obtain ⟨-, s, hs, vs, as⟩ := mate_iff.1 ha
  obtain ⟨-, t, ht, vt, bt⟩ := mate_iff.1 hb
  obtain ⟨-, u, hu, vu, cu⟩ := mate_iff.1 hc
  by_cases e1 : s = t
  · subst e1; exact .inl (tri_adj hs as bt ab)
  by_cases e2 : s = u
  · subst e2; exact .inr (.inl (tri_adj hs as cu ac))
  by_cases e3 : t = u
  · subst e3; exact .inr (.inr (tri_adj ht bt cu bc))
  have : 2 < rr G v := two_lt_card.2 ⟨s, mem_filter.2 ⟨hs, vs⟩, t, mem_filter.2 ⟨ht, vt⟩, u, mem_filter.2 ⟨hu, vu⟩, e1, e2, e3⟩
  have := h2 v
  omega

/-- A pentagon with four edges in triangles, started so that the fifth edge is the last. -/
def Long (G : SimpleGraph V) (P S : Finset V) : Prop :=
  ∃ a b c d e, Cyc G a b c d e ∧ P = {a, b, c, d, e} ∧ S = {b, c, d} ∧ Mate G a b ∧ Mate G b c ∧ Mate G c d ∧ Mate G d e

lemma Long.path (h4 : NoFourCycle G) {P S : Finset V} (h : Long G P S) : IsPath G S := by
  obtain ⟨a, b, c, d, e, h, -, rfl, m1, m2, m3, m4⟩ := h
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := h.ne
  exact ⟨b, c, d, rfl, n6, shared_of m1 m2 n2 (h.chord h4), shared_of m2 m3 n6 (h.rot.chord h4),
    shared_of m3 m4 n9 (h.rot.rot.chord h4), m2, m3, h.rot.chord h4⟩

omit [Fintype V] in
/-- Reading backwards. -/
lemma back {a b c d e : V} (h : Cyc G a b c d e) : Cyc G e d c b a := h.rot.rot.rot.rev

omit [Fintype V] in
lemma set_back {a b c d e : V} : ({a, b, c, d, e} : Finset V) = {e, d, c, b, a} := by
  ext; simp only [mem_insert, mem_singleton]; tauto

omit [Fintype V] in
lemma same_path {b c d b' c' d' : V} (hS : ({b, c, d} : Finset V) = {b', c', d'}) (k5 : b' ≠ c') (k6 : b' ≠ d') (k8 : c' ≠ d')
    (h1 : G.Adj b c) (h2 : G.Adj c d) (h' : ¬G.Adj b' d') : (b' = b ∧ c' = c ∧ d' = d) ∨ (b' = d ∧ c' = c ∧ d' = b) := by
  have mb : b' ∈ ({b, c, d} : Finset V) := by rw [hS]; simp
  have mc : c' ∈ ({b, c, d} : Finset V) := by rw [hS]; simp
  have md : d' ∈ ({b, c, d} : Finset V) := by rw [hS]; simp
  clear hS
  simp only [mem_insert, mem_singleton] at mb mc md
  have h3 := h1.symm
  have h5 := h2.symm
  grind

/-- **The three shared vertices determine the pentagon.** -/
lemma Long.unique (h4 : NoFourCycle G) (h2 : ∀ x, rr G x ≤ 2) {P P' S : Finset V} (h : Long G P S) (h' : Long G P' S) : P = P' := by
  obtain ⟨a, b, c, d, e, h, rfl, rfl, m1, m2, m3, m4⟩ := h
  -- first with the same names
  have key : ∀ a' e', Cyc G a' b c d e' → Mate G a' b → Mate G d e' → ({a, b, c, d, e} : Finset V) = {a', b, c, d, e'} := by
    intro a' e' h' m1' m4'
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := h.ne
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := h'.ne
    have ea : a = a' ∨ G.Adj a a' := by
      by_contra hn; push Not at hn
      rcases three_mates h2 m1.symm m1'.symm m2 hn.1 n2 k2 with r | r | r
      · exact hn.2 r
      · exact h.chord h4 r
      · exact h'.chord h4 r
    have ee : e = e' ∨ G.Adj e e' := by
      by_contra hn; push Not at hn
      rcases three_mates h2 m4 m4' m3.symm hn.1 (Ne.symm n9) (Ne.symm k9) with r | r | r
      · exact hn.2 r
      · exact h.rot.rot.chord h4 r.symm
      · exact h'.rot.rot.chord h4 r.symm
    rcases ea with rfl | ea <;> rcases ee with rfl | ee
    · rfl
    · rw [h4 a d n3 e e' h.ea.symm h.de h'.ea.symm h'.de]
    · rw [h4 b e n7 a a' h.ab.symm h.ea h'.ab.symm h'.ea]
    · exfalso
      by_cases q : a = e'
      · exact h.rot.rot.rot.chord h4 (q ▸ h'.de)
      · have := h4 a e' q a' e ea h'.ea h.ea.symm ee.symm
        exact h.rot.rot.rot.rot.chord h4 (this ▸ h'.ab)
  obtain ⟨a', b', c', d', e', h', rfl, hS, m1', m2', m3', m4'⟩ := h'
  rcases same_path hS h'.ne.2.2.2.2.1 h'.ne.2.2.2.2.2.1 h'.ne.2.2.2.2.2.2.2.1 h.bc h.cd (h'.rot.chord h4) with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact key _ _ h' m1' m4'
  · exact (key _ _ (back h') m4'.symm m1'.symm).trans set_back

/-- At most three edges in triangles, or four of them and a path, or five shared vertices. -/
lemma inTri_cases (h4 : NoFourCycle G) {P : Finset V} (hP : IsPentagon G P) (hw : (sh G).card ≤ 4) :
    inTri G P ≤ 3 ∨ inTri G P = 4 ∧ ∃ S, Long G P S := by
  obtain ⟨a, b, c, d, e, h, rfl⟩ := pent_iff.1 hP
  have h0 := inTri_eq h4 h
  have h1 := on_le h4 h.ab.ne
  have h2 := on_le h4 h.bc.ne
  have h3 := on_le h4 h.cd.ne
  have h5 := on_le h4 h.de.ne
  have h6 := on_le h4 h.ea.ne
  have m1 := on_mate (G := G) h.ab.ne
  have m2 := on_mate (G := G) h.bc.ne
  have m3 := on_mate (G := G) h.cd.ne
  have m4 := on_mate (G := G) h.de.ne
  have m5 := on_mate (G := G) h.ea.ne
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := h.ne
  by_cases q : inTri G {a, b, c, d, e} ≤ 3
  · exact .inl q
  right
  by_cases q1 : (on G a b).card = 0
  · exact ⟨by omega, _, b, c, d, e, a, h.rot, set_rot, rfl, m2 (by omega), m3 (by omega), m4 (by omega), m5 (by omega)⟩
  by_cases q2 : (on G b c).card = 0
  · exact ⟨by omega, _, c, d, e, a, b, h.rot.rot, set_rot.trans set_rot, rfl, m3 (by omega), m4 (by omega), m5 (by omega), m1 q1⟩
  by_cases q3 : (on G c d).card = 0
  · exact ⟨by omega, _, d, e, a, b, c, h.rot.rot.rot, (set_rot.trans set_rot).trans set_rot, rfl, m4 (by omega), m5 (by omega), m1 q1, m2 q2⟩
  by_cases q4 : (on G d e).card = 0
  · exact ⟨by omega, _, e, a, b, c, d, h.rot.rot.rot.rot, ((set_rot.trans set_rot).trans set_rot).trans set_rot, rfl, m5 (by omega), m1 q1, m2 q2,
      m3 q3⟩
  by_cases q5 : (on G e a).card = 0
  · exact ⟨by omega, _, a, b, c, d, e, h, rfl, rfl, m1 q1, m2 q2, m3 q3, m4 q4⟩
  exfalso
  have hs : ({a, b, c, d, e} : Finset V) ⊆ sh G := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rw [mem_sh]
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact shared_of (m5 q5) (m1 q1) (Ne.symm n7) (h.rot.rot.rot.rot.chord h4)
    · exact shared_of (m1 q1) (m2 q2) n2 (h.chord h4)
    · exact shared_of (m2 q2) (m3 q3) n6 (h.rot.chord h4)
    · exact shared_of (m3 q3) (m4 q4) n9 (h.rot.rot.chord h4)
    · exact shared_of (m4 q4) (m5 q5) (Ne.symm n3) (h.rot.rot.rot.chord h4)
  have h7 := card_le_card hs
  have h8 : ({a, b, c, d, e} : Finset V).card = 5 := by
    have := List.toFinset_card_of_nodup h.nd
    simpa using this
  omega

/-- **`P₅ ≤ 3 C₅ +` the number of paths of three shared mates**, for at most four shared vertices. -/
theorem total_le_paths (h4 : NoFourCycle G) (h2 : ∀ x, rr G x ≤ 2) (hw : (sh G).card ≤ 4) : total G ≤ 3 * (pentagons G).card + (paths G).card := by
  have h1 : ∀ P ∈ pentagons G, inTri G P ≤ 3 + if ∃ S, Long G P S then 1 else 0 := fun P hP => by
    rcases inTri_cases h4 (mem_pent.1 hP) hw with h | ⟨h, h'⟩
    · omega
    · rw [ite_eq_left h', h]
  have h3 := sum_le_sum h1
  rw [← total_eq, sum_add_distrib, sum_const, ← card_filter, smul_eq_mul] at h3
  have h5 : ({P ∈ pentagons G | ∃ S, Long G P S} : Finset _).card ≤ (paths G).card := by
    have key : ∀ P ∈ ({P ∈ pentagons G | ∃ S, Long G P S} : Finset _), ∃ S, Long G P S := fun P hP => (mem_filter.1 hP).2
    choose! f hf using key
    refine card_le_card_of_injOn f (fun P hP => ?_) fun P hP P' hP' h => ?_
    · rw [mem_coe, paths, mem_filter]; exact ⟨mem_univ _, (hf P hP).path h4⟩
    · have := hf P' hP'
      rw [← h] at this
      exact Long.unique h4 h2 (hf P hP) this
  omega

lemma path_sub {S : Finset V} (h : IsPath G S) : S ⊆ sh G ∧ S.card = 3 := by
  obtain ⟨b, c, d, rfl, n, h1, h2, h3, m1, m2, -⟩ := h
  refine ⟨fun v hv => ?_, card_eq_three.2 ⟨b, c, d, m1.1.ne, n, m2.1.ne, rfl⟩⟩
  simp only [mem_insert, mem_singleton] at hv
  rw [mem_sh]; rcases hv with rfl | rfl | rfl <;> assumption

/-- Three shared vertices: at most one path; none if they form a triangle. -/
theorem paths_three (hw : (sh G).card ≤ 3) : (paths G).card ≤ 1 ∧ (sh G ∈ triangles G → (paths G).card = 0) := by
  have h : ∀ S ∈ paths G, S = sh G := fun S hS => by
    obtain ⟨h1, h2⟩ := path_sub (mem_filter.1 hS).2
    exact eq_of_subset_of_card_le h1 (by omega)
  refine ⟨card_le_one.2 fun S hS S' hS' => (h S hS).trans (h S' hS').symm, fun ht => ?_⟩
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro S hS
  have e := h S hS
  obtain ⟨b, c, d, hb, n, -, -, -, -, -, k⟩ := (mem_filter.1 hS).2
  exact k (tri_adj ht (e ▸ hb ▸ by simp) (e ▸ hb ▸ by simp) n)

/-- The three ways to read a path. -/
lemma path_forms {p q r : V} (h : IsPath G {p, q, r}) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    (Mate G p q ∧ Mate G q r ∧ ¬G.Adj p r) ∨ (Mate G p q ∧ Mate G p r ∧ ¬G.Adj q r) ∨ (Mate G p r ∧ Mate G q r ∧ ¬G.Adj p q) := by
  obtain ⟨b, c, d, hS, n, -, -, -, m1, m2, k⟩ := h
  have mb : b ∈ ({p, q, r} : Finset V) := by rw [hS]; simp
  have mc : c ∈ ({p, q, r} : Finset V) := by rw [hS]; simp
  have md : d ∈ ({p, q, r} : Finset V) := by rw [hS]; simp
  have n1 := m1.1.ne
  have n2 := m2.1.ne
  have k' : ¬G.Adj d b := fun h => k h.symm
  have m1' := m1.symm
  have m2' := m2.symm
  simp only [mem_insert, mem_singleton] at mb mc md
  rcases mb with rfl | rfl | rfl <;> rcases mc with rfl | rfl | rfl <;> rcases md with rfl | rfl | rfl <;>
    first
    | exact absurd rfl n
    | exact absurd rfl n1
    | exact absurd rfl n2
    | exact .inl ⟨‹_›, ‹_›, ‹_›⟩
    | exact .inr (.inl ⟨‹_›, ‹_›, ‹_›⟩)
    | exact .inr (.inr ⟨‹_›, ‹_›, ‹_›⟩)

omit [Fintype V] in
lemma erase_four {W : Finset V} {v1 v2 v3 v4 : V} (hW : W = {v1, v2, v3, v4}) (m12 : v1 ≠ v2) (m13 : v1 ≠ v3) (m14 : v1 ≠ v4) (m23 : v2 ≠ v3)
    (m24 : v2 ≠ v4) (m34 : v3 ≠ v4) : W.erase v1 = {v4, v2, v3} ∧ W.erase v2 = {v4, v1, v3} ∧ W.erase v3 = {v4, v1, v2} := by
  subst hW
  refine ⟨?_, ?_, ?_⟩ <;> ext v <;> simp only [mem_erase, mem_insert, mem_singleton] <;> grind

lemma four_props {A1 A2 A3 A4 A5 A6 M1 M2 M3 M4 M5 M6 : Prop} (a1 : M1 → A1) (a2 : M2 → A2) (a3 : M3 → A3) (a4 : M4 → A4) (a5 : M5 → A5)
    (a6 : M6 → A6) (f1 : (M2 ∧ M6 ∧ ¬A3) ∨ (M2 ∧ M3 ∧ ¬A6) ∨ (M3 ∧ M6 ∧ ¬A2)) (f2 : (M1 ∧ M5 ∧ ¬A3) ∨ (M1 ∧ M3 ∧ ¬A5) ∨ (M3 ∧ M5 ∧ ¬A1))
    (f3 : (M1 ∧ M4 ∧ ¬A2) ∨ (M1 ∧ M2 ∧ ¬A4) ∨ (M2 ∧ M4 ∧ ¬A1)) (star : ¬(M1 ∧ M2 ∧ M3 ∧ ¬A4 ∧ ¬A5 ∧ ¬A6)) (r1 : ¬(A1 ∧ A4 ∧ A6 ∧ A3))
    (r2 : ¬(A1 ∧ A5 ∧ A6 ∧ A2)) (r3 : ¬(A2 ∧ A4 ∧ A5 ∧ A3)) : False := by
  grind

/-- **Four shared vertices: at most two paths.** -/
theorem paths_four (h4 : NoFourCycle G) (h2 : ∀ x, rr G x ≤ 2) (hw : (sh G).card ≤ 4) : (paths G).card ≤ 2 := by
  by_contra hn
  obtain ⟨S1, s1, S2, s2, S3, s3, n12, n13, n23⟩ := two_lt_card.1 (not_le.1 hn)
  have p1 := (mem_filter.1 s1).2
  have p2 := (mem_filter.1 s2).2
  have p3 := (mem_filter.1 s3).2
  obtain ⟨u1, c1⟩ := path_sub p1
  obtain ⟨u2, c2⟩ := path_sub p2
  obtain ⟨u3, c3⟩ := path_sub p3
  have w4 : (sh G).card = 4 := by
    by_contra k
    have a := eq_of_subset_of_card_le u1 (by omega)
    have b := eq_of_subset_of_card_le u2 (by omega)
    exact n12 (a.trans b.symm)
  have er : ∀ {S}, S ⊆ sh G → S.card = 3 → ∃ v ∈ sh G, S = (sh G).erase v := fun {S} hS hc => by
    have : (sh G \ S).card = 1 := by rw [card_sdiff_of_subset hS]; omega
    obtain ⟨v, hv⟩ := card_eq_one.1 this
    have hv' := mem_sdiff.1 (hv ▸ mem_singleton_self v)
    refine ⟨v, hv'.1, eq_of_subset_of_card_le (fun u hu => mem_erase.2 ⟨fun h => hv'.2 (h ▸ hu), hS hu⟩) ?_⟩
    rw [card_erase_of_mem hv'.1]; omega
  obtain ⟨v1, w1, rfl⟩ := er u1 c1
  obtain ⟨v2, w2, rfl⟩ := er u2 c2
  obtain ⟨v3, w3, rfl⟩ := er u3 c3
  have m12 : v1 ≠ v2 := fun h => n12 (by rw [h])
  have m13 : v1 ≠ v3 := fun h => n13 (by rw [h])
  have m23 : v2 ≠ v3 := fun h => n23 (by rw [h])
  have hsub : ({v1, v2, v3} : Finset V) ⊆ sh G := by
    intro v hv; simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl <;> assumption
  have hc : ({v1, v2, v3} : Finset V).card = 3 := card_eq_three.2 ⟨_, _, _, m12, m13, m23, rfl⟩
  obtain ⟨v4, hv4⟩ := card_eq_one.1 (show (sh G \ {v1, v2, v3}).card = 1 by rw [card_sdiff_of_subset hsub]; omega)
  have hv4' := mem_sdiff.1 (hv4 ▸ mem_singleton_self v4)
  simp only [mem_insert, mem_singleton, not_or] at hv4'
  obtain ⟨w5, m14, m24, m34⟩ := hv4'
  have hW : sh G = {v1, v2, v3, v4} := by
    ext v
    constructor
    · intro hv
      by_cases k : v ∈ ({v1, v2, v3} : Finset V)
      · simp only [mem_insert, mem_singleton] at k ⊢; tauto
      · have : v ∈ sh G \ {v1, v2, v3} := mem_sdiff.2 ⟨hv, k⟩
        rw [hv4, mem_singleton] at this
        simp [this]
    · intro hv; simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨e1, e2, e3⟩ := erase_four hW m12 m13 (Ne.symm m14) m23 (Ne.symm m24) (Ne.symm m34)
  rw [e1] at p1; rw [e2] at p2; rw [e3] at p3
  have f1 := path_forms p1 m24 m34 m23
  have f2 := path_forms p2 m14 m34 m13
  have f3 := path_forms p3 m14 m24 m12
  -- a ring of four is impossible
  have ring4 : ∀ {a b c d : V}, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → False :=
    fun n1 n2 k1 k2 k3 k4 => n2 (h4 _ _ n1 _ _ k1 k2.symm k4.symm k3)
  -- nor three mates that are pairwise not joined
  have star : ¬(Mate G v4 v1 ∧ Mate G v4 v2 ∧ Mate G v4 v3 ∧ ¬G.Adj v1 v2 ∧ ¬G.Adj v1 v3 ∧ ¬G.Adj v2 v3) := fun ⟨a, b, c, k1, k2, k3⟩ => by
    rcases three_mates h2 a b c m12 m13 m23 with r | r | r
    · exact k1 r
    · exact k2 r
    · exact k3 r
  have r1 : ¬(G.Adj v4 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v4 v3) := fun ⟨a, b, c, d⟩ => ring4 m24 m13 a b c d.symm
  have r2 : ¬(G.Adj v4 v1 ∧ G.Adj v1 v3 ∧ G.Adj v2 v3 ∧ G.Adj v4 v2) := fun ⟨a, b, c, d⟩ => ring4 m34 m12 a b c.symm d.symm
  have r3 : ¬(G.Adj v4 v2 ∧ G.Adj v1 v2 ∧ G.Adj v1 v3 ∧ G.Adj v4 v3) := fun ⟨a, b, c, d⟩ => ring4 m14 m23 a b.symm c d.symm
  have a1 : Mate G v4 v1 → G.Adj v4 v1 := fun h => h.1
  have a2 : Mate G v4 v2 → G.Adj v4 v2 := fun h => h.1
  have a3 : Mate G v4 v3 → G.Adj v4 v3 := fun h => h.1
  have a4 : Mate G v1 v2 → G.Adj v1 v2 := fun h => h.1
  have a5 : Mate G v1 v3 → G.Adj v1 v3 := fun h => h.1
  have a6 : Mate G v2 v3 → G.Adj v2 v3 := fun h => h.1
  exact four_props a1 a2 a3 a4 a5 a6 f1 f2 f3 star r1 r2 r3

/-- **(6)**: `P₅ ≤ 3 C₅ + 2` for four shared vertices, `+ 1` for three, `+ 0` if these form a triangle. -/
theorem total_six (h4 : NoFourCycle G) (h2 : ∀ x, rr G x ≤ 2) :
    ((sh G).card ≤ 4 → total G ≤ 3 * (pentagons G).card + 2) ∧ ((sh G).card ≤ 3 → total G ≤ 3 * (pentagons G).card + 1) ∧
    ((sh G).card ≤ 3 → sh G ∈ triangles G → total G ≤ 3 * (pentagons G).card) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩
  · have := total_le_paths h4 h2 h; have := paths_four h4 h2 h; omega
  · have := total_le_paths h4 h2 (by omega); have := (paths_three h).1; omega
  · have := total_le_paths h4 h2 (by omega); have := (paths_three h).2 h'; omega

end Pentagons
