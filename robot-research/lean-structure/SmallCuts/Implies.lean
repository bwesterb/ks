import SmallCuts.FourSound
import SmallCuts.Clifton

/-! # At most ten rays that forbid 10: one explicit system of ten rays (054b, section 2, second part)

By hand, except for four triangles on nine points (`Four.lean`, kernel).  No hypothesis on degrees and none on criticality. -/

open Classical
open scoped InnerProductSpace
open TriangleRules BowTies OneCut

namespace SmallCuts

section graph
variable {W : Type} {G : SimpleGraph W} {D : Finset W} {Z : Set W}

/-- Three disjoint triangles that are all triangles of `D`, where no three free points go together; `a` free in the first one and two free points in
each of the others.  Then `a` is joined to a free point of `s` and to one of `t`, and the second free points of `s` and `t` are joined. -/
theorem forced_pairs (hG : NoSquare G) {r s t : Finset W} (hs : Tri G s) (ht : Tri G t) (rs : Disjoint r s) (rt : Disjoint r t) (st : Disjoint s t)
    (no : ∀ a b d, Fr Z r a → Fr Z s b → Fr Z t d → Ok G a b → Ok G a d → Ok G b d → False) {a : W} (ha : Fr Z r a)
    (hs2 : ∃ b c, Fr Z s b ∧ Fr Z s c ∧ b ≠ c) (ht2 : ∃ b c, Fr Z t b ∧ Fr Z t c ∧ b ≠ c) :
    ∃ s₁ s₂ t₁ t₂, Fr Z s s₁ ∧ Fr Z s s₂ ∧ Fr Z t t₁ ∧ Fr Z t t₂ ∧ s₁ ≠ s₂ ∧ t₁ ≠ t₂ ∧ G.Adj a s₁ ∧ G.Adj a t₁ ∧ G.Adj s₂ t₂ ∧
      (∀ c, Fr Z s c → c = s₁ ∨ c = s₂) ∧ ∀ c, Fr Z t c → c = t₁ ∨ c = t₂ := by
  have as : a ∉ s := Finset.disjoint_left.1 rs ha.1
  have at' : a ∉ t := Finset.disjoint_left.1 rt ha.1
  have pick : ∀ {q : Finset W}, Tri G q → a ∉ q → (∃ b c, Fr Z q b ∧ Fr Z q c ∧ b ≠ c) → ∃ b b', Fr Z q b ∧ Fr Z q b' ∧ b' ≠ b ∧ Ok G a b := by
    rintro q hq aq ⟨b, c, hb, hc, bc⟩
    by_cases h : G.Adj a b
    · exact ⟨c, b, hc, hb, bc, fun h' => bc (hG.one_neighbour hq aq hb.1 hc.1 h h')⟩
    · exact ⟨b, c, hb, hc, bc.symm, h⟩
  obtain ⟨s₂, s₁, f2, f1, n1, o1⟩ := pick hs as hs2
  obtain ⟨t₂, t₁, g2, g1, n2, o2⟩ := pick ht at' ht2
  have e : G.Adj s₂ t₂ := by_contra fun h => no a s₂ t₂ ha f2 g2 o1 o2 h
  have us : ∀ c, Fr Z s c → c ≠ s₂ → G.Adj a c := fun c hc n => by_contra fun h => by
    have : G.Adj c t₂ := by_contra fun h' => no a c t₂ ha hc g2 h o2 h'
    exact n (hG.one_neighbour hs (Finset.disjoint_right.1 st g2.1) hc.1 f2.1 this.symm e.symm)
  have ut : ∀ c, Fr Z t c → c ≠ t₂ → G.Adj a c := fun c hc n => by_contra fun h => by
    have : G.Adj s₂ c := by_contra fun h' => no a s₂ c ha f2 hc o1 h h'
    exact n (hG.one_neighbour ht (Finset.disjoint_left.1 st f2.1) hc.1 g2.1 this e)
  refine ⟨s₁, s₂, t₁, t₂, f1, f2, g1, g2, n1, n2, us _ f1 n1, ut _ g1 n2, e, fun c hc => ?_, fun c hc => ?_⟩
  · by_cases h : c = s₂
    · exact Or.inr h
    · exact Or.inl (hG.one_neighbour hs as hc.1 f1.1 (us c hc h) (us _ f1 n1))
  · by_cases h : c = t₂
    · exact Or.inr h
    · exact Or.inl (hG.one_neighbour ht at' hc.1 g1.1 (ut c hc h) (ut _ g1 n2))

/-- Then the first triangle has only one free point. -/
theorem one_free (hG : NoSquare G) {r s t : Finset W} (hr : Tri G r) (hs : Tri G s) (ht : Tri G t) (rs : Disjoint r s) (rt : Disjoint r t) (st : Disjoint s t)
    (no : ∀ a b d, Fr Z r a → Fr Z s b → Fr Z t d → Ok G a b → Ok G a d → Ok G b d → False)
    (hs2 : ∃ b c, Fr Z s b ∧ Fr Z s c ∧ b ≠ c) (ht2 : ∃ b c, Fr Z t b ∧ Fr Z t c ∧ b ≠ c) {a a' : W} (ha : Fr Z r a) (ha' : Fr Z r a') : a = a' := by
  by_contra n
  obtain ⟨s₁, s₂, -, -, f1, f2, -, -, n1, -, e1, -, -, u, -⟩ := forced_pairs hG hs ht rs rt st no ha hs2 ht2
  obtain ⟨s₁', -, -, -, f1', -, -, -, -, -, e1', -, -, -, -⟩ := forced_pairs hG hs ht rs rt st no ha' hs2 ht2
  rcases u _ f1' with rfl | rfl
  · exact n (hG.one_neighbour hr (Finset.disjoint_right.1 rs f1.1) ha.1 ha'.1 e1.symm e1'.symm)
  · exact hG a s₁ s₁' a' (fun e => Finset.disjoint_left.1 rs ha.1 (e ▸ f2.1)) (fun e => Finset.disjoint_left.1 rs ha'.1 (e ▸ f1.1)) e1
      (hs.adj f1.1 f2.1 n1) e1'.symm (hr.adj ha'.1 ha.1 (Ne.symm n))

end graph

variable {V : Type} {x : V → E}

set_option maxHeartbeats 2000000 in
/-- **At most ten rays that forbid 10 on `p`, `q`, not at a right angle, are the ten-ray side.**  (With at most nine this is impossible: OneCut.) -/
theorem implies_exact [Fintype V] (hx : IsRays x) {B : Set V} (hB : B.ncard ≤ 10) {p q : V} (pB : p ∈ B) (qB : q ∈ B) (pq : p ≠ q)
    (npq : ¬Orth x p q) (h : No10 x B p q) : IsImplies x B p q := by
  set G := orthGraph x with hGdef
  have hG : NoSquare G := noSquare_orthGraph hx
  set D : Finset V := (B \ {p}).toFinset with hD
  have mD : ∀ w, w ∈ D ↔ w ∈ B ∧ w ≠ p := fun w => by simp [hD]
  have cD : D.card ≤ 9 := by
    have := Set.ncard_sdiff_singleton_add_one pB (Set.toFinite _)
    rw [hD, ← Set.ncard_eq_toFinset_card']; omega
  have qD : q ∈ D := (mD q).2 ⟨qB, pq.symm⟩
  set Z : Set V := {w | Orth x p w ∨ w = q} with hZ
  -- no set avoids `Z`
  have h0 : ¬Avoids G D Z := by
    rintro ⟨S, s1, s2, s3, s4⟩
    have np : ∀ w ∈ S, ¬Orth x p w := fun w hw o => s4 w hw (Or.inl o)
    have : q ∈ insert p S := h _ (isColouring_of ?_ ?_ ?_) (Set.mem_insert _ _)
    · rcases this with e | e
      exacts [pq e.symm, s4 q e (Or.inr rfl)]
    · rintro w (rfl | hw)
      exacts [pB, ((mD w).1 (s1 hw)).1]
    · rintro v (rfl | hv) w (rfl | hw) o
      exacts [not_orth_self hx _ o, np w hw o, np v hv (sym0 o), s2 v hv w hw ((adj_iff hx).2 o)]
    · intro a ha b hb c hc ab ac bc
      by_cases k : a = p ∨ b = p ∨ c = p
      · rcases k with rfl | rfl | rfl <;> simp
      · push Not at k
        rcases s3 a ((mD a).2 ⟨ha, k.1⟩) b ((mD b).2 ⟨hb, k.2.1⟩) c ((mD c).2 ⟨hc, k.2.2⟩) ⟨(adj_iff hx).2 ab, (adj_iff hx).2 ac, (adj_iff hx).2 bc⟩ with h | h | h
        exacts [Or.inl (Or.inr h), Or.inr (Or.inl (Or.inr h)), Or.inr (Or.inr (Or.inr h))]
  -- at most three triangles
  have c3 : (tris G D).card ≤ 3 := by
    by_contra hn
    obtain ⟨F, h1, h2⟩ := Finset.exists_subset_card_eq (show 4 ≤ (tris G D).card by omega)
    have hF : ∀ t ∈ F, Tri G t := fun t ht => (mem_tris.1 (h1 ht)).2
    have sub : F.biUnion id ⊆ D := fun a ha => by
      obtain ⟨t, ht, hat⟩ := Finset.mem_biUnion.1 ha
      exact (mem_tris.1 (h1 ht)).1 hat
    have c9 := hG.cover 3 le_rfl F hF h2
    have e : F.biUnion id = D := Finset.eq_of_subset_of_card_le sub (by omega)
    obtain ⟨S, s1, s2, s3, s4, s5⟩ := four_triangles hG hF h2 (by rw [e]; exact cD) (p := p) (by rw [e, mD]; simp) (w := q) (by rw [e]; exact qD)
    rw [e] at s1 s3
    have ins : ∀ w, w ∈ insert p D ↔ w ∈ B := fun w => by
      rw [Finset.mem_insert, mD]
      exact ⟨fun h => h.elim (fun e => e ▸ pB) fun h => h.1, fun h => (_root_.em (w = p)).imp id fun k => ⟨h, k⟩⟩
    refine s5 (h S (isColouring_of (fun w hw => ?_) (fun v hv w hw o => s2 v hv w hw ((adj_iff hx).2 o)) fun a ha b hb c hc ab ac bc =>
      s3 a ((ins a).2 ha) b ((ins b).2 hb) c ((ins c).2 hc) ⟨(adj_iff hx).2 ab, (adj_iff hx).2 ac, (adj_iff hx).2 bc⟩) s4)
    rcases s1 hw with rfl | hw
    exacts [pB, ((mD w).1 hw).1]
  have pn : ∀ {w}, w ∈ D → p ≠ w := fun hw => ((mD _).1 hw).2.symm
  -- a triangle has two points in `Z` only if one of them is `q`
  have two : ∀ {a b c}, T3 G a b c → c ∈ D → a ∈ Z → b ∈ Z → a = q ∨ b = q := by
    intro a b c h1 hc ha hb
    rcases ha with ha | ha
    · rcases hb with hb | hb
      exacts [(one_nb hx h1 (pn hc) ha hb).elim, Or.inr hb]
    · exact Or.inl ha
  have h1 : ¬TriOb G D Z := by
    rintro ⟨a, b, c, t, ⟨aD, bD, cD⟩, za, zb, zc⟩
    have := t.1.ne; have := t.2.1.ne; have := t.2.2.ne
    rcases two t cD za zb with rfl | rfl
    · rcases two t.rot aD zb zc with rfl | rfl <;> contradiction
    · rcases two t.rot.rot bD zc za with rfl | rfl <;> contradiction
  have h2 : ¬JoinedOb G D Z := by
    rintro ⟨a₁, a₂, a, b₁, b₂, b, t1, t2, -, ap, ⟨-, -, D3, -, -, D6⟩, m1, m2, m3, m4⟩
    rcases two t1 D3 m1 m2 with e | e <;> rcases two t2 D6 m3 m4 with e' | e' <;>
      exact ap _ (by simp) _ (by simp) (e.trans e'.symm)
  have h3 : ¬ForkOb G D Z := by
    rintro ⟨z, a', a, b', b, d', d₁, d₂, t1, t2, -, -, -, ap, -, ⟨-, D2, D3, D4, D5, -⟩, m1, m2, m3, -⟩
    have ab' : a' ≠ b' := ap _ (by simp) _ (by simp)
    have zq : z = q := by
      by_contra n
      exact ab' (((two t1 D3 m1 m2).resolve_left n).trans ((two t2 D5 m1 m3).resolve_left n).symm)
    have o1 : Orth x p a' := m2.resolve_right fun e => t1.1.ne (zq.trans e.symm)
    have o2 : Orth x p b' := m3.resolve_right fun e => t2.1.ne (zq.trans e.symm)
    exact no_ring_of_four hx (by rw [zq]; exact pq) ab' o1 (sym0 t1.1.2) t2.1.2 (sym0 o2)
  rcases leave_out_three hG c3 Z with k | k | k | k | ⟨r, s, t, d1, d2, d3, hT⟩
  · exact (h0 k).elim
  · exact (h1 k).elim
  · exact (h2 k).elim
  · exact (h3 k).elim
  -- three disjoint triangles
  have main : ∀ r s t : Finset V, Disjoint r s → Disjoint r t → Disjoint s t → (∀ u, u ∈ tris G D ↔ u = r ∨ u = s ∨ u = t) → q ∈ r → IsImplies x B p q := by
    intro r s t d1 d2 d3 hT qr
    obtain ⟨rD, hr⟩ := mem_tris.1 ((hT r).2 (Or.inl rfl))
    obtain ⟨sD, hs⟩ := mem_tris.1 ((hT s).2 (Or.inr (Or.inl rfl)))
    obtain ⟨tD, ht⟩ := mem_tris.1 ((hT t).2 (Or.inr (Or.inr rfl)))
    have no : ∀ a b d, Fr Z r a → Fr Z s b → Fr Z t d → Ok G a b → Ok G a d → Ok G b d → False := by
      intro a b d ha hb hd o1 o2 o3
      refine h0 (avoids_of ⟨rD ha.1, ha.2⟩ ⟨sD hb.1, hb.2⟩ ⟨tD hd.1, hd.2⟩ o1 o2 o3 fun u hu huD => ?_)
      rcases (hT u).1 (mem_tris.2 ⟨huD, hu⟩) with rfl | rfl | rfl
      exacts [Or.inl ha.1, Or.inr (Or.inl hb.1), Or.inr (Or.inr hd.1)]
    have twofree : ∀ {u : Finset V}, Tri G u → u ⊆ D → q ∉ u → ∃ b c, Fr Z u b ∧ Fr Z u c ∧ b ≠ c := by
      intro u hu uD qu
      obtain ⟨b, hb⟩ := exists_free h1 hu uD
      obtain ⟨c, d, hc, hd, t1, cb, db, -⟩ := others hu hb.1
      by_cases cZ : c ∈ Z
      · by_cases dZ : d ∈ Z
        · rcases two t1 (uD hb.1) cZ dZ with rfl | rfl <;> contradiction
        · exact ⟨b, d, hb, ⟨hd, dZ⟩, db.symm⟩
      · exact ⟨b, c, hb, ⟨hc, cZ⟩, cb.symm⟩
    have fs := twofree hs sD (Finset.disjoint_left.1 d1 qr)
    have ft := twofree ht tD (Finset.disjoint_left.1 d2 qr)
    obtain ⟨m, hm⟩ := exists_free h1 hr rD
    have mq : m ≠ q := fun e => hm.2 (Or.inr e)
    obtain ⟨n, nr, nm, nq⟩ := hr.third hm.1 qr
    have on : Orth x p n := by
      by_contra k
      exact nm (one_free hG hr hs ht d1 d2 d3 no fs ft hm ⟨nr, fun h => h.elim k nq⟩).symm
    obtain ⟨s₁, s₂, t₁, t₂, f1, f2, g1, g2, n1, n2, e1, e2, e3, us, ut⟩ := forced_pairs hG hs ht d1 d2 d3 no hm fs ft
    obtain ⟨s₃, k1, k2, k3⟩ := hs.third f1.1 f2.1
    obtain ⟨t₃, l1, l2, l3⟩ := ht.third g1.1 g2.1
    have o3 : Orth x p s₃ := by
      by_contra k
      rcases us s₃ ⟨k1, fun h => h.elim k fun e => Finset.disjoint_left.1 d1 qr (e ▸ k1)⟩ with e | e
      exacts [k2 e, k3 e]
    have o4 : Orth x p t₃ := by
      by_contra k
      rcases ut t₃ ⟨l1, fun h => h.elim k fun e => Finset.disjoint_left.1 d2 qr (e ▸ l1)⟩ with e | e
      exacts [l2 e, l3 e]
    let f : Fin 10 → V := ![q, p, s₁, t₁, t₂, s₂, t₃, s₃, n, m]
    have dj : ∀ {u v : Finset V} {a b : V}, Disjoint u v → a ∈ u → b ∈ v → a ≠ b := fun d ha hb e => Finset.disjoint_left.1 d ha (e ▸ hb)
    have inj : Function.Injective f := by
      rw [← List.nodup_ofFn]
      have a1 := pn (rD hm.1); have a2 := pn (rD nr); have a3 := pn (sD f1.1); have a4 := pn (sD f2.1); have a5 := pn (sD k1)
      have a6 := pn (tD g1.1); have a7 := pn (tD g2.1); have a8 := pn (tD l1)
      have b1 := dj d1 qr f1.1; have b2 := dj d1 qr f2.1; have b3 := dj d1 qr k1; have b4 := dj d2 qr g1.1; have b5 := dj d2 qr g2.1; have b6 := dj d2 qr l1
      have c1 := dj d1 nr f1.1; have c2 := dj d1 nr f2.1; have c3 := dj d1 nr k1; have c4 := dj d2 nr g1.1; have c5 := dj d2 nr g2.1; have c6 := dj d2 nr l1
      have e1 := dj d1 hm.1 f1.1; have e2 := dj d1 hm.1 f2.1; have e3 := dj d1 hm.1 k1; have e4 := dj d2 hm.1 g1.1; have e5 := dj d2 hm.1 g2.1; have e6 := dj d2 hm.1 l1
      have i1 := dj d3 f1.1 g1.1; have i2 := dj d3 f1.1 g2.1; have i3 := dj d3 f1.1 l1; have i4 := dj d3 f2.1 g1.1; have i5 := dj d3 f2.1 g2.1; have i6 := dj d3 f2.1 l1
      have j1 := dj d3 k1 g1.1; have j2 := dj d3 k1 g2.1; have j3 := dj d3 k1 l1
      clear * - pq a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6 e1 e2 e3 e4 e5 e6 i1 i2 i3 i4 i5 i6 j1 j2 j3 mq nq nm n1 n2 k2 k3 l2 l3
      simp only [f, List.ofFn_succ, List.ofFn_zero, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one, Matrix.cons_val_one, List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
    have hp := picture_of (L := implies) hx inj (fun i j hij => ?_) 1 0 npq (by decide +kernel)
    · have sub : Set.range f ⊆ B := by
        rintro _ ⟨i, rfl⟩
        have dB : ∀ {w}, w ∈ D → w ∈ B := fun hw => ((mD _).1 hw).1
        fin_cases i
        exacts [qB, pB, dB (sD f1.1), dB (tD g1.1), dB (tD g2.1), dB (sD f2.1), dB (tD l1), dB (sD k1), dB (rD nr), dB (rD hm.1)]
      have e : Set.range f = B := Set.eq_of_subset_of_ncard_le sub (by
        rw [← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ]; simpa using hB) (Set.toFinite _)
      rw [e] at hp
      exact ⟨f, hp, rfl, rfl⟩
    · have : ∀ i j, joined implies i j → (i, j) ∈ ([(0, 8), (0, 9), (8, 9), (2, 5), (2, 7), (5, 7), (3, 4), (3, 6), (4, 6), (1, 6), (1, 7), (1, 8), (9, 2), (9, 3), (5, 4)] : List (Fin 10 × Fin 10)) ∨
          (j, i) ∈ ([(0, 8), (0, 9), (8, 9), (2, 5), (2, 7), (5, 7), (3, 4), (3, 6), (4, 6), (1, 6), (1, 7), (1, 8), (9, 2), (9, 3), (5, 4)] : List (Fin 10 × Fin 10)) := by decide +kernel
      have all : ∀ e ∈ ([(0, 8), (0, 9), (8, 9), (2, 5), (2, 7), (5, 7), (3, 4), (3, 6), (4, 6), (1, 6), (1, 7), (1, 8), (9, 2), (9, 3), (5, 4)] : List (Fin 10 × Fin 10)), Orth x (f e.1) (f e.2) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨(hr.adj qr nr nq.symm).2, (hr.adj qr hm.1 mq.symm).2, (hr.adj nr hm.1 nm).2, (hs.adj f1.1 f2.1 n1).2, (hs.adj f1.1 k1 k2.symm).2, (hs.adj f2.1 k1 k3.symm).2,
          (ht.adj g1.1 g2.1 n2).2, (ht.adj g1.1 l1 l2.symm).2, (ht.adj g2.1 l1 l3.symm).2, o4, o3, on, e1.2, e2.2, e3.2⟩
      rcases this i j hij with e | e
      exacts [all _ e, sym0 (all _ e)]
  have hT' : ∀ u, u ∈ tris G D ↔ u = r ∨ u = s ∨ u = t := fun u => by rw [hT]; simp
  have q3 : q ∈ r ∨ q ∈ s ∨ q ∈ t := by
    have m : ∀ u, u = r ∨ u = s ∨ u = t → u ⊆ D ∧ u.card = 3 := fun u hu => ⟨(mem_tris.1 ((hT' u).2 hu)).1, (mem_tris.1 ((hT' u).2 hu)).2.2⟩
    have mr := m r (Or.inl rfl); have ms := m s (Or.inr (Or.inl rfl)); have mt := m t (Or.inr (Or.inr rfl))
    have : r ∪ (s ∪ t) = D := Finset.eq_of_subset_of_card_le (Finset.union_subset mr.1 (Finset.union_subset ms.1 mt.1)) (by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.2 ⟨d1, d2⟩), Finset.card_union_of_disjoint d3]; omega)
    rw [← this] at qD
    simpa using qD
  rcases q3 with k | k | k
  · exact main r s t d1 d2 d3 hT' k
  · exact main s r t d1.symm d3 d2 (fun u => by rw [hT']; tauto) k
  · exact main t r s d2.symm d3.symm d1 (fun u => by rw [hT']; tauto) k

/-- The ten-ray side has ten rays. -/
theorem IsImplies.card {S : Set V} {p q : V} (h : IsImplies x S p q) : S.ncard = 10 := by
  obtain ⟨f, ⟨inj, rfl, -⟩, -⟩ := h
  rw [← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ]; simp

/-- The eight-ray side has eight rays. -/
theorem IsClifton.card {S : Set V} {p q : V} (h : IsClifton x S p q) : S.ncard = 8 := by
  obtain ⟨f, ⟨inj, rfl, -⟩, -⟩ := h
  rw [← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ]; simp

/-- What a colouring does on a picture. -/
theorem Picture.rules {S c : Set V} {n : ℕ} {L : List (Finset (Fin n))} {f : Fin n → V} (hf : Picture x S L f) (hc : IsColouring x S c) :
    (∀ i j, joined L i j → f i ∈ c → f j ∉ c) ∧ ∀ i j k, joined L i j → joined L i k → joined L j k → f i ∈ c ∨ f j ∈ c ∨ f k ∈ c := by
  refine ⟨fun i j hij hi hj => hc.not_orth _ hi _ hj (hf.1.ne hij.1) ((hf.2.2 i j).2 hij), fun i j k h1 h2 h3 => ?_⟩
  obtain ⟨l, hl⟩ := hc.meets ![f i, f j, f k] (by
    intro a b ab
    have := (hf.2.2 i j).2 h1; have := (hf.2.2 i k).2 h2; have := (hf.2.2 j k).2 h3
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl ab | assumption | exact sym0 (by assumption)) (by
    intro a; rw [hf.2.1]; fin_cases a <;> exact ⟨_, rfl⟩)
  fin_cases l
  exacts [Or.inl hl, Or.inr (Or.inl hl), Or.inr (Or.inr hl)]

/-- **The type of the ten-ray side is exactly 00, 01, 11.** -/
theorem IsImplies.typ {S : Set V} {p q : V} (h : IsImplies x S p q) : typ2 x S p q = {s | s ≠ (true, false)} := by
  obtain ⟨f, hf, rfl, rfl⟩ := h
  ext ⟨s, t⟩
  constructor
  · rintro ⟨c, hc, h1, h2⟩ e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have p1 := h1.1 rfl
    have p2 : f 0 ∉ c := fun k => by have := h2.2 k; exact absurd this (by decide)
    obtain ⟨no, base⟩ := hf.rules hc
    have n6 := no 1 6 (by decide) p1
    have n7 := no 1 7 (by decide) p1
    have n8 := no 1 8 (by decide) p1
    have k9 := ((base 0 8 9 (by decide) (by decide) (by decide)).resolve_left p2).resolve_left n8
    have n2 := no 9 2 (by decide) k9
    have n3 := no 9 3 (by decide) k9
    have k5 := ((base 2 5 7 (by decide) (by decide) (by decide)).resolve_left n2).resolve_right n7
    have k4 := ((base 3 4 6 (by decide) (by decide) (by decide)).resolve_left n3).resolve_right n6
    exact no 4 5 (by decide) k4 k5
  · intro hst
    have key : ∀ s t : Bool, (s, t) ≠ (true, false) → ∃ u : Finset (Fin 10), (∀ i ∈ u, ∀ j ∈ u, ¬joined implies i j) ∧
        (∀ i j k, joined implies i j → joined implies i k → joined implies j k → i ∈ u ∨ j ∈ u ∨ k ∈ u) ∧ (s = true ↔ 1 ∈ u) ∧ (t = true ↔ 0 ∈ u) := by
      intro s t h
      cases s <;> cases t
      · exact ⟨{8, 2, 4}, by decide +kernel, by decide +kernel, by decide, by decide⟩
      · exact ⟨{0, 2, 4}, by decide +kernel, by decide +kernel, by decide, by decide⟩
      · exact absurd rfl h
      · exact ⟨{0, 1, 2, 4}, by decide +kernel, by decide +kernel, by decide, by decide⟩
    obtain ⟨u, h1, h2, h3, h4⟩ := key s t hst
    obtain ⟨c, hc, hm⟩ := hf.colouring u h1 h2
    exact ⟨c, hc, h3.trans (hm 1).symm, h4.trans (hm 0).symm⟩

end SmallCuts
