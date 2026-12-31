import TwelveUnknown.Step

/-! # Every component gives a step, or is the six (072g sections 1 to 5, 072h section 2) -/

open scoped InnerProductSpace
open TriangleRules BowTies LinearRelations OneOffPlanes OneCut

namespace TwelveUnknown

variable {V : Type} [Fintype V] {x y : V → E} {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E} {U : Set V}

/-- Some rays of `U` become known. -/
def Gives (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (y : V → E) (U : Set V) : Prop :=
  ∃ C ⊆ U, ∃ n, Within K b n (y '' C) ∧ Pays C.ncard n

theorem card3 {C : Set V} (u v w : V) (hu : u ∈ C) (hv : v ∈ C) (hw : w ∈ C) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) : 3 ≤ C.ncard :=
  ncard_of_list [u, v, w] (by simp [uv, uw, vw]) (by simp [hu, hv, hw])

section
variable (hx : IsSmallestKS x) (hG : GramIn K b) (hy : RealEmbeddings.Assignment x y) (h : Island K b x y U)
include hx hG hy h

/-- Every vertex has two neighbours inside. -/
theorem two_inside (v : U) : ∃ p q : U, p ≠ q ∧ (inner' x U).Adj v p ∧ (inner' x U).Adj v q := by
  have h1 := h.outside hG (noCollision_of_smallest hx) hy
  obtain ⟨p, q, r, vp, vq, vr, pq, qr, rp⟩ := RaySign.neighbours_of_third (third_of_critical (rayCritical_of_smallest hx) v)
  by_cases hp : p ∈ U <;> by_cases hq : q ∈ U
  · exact ⟨⟨p, hp⟩, ⟨q, hq⟩, fun e => pq (congrArg Subtype.val e), vp, vq⟩
  · have hr' : r ∈ U := by by_contra h; exact qr (h1 v v.2 q hq r h vq vr)
    exact ⟨⟨p, hp⟩, ⟨r, hr'⟩, fun e => rp (congrArg Subtype.val e).symm, vp, vr⟩
  · have hr' : r ∈ U := by by_contra h; exact rp (h1 v v.2 r h p hp vr vp)
    exact ⟨⟨q, hq⟩, ⟨r, hr'⟩, fun e => qr (congrArg Subtype.val e), vq, vr⟩
  · exact absurd (h1 v v.2 p hp q hq vp vq) pq

theorem three_card (v : U) : 3 ≤ U.ncard := by
  obtain ⟨p, q, pq, vp, vq⟩ := two_inside hx hG hy h v
  exact card3 (v : V) p q v.2 p.2 q.2 vp.1 vq.1 fun e => pq (Subtype.ext e)

/-- With an unmarked vertex there are at least five. -/
theorem five_card {v : U} (hv : ¬mark x U v) : 5 ≤ U.ncard := by
  have hr := hx.ks.isRays
  obtain ⟨p, q, r, vp, vq, vr, pq, qr, rp⟩ := RaySign.neighbours_of_third (third_of_critical (rayCritical_of_smallest hx) v)
  have i : ∀ {p}, (orthGraph x).Adj v p → p ∈ U := fun {p} a => by by_contra h; exact hv ⟨p, h, a⟩
  have sq : ∀ {a c d : V}, (orthGraph x).Adj v a → (orthGraph x).Adj v c → (orthGraph x).Adj d a → (orthGraph x).Adj d c → d ≠ v → a = c := fun {a c d} h1 h2 h3 h4 h5 => by
    by_contra ac; exact no_ring_of_four hr (a := (v : V)) (b := a) (c := d) (d := c) h5.symm ac h1.2 (sym0 h3.2) h4.2 (sym0 h2.2)
  -- a further neighbour of `p` or `q`
  have F : ∀ {p q r : V}, (orthGraph x).Adj v p → (orthGraph x).Adj v q → (orthGraph x).Adj v r → p ≠ q → q ≠ r → r ≠ p → ¬(orthGraph x).Adj p q → 5 ≤ U.ncard := by
    intro p q r vp vq vr pq qr rp npq
    -- one of them is not adjacent to `r`
    have G : ∀ {p q : V}, (orthGraph x).Adj v p → (orthGraph x).Adj v q → p ≠ q → q ≠ r → r ≠ p → ¬(orthGraph x).Adj p q → ¬(orthGraph x).Adj p r → 5 ≤ U.ncard := by
      intro p q vp vq pq qr rp npq npr
      obtain ⟨s, s', ss, a, a'⟩ := two_inside hx hG hy h ⟨p, i vp⟩
      obtain ⟨d, hd, ad, dv⟩ : ∃ d ∈ U, (orthGraph x).Adj p d ∧ d ≠ v := by
        by_cases e : (s : V) = v
        · exact ⟨s', s'.2, a', fun e' => ss (Subtype.ext (e.trans e'.symm))⟩
        · exact ⟨s, s.2, a, e⟩
      refine ncard_of_list [(v : V), p, q, r, d] ?_ (by simp [i vp, i vq, i vr, hd])
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨vp.1, vq.1, vr.1, dv.symm⟩, ⟨pq, rp.symm, ad.1⟩, ⟨qr, fun e => npq (e ▸ ad)⟩, fun e => npr (e ▸ ad)⟩
    by_cases hpr : (orthGraph x).Adj p r
    · by_cases hqr : (orthGraph x).Adj q r
      · exact absurd (sq vp vq hpr.symm hqr.symm vr.1.symm) pq
      · exact G vq vp pq.symm rp.symm qr.symm (fun a => npq a.symm) hqr
    · exact G vp vq pq qr rp npq hpr
  by_cases h1 : (orthGraph x).Adj p q
  · by_cases h2 : (orthGraph x).Adj q r
    · exact absurd (sq vp vr h1.symm h2 vq.1.symm) rp.symm
    · exact F vq vr vp qr rp pq h2
  · exact F vp vq vr pq qr rp h1

/-- A base of three marks. -/
theorem base_step {a c d : U} (t : (marked x U).Tri a c d) (ha : mark x U a) (hc : mark x U c) (hd : mark x U d) : Gives K b y U := by
  have M := fun {v : U} => mark_plane hG hy h (v := v)
  refine ⟨{(a : V), (c : V), (d : V)}, by rintro _ (rfl | rfl | rfl); exacts [a.2, c.2, d.2], 2, ?_, Or.inl ⟨?_, le_rfl⟩⟩
  · refine (marked_base hG (M ha) (M hc) (M hd) (hy.orth _ _ t.1.1 t.1.2) (hy.orth _ _ t.2.1.1 t.2.1.2) (hy.orth _ _ t.2.2.1 t.2.2.2)).mono le_rfl ?_
    rintro _ ⟨v, hv, rfl⟩; rcases hv with rfl | rfl | rfl <;> simp
  · exact card3 (a : V) c d (by simp) (by simp) (by simp) t.1.1 t.2.1.1 t.2.2.1

/-- Three groups. -/
theorem groups_step (hg : (marked x U).Groups) (nb : ∀ a c d, (marked x U).Tri a c d → ¬(mark x U a ∧ mark x U c ∧ mark x U d)) : Gives K b y U := by
  have nc := noCollision_of_smallest hx
  have hr := hx.ks.isRays
  obtain ⟨a, a', c, c', d, d', ma, mc, md, sa, sc, sd, nac, nad, ncd, ac, c'd, d'a'⟩ := hg
  have symm : ∀ {p q : U}, (marked x U).Same p q → (marked x U).Same q p := fun {p q} h => h.elim (fun h => Or.inl h.symm) fun ⟨h, q, hq, h1, h2⟩ => Or.inr ⟨h.symm, q, hq, h2, h1⟩
  have h1 := h.outside hG nc hy
  have tr : ∀ {p q r : U}, (marked x U).Same p q → (marked x U).Same p r → (marked x U).Same q r := by
    intro p q r h2 h3
    rcases h2 with rfl | ⟨pq, s, hs, ps, qs⟩
    · exact h3
    rcases h3 with rfl | ⟨pr, s', hs', ps', rs'⟩
    · exact symm (Or.inr ⟨pq, s, hs, ps, qs⟩)
    · left
      have := h1 p p.2 s hs s' hs' ps ps'; subst this
      by_contra qr
      exact no_ring_of_four hr (a := (p : V)) (b := q) (c := s) (d := r) (fun e => hs (e ▸ p.2)) (fun e => qr (Subtype.ext e)) pq.2 qs.2 (sym0 rs'.2) (sym0 pr.2)
  have dis : ∀ {p p' q q' : U}, (marked x U).Same p p' → (marked x U).Same q q' → ¬(marked x U).Same p q → p ≠ q ∧ p ≠ q' ∧ p' ≠ q ∧ p' ≠ q' := by
    intro p p' q q' h2 h3 h4
    exact ⟨fun e => h4 (Or.inl e), fun e => h4 (by rw [e]; exact symm h3), fun e => h4 (by rw [← e]; exact h2), fun e => h4 (tr (symm h2) (by rw [e]; exact symm h3))⟩
  have mk : ∀ {p p' : U}, mark x U p → (marked x U).Same p p' → LinkedWings.Group K b {y p, y p'} := by
    rintro p p' ⟨q, hq, a⟩ hs
    rcases hs with rfl | ⟨pp, s, hs, ps, ps'⟩
    · refine ⟨Or.inl ⟨y p, by simp⟩, y q, h.known p p.2 q hq a, fun v hv => ?_⟩
      have hv : v = y p := by simpa using hv
      rw [hv]; exact ⟨⟨hy.ne_zero _, h.out p p.2⟩, sw (hy.orth _ _ a.1 a.2)⟩
    · refine ⟨Or.inr ⟨y p, y p', hy.orth _ _ pp.1 pp.2, rfl⟩, y s, h.known p p.2 s hs ps, ?_⟩
      rintro _ (rfl | rfl)
      exacts [⟨⟨hy.ne_zero _, h.out p p.2⟩, sw (hy.orth _ _ ps.1 ps.2)⟩, ⟨⟨hy.ne_zero _, h.out p' p'.2⟩, sw (hy.orth _ _ ps'.1 ps'.2)⟩]
  have dy : ∀ {p q : U}, p ≠ q → LinkedWings.Differ (y p) (y q) := fun pq => nc y hy _ _ fun e => pq (Subtype.ext e)
  have o : ∀ {p q : U}, (marked x U).G.Adj p q → ⟪y p, y q⟫_ℝ = 0 := fun h => hy.orth _ _ h.1 h.2
  obtain ⟨a1, a2, a3, a4⟩ := dis sa sc nac
  obtain ⟨b1, b2, b3, b4⟩ := dis sa sd nad
  obtain ⟨c1, c2, c3, c4⟩ := dis sc sd ncd
  have TG : LinkedWings.ThreeGroups K b ![{y a, y a'}, {y c, y c'}, {y d, y d'}] := by
    refine ⟨fun i => ?_, fun i j hij p hp q hq => ?_, fun i j hij => ?_⟩
    · fin_cases i
      exacts [mk ma sa, mk mc sc, mk md sd]
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> first
        | exact dy ‹_› | exact dy (Ne.symm ‹_›))
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact ⟨y a, Or.inl rfl, y c, Or.inl rfl, o ac⟩
      · exact ⟨y a', Or.inr rfl, y d', Or.inr rfl, sw (o d'a')⟩
      · exact ⟨y c, Or.inl rfl, y a, Or.inl rfl, sw (o ac)⟩
      · exact absurd rfl hij
      · exact ⟨y c', Or.inr rfl, y d, Or.inl rfl, o c'd⟩
      · exact ⟨y d', Or.inr rfl, y a', Or.inr rfl, o d'a'⟩
      · exact ⟨y d, Or.inl rfl, y c', Or.inr rfl, sw (o c'd)⟩
      · exact absurd rfl hij
  have W := within_of_degree (LinkedWings.three_groups_degree hG TG) (by
    rintro p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hp
    fin_cases i <;> rcases hi with rfl | rfl <;> exact hy.ne_zero _)
  refine ⟨Subtype.val '' {a, a', c, c', d, d'}, by rintro _ ⟨v, -, rfl⟩; exact v.2, 2, W.mono le_rfl ?_, Or.inr (Or.inl ⟨?_, by norm_num⟩)⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [Set.mem_iUnion]
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, Or.inl rfl⟩, ⟨0, Or.inr rfl⟩, ⟨1, Or.inl rfl⟩, ⟨1, Or.inr rfl⟩, ⟨2, Or.inl rfl⟩, ⟨2, Or.inr rfl⟩]
  · rw [Set.ncard_image_of_injective _ Subtype.val_injective]
    -- at most one group is a single mark
    have msame : ∀ {p q : U}, mark x U p → (marked x U).Same p q → mark x U q := fun {p q} hp h => h.elim (fun h => h ▸ hp) fun ⟨_, s, hs, _, qs⟩ => ⟨s, hs, qs⟩
    have sq : ∀ {p q r s : U}, (marked x U).G.Adj p q → (marked x U).G.Adj q r → (marked x U).G.Adj r s → (marked x U).G.Adj s p → p ≠ r → q ≠ s → False :=
      fun {p q r s} h1 h2 h3 h4 pr qs => no_ring_of_four hr (a := (p : V)) (b := q) (c := r) (d := s) (fun e => pr (Subtype.ext e)) (fun e => qs (Subtype.ext e)) h1.2 h2.2 h3.2 h4.2
    have two : ∀ {p q r r' : U}, mark x U p → mark x U q → mark x U r → (marked x U).Same r r' → (marked x U).G.Adj p q → (marked x U).G.Adj q r → (marked x U).G.Adj r' p →
        p ≠ r → q ≠ r' → False := by
      intro p q r r' mp mq mr hs h1 h2 h3 pr qr
      rcases hs with rfl | ⟨rr, -⟩
      · exact nb p q r ⟨h1, h3.symm, h2⟩ ⟨mp, mq, mr⟩
      · exact sq h1 h2 rr h3 pr qr
    by_cases ea : a = a'
    · subst ea
      have ec : c ≠ c' := by rintro rfl; exact two ma mc md sd ac c'd d'a' b1 c2
      have ed : d ≠ d' := by rintro rfl; exact two md ma mc sc d'a' ac c'd (Ne.symm c1) a2
      refine ncard_of_list [a, c, c', d, d'] ?_ (by simp)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨a1, a2, b1, b2⟩, ⟨ec, c1, c2⟩, ⟨c3, c4⟩, ed⟩
    by_cases ec : c = c'
    · subst ec
      have ed : d ≠ d' := by rintro rfl; exact two mc md (msame ma sa) (symm sa) c'd d'a' ac (Ne.symm a3) (Ne.symm b1)
      refine ncard_of_list [a, a', c, d, d'] ?_ (by simp)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨ea, a1, b1, b2⟩, ⟨a3, b3, b4⟩, ⟨c1, c2⟩, ed⟩
    · refine ncard_of_list [a, a', c, c', d] ?_ (by simp)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨ea, a1, a2, b1⟩, ⟨a3, a4, b3⟩, ⟨ec, c1⟩, c3⟩

end

/-- The size of a component that can be treated: at most twelve, or thirteen with the second table. -/
def Small (m : ℕ) : Prop := m ≤ 12 ∨ (m = 13 ∧ TableThirteen)

/-- **One step.**  A component of the unknown rays with at most twelve (thirteen) members: at least 3, 5 or 9 of its rays are together defined over an extension of
degree at most 2, 4 or 16, or it is the six. -/
theorem step (hx : IsSmallestKS x) (T : Thresholds) (tab : TableTwelve) (hn : Fintype.card V ≤ 31) (hG : GramIn K b) (hy : RealEmbeddings.Assignment x y) {v₀ : V}
    (h₀ : ¬IsKRay K b (y v₀)) (hc : Small (component x (kRays K b y) v₀).ncard) :
    Gives K b y (component x (kRays K b y) v₀) ∨ IsSix (marked x (component x (kRays K b y) v₀)) := by
  classical
  have nc := noCollision_of_smallest hx
  have cr := rayCritical_of_smallest hx
  have isl := comp_island (b := b) hG nc hy v₀
  have conn := comp_conn (x := x) (S := kRays K b y) (v₀ := v₀) h₀
  have mem : v₀ ∈ component x (kRays K b y) v₀ := component_self h₀
  have deg := fun v hpl => component_degree hx hG hy h₀ v hpl
  set U := component x (kRays K b y) v₀ with hU
  have MP := fun {v : U} => mark_plane hG hy isl (v := v)
  by_cases un : ∃ v : U, ¬mark x U v
  swap
  · -- all marked
    push Not at un
    obtain ⟨d1, -, -, d2⟩ := deg v₀ fun w hw _ => (MP (un ⟨w, hw⟩)).2
    exact Or.inl ⟨U, le_rfl, 2, within_of_degree ((partField_id y U).2 ⟨d1, d2 fun w hw => (MP (un ⟨w, hw⟩)).2⟩) (by rintro _ ⟨v, -, rfl⟩; exact hy.ne_zero v),
      Or.inl ⟨three_card hx hG hy isl ⟨v₀, mem⟩, le_rfl⟩⟩
  obtain ⟨v, hv⟩ := un
  by_cases un2 : ∃ a : U, v ≠ a ∧ ¬mark x U a
  swap
  · -- one unmarked vertex
    push Not at un2
    obtain ⟨d1, d2, -⟩ := deg v fun w hw e => (MP (un2 ⟨w, hw⟩ fun h => e (congrArg Subtype.val h).symm)).2
    exact Or.inl ⟨U, le_rfl, 4, within_of_degree ((partField_id y U).2 ⟨d1, d2⟩) (by rintro _ ⟨v, -, rfl⟩; exact hy.ne_zero v),
      Or.inr (Or.inl ⟨five_card hx hG hy isl hv, le_rfl⟩)⟩
  obtain ⟨a, va, ha⟩ := un2
  by_cases nb : ∀ a c d, (marked x U).Tri a c d → ¬(mark x U a ∧ mark x U c ∧ mark x U d)
  swap
  · push Not at nb
    obtain ⟨p, q, r, t, h1, h2, h3⟩ := nb
    exact Or.inl (base_step hx hG hy isl t h1 h2 h3)
  have S := shape cr (isl.outside hG nc hy) conn nb ⟨v, a, va, hv, ha⟩
  have Te := tests cr T hn (isl.outside hG nc hy)
  have cd : Fintype.card U = U.ncard := card_sub U
  have gen : ∀ {d : ℕ}, Generated (marked x U).G (marked x U).mark d → 9 ≤ U.ncard ∧ d ≤ 16 ∨ 5 ≤ U.ncard ∧ d ≤ 4 → Gives K b y U := fun g h =>
    ⟨U, le_rfl, _, generated_degree hG nc (third_of_critical cr) hy isl g, h.elim (fun h => Or.inr (Or.inr h)) fun h => Or.inr (Or.inl h)⟩
  rcases hc with hc | ⟨hc, tab'⟩
  · have := tab U (marked x U) (by rw [cd]; exact hc) S (by rw [cd]; exact Te)
    rw [cd] at this
    rcases this with ⟨m, g⟩ | ⟨m, g⟩ | ⟨m, g⟩ | ⟨m, g⟩ | ⟨-, g⟩ | ⟨m, g⟩ | ⟨m, g⟩ | ⟨-, g⟩
    · exact Or.inl (gen g (Or.inr (by omega)))
    · exact Or.inl (gen g (Or.inr (by omega)))
    · exact Or.inl (gen g (Or.inl (by omega)))
    · exact Or.inl (gen g (Or.inl (by omega)))
    · exact Or.inr g
    · exact Or.inl ⟨U, le_rfl, 16, nine_step hx T hn hG hy isl g, Or.inr (Or.inr ⟨by omega, le_rfl⟩)⟩
    · exact Or.inl ⟨U, le_rfl, 8, ten_step hx hG hy isl g, Or.inr (Or.inr ⟨by omega, by norm_num⟩)⟩
    · exact (twelve_step hx hG hy isl g).elim
  · by_cases ce : (marked x U).Centre
    · exact Or.inl (centre_step hx hG hy isl ce)
    by_cases gr : (marked x U).Groups
    · exact Or.inl (groups_step hx hG hy isl gr nb)
    · exact Or.inl (gen (tab' U (marked x U) (by rw [cd, hc]) S (by rw [← hc]; exact Te) ce gr) (Or.inl (by omega)))

end TwelveUnknown
