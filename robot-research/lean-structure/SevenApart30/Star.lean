import SevenApart30.Centre

/-!
# The seven bases away from the centre satisfy `Star` (math-model 056f, 056g)
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual
open TwelveInterior hiding pos

namespace SevenApart30

variable {V : Type} [Fintype V] {x : V → E}

/-- Two different bases through a ray. -/
lemma times_two {L : Finset (Finset V)} {v : V} {s s' : Finset V} (h1 : s ∈ L) (h2 : s' ∈ L) (h3 : s ≠ s') (h4 : v ∈ s) (h5 : v ∈ s') :
    2 ≤ times L v := by
  rw [← Finset.card_pair h3]
  refine Finset.card_le_card fun r hr => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  exacts [Finset.mem_filter.2 ⟨h1, h4⟩, Finset.mem_filter.2 ⟨h2, h5⟩]

lemma times_three {L : Finset (Finset V)} {v : V} {s s' s'' : Finset V} (h1 : s ∈ L) (h2 : s' ∈ L) (h2' : s'' ∈ L) (h3 : s ≠ s')
    (h3' : s ≠ s'') (h3'' : s' ≠ s'') (h4 : v ∈ s) (h5 : v ∈ s') (h5' : v ∈ s'') : 3 ≤ times L v := by
  rw [← Finset.card_eq_three.2 ⟨s, s', s'', h3, h3', h3'', rfl⟩]
  refine Finset.card_le_card fun r hr => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  exacts [Finset.mem_filter.2 ⟨h1, h4⟩, Finset.mem_filter.2 ⟨h2, h5⟩, Finset.mem_filter.2 ⟨h2', h5'⟩]

namespace Centre
variable {t : Finset V} {e : Fin 3 → E} {p : Fin 3 → V} (h : Eleven x) (C : Centre x t e p) {b : Fin 7 → Fin 3 → V}
  (B : Listing x (allBases x) e b)
include h C B

lemma ray_notin (k : Fin 7) (j : Fin 3) : b k j ∉ t := fun hv => by
  obtain ⟨i, hi⟩ := C.all _ hv
  exact (mem_residual.1 (B.mem k)).2 _ (B.mem_base k j) i (hi ▸ C.line i)

/-- An interior ray is in one of the seven bases. -/
lemma of_interior {v : V} (hv : Interior (at_ x e v)) : ∃ k j, b k j = v :=
  kept_interior h.real h.rays C.frame B (Or.inr (h.cover v)) hv

/-- A ray that occurs twice in the sense of `Twice` is a shared ray outside the centre. -/
lemma of_twice {u : Vec} (hu : Twice (fam x e b) (planeRays x e) u) : ∃ v, at_ x e v = u ∧ v ∉ t ∧ times (allBases x) v = 2 := by
  rcases hu with ⟨k, l, hkl, ⟨j, hj⟩, j', hj'⟩ | ⟨⟨k, j, hj⟩, i, hi, g, hg, o⟩
  · have e' : b k j = b l j' := at_inj h.rays C.frame (hj.trans hj'.symm)
    refine ⟨b k j, hj, C.ray_notin h B k j, le_antisymm (h.le_two _) ?_⟩
    exact times_two (B.base k) (B.base l) (fun e => hkl (B.one _ _ e)) (B.mem_base k j) (e' ▸ B.mem_base l j')
  · obtain ⟨v, hv, rfl⟩ := mem_planeRays.1 hi
    obtain ⟨w, hw, rfl⟩ := mem_planeRays.1 hg
    have e' : b k j = v := at_inj h.rays C.frame hj
    subst e'
    refine ⟨b k j, rfl, C.ray_notin h B k j, le_antisymm (h.le_two _) ?_⟩
    refine times_two (B.base k) (C.wing h hv hw ((orth_iff C.frame).2 o)) (fun e' => ?_) (B.mem_base k j) (by simp)
    have : p i ∈ Finset.univ.image (b k) := by rw [e']; simp
    exact (mem_residual.1 (B.mem k)).2 _ this i (C.line i)

/-- **A shared ray outside the centre occurs twice in the sense of `Twice`.** -/
lemma twice_of {v : V} (vt : v ∉ t) (hv : times (allBases x) v = 2) : Twice (fam x e b) (planeRays x e) (at_ x e v) := by
  obtain ⟨s, s', hss, hs⟩ := Finset.card_eq_two.1 hv
  have m1 : s ∈ (allBases x).filter fun t => v ∈ t := by rw [hs]; simp
  have m2 : s' ∈ (allBases x).filter fun t => v ∈ t := by rw [hs]; simp
  obtain ⟨m1, v1⟩ := Finset.mem_filter.1 m1
  obtain ⟨m2, v2⟩ := Finset.mem_filter.1 m2
  have vp : ∀ i, p i ≠ v := fun i e' => vt (e' ▸ C.mem i)
  -- a base with an axis
  have ax : ∀ s ∈ allBases x, v ∈ s → s ∉ residual x (allBases x) e → ∃ i, p i ∈ s := fun s hs _ hr => by
    rw [mem_residual] at hr; push Not at hr
    obtain ⟨w, hw, i, hi⟩ := hr hs
    exact ⟨i, onLine_unique h.rays (C.line i) hi ▸ hw⟩
  have res : ∀ s ∈ residual x (allBases x) e, v ∈ s → ∃ k, s = Finset.univ.image (b k) ∧ ∃ j, b k j = v := fun s hs hv => by
    obtain ⟨k, rfl⟩ := B.all s hs
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hv
    exact ⟨k, rfl, j, hj⟩
  -- one residual base and one with an axis
  have mix : ∀ s s', s ∈ residual x (allBases x) e → s' ∈ allBases x → s' ∉ residual x (allBases x) e → v ∈ s → v ∈ s' →
      Twice (fam x e b) (planeRays x e) (at_ x e v) := by
    intro s s' hs hs' hr v1 v2
    obtain ⟨k, -, j, hj⟩ := res s hs v1
    obtain ⟨i, hi⟩ := ax s' hs' v2 hr
    right
    refine ⟨⟨k, j, by simp only [fam, hj]⟩, i, ?_⟩
    have o := (h.real s' hs').2.2 _ hi _ v2 (vp i)
    have z := (C.axis_orth h).1 o
    have pv : Pl i (at_ x e v) := by
      rcases classify (coords_ne C.frame (h.rays.ne_zero v)) with a | ⟨i', a⟩ | ⟨i', a⟩
      · exact absurd z (a i)
      · obtain rfl : i = i' := by by_contra hii; exact a.2 i hii z
        exact a
      · exact absurd (C.of_axis h a).symm (vp i')
    obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (s := s'.erase (p i)) (by rw [Finset.card_erase_of_mem hi, (h.real s' hs').1]; norm_num) v
    obtain ⟨hwp, hw⟩ := Finset.mem_erase.1 hw
    have ow := (h.real s' hs').2.2 _ hi _ hw hwp.symm
    have ovw := (h.real s' hs').2.2 _ v2 _ hw hwv.symm
    have pw : Pl i (at_ x e w) := by
      rcases C.plane_cases h pv ovw with a | a | a
      exacts [absurd ((C.axis_orth h).1 ow) (a i), a, absurd a hwp]
    exact ⟨mem_planeRays.2 ⟨v, pv, rfl⟩, _, mem_planeRays.2 ⟨w, pw, rfl⟩, (orth_iff C.frame).1 ovw⟩
  by_cases r1 : s ∈ residual x (allBases x) e <;> by_cases r2 : s' ∈ residual x (allBases x) e
  · obtain ⟨k, hk, j, hj⟩ := res s r1 v1
    obtain ⟨l, hl, j', hj'⟩ := res s' r2 v2
    exact Or.inl ⟨k, l, fun e' => hss (by rw [hk, hl, e']), ⟨j, by simp only [fam, hj]⟩, j', by simp only [fam, hj']⟩
  · exact mix s s' r1 m2 r2 v1 v2
  · exact mix s' s r2 m1 r1 v2 v1
  · exfalso
    obtain ⟨i, hi⟩ := ax s m1 v1 r1
    obtain ⟨j, hj⟩ := ax s' m2 v2 r2
    by_cases hij : i = j
    · subst hij; exact hss (EssentialBases.eq_of_common h.rays h.real m1 m2 (vp i) hi v1 hj v2)
    · exact vt (EssentialBases.close h.rays h.real C.base (C.mem i) (C.mem j) (C.inj.ne hij)
        ((h.real s m1).2.2 _ hi _ v1 (vp i)) ((h.real s' m2).2.2 _ hj _ v2 (vp j)))

/-- **Sections 1 and 3 of 056f, sections 1 to 3 of 056g.** -/
theorem star : Star (fam x e b) (planeRays x e) := by
  have hx := h.rays
  have hT := h.real
  have he := C.frame
  -- from the escape lemma to a ray of the seven bases
  have esc : ∀ i, ∀ g ∈ planeRays x e i, ∃ v, at_ x e v = g ∧ Pl i (at_ x e v) ∧
      ∃ w, ⟪x v, x w⟫_ℝ = 0 ∧ (∀ s ∈ allBases x, v ∈ s → w ∉ s) ∧ (Interior (at_ x e w) ∨ Pl i (at_ x e w)) := by
    intro i g hg
    obtain ⟨v, hv, rfl⟩ := mem_planeRays.1 hg
    obtain ⟨w, -, o, hwp, hw⟩ := C.escape h hv ((allBases x).filter fun s => v ∈ s) (fun s hs => by simp [hs]) (Finset.filter_subset _ _)
    refine ⟨v, rfl, hv, w, o, fun s hs hvs => hw s (Finset.mem_filter.2 ⟨hs, hvs⟩), ?_⟩
    rcases C.plane_cases h hv o with a | a | a
    exacts [Or.inl a, Or.inr a, absurd a hwp]
  have kn : ∀ i, ∀ u ∈ planeRays x e i, (∃ k j, fam x e b k j = u) ∨ ∃ h ∈ planeRays x e i, dot u h = 0 := fun i u hu => by
    obtain ⟨v, hv, rfl⟩ := mem_planeRays.1 hu
    obtain ⟨s, hs, hvs⟩ := h.cover v
    rcases plane_known hT hx he B hs hvs hv with ⟨k, j, hj⟩ | ⟨w, -, h1, h2⟩
    · exact Or.inl ⟨k, j, congrArg (at_ x e) hj⟩
    · exact Or.inr ⟨_, mem_planeRays.2 ⟨w, h1, rfl⟩, (orth_iff he).1 h2⟩
  refine ⟨planes_of hx he b, kn, blocked_of hx hT h.unc he B, weights_of hx hT h.unc he B, fun i => ?_, fun i g hg _ => ?_, fun i g hg hn => ?_,
    ?_, fun u v hu hv => ?_, ?_, ?_⟩
  · obtain ⟨g, g', hgg, hs⟩ := Finset.card_eq_two.1 (C.two_paired h i)
    have mem : ∀ u, u ∈ paired (planeRays x e i) ↔ u = g ∨ u = g' := fun u => by rw [hs]; simp
    obtain ⟨h1, h2, h2', h3⟩ := Finset.mem_filter.1 ((mem g).2 (Or.inl rfl))
    have : h2 = g' := by
      rcases (mem h2).1 (Finset.mem_filter.2 ⟨h2', g, h1, by rw [dot_comm]; exact h3⟩) with a | a
      · subst a; exact absurd h3 (EssentialBases.dot_self_ne (Pl.nonzero ((planes_of hx he b).plane i _ h1)))
      · exact a
    subst this
    exact ⟨g, h1, h2, h2', h3, fun u hu u' hu' o => (mem u).1 (Finset.mem_filter.2 ⟨hu, u', hu', o⟩)⟩
  · obtain ⟨v, rfl, hv, w, o, hw, a | a⟩ := esc i g hg
    · obtain ⟨k, j, rfl⟩ := C.of_interior h B a
      exact ⟨k, j, a, (orth_iff he).1 o⟩
    · exact absurd (by simp) (hw _ (C.wing h hv a o) (by simp))
  · obtain ⟨v, rfl, hv, w, o, hw, a | a⟩ := esc i g hg
    · obtain ⟨k, j, rfl⟩ := C.of_interior h B a
      refine ⟨k, j, a, (orth_iff he).1 o, fun l ⟨j', hj'⟩ j'' hj'' => ?_⟩
      have e1 : b l j' = v := at_inj hx he hj'
      have e2 : b l j'' = b k j := at_inj hx he hj''
      exact hw _ (B.base l) (e1 ▸ B.mem_base l j') (e2 ▸ B.mem_base l j'')
    · exact absurd ((orth_iff he).1 o) (hn _ (mem_planeRays.2 ⟨w, a, rfl⟩))
  · -- closed
    have pre : ∀ u, Present (fam x e b) (planeRays x e) u → ∃ v, at_ x e v = u ∧ ∀ i, ¬OnLine x (e i) v := by
      rintro u (⟨k, j, rfl⟩ | ⟨i, hi⟩)
      · exact ⟨b k j, rfl, (mem_residual.1 (B.mem k)).2 _ (B.mem_base k j)⟩
      · obtain ⟨v, hv, rfl⟩ := mem_planeRays.1 hi
        exact ⟨v, rfl, fun j hj => C.plane_notin h hv (onLine_unique hx (C.line j) hj ▸ C.mem j)⟩
    intro u v w hu hv hw o1 o2 o3
    obtain ⟨a, rfl, ha⟩ := pre u hu
    obtain ⟨c, rfl, hc⟩ := pre v hv
    obtain ⟨d, rfl, hd⟩ := pre w hw
    have o1 := (orth_iff he).2 o1; have o2 := (orth_iff he).2 o2; have o3 := (orth_iff he).2 o3
    have ne : ∀ {v w : V}, ⟪x v, x w⟫_ℝ = 0 → v ≠ w := fun o e' => by subst e'; exact hx.ne_zero _ (inner_self_eq_zero.1 o)
    have hb := mem_all (ne o1) (ne o2) (ne o3) o1 o2 o3
    obtain ⟨k, hk⟩ := B.all _ (mem_residual.2 ⟨hb, fun v hv => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption⟩)
    have get : ∀ v ∈ ({a, c, d} : Finset V), ∃ j, fam x e b k j = at_ x e v := fun v hv => by
      rw [← hk] at hv
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv; exact ⟨j, rfl⟩
    exact ⟨k, get a (by simp), get c (by simp), get d (by simp)⟩
  · obtain ⟨a, rfl, a1, a2⟩ := C.of_twice h B hu
    obtain ⟨c, rfl, c1, c2⟩ := C.of_twice h B hv
    rw [C.shared_unique h a2 c2 a1 c1]
  · intro k l m j j' j'' hkl hkm hlm e1 e2
    have e1 : b k j = b l j' := at_inj hx he e1
    have e2 : b k j = b m j'' := at_inj hx he e2
    have := times_three (B.base k) (B.base l) (B.base m) (fun e => hkl (B.one _ _ e)) (fun e => hkm (B.one _ _ e))
      (fun e => hlm (B.one _ _ e)) (B.mem_base k j) (e1 ▸ B.mem_base l j') (e2 ▸ B.mem_base m j'')
    have := h.le_two (b k j); omega
  · intro k l j j' hkl e1 i hi g hg o
    have e1 : b k j = b l j' := at_inj hx he e1
    obtain ⟨v, hv, hv'⟩ := mem_planeRays.1 hi
    obtain ⟨w, hw, rfl⟩ := mem_planeRays.1 hg
    have e2 : v = b k j := at_inj hx he hv'
    subst e2
    have wb := C.wing h hv hw ((orth_iff he).2 o)
    have nb : ∀ k', Finset.univ.image (b k') ≠ {p i, b k j, w} := fun k' e' => by
      have : p i ∈ Finset.univ.image (b k') := by rw [e']; simp
      exact (mem_residual.1 (B.mem k')).2 _ this i (C.line i)
    have := times_three (B.base k) (B.base l) wb (fun e => hkl (B.one _ _ e)) (nb k) (nb l) (B.mem_base k j) (e1 ▸ B.mem_base l j') (by simp)
    have := h.le_two (b k j); omega

end Centre

/-- The kinds of the seven bases, one or two sides of every label. -/
theorem Centre.form {t : Finset V} {e : Fin 3 → E} {p : Fin 3 → V} (h : Eleven x) (h30 : Fintype.card V ≤ 30) (C : Centre x t e p) :
    ∃ (e' : Fin 3 → E) (p' : Fin 3 → V) (b : Fin 7 → Fin 3 → V) (n : Fin 7), Centre x t e' p' ∧ Listing x (allBases x) e' b ∧
      ∀ a, HasKind (fam x e' b a) (kind (forms n a)) := by
  obtain ⟨b, B⟩ := exists_listing h.real (C.seven h)
  choose w hw using B.has_kind h.real C.frame
  have h1 : ∀ i, ∃ k b, w k = .inr (i, b) := fun i => by
    obtain ⟨s, hs, v, hv, o⟩ := C.contact h i
    obtain ⟨k, rfl⟩ := B.all s hs
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
    have o : fam x e b k j i = 0 := o
    rcases B.ray_cases h.rays h.real C.frame k j with a | ⟨i', a⟩
    · exact absurd o (a i)
    · obtain rfl : i = i' := by by_contra hii; exact a.2 i hii o
      exact ⟨k, kind_of_plane (hw k) a⟩
  have h2 : ∀ i, (Finset.univ.filter fun k => ∃ b, w k = .inr (i, b)).card ≤ 2 := fun i => by
    have f5 := C.five h h30 i
    rw [← card_far h.rays h.real C.frame B i] at f5
    have dis : Disjoint (Finset.univ.filter fun k => ∃ b, w k = .inr (i, b)) (far (fam x e b) i) := by
      rw [Finset.disjoint_left]
      intro k hk hf
      obtain ⟨b', hb'⟩ := (Finset.mem_filter.1 hk).2
      have := hw k; rw [hb'] at this
      obtain ⟨j, hj⟩ := plane_of_kind this
      exact (Finset.mem_filter.1 hf).2 j hj.1
    have := Finset.card_le_univ ((Finset.univ.filter fun k => ∃ b, w k = .inr (i, b)) ∪ far (fam x e b) i)
    rw [Finset.card_union_of_disjoint dis, Fintype.card_fin] at this
    omega
  obtain ⟨π, r, n, s, hs⟩ := words_seven w (fun m i => blockers hw (B.not_selectable h.real h.unc C.frame) m i) h1 h2
  refine ⟨_, _, b ∘ s, n, C.moved π r, (B.moved π r).reorder s, fun a => ?_⟩
  rw [← hs]; exact moved_kind π r C.frame (t := fun j => x (b (s a) j)) (hw (s a))

end SevenApart30
