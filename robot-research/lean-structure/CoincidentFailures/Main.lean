import CoincidentFailures.Cost

/-!
# 085d, section 2: the theorems

* `one_normal`: a side has one normal, at one axis.
* `two_poles`: two orthogonal poles that miss only `F`: 6 sides, 7 bases disjoint from `F`, 8 if only 6 are sides.
* `three_same`: three such poles: `F` is private, 3 normals with both signs at each axis, 9 sides.
* `twelve_profile`: twelve bases: side counts (3,3,3), (3,3,4), (3,3,5) or (3,4,4).
No hypothesis on general position.
-/

open scoped InnerProductSpace
open TriangleRules OneMistake Finset SixResidual TwelveInterior

namespace CoincidentFailures

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {F : Finset V}

theorem near_comm {p q : E} (h : Exchange.Near p q) : Exchange.Near q p := by
  unfold Exchange.Near at *; rw [real_inner_comm]; linarith

/-- Orthogonal poles have disjoint caps. -/
theorem caps_ne {p q : E} (h : ⟪p, q⟫_ℝ = 0) {v w : V} (hv : v ∈ cap x p) (hw : w ∈ cap x q) : v ≠ w := by
  rintro rfl; exact Exchange.near_not_orth (near_comm hv) (near_comm hw) h

theorem mem_sidesAt {a : V} {t : Finset V} : t ∈ sidesAt x T F a ↔ t ∈ away T F ∧ ∃ y ∈ t, ⟪x a, x y⟫_ℝ = 0 := by classical simp [sidesAt]
theorem mem_sides {t : Finset V} : t ∈ sides x T F ↔ t ∈ away T F ∧ ∃ a ∈ F, ∃ y ∈ t, ⟪x a, x y⟫_ℝ = 0 := by classical simp [sides]
theorem mem_normals {a y : V} : y ∈ normals x T F a ↔ (∃ t ∈ away T F, y ∈ t) ∧ ⟪x a, x y⟫_ℝ = 0 := by classical simp [normals]

theorem one_normal : OneNormal := by
  classical
  intro V x T F hs hF
  obtain ⟨f, e, h⟩ := exists_frame hs hF
  have one : ∀ t ∈ away T F, ∀ a ∈ F, ∀ b ∈ F, ∀ y ∈ t, ∀ z ∈ t, ⟪x a, x y⟫_ℝ = 0 → ⟪x b, x z⟫_ℝ = 0 → a = b ∧ y = z := by
    intro t ht a ha b hb y hy z hz k l
    obtain ⟨i, rfl⟩ := (h.mem a).1 ha; obtain ⟨j, rfl⟩ := (h.mem b).1 hb
    obtain ⟨q, r⟩ := h.one_normal ht hy hz k l
    exact ⟨by rw [q], r⟩
  refine ⟨one, ?_⟩
  have : sides x T F = F.biUnion fun a => sidesAt x T F a := by
    ext t; simp only [mem_sides, mem_biUnion, mem_sidesAt]
    exact ⟨fun ⟨h1, a, ha, k⟩ => ⟨a, ha, h1, k⟩, fun ⟨a, ha, h1, k⟩ => ⟨h1, a, ha, k⟩⟩
  rw [this, card_biUnion]
  intro a ha b hb ab
  refine disjoint_left.2 fun t h1 h2 => ab ?_
  obtain ⟨h1, y, hy, k⟩ := mem_sidesAt.1 h1; obtain ⟨-, z, hz, l⟩ := mem_sidesAt.1 h2
  exact (one t h1 a ha b hb y hy z hz k l).1

/-- Different normals at an axis are in different bases. -/
theorem normals_le (hs : Setting x T) (hF : F ∈ T) {a : V} (ha : a ∈ F) : (normals x T F a).card ≤ (sidesAt x T F a).card := by
  classical
  have ex : ∀ y ∈ normals x T F a, ∃ t ∈ away T F, y ∈ t := fun y hy => (mem_normals.1 hy).1
  choose! g g1 g2 using ex
  refine card_le_card_of_injOn g (fun y hy => mem_sidesAt.2 ⟨g1 y hy, y, g2 y hy, (mem_normals.1 hy).2⟩) fun y hy z hz k => ?_
  have k : g y = g z := k
  exact ((one_normal V x T F hs hF).1 _ (g1 y hy) a ha a ha y (g2 y hy) z (k ▸ g2 z hz) (mem_normals.1 hy).2 (mem_normals.1 hz).2).2

/-- With at least `n` normals at each ray of `F`, at least `3 n` sides. -/
theorem sides_ge (hs : Setting x T) (hF : F ∈ T) {n : ℕ} (hn : ∀ a ∈ F, n ≤ (sidesAt x T F a).card) : 3 * n ≤ (sides x T F).card := by
  rw [(one_normal V x T F hs hF).2, ← (hs.bases F hF).card_eq, ← smul_eq_mul]
  exact card_nsmul_le_sum _ _ _ hn

theorem Misses.listed {p : E} (h : Misses x T p F) : F ∈ T := by
  have : F ∈ failing T (cap x p) := by rw [h]; exact mem_singleton_self F
  classical
  simp only [failing, mem_filter] at this; exact this.1

theorem Misses.far {p : E} (h : Misses x T p F) {a : V} (ha : a ∈ F) : a ∉ cap x p := by
  have : F ∈ failing T (cap x p) := by rw [h]; exact mem_singleton_self F
  classical
  simp only [failing, mem_filter] at this; exact this.2 a ha

theorem Misses.hits {p : E} (h : Misses x T p F) {t : Finset V} (ht : t ∈ T) (tF : t ≠ F) : ∃ v ∈ t, v ∈ cap x p := by
  by_contra hn
  push Not at hn
  have : t ∈ failing T (cap x p) := by classical simp only [failing, mem_filter]; exact ⟨ht, hn⟩
  rw [h, mem_singleton] at this; exact tF this

/-- **Six sides are not enough**: two triples of interior rays are needed too. -/
theorem six_sides {p q : E} (hs : Setting x T) (hp : p ≠ 0) (hq : q ≠ 0) (o : ⟪p, q⟫_ℝ = 0) (mp : Misses x T p F) (mq : Misses x T q F) (two : ∀ a ∈ F, 2 ≤ (sidesAt x T F a).card)
    (six : (sides x T F).card = 6) : 8 ≤ (away T F).card := by
  classical
  obtain ⟨f, e, h⟩ := exists_frame hs mp.listed
  set P := coords e p; set Q := coords e q
  -- a plane in which the poles have equal signs
  have hdot : P 0 * Q 0 + P 1 * Q 1 + P 2 * Q 2 = 0 := by have := inner_eq_dot h.orthonormal p q; rw [o] at this; exact this.symm
  have pne : ∀ i, P i ≠ 0 := fun i => by
    obtain ⟨j, k, ji, jk, ik⟩ : ∃ j k : Fin 3, j ≠ i ∧ j ≠ k ∧ i ≠ k := by revert i; decide
    obtain ⟨_, _, _, _, _, _, g⟩ := h.normal hp mp j
    have := g i k ji.symm jk.symm ik
    intro z; rw [show coords e p i = 0 from z] at this; simp at this
  have qne : ∀ i, Q i ≠ 0 := fun i => by
    obtain ⟨j, k, ji, jk, ik⟩ : ∃ j k : Fin 3, j ≠ i ∧ j ≠ k ∧ i ≠ k := by revert i; decide
    obtain ⟨_, _, _, _, _, _, g⟩ := h.normal hq mq j
    have := g i k ji.symm jk.symm ik
    intro z; rw [show coords e q i = 0 from z] at this; simp at this
  obtain ⟨i, u, v, ui, vi, uv, same⟩ : ∃ i u v : Fin 3, u ≠ i ∧ v ≠ i ∧ u ≠ v ∧ 0 < (P u * P v) * (Q u * Q v) := by
    have s : ∀ i, P i * Q i ≠ 0 := fun i => mul_ne_zero (pne i) (qne i)
    rcases lt_or_gt_of_ne (s 0) with a | a <;> rcases lt_or_gt_of_ne (s 1) with b | b <;> rcases lt_or_gt_of_ne (s 2) with c | c
    · linarith
    · exact ⟨2, 0, 1, by decide, by decide, by decide, by nlinarith [mul_pos_of_neg_of_neg a b]⟩
    · exact ⟨1, 0, 2, by decide, by decide, by decide, by nlinarith [mul_pos_of_neg_of_neg a c]⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, by nlinarith [mul_pos b c]⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, by nlinarith [mul_pos_of_neg_of_neg b c]⟩
    · exact ⟨1, 0, 2, by decide, by decide, by decide, by nlinarith [mul_pos a c]⟩
    · exact ⟨2, 0, 1, by decide, by decide, by decide, by nlinarith [mul_pos a b]⟩
    · linarith
  have fi : f i ∈ F := (h.mem _).2 ⟨i, rfl⟩
  -- exactly two sides at this axis
  have at2 : (sidesAt x T F (f i)).card = 2 := by
    have e1 := (one_normal V x T F hs mp.listed).2
    rw [six, ← add_sum_erase _ _ fi] at e1
    have := card_nsmul_le_sum (F.erase (f i)) (fun a => (sidesAt x T F a).card) 2 fun a ha => two a (mem_of_mem_erase ha)
    rw [card_erase_of_mem fi, (hs.bases F mp.listed).card_eq, smul_eq_mul] at this
    have := two _ fi
    omega
  obtain ⟨t1, a1, y1, m1, c1, z1, s1⟩ := h.normal hp mp i
  obtain ⟨t2, a2, y2, m2, c2, z2, s2⟩ := h.normal hq mq i
  have y12 := caps_ne o c1 c2
  have t12 : t1 ≠ t2 := by rintro rfl; exact y12 (h.one_normal a1 m1 m2 z1 z2).2
  have two_eq : sidesAt x T F (f i) = {t1, t2} := (eq_of_subset_of_card_le (by
    intro t ht; rcases mem_insert.1 ht with rfl | ht
    · exact mem_sidesAt.2 ⟨a1, y1, m1, z1⟩
    · rw [mem_singleton.1 ht]; exact mem_sidesAt.2 ⟨a2, y2, m2, z2⟩) (by rw [at2, card_pair t12])).symm
  have sgn : (0 < coords e (x y1) u * coords e (x y1) v) ↔ 0 < coords e (x y2) u * coords e (x y2) v := by
    have k1 : 0 < (P u * P v) * _ := s1 u v ui vi uv
    have k2 : 0 < (Q u * Q v) * _ := s2 u v ui vi uv
    generalize coords e (x y1) u * coords e (x y1) v = A at *; generalize coords e (x y2) u * coords e (x y2) v = B at *
    generalize P u * P v = C at *; generalize Q u * Q v = D at *
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos same with ⟨c, d⟩ | ⟨c, d⟩
    · exact ⟨fun _ => (pos_iff_pos_of_mul_pos k2).1 d, fun _ => (pos_iff_pos_of_mul_pos k1).1 c⟩
    · exact ⟨fun a => absurd (mul_neg_of_neg_of_pos c a) (not_lt.2 k1.le), fun a => absurd (mul_neg_of_neg_of_pos d a) (not_lt.2 k2.le)⟩
  -- the kinds of the bases disjoint from F
  have h3 : ∀ t : residual x T e, t.1.card = 3 := fun t => (hs.bases _ (mem_residual.1 t.2).1).card_eq
  choose g gi gm ga using fun t : residual x T e => exists_enum (h3 t)
  have gm' : ∀ (t : residual x T e) v, v ∈ t.1 ↔ ∃ j, v = g t j := fun t v => ⟨ga t v, fun ⟨j, k⟩ => k ▸ gm t j⟩
  choose w hw using fun t : residual x T e => residual_kind hs.realizes h.orthonormal t.2 (gi t) (gm t)
  have nsel := residual_not hs.realizes hs.vector h.orthonormal (R := residual x T e) (fun t ht => ⟨t, ht, fun v hv => ⟨v, hv, 1, (one_smul _ _).symm⟩⟩) g gm
  obtain ⟨b, w1, b1⟩ := h.side_kind a1 (gm' ⟨t1, h.res.2 a1⟩) (hw _) m1 z1
  obtain ⟨b', w2, b2⟩ := h.side_kind a2 (gm' ⟨t2, h.res.2 a2⟩) (hw _) m2 z2
  have bb : b' = b := by
    have n1 : coords e (x y1) u * coords e (x y1) v ≠ 0 := fun k => by have := s1 u v ui vi uv; rw [k, mul_zero] at this; exact lt_irrefl _ this
    have n2 : coords e (x y2) u * coords e (x y2) v ≠ 0 := fun k => by have := s2 u v ui vi uv; rw [k, mul_zero] at this; exact lt_irrefl _ this
    have q1 := b1 u v ui vi uv; have q2 := b2 u v ui vi uv
    rw [Bool.eq_iff_iff, q1, q2, ← not_iff_not, not_lt, not_lt, n1.symm.le_iff_lt, n2.symm.le_iff_lt, sgn]
  subst bb
  -- both octants that need the other sign are absent from a triple
  have tr : ∀ C : Fin 4, SixResidual.pos C i = b' → ∃ t : residual x T e, w t = .inl C := by
    intro C hC
    rcases blockers hw nsel C i with k | ⟨t, k⟩
    · exact k
    · exfalso
      have hk := hw t
      rw [k] at hk
      obtain ⟨-, ⟨j, j0, -⟩, -⟩ := hk
      have : t.1 ∈ sidesAt x T F (f i) := mem_sidesAt.2 ⟨h.res.1 t.2, g t j, gm t j, h.coord_zero.1 j0⟩
      rw [two_eq, mem_insert, mem_singleton] at this
      have : w t = .inr (i, b') := by
        rcases this with q | q
        · rw [show t = ⟨t1, h.res.2 a1⟩ from Subtype.ext q]; exact w1
        · rw [show t = ⟨t2, h.res.2 a2⟩ from Subtype.ext q]; exact w2
      rw [k, hC] at this
      cases b' <;> simp at this
  obtain ⟨C, D, CD, hC, hD⟩ : ∃ C D : Fin 4, C ≠ D ∧ SixResidual.pos C i = b' ∧ SixResidual.pos D i = b' := by clear * -; revert i b'; decide
  obtain ⟨r, hr⟩ := tr C hC; obtain ⟨r', hr'⟩ := tr D hD
  have rr : r.1 ≠ r'.1 := fun k => by rw [Subtype.ext k, hr'] at hr; exact CD (by simpa using hr.symm)
  have ns : ∀ (r : residual x T e) (C : Fin 4), w r = .inl C → r.1 ∉ sides x T F := fun r C hr k => by
    obtain ⟨k1, a, ha, y, hy, k2⟩ := mem_sides.1 k
    obtain ⟨l, rfl⟩ := (h.mem a).1 ha
    obtain ⟨c, k3, -⟩ := h.side_kind k1 (gm' r) (hw r) hy k2
    rw [hr] at k3; cases k3
  have sub : insert r.1 (insert r'.1 (sides x T F)) ⊆ away T F := by
    intro t ht
    rcases mem_insert.1 ht with rfl | ht
    · exact h.res.1 r.2
    rcases mem_insert.1 ht with rfl | ht
    · exact h.res.1 r'.2
    · exact (mem_sides.1 ht).1
  have := card_le_card sub
  rw [card_insert_of_notMem (by rw [mem_insert]; push Not; exact ⟨rr, ns r C hr⟩), card_insert_of_notMem (ns r' D hr'), six] at this
  exact this

/-- **085d, section 2, two poles.** -/
theorem two_poles : TwoPoles := by
  classical
  intro V x T F p q hs hp hq o mp mq
  obtain ⟨f, e, h⟩ := exists_frame hs mp.listed
  have nn : ∀ a ∈ F, 2 ≤ (normals x T F a).card := by
    intro a ha
    obtain ⟨i, rfl⟩ := (h.mem a).1 ha
    obtain ⟨t1, a1, y1, m1, c1, z1, -⟩ := h.normal hp mp i
    obtain ⟨t2, a2, y2, m2, c2, z2, -⟩ := h.normal hq mq i
    rw [← card_pair (caps_ne o c1 c2)]
    refine card_le_card fun y hy => ?_
    rcases mem_insert.1 hy with rfl | hy
    · exact mem_normals.2 ⟨⟨t1, a1, m1⟩, z1⟩
    · rw [mem_singleton.1 hy]; exact mem_normals.2 ⟨⟨t2, a2, m2⟩, z2⟩
  have ss : ∀ a ∈ F, 2 ≤ (sidesAt x T F a).card := fun a ha => (nn a ha).trans (normals_le hs mp.listed ha)
  have six := sides_ge hs mp.listed ss
  have le : (sides x T F).card ≤ (away T F).card := card_le_card fun t ht => (mem_sides.1 ht).1
  have k := six_sides hs hp hq o mp mq ss
  exact ⟨fun a ha => ⟨nn a ha, ss a ha⟩, six, by omega, k⟩

/-- **085d, section 2, three poles.** -/
theorem three_same : ThreeSame := by
  classical
  intro V x T F p hs hp o m
  obtain ⟨f, e, h⟩ := exists_frame hs (m 0).listed
  have key : ∀ i, ∃ y : Fin 3 → V, Function.Injective y ∧ ∀ k, y k ∈ normals x T F (f i) ∧ ∀ u v, u ≠ i → v ≠ i → u ≠ v → 0 < (coords e (p k) u * coords e (p k) v) * (coords e (x (y k)) u * coords e (x (y k)) v) := by
    intro i
    choose t a y my c z s using fun k => h.normal (hp k) (m k) i
    exact ⟨y, fun k l kl => by_contra fun n => caps_ne (o k l n) (c k) (c l) kl, fun k => ⟨mem_normals.2 ⟨⟨t k, a k, my k⟩, z k⟩, s k⟩⟩
  have nn : ∀ a ∈ F, 3 ≤ (normals x T F a).card := by
    intro a ha
    obtain ⟨i, rfl⟩ := (h.mem a).1 ha
    obtain ⟨y, yi, hy⟩ := key i
    have := card_le_card (s := univ.image y) (t := normals x T F (f i)) fun v hv => by obtain ⟨k, -, rfl⟩ := mem_image.1 hv; exact (hy k).1
    rwa [card_image_of_injective _ yi, card_univ, Fintype.card_fin] at this
  have ss : ∀ a ∈ F, 3 ≤ (sidesAt x T F a).card := fun a ha => (nn a ha).trans (normals_le hs (m 0).listed ha)
  refine ⟨fun a ha t ht hat => ?_, fun a ha => ⟨nn a ha, ss a ha⟩, fun a ha b hb c hc ab ac bc => ?_, sides_ge hs (m 0).listed ss⟩
  · by_contra tF
    choose y yt yc using fun k => (m k).hits ht tF
    have yi : Function.Injective y := fun k l kl => by_contra fun n => caps_ne (o k l n) (yc k) (yc l) kl
    have := card_le_card (s := univ.image y) (t := t.erase a) fun v hv => by
      obtain ⟨k, -, rfl⟩ := mem_image.1 hv
      exact mem_erase.2 ⟨fun q => (m k).far ha (q ▸ yc k), yt k⟩
    rw [card_image_of_injective _ yi, card_univ, Fintype.card_fin, card_erase_of_mem hat, (hs.bases t ht).card_eq] at this
    omega
  · obtain ⟨i, rfl⟩ := (h.mem a).1 ha; obtain ⟨u, rfl⟩ := (h.mem b).1 hb; obtain ⟨v, rfl⟩ := (h.mem c).1 hc
    have ui : u ≠ i := fun q => ab (by rw [q]); have vi : v ≠ i := fun q => ac (by rw [q]); have uv : u ≠ v := fun q => bc (by rw [q])
    obtain ⟨y, -, hy⟩ := key i
    have par := RepairPaths.Tri.parseval ⟨hp 0, hp 1, hp 2, o 0 1 (by decide), o 0 2 (by decide), o 1 2 (by decide)⟩ (e u) (e v)
    rw [h.orthonormal.2 uv] at par
    have c' : ∀ k j, ⟪p k, e j⟫_ℝ = coords e (p k) j := fun k j => by rw [coords, real_inner_comm]
    simp only [c'] at par
    have n0 : ∀ k, 0 < ⟪p k, p k⟫_ℝ := fun k => real_inner_self_pos.2 (hp k)
    have sg : ∀ k, ∃ r : ℝ, 0 < r ∧ coords e (x (y k)) u * coords e (x (y k)) v = r * signAt x (f u) (f v) (y k) := fun k => by
      obtain ⟨r, r0, q⟩ := h.axis u; obtain ⟨r', r0', q'⟩ := h.axis v
      exact ⟨r * r', mul_pos r0 r0', by simp only [coords, signAt, q, q', real_inner_smul_left]; ring⟩
    have go : ∀ k, (0 < coords e (p k) u * coords e (p k) v → 0 < signAt x (f u) (f v) (y k)) ∧ (coords e (p k) u * coords e (p k) v < 0 → signAt x (f u) (f v) (y k) < 0) := fun k => by
      have s := (hy k).2 u v ui vi uv
      obtain ⟨r, r0, q⟩ := sg k
      rw [q] at s
      exact ⟨fun a => pos_of_mul_pos_right (pos_of_mul_pos_right s a.le) r0.le, fun a => by
        by_contra n; exact absurd (mul_nonpos_of_nonpos_of_nonneg a.le (mul_nonneg r0.le (not_lt.1 n))) (not_le.2 s)⟩
    have ne : ∀ k, coords e (p k) u * coords e (p k) v ≠ 0 := fun k q => by have := (hy k).2 u v ui vi uv; rw [q, zero_mul] at this; exact lt_irrefl _ this
    constructor
    · by_contra hn
      push Not at hn
      have : ∀ k, coords e (p k) u * coords e (p k) v / ⟪p k, p k⟫_ℝ < 0 := fun k =>
        div_neg_of_neg_of_pos (lt_of_le_of_ne (not_lt.1 fun a => absurd ((go k).1 a) (not_lt.2 (hn _ (hy k).1))) (ne k)) (n0 k)
      linarith [this 0, this 1, this 2]
    · by_contra hn
      push Not at hn
      have : ∀ k, 0 < coords e (p k) u * coords e (p k) v / ⟪p k, p k⟫_ℝ := fun k =>
        div_pos (lt_of_le_of_ne (not_lt.1 fun a => absurd ((go k).2 a) (not_lt.2 (hn _ (hy k).1))) (ne k).symm) (n0 k)
      linarith [this 0, this 1, this 2]

/-- **085d, twelve bases.** -/
theorem twelve_profile : TwelveProfile := by
  classical
  intro V x T F p hs hp o m h12
  obtain ⟨-, ss, -, -⟩ := three_same V x T F p hs hp o m
  have hF := (m 0).listed
  have sum := (one_normal V x T F hs hF).2
  have F0 : F ∉ sides x T F := fun k => by
    obtain ⟨a, ha⟩ : F.Nonempty := card_pos.1 (by rw [(hs.bases F hF).card_eq]; norm_num)
    exact disjoint_left.1 (mem_away.1 (mem_sides.1 k).1).2 ha ha
  have le : (sides x T F).card + 1 ≤ 12 := by
    rw [← card_insert_of_notMem F0, ← h12]
    refine card_le_card fun t ht => ?_
    rcases mem_insert.1 ht with rfl | ht
    · exact hF
    · exact (mem_away.1 (mem_sides.1 ht).1).1
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := card_eq_three.1 (hs.bases F hF).card_eq
  rw [sum_insert (by simp [ab, ac]), sum_insert (by simp [bc]), sum_singleton] at sum
  have ha := ss a (by simp); have hb := ss b (by simp); have hc := ss c (by simp)
  rw [insert_val_of_notMem (by simp [ab, ac]), insert_val_of_notMem (by simp [bc]), singleton_val, Multiset.map_cons, Multiset.map_cons, Multiset.map_singleton]
  generalize (sidesAt x T {a, b, c} a).card = A at *
  generalize (sidesAt x T {a, b, c} b).card = B at *
  generalize (sidesAt x T {a, b, c} c).card = C at *
  have : A ≤ 5 := by omega
  have : B ≤ 5 := by omega
  have : C ≤ 5 := by omega
  interval_cases A <;> interval_cases B <;> interval_cases C <;> first | omega | decide

end CoincidentFailures
