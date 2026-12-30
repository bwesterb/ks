import EighteenActive.Average

/-! # Few starting rays without flatness (math-model 034c)

"When the peeling in 033 stops" and "Thirteen bases". -/

open scoped InnerProductSpace
open Classical TriangleRules FrameForest
open SevenStarts (pairs)

namespace EighteenActive

variable {V : Type} [Fintype V] {x : V → E} {b : Fin 3 → V} {C : Finset (Finset V)}

/-! ### A stuck set of bases -/

/-- The interior rays of the bases in `C`. -/
noncomputable def rays (G : SimpleGraph V) (b : Fin 3 → V) (C : Finset (Finset V)) : Finset V :=
  (C.biUnion id).filter (Inner G b)

/-- How often `v` occurs in `C`. -/
noncomputable def times (C : Finset (Finset V)) (v : V) : ℕ := {t ∈ C | v ∈ t}.card

/-- The interior triples and the side pairs of `C`. -/
noncomputable def triples (G : SimpleGraph V) (b : Fin 3 → V) (C : Finset (Finset V)) : Finset (Finset V) :=
  {t ∈ C | ∀ v ∈ t, Inner G b v}

variable {G : SimpleGraph V}

omit [Fintype V] in
lemma mem_rays {v : V} : v ∈ rays G b C ↔ (∃ t ∈ C, v ∈ t) ∧ Inner G b v := by simp [rays]

lemma stuck_base (h : Stuck G b C) {t : Finset V} (ht : t ∈ C) : t ∈ bases G :=
  (Finset.mem_filter.1 (h.sub ht)).1

omit [Fintype V] in
lemma inter_rays {t : Finset V} (ht : t ∈ C) : t ∩ rays G b C = {v ∈ t | Inner G b v} := by
  ext v; simp only [Finset.mem_inter, mem_rays, Finset.mem_filter]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ⟨t, ht, h.1⟩, h.2⟩⟩

/-- An interior triple has three interior rays, every other member two. -/
lemma card_inter (hb : IsFrame G b) (hS : FrameForest.NoSquare G) (h : Stuck G b C) {t : Finset V}
    (ht : t ∈ C) : (t ∩ rays G b C).card = if ∀ v ∈ t, Inner G b v then 3 else 2 := by
  have h3 := (mem_bases.1 (stuck_base h ht)).card_eq
  rw [inter_rays ht]
  split_ifs with hi
  · rw [Finset.filter_true_of_mem hi, h3]
  · push Not at hi
    obtain ⟨v, hv, hvi⟩ := hi
    have : {v ∈ t | Inner G b v} = t.erase v := by
      ext w; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by rintro rfl; exact hvi h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, (residual_shape hb hS (h.sub ht) v hv hvi).2 w h2 h1⟩
    rw [this, Finset.card_erase_of_mem hv, h3]

lemma two_times (h : Stuck G b C) {v : V} (hv : v ∈ rays G b C) : 2 ≤ times C v := by
  obtain ⟨⟨t, ht, hvt⟩, hi⟩ := mem_rays.1 hv
  obtain ⟨s, hs, hst, hvs⟩ := h.twice t ht v hvt hi
  exact Finset.one_lt_card.2 ⟨s, Finset.mem_filter.2 ⟨hs, hvs⟩, t, Finset.mem_filter.2 ⟨ht, hvt⟩, hst⟩

lemma times_le (h : Stuck G b C) (v : V) : times C v ≤ k G v :=
  Finset.card_le_card fun t ht => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    exact Finset.mem_filter.2 ⟨stuck_base h h1, h2⟩

lemma rays_sub (h : Stuck G b C) : rays G b C ⊆ shared G := fun v hv =>
  mem_shared.2 ((two_times h hv).trans (times_le h v))

/-- The counts of a stuck set: `a` interior triples and `d` side pairs on `r ≤ 9` interior rays. -/
structure Counts (G : SimpleGraph V) (b : Fin 3 → V) (C : Finset (Finset V)) (a d : ℕ) : Prop where
  triples : (triples G b C).card = a
  size : C.card = a + d
  sum : ∑ v ∈ rays G b C, times C v = 3 * a + 2 * d
  forest : d + 1 ≤ (rays G b C).card
  table : 3 * a + d ≤ ff (rays G b C).card

theorem counts (hx : BowTies.IsRays x) (hb : IsFrame (orthGraph x) b) (h : Stuck (orthGraph x) b C)
    (h9 : (rays (orthGraph x) b C).card ≤ 9) : ∃ a d, Counts (orthGraph x) b C a d := by
  set G := orthGraph x with hG
  have hS : FrameForest.NoSquare G := noSquare hx
  have hN := nf_square hS
  set R := rays G b C with hR
  have hT : ∀ t ∈ C, G.IsNClique 3 t := fun t ht => mem_bases.1 (stuck_base h ht)
  let P : Finset V → Prop := fun t => ∀ v ∈ t, Inner G b v
  have hc : ∀ t ∈ C, (t ∩ R).card = if P t then 3 else 2 := fun t ht => card_inter hb hS h ht
  have size : {t ∈ C | P t}.card + {t ∈ C | ¬P t}.card = C.card := Finset.card_filter_add_card_filter_not _
  have hsum : ∑ v ∈ R, times C v = ∑ t ∈ C, (t ∩ R).card := by
    simp only [times, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.card_filter]; congr 1; ext v; simp [and_comm]
  have two : ∀ f : ℕ → ℕ, ∑ t ∈ C, f (t ∩ R).card =
      {t ∈ C | P t}.card * f 3 + {t ∈ C | ¬P t}.card * f 2 := fun f => by
    rw [← Finset.sum_filter_add_sum_filter_not C P]
    congr 1
    · rw [Finset.sum_congr rfl fun t ht => by
        rw [hc t (Finset.mem_filter.1 ht).1, ite_eq_left (Finset.mem_filter.1 ht).2], Finset.sum_const, smul_eq_mul]
    · rw [Finset.sum_congr rfl fun t ht => by
        rw [hc t (Finset.mem_filter.1 ht).1, ite_eq_right (Finset.mem_filter.1 ht).2], Finset.sum_const, smul_eq_mul]
  have Rne : R.Nonempty := by
    obtain ⟨t, ht⟩ := h.ne
    have : 0 < (t ∩ R).card := by rw [hc t ht]; split_ifs <;> norm_num
    obtain ⟨v, hv⟩ := Finset.card_pos.1 this
    exact ⟨v, (Finset.mem_inter.1 hv).2⟩
  refine ⟨_, _, rfl, size.symm, ?_, ?_, ?_⟩
  · rw [hsum, two fun n => n]
    change _ = 3 * {t ∈ C | P t}.card + _
    omega
  · -- the side pairs are edges of a forest
    change _ + 1 ≤ R.card
    have hF := forest_pairs (F := sideEdges G b) (fun Q hQ => by
      by_contra hn
      push Not at hn
      refine no_core_real hx hb Q hQ fun v hv => ?_
      obtain ⟨w, hw, w', hw', hne⟩ := Finset.one_lt_card.1 (hn v hv)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
      obtain ⟨h1', h2'⟩ := Finset.mem_filter.1 hw'
      exact ⟨w, h1, w', h1', hne, h2, h2'⟩) R Rne
    have hD : ({t ∈ C | ¬P t}.biUnion fun t => (t ∩ R).offDiag) ⊆
        (R ×ˢ R).filter fun q => (sideEdges G b).Adj q.1 q.2 := by
      intro q hq
      obtain ⟨t, ht, hq⟩ := Finset.mem_biUnion.1 hq
      obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hq
      obtain ⟨h1, h1'⟩ := Finset.mem_inter.1 h1
      obtain ⟨h2, h2'⟩ := Finset.mem_inter.1 h2
      obtain ⟨ht, hP⟩ := Finset.mem_filter.1 ht
      simp only [P] at hP; push Not at hP
      obtain ⟨g, hg, hgi⟩ := hP
      have i1 := (mem_rays.1 h1').2
      have i2 := (mem_rays.1 h2').2
      have cl := (hT t ht).isClique
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1', h2'⟩, i1, i2, cl h1 h2 h3, g, hgi,
        cl h1 hg (by rintro rfl; exact hgi i1), cl h2 hg (by rintro rfl; exact hgi i2)⟩
    have hD' := Finset.card_le_card hD
    rw [← SevenStarts.pairs_card, Finset.card_biUnion] at hD'
    · rw [Finset.sum_congr rfl fun t ht => by
        rw [Finset.offDiag_card, hc t (Finset.mem_filter.1 ht).1, ite_eq_right (Finset.mem_filter.1 ht).2],
        Finset.sum_const, smul_eq_mul] at hD'
      omega
    · intro s hs t ht hst
      refine Finset.disjoint_left.2 fun q hq hq' => hst ?_
      obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hq
      obtain ⟨h1', h2', -⟩ := Finset.mem_offDiag.1 hq'
      exact base_eq hS (stuck_base h (Finset.mem_filter.1 hs).1) (stuck_base h (Finset.mem_filter.1 ht).1) h3
        (Finset.mem_inter.1 h1).1 (Finset.mem_inter.1 h2).1 (Finset.mem_inter.1 h1').1 (Finset.mem_inter.1 h2').1
  · have h1 := (SevenStarts.sum_pairs_le hN hT R).trans (pairs_ff hN h9)
    rw [two fun n => n * n - n] at h1
    change 3 * {t ∈ C | P t}.card + _ ≤ ff R.card
    omega

/-- **The possible sizes** of a stuck set on at most nine rays. -/
lemma Counts.cases {a d : ℕ} (h : Stuck G b C) (hc : Counts G b C a d) (h9 : (rays G b C).card ≤ 9) :
    7 ≤ (rays G b C).card ∧ 7 ≤ C.card ∧ 1 ≤ a ∧
      (a = 1 ∧ (rays G b C).card = d + 1 ∨ a = 2 ∧ 8 ≤ (rays G b C).card ∧ d + 3 = (rays G b C).card ∨
        a = 2 ∧ (rays G b C).card = 9 ∧ d = 7) := by
  have h1 := Finset.card_nsmul_le_sum (rays G b C) (times C) 2 fun v hv => two_times h hv
  obtain ⟨-, h2, h3, h4, h5⟩ := hc
  rw [smul_eq_mul] at h1
  have h1' : (rays G b C).card * 2 ≤ ∑ v ∈ rays G b C, times C v := h1
  rw [h3] at h1'
  generalize (rays G b C).card = r at *
  interval_cases r <;> simp only [ff] at h5 <;> omega

/-! ### One ignored base is enough -/

/-- All bases that lie in some stuck set. -/
noncomputable def core (G : SimpleGraph V) (b : Fin 3 → V) : Finset (Finset V) :=
  {t ∈ residual G b | ∃ C, Stuck G b C ∧ t ∈ C}

lemma core_sup (h : Stuck G b C) : C ⊆ core G b := fun _ ht =>
  Finset.mem_filter.2 ⟨h.sub ht, C, h, ht⟩

lemma core_stuck (h : Stuck G b C) : Stuck G b (core G b) where
  sub := Finset.filter_subset _ _
  ne := h.ne.mono (core_sup h)
  twice t ht v hv hi := by
    obtain ⟨-, C', hC', ht'⟩ := Finset.mem_filter.1 ht
    obtain ⟨s, hs, h1, h2⟩ := hC'.twice t ht' v hv hi
    exact ⟨s, core_sup hC' hs, h1, h2⟩

/-- **One ignored base suffices**, if there are at most nine shared rays and `∑ (k - 1) ≤ 10`. -/
theorem ignore_one (hx : BowTies.IsRays x) (hb : IsFrame (orthGraph x) b) (h : Stuck (orthGraph x) b C)
    (hs9 : (shared (orthGraph x)).card ≤ 9) (hk : ∀ v, 1 ≤ k (orthGraph x) v)
    (hw : ∑ v, (k (orthGraph x) v - 1) ≤ 10) :
    ∃ c ∈ residual (orthGraph x) b, ∀ C' ⊆ residual (orthGraph x) b \ {c}, ¬Stuck (orthGraph x) b C' := by
  set G := orthGraph x with hG
  have hD := core_stuck h
  set D := core G b with hDdef
  have r9 : ∀ {C'}, Stuck G b C' → (rays G b C').card ≤ 9 := fun h' =>
    (Finset.card_le_card (rays_sub h')).trans hs9
  obtain ⟨a, d, hc⟩ : ∃ a d, Counts G b D a d := counts hx hb hD (r9 hD)
  have k1 := hc.cases hD (r9 hD)
  -- the budget
  have bud : 3 * a + 2 * d ≤ (rays G b D).card + 10 := by
    rw [← hc.sum]
    calc ∑ v ∈ rays G b D, times D v ≤ ∑ v ∈ rays G b D, (1 + (k G v - 1)) :=
          Finset.sum_le_sum fun v _ => by have := times_le hD v; have := hk v; omega
      _ = (rays G b D).card + ∑ v ∈ rays G b D, (k G v - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ _ := Nat.add_le_add_left ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans hw) _
  obtain ⟨c, hcT⟩ := Finset.card_pos.1 (show 0 < (triples G b D).card by rw [hc.triples]; omega)
  obtain ⟨hcD, hcI⟩ := Finset.mem_filter.1 hcT
  refine ⟨c, hD.sub hcD, fun C' hC' h' => ?_⟩
  have hcC : c ∉ C' := fun e => by have := hC' e; simp at this
  have sub : C' ⊆ D := core_sup h'
  obtain ⟨a', d', hc'⟩ : ∃ a d, Counts G b C' a d := counts hx hb h' (r9 h')
  have k2 := hc'.cases h' (r9 h')
  have a1 : a' + 1 ≤ a := by
    rw [← hc'.triples, ← hc.triples, ← Finset.card_erase_add_one hcT]
    refine Nat.add_le_add_right (Finset.card_le_card fun t ht => ?_) 1
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    exact Finset.mem_erase.2 ⟨by rintro rfl; exact hcC h1, Finset.mem_filter.2 ⟨sub h1, h2⟩⟩
  have d1 : d' ≤ d := by
    have e1 : {t ∈ C' | ¬∀ v ∈ t, Inner G b v} ⊆ {t ∈ D | ¬∀ v ∈ t, Inner G b v} := Finset.filter_subset_filter _ sub
    have e2 := Finset.card_le_card e1
    have e3 := Finset.card_filter_add_card_filter_not (s := C') (fun t => ∀ v ∈ t, Inner G b v)
    have e4 := Finset.card_filter_add_card_filter_not (s := D) (fun t => ∀ v ∈ t, Inner G b v)
    have e5 := hc.triples; have e6 := hc'.triples; have e7 := hc.size; have e8 := hc'.size
    unfold triples at e5 e6
    omega
  -- only one case is left: nine rays, each exactly twice
  have r : (rays G b D).card = 9 ∧ d = 6 ∧ a = 2 ∧ (rays G b C').card = 7 := by
    have q := r9 hD
    clear hs9 hw hk
    generalize (rays G b D).card = r at *
    generalize (rays G b C').card = r' at *
    obtain ⟨-, -, -, k1 | k1 | k1⟩ := k1 <;> obtain ⟨k3, -, -, k2 | k2 | k2⟩ := k2 <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  obtain ⟨r1, r2, r3, r4⟩ := r
  have all2 : ∀ v ∈ rays G b D, times D v = 2 := by
    by_contra hn
    push Not at hn
    obtain ⟨v, hv, hn⟩ := hn
    have : ∑ _v ∈ rays G b D, 2 < ∑ v ∈ rays G b D, times D v :=
      Finset.sum_lt_sum (fun v hv => two_times hD hv) ⟨v, hv, lt_of_le_of_ne (two_times hD hv) (Ne.symm hn)⟩
    rw [Finset.sum_const, smul_eq_mul, hc.sum] at this; omega
  have csub : c ⊆ rays G b D := fun v hv => mem_rays.2 ⟨⟨c, hcD, hv⟩, hcI v hv⟩
  have rsub : rays G b C' ⊆ rays G b D \ c := fun v hv => by
    obtain ⟨⟨t, ht, hvt⟩, hi⟩ := mem_rays.1 hv
    have hvD : v ∈ rays G b D := mem_rays.2 ⟨⟨t, sub ht, hvt⟩, hi⟩
    refine Finset.mem_sdiff.2 ⟨hvD, fun hvc => ?_⟩
    have h1 := two_times h' hv
    have h2 : {t ∈ C' | v ∈ t} ⊆ {t ∈ D | v ∈ t}.erase c := fun s hs => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
      exact Finset.mem_erase.2 ⟨by rintro rfl; exact hcC h1, Finset.mem_filter.2 ⟨sub h1, h2⟩⟩
    have h3 := Finset.card_le_card h2
    have h4 := Finset.card_erase_add_one (show c ∈ {t ∈ D | v ∈ t} from Finset.mem_filter.2 ⟨hcD, hvc⟩)
    have h5 := all2 v hvD
    unfold times at h1 h5
    omega
  have h1 := Finset.card_le_card rsub
  rw [Finset.card_sdiff_of_subset csub, (mem_bases.1 (stuck_base hD hcD)).card_eq] at h1
  omega

/-! ### Every member of a stuck set is a good frame -/

/-- If `C` is stuck for one frame, no set is stuck for a frame that is a member of `C`. -/
theorem member_good (hx : BowTies.IsRays x) {b b' : Fin 3 → V} (hb : IsFrame (orthGraph x) b)
    (hb' : IsFrame (orthGraph x) b') (hs9 : (shared (orthGraph x)).card ≤ 9)
    (h : Stuck (orthGraph x) b C) (hm : Finset.univ.image b' ∈ C) (C' : Finset (Finset V)) :
    ¬Stuck (orthGraph x) b' C' := by
  intro h'
  set G := orthGraph x with hG
  have hS : FrameForest.NoSquare G := noSquare hx
  -- another interior ray of a member
  have other : ∀ t ∈ C, ∀ v ∈ t, ∃ y ∈ t, y ≠ v ∧ y ∈ rays G b C := by
    intro t ht v hv
    have h1 : 1 < (t ∩ rays G b C).card := by rw [card_inter hb hS h ht]; split_ifs <;> norm_num
    obtain ⟨y, hy, hne⟩ := Finset.exists_mem_ne h1 v
    exact ⟨y, (Finset.mem_inter.1 hy).1, hne, (Finset.mem_inter.1 hy).2⟩
  set t := Finset.univ.image b' with ht
  have hbT := stuck_base h hm
  obtain ⟨z, hz⟩ := Finset.card_pos.1 (by rw [(mem_bases.1 hbT).card_eq]; norm_num : 0 < t.card)
  obtain ⟨v, hvt, -, hvR⟩ := other t hm z hz
  obtain ⟨s, hs, hst, hvs⟩ := h.twice t hm v hvt (mem_rays.1 hvR).2
  obtain ⟨y1, y1t, y1v, y1R⟩ := other t hm v hvt
  obtain ⟨y2, y2s, y2v, y2R⟩ := other s hs v hvs
  have y12 : y1 ≠ y2 := by
    rintro rfl
    exact hst (base_eq hS (stuck_base h hs) hbT y1v y2s hvs y1t hvt)
  have a1 : G.Adj v y1 := (mem_bases.1 hbT).isClique hvt y1t y1v.symm
  have a2 : G.Adj v y2 := (mem_bases.1 (stuck_base h hs)).isClique hvs y2s y2v.symm
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hvt
  have sub : rays G b' C' ⊆ shared G \ {v, y1, y2} := fun u hu => by
    have hin := (mem_rays.1 hu).2 i
    rw [hi] at hin
    refine Finset.mem_sdiff.2 ⟨rays_sub h' hu, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl)
    exacts [hin.1 rfl, hin.2 a1, hin.2 a2]
  have h3 : ({v, y1, y2} : Finset V) ⊆ shared G := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨rays_sub h hvR, rays_sub h y1R, rays_sub h y2R⟩
  have c1 := Finset.card_le_card sub
  rw [Finset.card_sdiff_of_subset h3, Finset.card_eq_three.2 ⟨v, y1, y2, y1v.symm, y2v.symm, y12, rfl⟩] at c1
  obtain ⟨a, d, hc⟩ : ∃ a d, Counts G b' C' a d := counts hx hb' h' (show (rays G b' C').card ≤ 9 by omega)
  have := hc.cases h' (by omega)
  omega

/-! ### The theorem -/

/-- `∑ k = 3 T`. -/
lemma sum_k : ∑ v, k G v = 3 * (bases G).card := by
  unfold k
  simp only [Finset.card_filter]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun t ht => by
    rw [← Finset.card_filter, Finset.filter_univ_mem, (mem_bases.1 ht).card_eq], Finset.sum_const,
    smul_eq_mul, mul_comm]

/-- **Nonflat structures** (math-model 034c).  At least 29 rays; 11, 12 or 13 bases; every ray in a base,
every ray with three neighbours, no colouring, some ray in three or more bases.  Then for some base
taken as axes at most `n - 20` interior rays and the axes give everything. -/
theorem nonflat_frame (hx : BowTies.IsRays x) (hc : ∀ v, ∃ t ∈ bases (orthGraph x), v ∈ t)
    (hd : ∀ v, 3 ≤ (orthGraph x).degree v)
    (hG : GraphUncolourable (orthGraph x) (bases (orthGraph x))) (h3 : ∃ v, 3 ≤ k (orthGraph x) v)
    (hn : 29 ≤ Fintype.card V)
    (hT : (bases (orthGraph x)).card = 11 ∨ (bases (orthGraph x)).card = 12 ∨
      (bases (orthGraph x)).card = 13) :
    ∃ b, IsFrame (orthGraph x) b ∧ Good20 x b := by
  have h67 := sixty_seven hx hc hG h3
  set G := orthGraph x with hGdef
  have hS : FrameForest.NoSquare G := noSquare hx
  have k1 : ∀ v, 1 ≤ k G v := fun v => by obtain ⟨t, ht, hv⟩ := hc v; exact one_le_k ht hv
  have hw : ∑ v, (k G v - 1) + Fintype.card V = 3 * (bases G).card := by
    rw [← sum_k, ← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by have := k1 v; omega
  have hs : (shared G).card + 1 ≤ ∑ v, (k G v - 1) := by
    obtain ⟨v0, h0⟩ := h3
    have h1 : ∀ v, (if v ∈ shared G then 1 else 0) + (if v = v0 then 1 else 0) ≤ k G v - 1 := fun v => by
      have := k1 v
      by_cases h2 : v = v0
      · subst h2; rw [ite_eq_left rfl]; split_ifs <;> omega
      · rw [ite_eq_right h2]; split_ifs with h3
        · have := mem_shared.1 h3; omega
        · omega
    have h2 := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset V)) => h1 v
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ v0, ite_eq_left (Finset.mem_univ _),
      ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at h2
    exact h2
  have s9 : (shared G).card ≤ 9 := by omega
  have ht := pairs_ff (nf_square hS) s9
  by_contra hno
  have fr : ∀ t ∈ bases G, ∃ b, IsFrame G b ∧ Finset.univ.image b = t := fun t ht => exists_frame ht
  have finish : ∀ b, IsFrame G b → ∀ I ⊆ residual G b, (∀ C ⊆ residual G b \ I, ¬Stuck G b C) →
      D G (Finset.univ.image b) + (bases G).card ≤ 17 + I.card := by
    intro b hb I hI hs
    by_contra hlt
    obtain ⟨S, h1, h2, h3⟩ := starting_rays hb hS hd I hI hs
    exact hno ⟨b, hb, S, h1, by omega, h3⟩
  have free : ∀ b, IsFrame G b → (∀ C, ¬Stuck G b C) → D G (Finset.univ.image b) + (bases G).card ≤ 17 :=
    fun b hb hs => by simpa using finish b hb ∅ (by simp) fun C _ => hs C
  by_cases hbad : ∃ b C, IsFrame G b ∧ Stuck G b C
  · obtain ⟨b0, C0, hb0, hC0⟩ := hbad
    have r0 := Finset.card_le_card (rays_sub hC0)
    obtain ⟨a, d, hc0⟩ : ∃ a d, Counts G b0 C0 a d := counts hx hb0 hC0 (r0.trans s9)
    have c0 := hc0.cases hC0 (r0.trans s9)
    have T13 : (bases G).card = 13 := by omega
    have hD : ∀ t ∈ bases G, D G t ≤ 4 + if t ∈ C0 then 0 else 1 := by
      intro t ht
      obtain ⟨b, hb, rfl⟩ := fr t ht
      split_ifs with hm
      · have := free b hb (member_good hx hb0 hb s9 hC0 hm); omega
      · by_cases hst : ∃ C, Stuck G b C
        · obtain ⟨C, hC⟩ := hst
          obtain ⟨c, hcr, hcs⟩ := ignore_one hx hb hC s9 k1 (show ∑ v, (k G v - 1) ≤ 10 by omega)
          have := finish b hb {c} (by simpa using hcr) hcs
          rw [Finset.card_singleton] at this; omega
        · push Not at hst
          have := free b hb hst; omega
    have h1 := Finset.sum_le_sum hD
    have h2 : ∑ t ∈ bases G, (if t ∈ C0 then 0 else 1) + C0.card = (bases G).card := by
      have hsub : C0 ⊆ bases G := fun t ht => stuck_base hC0 ht
      rw [← Finset.card_sdiff_add_card_eq_card hsub, Finset.card_eq_sum_ones (_ \ _), Finset.sdiff_eq_filter,
        Finset.sum_filter]
      simp only [ite_not]
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1
    generalize (shared G).card = s at *
    interval_cases s <;> simp only [ff] at ht <;> omega
  · push Not at hbad
    have h1 := Finset.sum_le_card_nsmul (bases G) (D G) (17 - (bases G).card) fun t ht => by
      obtain ⟨b, hb, rfl⟩ := fr t ht
      have := free b hb (hbad b · hb); omega
    rw [smul_eq_mul] at h1
    have h1' : ∑ t ∈ bases G, D G t ≤ (bases G).card * (17 - (bases G).card) := h1
    rcases hT with hT | hT | hT <;> rw [hT] at h1' hw <;> generalize (shared G).card = s at * <;>
      interval_cases s <;> simp only [ff] at ht <;> omega

end EighteenActive
