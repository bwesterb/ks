import TwoZeros.Statement

/-! # A forced 0 on twenty rays: only the known example, and it allows 00 on any two rays beside it -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive EighteenActive

namespace TwoZeros

variable {Y : Type} {y : Y → E} {v : Y}

/-- An active context of two rays comes from a base, whose third ray is a side ray of `v`. -/
theorem third_of_context [Fintype Y] {t : Finset {w // Active y (y v) w}}
    (ht : t ∈ activeContexts y (y v) (bases y ∪ {{v}})) (h2 : t.card = 2) :
    ∃ w ∈ sides y v, ∀ a ∈ t, ⟪y w, y a.1⟫_ℝ = 0 := by
  classical
  obtain ⟨t0, ht0, hnt, hm⟩ := ht
  rcases ht0 with ⟨h3, ho⟩ | rfl
  swap
  · exact absurd (one_smul ℝ _).symm (hnt v (by simp) 1)
  obtain ⟨w, hwt, hw⟩ : ∃ w ∈ t0, w ∉ t.map (Function.Embedding.subtype _) := by
    by_contra hn
    push Not at hn
    have := Finset.card_le_card (show t0 ⊆ _ from hn)
    rw [Finset.card_map] at this
    omega
  have hwv : ⟪y w, y v⟫_ℝ = 0 := by
    by_contra hne
    exact hw (Finset.mem_map.2 ⟨⟨w, hne, hnt w hwt⟩, (hm _).2 hwt, rfl⟩)
  refine ⟨w, ?_, fun a ha => ho w hwt a.1 ((hm a).1 ha) ?_⟩
  · simp only [sides, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by rintro rfl; exact hnt w hwt 1 (one_smul _ _).symm, hwv⟩
  · rintro rfl; exact hw (Finset.mem_map.2 ⟨a, ha, rfl⟩)

open Classical in
/-- **Exactly fifteen active rays: the known rays are present.**  The fifteen active rays, the third rays of the four
pairs and `v` itself are the known twenty rays.  There may be further rays at a right angle to `v`. -/
theorem known_of_fifteen [Fintype Y] (h : OnlyOne) (hy : IsRays y) (hf : Forced y v)
    (h15 : Fintype.card {w // Active y (y v) w} = 15) :
    ∃ (L : E ≃ₗᵢ[ℝ] E) (l : ℕ → Y), Set.InjOn l (Set.Iio 20) ∧ l 19 = v ∧ ∀ i < 20, Dir (y (l i)) (L (ex i)) := by
  have hg := (ghz_of_forced hy hf).active
  obtain ⟨l, hl, hP⟩ := h _ _ _ _ hg (fun w => w.2) h15
  have hC := contexts_unique hg hl hP
  obtain ⟨L, hL, hp⟩ := hP.isExample
  have side : ∀ k ∈ hors, ∃ w, Dir (y w) (L (ex k)) := by
    intro k hk
    obtain ⟨i, hi, j, hj, hij, hpr, oi, oj⟩ : ∃ i ∈ actives, ∃ j ∈ actives, i ≠ j ∧
        ({i, j} : Finset ℕ) ∈ FifteenActive.pairs ∧ oZ k i = true ∧ oZ k j = true := by
      revert k; decide +kernel
    have hlij : l i ≠ l j := fun e => hij (hl.injOn hi hj e)
    have hinC : ({l i, l j} : Finset {w // Active y (y v) w}) ∈
        activeContexts y (y v) (bases y ∪ {{v}}) := by
      rw [hC]
      refine ⟨{i, j}, Finset.mem_union_right _ hpr, fun m hm => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact or_congr (hl.injOn.eq_iff hm hi) (hl.injOn.eq_iff hm hj)
    obtain ⟨w, -, hw⟩ := third_of_context hinC (Finset.card_pair hlij)
    have oij : ⟪y (l i).1, y (l j).1⟫_ℝ = 0 :=
      hg.orth _ hinC _ (by simp) _ (by simp) hlij
    have di : Dir (y (l i).1) (L (ex i)) := hL i hi
    have dj : Dir (y (l j).1) (L (ex j)) := hL j hj
    refine ⟨w, dir_perp (hy.ne_zero _) (hy.ne_zero _) oij (hy.ne_zero _)
      ((map_ne_zero_iff L L.injective).2 (ex_ne_zero (hors_lt hk))) (hw _ (by simp)) (hw _ (by simp)) ?_ ?_⟩
    · rw [real_inner_comm, di.zero_iff, real_inner_comm, L.inner_map_map]; exact inner_ex_zero.2 oi
    · rw [real_inner_comm, dj.zero_iff, real_inner_comm, L.inner_map_map]; exact inner_ex_zero.2 oj
  have all : ∀ i < 20, ∃ w, Dir (y w) (L (ex i)) := by
    intro i hi
    have : i ∈ actives ∨ i ∈ hors ∨ i = 19 := by interval_cases i <;> decide
    rcases this with h1 | h1 | rfl
    exacts [⟨_, hL i h1⟩, side i h1, ⟨v, hp⟩]
  have : Nonempty Y := ⟨v⟩
  choose! f hf' using all
  refine ⟨L, f, ?_, not_dir hy.not_parallel ((hf' 19 (by norm_num)).trans (Dir.symm hp)) |>.symm, hf'⟩
  intro a ha b hb hab
  by_contra hne
  obtain ⟨r, -, e⟩ := (Dir.symm (hf' b hb)).trans (hab ▸ hf' a ha)
  exact ex_not_parallel ha hb hne r (L.injective (by rw [e, map_smul]))

open Classical in
/-- With exactly seventeen active rays and only two side rays, one ray can be left out and `v` is still forced to 0. -/
theorem smaller_of_seventeen [Fintype Y] (h17 : NoTwoThirds17) (hy : IsRays y) (hf : Forced y v)
    (hc : Fintype.card {w // Active y (y v) w} = 17) (hs : (sides y v).card = 2) :
    ∃ w, ∃ hvw : v ≠ w, Forced (fun u : {u // u ≠ w} => y u.1) ⟨v, hvw⟩ := by
  by_cases hm : ∃ w, IsGHZ (fun u : {u // u ≠ w} => y u.1.1) (y v)
      (without (activeContexts y (y v) (bases y ∪ {{v}})) w)
  · obtain ⟨w, hw⟩ := hm
    have hvw : v ≠ w.1 := fun e => w.2.2 1 (by rw [← e, one_smul])
    exact ⟨w.1, hvw, forced_without hvw hw⟩
  · exfalso
    push Not at hm
    obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.1 hs
    obtain ⟨t, ht, h2, ⟨c, hc1, hc2⟩, d, hd1, hd2⟩ := h17 _ _ _ _
      ⟨(ghz_of_forced hy hf).active, fun w => w.2, hc, bases_active Set.subset_union_left, hm⟩
      (y a) (y b) (hy.ne_zero a) (hy.ne_zero b)
    obtain ⟨w, hw, hwt⟩ := third_of_context ht h2
    rw [hab, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    exacts [hc2 (hwt c hc1), hd2 (hwt d hd1)]

theorem isRays_ne (hy : IsRays y) (w : Y) : IsRays (fun u : {u // u ≠ w} => y u.1) :=
  ⟨fun _ => hy.ne_zero _, fun _ _ hab r => hy.not_parallel _ _ (fun e => hab (Subtype.ext e)) r⟩

/-- **A forced 0 on twenty rays: only one example**, given the searches at 15 and 16 active rays and the check
at 17. -/
theorem isTwenty_of_forced (h : Enumeration) (h16 : OnlyOne16) (h17 : NoTwoThirds17) [Fintype Y] (hy : IsRays y)
    (hf : Forced y v) (hc : Fintype.card Y = 20) : IsTwenty y v := by
  classical
  have h20 := zeroNeeds_twenty h h16
  have less : ∀ w (z : {u // u ≠ w}), ¬Forced (fun u : {u // u ≠ w} => y u.1) z := by
    intro w z hz
    have := h20 _ _ z (isRays_ne hy w) hz
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at this
    omega
  have h1 := h.1 _ _ _ _ (ghz_of_forced hy hf).active fun w => w.2
  have h3 := card_eq hy v
  have hs2 : 2 ≤ (sides y v).card := by
    by_contra h2
    obtain ⟨z, hz⟩ := smaller hy hf fun a b ha hb h1 h2' =>
      Finset.card_le_one.1 (show (sides y v).card ≤ 1 by omega) a (by simp [sides, ha, h1]) b
        (by simp [sides, hb, h2'])
    exact less v z hz
  have n16 : Fintype.card {w // Active y (y v) w} ≠ 16 := fun e => by
    have := four_sides16 h h16 hy hf e; omega
  have n17 : Fintype.card {w // Active y (y v) w} ≠ 17 := fun e => by
    obtain ⟨w, hvw, hz⟩ := smaller_of_seventeen h17 hy hf e (by omega)
    exact less w _ hz
  obtain ⟨L, l, hl, h19, hd⟩ := known_of_fifteen h.2 hy hf (by omega)
  refine ⟨L, l, ⟨fun _ _ => trivial, hl, ?_⟩, h19, hd⟩
  have hI : (Finset.range 20).image l = Finset.univ := by
    rw [← Finset.card_eq_iff_eq_univ, Finset.card_image_of_injOn (by simpa using hl), hc, Finset.card_range]
  intro w _
  obtain ⟨i, hi, e⟩ := Finset.mem_image.1 (hI ▸ Finset.mem_univ w)
  exact ⟨i, by simpa using hi, e⟩

/-! ### The known example allows 00 on any two side rays -/

/-- The table of right angles of the known twenty rays: row `i`, bit `j`. -/
def rowsK : List ℕ :=
  [30, 101, 6147, 131473, 24585, 1602, 40994, 2824, 524424, 3232, 524832, 4740, 198660, 49232, 335888, 532544, 413696,
    69640, 606208, 296192]

theorem rowsK_eq : ∀ i ∈ Finset.range 20, ∀ j ∈ Finset.range 20, oZ i j = bit rowsK i j := by decide +kernel

/-- A colouring in which `h` is the only side ray that is 1. -/
def only : ℕ → Finset ℕ
  | 8 => {2, 4, 6, 8, 9, 16}
  | 10 => {2, 4, 6, 7, 10, 16}
  | 15 => {2, 4, 5, 7, 15, 16}
  | _ => {1, 3, 9, 12, 13, 18}

theorem only_fact : ∀ h ∈ hors, (∀ i ∈ only h, i ∈ Finset.range 20) ∧ only h ∩ hors = {h} ∧
    ∀ i ∈ only h, ∀ j ∈ only h, bit rowsK i j = false := by decide +kernel

theorem only_hits : ∀ h ∈ hors, ∀ i ∈ Finset.range 20, ∀ j ∈ Finset.range 20, bit rowsK i j = true →
    ∀ k ∈ Finset.range 20, bit rowsK i k = true → bit rowsK j k = true →
      (i ∈ only h ∨ j ∈ only h ∨ k ∈ only h) := by decide +kernel

theorem side_fact20 : ∀ i ∈ Finset.range 20, oZ i 19 = true → i ∈ hors := by decide +kernel

theorem third_side : ∀ i ∈ hors, ∀ j ∈ hors, ∃ h ∈ hors, h ≠ i ∧ h ≠ j := by decide

/-- **In the known twenty rays, any one of the four rays at a right angle to `v` can be the only one that is 1**: so
any two of them can be 0 together. -/
theorem IsTwenty.zero_zero (h : IsTwenty y v) (hy : IsRays y) {a b : Y} (ha : Orth y v a) (hb : Orth y v b) :
    ∃ c, IsColouring y Set.univ c ∧ a ∉ c ∧ b ∉ c := by
  classical
  obtain ⟨L, l, hl, h19, hd⟩ := h
  have hd : ∀ i < 20, Dir (y (l i)) (L (ex i)) := hd
  have lab : ∀ w, ∃ i < 20, l i = w := fun w => hl.surjOn (Set.mem_univ w)
  have ho : ∀ i < 20, ∀ j < 20, (⟪y (l i), y (l j)⟫_ℝ = 0 ↔ bit rowsK i j = true) := fun i hi j hj => by
    rw [(hd i hi).inner (hd j hj), L.inner_map_map, inner_ex_zero,
      rowsK_eq i (Finset.mem_range.2 hi) j (Finset.mem_range.2 hj)]
  have sd : ∀ w, Orth y v w → ∃ i ∈ hors, l i = w := fun w hw => by
    obtain ⟨i, hi, rfl⟩ := lab w
    refine ⟨i, side_fact20 i (Finset.mem_range.2 hi) ?_, rfl⟩
    rw [rowsK_eq i (Finset.mem_range.2 hi) 19 (by simp), ← ho i hi 19 (by norm_num), h19, real_inner_comm]
    exact hw
  obtain ⟨i, hi, rfl⟩ := sd a ha
  obtain ⟨j, hj, rfl⟩ := sd b hb
  obtain ⟨m, hm, mi, mj⟩ := third_side i hi j hj
  obtain ⟨f1, f2, f3⟩ := only_fact m hm
  have f4 := only_hits m hm
  have lt : ∀ i ∈ only m, i < 20 := fun i hi => Finset.mem_range.1 (f1 i hi)
  have out : ∀ i ∈ hors, m ≠ i → l i ∉ l '' (only m : Set ℕ) := by
    rintro i hi hne ⟨u, hu, e⟩
    have : u = i := hl.injOn (lt u hu) (hors_lt hi) e
    subst this
    have : u ∈ only m ∩ hors := Finset.mem_inter.2 ⟨hu, hi⟩
    rw [f2, Finset.mem_singleton] at this
    exact hne this.symm
  refine ⟨l '' (only m : Set ℕ), isColouring_of hy ?_ ?_, out i hi mi, out j hj mj⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ - h0
    rw [ho u (lt u hu) w (lt w hw), f3 u hu w hw] at h0
    exact absurd h0 (by decide)
  · rintro t ⟨h3, hot⟩
    obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := Finset.card_eq_three.1 h3
    have o1 := hot p (by simp) q (by simp) pq
    have o2 := hot p (by simp) r (by simp) pr
    have o3 := hot q (by simp) r (by simp) qr
    obtain ⟨i, hi, rfl⟩ := lab p
    obtain ⟨j, hj, rfl⟩ := lab q
    obtain ⟨k, hk, rfl⟩ := lab r
    rcases f4 i (Finset.mem_range.2 hi) j (Finset.mem_range.2 hj) ((ho i hi j hj).1 o1) k (Finset.mem_range.2 hk)
      ((ho i hi k hk).1 o2) ((ho j hj k hk).1 o3) with e | e | e
    exacts [⟨_, by simp, _, e, rfl⟩, ⟨_, by simp, _, e, rfl⟩, ⟨_, by simp, _, e, rfl⟩]

end TwoZeros
