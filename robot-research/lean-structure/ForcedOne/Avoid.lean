import ForcedOne.Closers
import ForcedOne.Statement

/-! # Forbidden pairs (math-model 037b, "The mates of a forced one"), without the search on fifteen vertices

`W` rays, `u` a vector on none of their lines, mistakes `k` with two rays `z k false`, `z k true` and with mates
`m k false ⟂ m k true` at right angles to `u` and to these rays.  Two mistakes: a direction at right angles to a ray of
each.  Three or four: `closing_direction` and `closers`.  Five: `FivePairs`. -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive

namespace ForcedOne

variable {W : Type} {y : W → E}

/-- A colouring, written with the bases as sets. -/
def Col (y : W → E) (c : Set W) : Prop :=
  (∀ a ∈ c, ∀ b ∈ c, a ≠ b → ⟪y a, y b⟫_ℝ ≠ 0) ∧ ∀ t ∈ bases y, ∃ a ∈ t, a ∈ c

/-- **At most seventeen rays**: every direction `v` can get a 1, given the enumeration at fifteen. -/
theorem one_at (h : Enumeration) [Fintype W] (hy : IsRays y) (hW : Fintype.card W ≤ 17) {v : E}
    (hv : v ≠ 0) : ∃ c, Col y c ∧ ∀ a ∈ c, ⟪y a, v⟫_ℝ ≠ 0 := by
  classical
  have h19 := zeroNeeds_19 h
  by_cases hd : ∃ w, Dir (y w) v
  · obtain ⟨w, hw⟩ := hd
    by_contra hno
    push Not at hno
    have := h19 W y w hy fun c hc hwc => by
      obtain ⟨a, ha, h0⟩ := hno c ⟨hc.not_orth, fun t ht => IsColouring.hits hc ht⟩
      have h0 : ⟪y a, y w⟫_ℝ = 0 := symm0 ((hw.zero_iff _).2 (symm0 h0))
      by_cases e : a = w
      · subst e; exact hy.ne_zero a (inner_self_eq_zero.1 h0)
      · exact hc.not_orth a ha w hwc e h0
    omega
  · push Not at hd
    by_contra hno
    push Not at hno
    let y' : Option W → E := fun o => o.elim v y
    have hy' : IsRays y' := by
      refine ⟨?_, ?_⟩
      · rintro (_ | w); exacts [hv, hy.ne_zero w]
      · rintro (_ | w) (_ | w') hne r e
        · exact hne rfl
        · exact hd w' ⟨r, by rintro rfl; exact hy.ne_zero w' (by simpa [y'] using e), e⟩
        · have hr : r ≠ 0 := by rintro rfl; exact hv (by simpa [y'] using e)
          exact hd w (Dir.symm ⟨r, hr, e⟩)
        · exact hy.not_parallel w w' (fun e => hne (by rw [e])) r e
    have := h19 (Option W) y' none hy' fun c hc hvc => by
      obtain ⟨a, ha, h0⟩ := hno {w | some w ∈ c} ⟨fun a ha b hb hab =>
        hc.not_orth _ ha _ hb fun e => hab (Option.some.inj e), fun t ht => by
          obtain ⟨o, ho, hoc⟩ := IsColouring.hits hc (t := t.map Function.Embedding.some) ⟨by
            rw [Finset.card_map, ht.1], by
              intro a ha b hb hab
              obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
              obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
              exact ht.2 a' ha' b' hb' fun e => hab (by rw [e])⟩
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 ho
          exact ⟨a, ha, hoc⟩⟩
      exact hc.not_orth _ ha _ hvc (by simp) h0
    rw [Fintype.card_option] at this
    omega

/-- No ring of four right angles. -/
theorem no_ring (hy : IsRays y) {a b c d : W} (hac : a ≠ c) (hbd : b ≠ d) (h1 : ⟪y a, y b⟫_ℝ = 0)
    (h2 : ⟪y b, y c⟫_ℝ = 0) (h3 : ⟪y c, y d⟫_ℝ = 0) (h4 : ⟪y d, y a⟫_ℝ = 0) : False :=
  hbd (not_dir hy.not_parallel (dir_perp' (hy.ne_zero a) (hy.not_parallel a c hac) (hy.ne_zero d) (hy.ne_zero b)
    (symm0 h3) h4 h2 (symm0 h1)))

/-- **Five mistakes**, from the search on graphs with eleven vertices. -/
theorem avoid_five (h5 : FivePairs) [Fintype W] (hy : IsRays y) {J : Type} [Fintype J] (hJ : Fintype.card J = 5)
    {z : J → Bool → W} (hz : Function.Injective fun q : J × Bool => z q.1 q.2) (hW : Fintype.card W ≤ 11)
    (hcov : ∀ k b, ∃ t ∈ bases y, z k b ∈ t) :
    ∃ c, Col y c ∧ ∀ k, ¬(z k false ∈ c ∧ z k true ∈ c) := by
  classical
  let e : Fin 5 ≃ J := (Fintype.equivFinOfCardEq hJ).symm
  let q : Fin 11 → Option W := fun i =>
    if h : (i : ℕ) < 10 then some (z (e ⟨i / 2, by omega⟩) (decide ((i : ℕ) % 2 = 1)))
    else if h' : ∃ w, ∀ k b, w ≠ z k b then some h'.choose else none
  have qlt : ∀ i : Fin 11, (h : (i : ℕ) < 10) →
      q i = some (z (e ⟨i / 2, by omega⟩) (decide ((i : ℕ) % 2 = 1))) := fun i h => dite_eq_left h
  have qz : ∀ k b, ∃ i : Fin 11, (i : ℕ) < 10 ∧ (i : ℕ) / 2 = e.symm k ∧ q i = some (z k b) := by
    intro k b
    have h1 := (e.symm k).2
    cases b
    · refine ⟨⟨2 * (e.symm k), by omega⟩, by simp only; omega, by simp only; omega, ?_⟩
      rw [qlt _ (by simp only; omega)]
      congr 2
      · rw [show (⟨2 * (e.symm k : ℕ) / 2, by omega⟩ : Fin 5) = e.symm k from Fin.ext (by simp only; omega)]; simp
      · simp
    · refine ⟨⟨2 * (e.symm k) + 1, by omega⟩, by simp only; omega, by simp only; omega, ?_⟩
      rw [qlt _ (by simp only; omega)]
      congr 2
      · rw [show (⟨(2 * (e.symm k : ℕ) + 1) / 2, by omega⟩ : Fin 5) = e.symm k from Fin.ext (by simp only; omega)]
        simp
      · simp
  have qs : ∀ w, ∃ i, q i = some w := by
    intro w
    by_cases hw : ∃ k b, w = z k b
    · obtain ⟨k, b, rfl⟩ := hw; obtain ⟨i, -, -, hi⟩ := qz k b; exact ⟨i, hi⟩
    · push Not at hw
      have h' : ∃ w, ∀ k b, w ≠ z k b := ⟨w, hw⟩
      refine ⟨⟨10, by norm_num⟩, ?_⟩
      have : q ⟨10, by norm_num⟩ = some h'.choose := by simp only [q]; rw [dite_eq_right (by norm_num), dite_eq_left h']
      rw [this]
      congr 1
      by_contra hne
      -- ten rays and two more
      have hc : (Finset.univ.image fun q : J × Bool => z q.1 q.2).card = 10 := by
        rw [Finset.card_image_of_injective _ hz, Finset.card_univ, Fintype.card_prod, hJ, Fintype.card_bool]
      have n1 : w ∉ Finset.univ.image fun q : J × Bool => z q.1 q.2 := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        rintro ⟨k, b⟩ e; exact hw k b e.symm
      have n2 : h'.choose ∉ insert w (Finset.univ.image fun q : J × Bool => z q.1 q.2) := by
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
        refine ⟨hne, ?_⟩
        rintro ⟨k, b⟩ e; exact h'.choose_spec k b e.symm
      have := Finset.card_le_univ (insert h'.choose (insert w (Finset.univ.image fun q : J × Bool => z q.1 q.2)))
      rw [Finset.card_insert_of_notMem n2, Finset.card_insert_of_notMem n1, hc] at this
      omega
  have qi : ∀ i j w, q i = some w → q j = some w → i = j := by
    have ten : ∀ i : Fin 11, ¬(i : ℕ) < 10 → ∀ w, q i = some w → ∀ k b, w ≠ z k b := by
      intro i hi w hw
      simp only [q, dite_eq_right hi] at hw
      split at hw
      · next h' => rw [← Option.some.inj hw]; exact h'.choose_spec
      · exact absurd hw (by simp)
    intro i j w hi hj
    by_cases li : (i : ℕ) < 10 <;> by_cases lj : (j : ℕ) < 10
    · rw [qlt i li] at hi; rw [qlt j lj] at hj
      have := hz (a₁ := (_, _)) (a₂ := (_, _)) (Option.some.inj (hi.trans hj.symm))
      simp only [Prod.mk.injEq, e.injective.eq_iff, Fin.mk.injEq] at this
      have hp := decide_eq_decide.1 this.2
      apply Fin.ext; omega
    · rw [qlt i li] at hi; exact absurd (Option.some.inj hi).symm (ten j lj w hj _ _)
    · rw [qlt j lj] at hj; exact absurd (Option.some.inj hj).symm (ten i li w hi _ _)
    · apply Fin.ext; omega
  let G : SimpleGraph (Fin 11) :=
    { Adj := fun a b => ∃ w w', q a = some w ∧ q b = some w' ∧ ⟪y w, y w'⟫_ℝ = 0
      symm := ⟨fun a b ⟨w, w', h1, h2, h3⟩ => ⟨w', w, h2, h1, symm0 h3⟩⟩
      loopless := ⟨fun a ⟨w, w', h1, h2, h3⟩ => by
        rw [h1] at h2; rw [← Option.some.inj h2] at h3
        exact hy.ne_zero w (inner_self_eq_zero.1 h3)⟩ }
  have ad : ∀ {a b w w'}, q a = some w → q b = some w' → (G.Adj a b ↔ ⟪y w, y w'⟫_ℝ = 0) := by
    intro a b w w' ha hb
    constructor
    · rintro ⟨v, v', h1, h2, h3⟩
      rw [ha] at h1; rw [hb] at h2
      rwa [Option.some.inj h1, Option.some.inj h2]
    · intro h; exact ⟨w, w', ha, hb, h⟩
  obtain ⟨S, s1, s2, s3⟩ := h5 G (by
    rintro a b c d hac hbd ⟨w1, w2, a1, b1, o1⟩ hbc hcd hda
    obtain ⟨_, w3, _, c1, -⟩ := id hbc
    obtain ⟨_, w4, _, d1, -⟩ := id hcd
    refine no_ring hy (a := w1) (b := w2) (c := w3) (d := w4) ?_ ?_ o1 ((ad b1 c1).1 hbc) ((ad c1 d1).1 hcd)
      ((ad d1 a1).1 hda)
    · rintro rfl; exact hac (qi _ _ _ a1 c1)
    · rintro rfl; exact hbd (qi _ _ _ b1 d1)) (by
    intro a ha
    obtain ⟨t, ht, hzt⟩ := hcov (e ⟨a / 2, by omega⟩) (decide ((a : ℕ) % 2 = 1))
    obtain ⟨w, v, hwv, hs⟩ := Finset.card_eq_two.1 (by rw [Finset.card_erase_of_mem hzt, ht.1] :
      (t.erase (z (e ⟨a / 2, by omega⟩) (decide ((a : ℕ) % 2 = 1)))).card = 2)
    have hw := Finset.mem_erase.1 (hs ▸ Finset.mem_insert_self w {v})
    have hv := Finset.mem_erase.1 (hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v) : v ∈ t.erase _)
    obtain ⟨i, hi⟩ := qs w
    obtain ⟨j, hj⟩ := qs v
    exact ⟨i, j, (ad (qlt a ha) hi).2 (ht.2 _ hzt _ hw.2 hw.1.symm), (ad hi hj).2 (ht.2 _ hw.2 _ hv.2 hwv),
      (ad (qlt a ha) hj).2 (ht.2 _ hzt _ hv.2 hv.1.symm)⟩)
  refine ⟨{w | ∃ i ∈ S, q i = some w}, ⟨?_, ?_⟩, ?_⟩
  · rintro a ⟨i, hi, ei⟩ b ⟨j, hj, ej⟩ - h0
    exact s1 i hi j hj ((ad ei ej).2 h0)
  · rintro t ⟨h3, ht⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h3
    obtain ⟨i, hi⟩ := qs a
    obtain ⟨j, hj⟩ := qs b
    obtain ⟨k, hk⟩ := qs c
    rcases s2 i j k ((ad hi hj).2 (ht a (by simp) b (by simp) hab)) ((ad hj hk).2 (ht b (by simp) c (by simp) hbc))
      ((ad hi hk).2 (ht a (by simp) c (by simp) hac)) with h | h | h
    exacts [⟨a, by simp, i, h, hi⟩, ⟨b, by simp, j, h, hj⟩, ⟨c, by simp, k, h, hk⟩]
  · rintro k ⟨⟨i, hi, ei⟩, ⟨j, hj, ej⟩⟩
    obtain ⟨i', li, di, ei'⟩ := qz k false
    obtain ⟨j', lj, dj, ej'⟩ := qz k true
    rw [qi i i' _ ei ei'] at hi
    rw [qi j j' _ ej ej'] at hj
    refine s3 i' hi j' hj ?_ li lj (di.trans dj.symm)
    rintro rfl
    have := hz (a₁ := (k, false)) (a₂ := (k, true)) (Option.some.inj (ei'.symm.trans ej'))
    simp at this

/-- **All mistakes avoided at once, at most four or each ray of a mistake in a base.**  At most `21 - 2 K` rays and `K` disjoint mistakes at `u`; every ray is 0 in
some colouring of the rays.  Then some colouring contains no mistake. -/
theorem avoid_aux (h : Enumeration) (h5 : FivePairs) [Fintype W] (hy : IsRays y) {u : E} (hu : u ≠ 0)
    (hyu : ∀ w, ∀ r : ℝ, y w ≠ r • u) {J : Type} [Fintype J] {z : J → Bool → W}
    (hz : Function.Injective fun q : J × Bool => z q.1 q.2) {m : J → Bool → E} (hm : ∀ k b, m k b ≠ 0)
    (mu : ∀ k b, ⟪m k b, u⟫_ℝ = 0) (mm : ∀ k, ⟪m k false, m k true⟫_ℝ = 0)
    (mz : ∀ k b, ⟪m k b, y (z k b)⟫_ℝ = 0) (hc : Fintype.card W + 2 * Fintype.card J ≤ 21)
    (h0 : ∀ w, ∃ c, Col y c ∧ w ∉ c)
    (hcov : Fintype.card J = 5 → ∀ k b, ∃ t ∈ bases y, z k b ∈ t) :
    ∃ c, Col y c ∧ ∀ k, ¬(z k false ∈ c ∧ z k true ∈ c) := by
  classical
  have c1 : Fintype.card J * 2 ≤ Fintype.card W := by
    have := Fintype.card_le_of_injective _ hz
    rwa [Fintype.card_prod, Fintype.card_bool] at this
  have hJ : Fintype.card J ≤ 5 := by omega
  by_cases e5 : Fintype.card J = 5
  · exact avoid_five h5 hy e5 hz (by omega) (hcov e5)
  by_cases e0 : Fintype.card J = 0
  · have := Fintype.card_eq_zero_iff.1 e0
    by_cases hW : Nonempty W
    · obtain ⟨w⟩ := hW
      obtain ⟨c, hc, -⟩ := h0 w
      exact ⟨c, hc, fun k => isEmptyElim k⟩
    · refine ⟨∅, ⟨by simp, fun t ht => ?_⟩, fun k => isEmptyElim k⟩
      obtain ⟨a, -⟩ := Finset.card_pos.1 (by rw [ht.1]; norm_num : 0 < t.card)
      exact absurd ⟨a⟩ hW
  by_cases e1 : Fintype.card J = 1
  · obtain ⟨k, hk⟩ := Fintype.card_eq_one_iff.1 e1
    obtain ⟨c, hc, hn⟩ := h0 (z k false)
    exact ⟨c, hc, fun k' hk' => hn (hk k' ▸ hk'.1)⟩
  obtain ⟨i0, i1, h01⟩ := Fintype.exists_pair_of_one_lt_card (α := J) (by omega)
  have zne : ∀ i j, i ≠ j → ∀ b b', z i b ≠ z j b' := by
    intro i j hij b b' e
    have := hz (a₁ := (i, b)) (a₂ := (j, b')) e
    simp only [Prod.mk.injEq] at this; exact hij this.1
  obtain ⟨i, j, hij, b, b', v, hv, vi, vj, hcl⟩ := closing_direction (pt := fun k b => y (z k b)) (by omega) h01 hu
    (fun k b => hy.ne_zero _) hm mu mm mz (fun k b => hyu _)
    (fun i j hij b b' => hy.not_parallel _ _ (zne i j hij b b'))
  -- a colouring without a ray at a right angle to `v` avoids the mistakes `i` and `j`
  have fin : ∀ c : Set W, (∀ a ∈ c, ⟪y a, v⟫_ℝ ≠ 0) → ∀ k b, ⟪y (z k b), v⟫_ℝ = 0 →
      ¬(z k false ∈ c ∧ z k true ∈ c) := by
    intro c hc k b h0 h1
    cases b; exacts [hc _ h1.1 h0, hc _ h1.2 h0]
  by_cases e2 : Fintype.card J = 2
  · obtain ⟨c, hc, hcv⟩ := one_at h hy (by omega) hv
    refine ⟨c, hc, fun k => ?_⟩
    have : k = i ∨ k = j := by
      by_contra hk
      push Not at hk
      have := Finset.card_le_univ ({k, i, j} : Finset J)
      rw [Finset.card_eq_three.2 ⟨k, i, j, hk.1, hk.2, hij, rfl⟩] at this; omega
    rcases this with rfl | rfl
    exacts [fin c hcv _ b vi, fin c hcv _ b' vj]
  · let J' := {k // k ≠ i ∧ k ≠ j}
    have cJ : Fintype.card J' + 2 = Fintype.card J := by
      rw [Fintype.card_subtype, ← Finset.card_univ (α := J), ← Finset.card_pair hij,
        ← Finset.card_union_of_disjoint]
      · congr 1; ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]; tauto
      · rw [Finset.disjoint_left]; intro k; simp
    have : Nonempty J' := Fintype.card_pos_iff.1 (by omega)
    have cW : Fintype.card {w // Active y v w} + 2 ≤ Fintype.card W := by
      rw [Fintype.card_subtype, ← Finset.card_pair (zne i j hij b b'), ← Finset.card_union_of_disjoint]
      · exact Finset.card_le_univ _
      · rw [Finset.disjoint_left]; intro w hw hw'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
        rcases hw' with rfl | rfl; exacts [hw.1 vi, hw.1 vj]
    obtain ⟨c, a1, a2, a3, a4⟩ := closers h hy hv (J := J') (z := fun k => z k.1) (fun k => hcl k.1) (by omega)
    refine ⟨c, ⟨a1, a2⟩, fun k => ?_⟩
    by_cases ki : k = i
    · subst ki; exact fin c a3 _ b vi
    by_cases kj : k = j
    · subst kj; exact fin c a3 _ b' vj
    exact a4 ⟨k, ki, kj⟩

/-- **All mistakes avoided at once.**  At most `21 - 2 K` rays and `K` disjoint mistakes at `u`; every ray is 0 in
some colouring of the rays.  Then some colouring contains no mistake.  A ray in no base can always get a 0; so at five
mistakes either one can be left out or `FivePairs` applies. -/
theorem avoid (h : Enumeration) (h5 : FivePairs) [Fintype W] (hy : IsRays y) {u : E} (hu : u ≠ 0)
    (hyu : ∀ w, ∀ r : ℝ, y w ≠ r • u) {J : Type} [Fintype J] {z : J → Bool → W}
    (hz : Function.Injective fun q : J × Bool => z q.1 q.2) {m : J → Bool → E} (hm : ∀ k b, m k b ≠ 0)
    (mu : ∀ k b, ⟪m k b, u⟫_ℝ = 0) (mm : ∀ k, ⟪m k false, m k true⟫_ℝ = 0)
    (mz : ∀ k b, ⟪m k b, y (z k b)⟫_ℝ = 0) (hc : Fintype.card W + 2 * Fintype.card J ≤ 21)
    (h0 : ∀ w, ∃ c, Col y c ∧ w ∉ c) : ∃ c, Col y c ∧ ∀ k, ¬(z k false ∈ c ∧ z k true ∈ c) := by
  classical
  by_cases hcov : Fintype.card J = 5 → ∀ k b, ∃ t ∈ bases y, z k b ∈ t
  · exact avoid_aux h h5 hy hu hyu hz hm mu mm mz hc h0 hcov
  push Not at hcov
  obtain ⟨e5, i, b, hi⟩ := hcov
  let J' := {k // k ≠ i}
  have cJ : Fintype.card J' = 4 := by
    simp only [J', Fintype.card_subtype_compl, Fintype.card_subtype_eq, e5]
  obtain ⟨c, ⟨c1, c2⟩, c3⟩ := avoid_aux h h5 hy hu hyu (J := J') (z := fun k => z k.1) (m := fun k => m k.1) (by
      rintro ⟨k, b⟩ ⟨k', b'⟩ e
      have := hz (a₁ := (k.1, b)) (a₂ := (k'.1, b')) e
      simp only [Prod.mk.injEq] at this
      exact Prod.ext (Subtype.ext this.1) this.2) (fun k => hm k.1) (fun k => mu k.1) (fun k => mm k.1)
    (fun k => mz k.1) (by omega) h0 (fun e => by omega)
  refine ⟨c \ {z i b}, ⟨fun a ha a' ha' => c1 a ha.1 a' ha'.1, fun t ht => ?_⟩, fun k hk => ?_⟩
  · obtain ⟨a, ha, hac⟩ := c2 t ht
    exact ⟨a, ha, hac, fun e => hi t ht (Set.mem_singleton_iff.1 e ▸ ha)⟩
  · by_cases hki : k = i
    · subst hki
      cases b
      exacts [hk.1.2 rfl, hk.2.2 rfl]
    · exact c3 ⟨k, hki⟩ ⟨hk.1.1, hk.2.1⟩

end ForcedOne
