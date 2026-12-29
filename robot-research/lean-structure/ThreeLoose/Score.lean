import ThreeLoose.Statement

/-! # The score lemma, for any number of bases of any size -/

namespace ThreeLoose

variable {J ι : Type*} [DecidableEq ι]

/-- Score for bases of any size: 0 if `g` is not blocked, otherwise 1, 1/2, 1/4 if no ray, one ray,
or more than one ray is not blocked. -/
def scoreG [Fintype ι] (K : Finset ι) (g : ι) : ℚ :=
  if g ∈ K then (if Kᶜ.card = 0 then 1 else if Kᶜ.card = 1 then 1 / 2 else 1 / 4) else 0

theorem score_eq (K : Finset (Fin 3)) (g : Fin 3) : score K g = scoreG K g := by
  revert K g; decide +kernel

theorem scoreG_nonneg [Fintype ι] (K : Finset ι) (g : ι) : 0 ≤ scoreG K g := by
  unfold scoreG; split_ifs <;> norm_num

omit [DecidableEq ι] in
theorem avoid {A : Finset ι} (hA : 2 ≤ A.card) {P : ι → Prop}
    (hP : ∀ a b, P a → P b → a = b) : ∃ a ∈ A, ¬P a := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hA
  by_cases h : P a
  · exact ⟨b, hb, fun h' => hab (hP _ _ h h')⟩
  · exact ⟨a, ha, h⟩

/-- **Score lemma**, any finite number of bases of any finite size. -/
theorem score_general [Fintype J] [Fintype ι] {K : J → Finset ι} {R : J → ι → J → ι → Prop}
    (hR : OnePair R) (g : J → ι) (hg : ∀ j k b, j ≠ k → ¬R j (g j) k b) (hs : Stopped K R) :
    1 ≤ ∑ j, scoreG (K j) (g j) := by
  classical
  by_contra hlt
  push Not at hlt
  set D : Finset J := Finset.univ.filter fun j => g j ∈ K j with hD
  have hsum : ∑ j ∈ D, scoreG (K j) (g j) < 1 :=
    lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun j _ _ => scoreG_nonneg _ _) hlt
  have hq : ∀ j ∈ D, 1 / 4 ≤ scoreG (K j) (g j) := by
    intro j hj
    have : g j ∈ K j := (Finset.mem_filter.1 hj).2
    unfold scoreG; rw [ite_eq_left this]; split_ifs <;> norm_num
  have h0 : ∀ j ∈ D, scoreG (K j) (g j) < 1 := fun j hj =>
    lt_of_le_of_lt (Finset.single_le_sum (f := fun j => scoreG (K j) (g j))
      (fun j _ => scoreG_nonneg _ _) hj) hsum
  have ne : ∀ j ∈ D, ((K j)ᶜ).Nonempty := by
    intro j hj
    by_contra h
    have := h0 j hj
    rw [Finset.not_nonempty_iff_eq_empty] at h
    unfold scoreG at this
    rw [ite_eq_left (Finset.mem_filter.1 hj).2, ite_eq_left (by rw [h]; rfl)] at this
    exact lt_irrefl _ this
  have two : ∀ j ∈ D, scoreG (K j) (g j) < 1 / 2 → 2 ≤ ((K j)ᶜ).card := by
    intro j hj h
    unfold scoreG at h
    rw [ite_eq_left (Finset.mem_filter.1 hj).2] at h
    split_ifs at h with h1 h2
    · norm_num at h
    · norm_num at h
    · omega
  -- it is enough to choose in `D`
  have key : ∀ s : J → ι, (∀ j ∈ D, s j ∉ K j) → (∀ j ∈ D, ∀ k ∈ D, j ≠ k → ¬R j (s j) k (s k)) →
      False := by
    intro s h1 h2
    obtain ⟨j, k, hjk, h⟩ := hs (fun j => if j ∈ D then s j else g j) (by
      intro j
      by_cases hj : j ∈ D
      · simpa [hj] using h1 j hj
      · simpa [hj] using fun h => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    by_cases hj : j ∈ D <;> by_cases hk : k ∈ D <;> simp only [hj, hk, ite_true, ite_false] at h
    · exact h2 j hj k hk hjk h
    · exact hg k j _ hjk.symm (hR.symm _ _ _ _ h)
    · exact hg j k _ hjk h
    · exact hg j k _ hjk h
  have hcard : D.card ≤ 3 := by
    have := Finset.card_nsmul_le_sum D (fun j => scoreG (K j) (g j)) (1 / 4) hq
    rw [nsmul_eq_mul] at this
    have h : (D.card : ℚ) < 4 := by linarith
    have : D.card < 4 := by exact_mod_cast h
    omega
  -- two bases, the second with two rays left
  have pair : ∀ a b, a ≠ b → D = {a, b} → 2 ≤ ((K b)ᶜ).card → False := by
    intro a b hab e hb
    obtain ⟨p, hp⟩ := ne a (by simp [e])
    obtain ⟨q, hq, hpq⟩ := avoid hb (P := fun q => R a p b q)
      (fun q q' h h' => (hR.unique _ _ hab _ _ _ _ h h').2)
    refine key (fun j => if j = a then p else q) ?_ ?_
    · intro j hj
      rw [e] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · simpa using hp
      · simpa [hab.symm] using hq
    · intro j hj k hk hjk
      rw [e] at hj hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj hk
      rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
      · exact absurd rfl hjk
      · simpa [hab.symm] using hpq
      · simpa [hab.symm] using fun h => hpq (hR.symm _ _ _ _ h)
      · exact absurd rfl hjk
  rcases Nat.lt_or_ge D.card 2 with h | h
  · refine key (fun j => if h : ((K j)ᶜ).Nonempty then h.choose else g j) ?_ ?_
    · intro j hj
      have := (ne j hj).choose_spec
      simpa [ne j hj] using this
    · intro j hj k hk hjk
      exact absurd (Finset.card_le_one.1 (by omega) j hj k hk) hjk
  rcases Nat.lt_or_ge D.card 3 with h' | h'
  · obtain ⟨a, b, hab, e⟩ := Finset.card_eq_two.1 (show D.card = 2 by omega)
    rw [e, Finset.sum_pair hab] at hsum
    by_cases h2 : scoreG (K b) (g b) < 1 / 2
    · exact pair a b hab e (two b (by simp [e]) h2)
    · exact pair b a hab.symm (by rw [e, Finset.pair_comm]) (two a (by simp [e]) (by linarith))
  · obtain ⟨a, b, d, hab, had, hbd, e⟩ := Finset.card_eq_three.1 (show D.card = 3 by omega)
    have ha : a ∈ D := by simp [e]
    have hb : b ∈ D := by simp [e]
    have hd : d ∈ D := by simp [e]
    have qa := hq a ha
    have qb := hq b hb
    have qd := hq d hd
    rw [e, Finset.sum_insert (by simp [hab, had]), Finset.sum_pair hbd] at hsum
    -- `p` has no right angle to `d`, `q` none to `p`, `r` none to `q`
    obtain ⟨p, hp, hp'⟩ := avoid (two a ha (by linarith)) (P := fun p => ∃ r, R a p d r)
      (fun p p' ⟨r, h⟩ ⟨r', h'⟩ => (hR.unique _ _ had _ _ _ _ h h').1)
    obtain ⟨q, hq1, hq2⟩ := avoid (two b hb (by linarith)) (P := fun q => R a p b q)
      (fun q q' h h' => (hR.unique _ _ hab _ _ _ _ h h').2)
    obtain ⟨r, hr1, hr2⟩ := avoid (two d hd (by linarith)) (P := fun r => R b q d r)
      (fun q q' h h' => (hR.unique _ _ hbd _ _ _ _ h h').2)
    push Not at hp'
    refine key (fun j => if j = a then p else if j = b then q else r) ?_ ?_
    · intro j hj
      rw [e] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · simpa using hp
      · simpa [hab.symm] using hq1
      · simpa [had.symm, hbd.symm] using hr1
    · intro j hj k hk hjk
      rw [e] at hj hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj hk
      rcases hj with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl
      · exact absurd rfl hjk
      · simpa [hab.symm] using hq2
      · simpa [had.symm, hbd.symm] using hp' r
      · simpa [hab.symm] using fun h => hq2 (hR.symm _ _ _ _ h)
      · exact absurd rfl hjk
      · simpa [hab.symm, had.symm, hbd.symm] using hr2
      · simpa [had.symm, hbd.symm] using fun h => hp' r (hR.symm _ _ _ _ h)
      · simpa [hab.symm, had.symm, hbd.symm] using fun h => hr2 (hR.symm _ _ _ _ h)
      · exact absurd rfl hjk

/-- With at most three bases of three rays, every base has a ray without a right angle to another
of the bases. -/
theorem exists_free [Fintype J] (hJ : Fintype.card J ≤ 3) {R : J → Fin 3 → J → Fin 3 → Prop}
    (hR : OnePair R) (j : J) : ∃ g, ∀ k b, j ≠ k → ¬R j g k b := by
  classical
  by_contra hn
  push Not at hn
  choose k b hk h using hn
  have hinj : Function.Injective k := by
    intro a a' e
    have h1 := h a
    have h2 := h a'
    rw [← e] at h2
    exact (hR.unique _ _ (hk a) _ _ _ _ h1 h2).1
  have hsub : Finset.univ.image k ⊆ Finset.univ.erase j := by
    intro z hz
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hz
    exact Finset.mem_erase.2 ⟨(hk a).symm, Finset.mem_univ _⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Finset.card_univ, Fintype.card_fin] at this
  omega

/-- The score is at most a third of the number of blocked rays. -/
theorem score_le (K : Finset (Fin 3)) (g : Fin 3) : score K g ≤ (K.card : ℚ) / 3 := by
  revert K g; decide +kernel

end ThreeLoose
