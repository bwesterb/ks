import HighMultiplicity.Mates

/-!
# Pairs of bases joined by a path (046g, sections 2 and 4)

`paths`: for any part `S` of the list `T` count the ordered pairs of different bases of `S` with a common ray, and those with a base of `T` between them.
All these pairs are different.  `path_sum`: the form used in certificates.
-/

open scoped InnerProductSpace

namespace HighMultiplicity

open Classical TriangleRules
open FlatBudget
open NoFourfold (Covered Shared through)
open ReflectedRepairs (cm priv)

variable {V : Type} {G : SimpleGraph V} {T S : Finset (Finset V)} {x : V → E}

/-- **The pairs of bases of `S`** joined directly or by one base of `T` are all different. -/
theorem paths [Fintype V] (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hS : S ⊆ T) :
    ∑ v, (through S v).card * ((through S v).card - 1) +
      ∑ t ∈ T, ∑ q ∈ t.offDiag, ((through S q.1).erase t).card * ((through S q.2).erase t).card ≤ S.card * (S.card - 1) := by
  have hL : Linear T := linear_of_embedding hx hT
  have mS : ∀ {v : V} {s : Finset V}, s ∈ through S v → s ∈ T ∧ v ∈ s := fun h =>
    ⟨hS (mem_through.1 h).1, (mem_through.1 h).2⟩
  have adj : ∀ {t : Finset V} {v u : V}, t ∈ T → v ∈ t → u ∈ t → v ≠ u → G.Adj v u := fun ht h1 h2 h => (hT _ ht).isClique h1 h2 h
  -- two rays in two bases
  have two : ∀ {s t : Finset V} {v u : V}, s ∈ T → t ∈ T → v ≠ u → v ∈ s → v ∈ t → u ∈ s → u ∈ t → s = t := fun hs ht h a b c d =>
    hL.eq hs ht h a c b d
  -- a ray at a right angle to two rays of a base lies in it
  have inside : ∀ {t : Finset V} {v u w : V}, t ∈ T → v ∈ t → u ∈ t → v ≠ u → G.Adj w v → G.Adj w u → w ∈ t := by
    intro t v u w ht hv hu hvu h1 h2
    obtain ⟨z, z1, z2, e⟩ := TakeOver.third (hT t ht) hv hu hvu
    rw [square hx h1.symm h2 z2 z1.symm hvu, e]; simp
  set X1 := (Finset.univ : Finset V).biUnion fun v => (through S v).offDiag with hX1
  set F : Finset (Finset V × V × V) := T.sigma (fun t => t.offDiag) |>.image fun q => (q.1, q.2) with hF
  have mF : ∀ {t v u}, (t, v, u) ∈ F ↔ t ∈ T ∧ v ∈ t ∧ u ∈ t ∧ v ≠ u := by
    intro t v u
    simp only [hF, Finset.mem_image, Finset.mem_sigma, Finset.mem_offDiag, Prod.mk.injEq, Sigma.exists, Prod.exists]
    constructor
    · rintro ⟨a, b, c, h, rfl, rfl, rfl⟩; exact h
    · exact fun h => ⟨t, v, u, h, rfl, rfl, rfl⟩
  set X2 := F.biUnion fun q => ((through S q.2.1).erase q.1) ×ˢ ((through S q.2.2).erase q.1) with hX2
  have c1 : X1.card = ∑ v, (through S v).card * ((through S v).card - 1) := by
    rw [hX1, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun v _ => by rw [Finset.offDiag_card, Nat.mul_sub_one]
    · intro v _ u _ hvu
      refine Finset.disjoint_left.2 fun q h1 h2 => ?_
      obtain ⟨a1, a2, a3⟩ := Finset.mem_offDiag.1 h1
      obtain ⟨b1, b2, -⟩ := Finset.mem_offDiag.1 h2
      exact a3 (two (mS a1).1 (mS a2).1 hvu (mS a1).2 (mS a2).2 (mS b1).2 (mS b2).2)
  have c2 : X2.card = ∑ t ∈ T, ∑ q ∈ t.offDiag, ((through S q.1).erase t).card * ((through S q.2).erase t).card := by
    rw [hX2, Finset.card_biUnion]
    · rw [hF, Finset.sum_image (by rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl), Finset.sum_sigma]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun q _ => Finset.card_product _ _
    · rintro ⟨t, v, u⟩ h1 ⟨t', v', u'⟩ h2 hne
      refine Finset.disjoint_left.2 ?_
      rintro ⟨s, s'⟩ h3 h4
      obtain ⟨tT, vt, ut, vu⟩ := mF.1 h1
      obtain ⟨tT', vt', ut', vu'⟩ := mF.1 h2
      simp only [Finset.mem_product, Finset.mem_erase] at h3 h4
      obtain ⟨⟨st, hs⟩, st', hs'⟩ := h3
      obtain ⟨⟨rt, hr⟩, rt', hr'⟩ := h4
      obtain ⟨sT, vs⟩ := mS hs
      obtain ⟨sT', us⟩ := mS hs'
      have vs' := (mS hr).2
      have us' := (mS hr').2
      by_cases e1 : v = v'
      · subst e1
        by_cases e2 : u = u'
        · subst e2; exact hne (by rw [two tT tT' vu vt vt' ut ut'])
        · exact st' (two sT' tT vu (inside sT' us us' e2 (adj tT vt ut vu) (adj tT' vt' ut' vu')) vt us ut)
      · by_cases e2 : u = u'
        · subst e2
          exact st (two sT tT vu vs vt (inside sT vs vs' e1 (adj tT vt ut vu).symm (adj tT' vt' ut' vu').symm) ut)
        · by_cases e3 : v = u'
          · subst e3; exact st' (two sT' tT vu us' vt us ut)
          · have := square hx (adj tT vt ut vu) (adj sT' us us' e2) (adj tT' vt' ut' vu').symm (adj sT vs vs' e1).symm e3
            subst this; exact st (two sT tT vu vs vt vs' ut)
  have d12 : Disjoint X1 X2 := by
    refine Finset.disjoint_left.2 ?_
    rintro ⟨s, s'⟩ h1 h2
    obtain ⟨z, -, h1⟩ := Finset.mem_biUnion.1 h1
    obtain ⟨⟨t, v, u⟩, hq, h2⟩ := Finset.mem_biUnion.1 h2
    obtain ⟨a1, a2, -⟩ := Finset.mem_offDiag.1 h1
    obtain ⟨tT, vt, ut, vu⟩ := mF.1 hq
    simp only [Finset.mem_product, Finset.mem_erase] at h2
    obtain ⟨⟨st, hs⟩, st', hs'⟩ := h2
    obtain ⟨sT, vs⟩ := mS hs
    obtain ⟨sT', us⟩ := mS hs'
    have zs := (mS a1).2
    have zs' := (mS a2).2
    by_cases e1 : z = v
    · subst e1; exact st' (two sT' tT vu zs' vt us ut)
    by_cases e2 : z = u
    · subst e2; exact st (two sT tT vu vs vt zs ut)
    exact st (two sT tT e1 zs (inside tT vt ut vu (adj sT zs vs e1) (adj sT' zs' us e2)) vs vt)
  have sub : X1 ∪ X2 ⊆ S.offDiag := by
    refine Finset.union_subset (Finset.biUnion_subset.2 fun v _ => Finset.offDiag_mono (Finset.filter_subset _ _)) ?_
    refine Finset.biUnion_subset.2 ?_
    rintro ⟨t, v, u⟩ hq ⟨s, s'⟩ h2
    obtain ⟨tT, vt, ut, vu⟩ := mF.1 hq
    simp only [Finset.mem_product, Finset.mem_erase] at h2
    obtain ⟨⟨st, hs⟩, st', hs'⟩ := h2
    refine Finset.mem_offDiag.2 ⟨(mem_through.1 hs).1, (mem_through.1 hs').1, ?_⟩
    intro e
    have e : s = s' := e
    subst e
    exact st (two (mS hs).1 tT vu (mS hs).2 vt (mS hs').2 ut)
  have := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint d12, c1, c2, Finset.offDiag_card] at this
  rwa [Nat.mul_sub_one]

/-- The same with a parameter `k`: `d² ≥ (2k+1) d - k (k+1)` in every base of `S`; `R` counts the pairs with a middle base outside `S`. -/
theorem path_sum [Fintype V] (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hS : S ⊆ T) (k : ℕ) :
    ∑ v, ((through S v).card * ((through S v).card - 1) * (2 * k + 3 - (through S v).card) : ℤ) +
      ∑ t ∈ T \ S, ∑ q ∈ t.offDiag, ((through S q.1).card * (through S q.2).card : ℤ) ≤ S.card * (S.card - 1 + k * (k + 1)) := by
  have h := paths hx hT hS
  have cz : ∀ n : ℕ, ((n * (n - 1) : ℕ) : ℤ) = n * (n - 1) := fun n => by
    rcases n with _ | n
    · simp
    · push_cast; simp
  have h' : (∑ v, ((through S v).card * ((through S v).card - 1) : ℤ) +
      ∑ t ∈ T, ∑ q ∈ t.offDiag, (((through S q.1).erase t).card * ((through S q.2).erase t).card : ℤ)) ≤ S.card * (S.card - 1) := by
    rw [← cz]; simp_rw [← cz]; exact_mod_cast h
  rw [← Finset.sum_sdiff hS] at h'
  have out : ∑ t ∈ T \ S, ∑ q ∈ t.offDiag, (((through S q.1).erase t).card * ((through S q.2).erase t).card : ℤ) =
      ∑ t ∈ T \ S, ∑ q ∈ t.offDiag, ((through S q.1).card * (through S q.2).card : ℤ) := by
    refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun q _ => ?_
    have : ∀ v, (through S v).erase t = through S v := fun v =>
      Finset.erase_eq_of_notMem fun h => (Finset.mem_sdiff.1 ht).2 (mem_through.1 h).1
    rw [this, this]
  rw [out] at h'
  have ins : ∀ t ∈ S, ∑ v ∈ t, ((2 * k + 1) * ((through S v).card - 1) - ((through S v).card - 1) ^ 2 : ℤ) - k * (k + 1) ≤
      ∑ q ∈ t.offDiag, (((through S q.1).erase t).card * ((through S q.2).erase t).card : ℤ) := by
    intro t ht
    have e : ∀ v ∈ t, (((through S v).erase t).card : ℤ) = (through S v).card - 1 := fun v hv => by
      have m : t ∈ through S v := mem_through.2 ⟨ht, hv⟩
      rw [Finset.card_erase_of_mem m, Nat.cast_sub (Finset.card_pos.2 ⟨t, m⟩)]; rfl
    have e2 : ∑ q ∈ t.offDiag, (((through S q.1).erase t).card * ((through S q.2).erase t).card : ℤ) =
        (∑ v ∈ t, ((through S v).card - 1 : ℤ)) ^ 2 - ∑ v ∈ t, ((through S v).card - 1 : ℤ) ^ 2 := by
      have a : ∑ q ∈ t.offDiag, (((through S q.1).erase t).card * ((through S q.2).erase t).card : ℤ) =
          ∑ q ∈ t.offDiag, (((through S q.1).card - 1) * ((through S q.2).card - 1) : ℤ) :=
        Finset.sum_congr rfl fun q hq => by obtain ⟨h1, h2, -⟩ := Finset.mem_offDiag.1 hq; rw [e _ h1, e _ h2]
      have b := Finset.sum_union (Finset.disjoint_diag_offDiag t) (f := fun q : V × V => (((through S q.1).card - 1) * ((through S q.2).card - 1) : ℤ))
      rw [Finset.diag_union_offDiag, Finset.sum_product, Finset.sum_diag] at b
      rw [a, sq, Finset.sum_mul_sum, b]; simp only [sq]; ring
    rw [e2, Finset.sum_sub_distrib, ← Finset.mul_sum]
    set d := ∑ v ∈ t, ((through S v).card - 1 : ℤ)
    have : 0 ≤ (d - k) * (d - k - 1) := by
      rcases le_or_gt d k with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · exact mul_nonneg (by linarith) (by linarith [Int.add_one_le_iff.2 h])
    nlinarith
  have ins' := Finset.sum_le_sum ins
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at ins'
  have sw : ∑ t ∈ S, ∑ v ∈ t, ((2 * k + 1) * ((through S v).card - 1) - ((through S v).card - 1) ^ 2 : ℤ) =
      ∑ v, ((through S v).card * ((2 * k + 1) * ((through S v).card - 1) - ((through S v).card - 1) ^ 2) : ℤ) := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun v => through S v) (fun t v => by simp [mem_through])]
    exact Finset.sum_congr rfl fun v _ => by rw [Finset.sum_const, nsmul_eq_mul]
  rw [sw] at ins'
  have fin : ∑ v, ((through S v).card * ((through S v).card - 1) * (2 * k + 3 - (through S v).card) : ℤ) =
      ∑ v, ((through S v).card * ((through S v).card - 1) : ℤ) +
      ∑ v, ((through S v).card * ((2 * k + 1) * ((through S v).card - 1) - ((through S v).card - 1) ^ 2) : ℤ) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
  rw [fin]; linarith

/-! ### Two parts of the list -/

/-- The bases with at least `i` shared rays. -/
noncomputable def big (T : Finset (Finset V)) (i : ℕ) : Finset (Finset V) := T.filter fun t => i ≤ (sharedIn T t).card

variable [Fintype V]

omit [Fintype V] in
lemma big_two (hT : ∀ t ∈ T, G.IsNClique 3 t) (v : V) : (through (big T 2) v).card = occ T 2 v + occ T 3 v := by
  unfold occ
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext t
    simp only [big, mem_through, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have := card_sharedIn_le hT h1
      rcases (show (sharedIn T t).card = 2 ∨ (sharedIn T t).card = 3 by omega) with h | h
      · exact Or.inl ⟨⟨h1, h3⟩, h⟩
      · exact Or.inr ⟨⟨h1, h3⟩, h⟩
    · rintro (⟨⟨h1, h3⟩, h⟩ | ⟨⟨h1, h3⟩, h⟩) <;> exact ⟨⟨h1, by omega⟩, h3⟩
  · exact Finset.disjoint_filter.2 fun t _ h1 h2 => by omega

omit [Fintype V] in
lemma big_three (hT : ∀ t ∈ T, G.IsNClique 3 t) (v : V) : (through (big T 3) v).card = occ T 3 v := by
  unfold occ
  congr 1; ext t
  simp only [big, mem_through, Finset.mem_filter]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, h3⟩, le_antisymm (card_sharedIn_le hT h1) h2⟩
  · rintro ⟨⟨h1, h3⟩, h⟩; exact ⟨⟨h1, h.ge⟩, h3⟩

omit [Fintype V] in
lemma card_big_two (hT : ∀ t ∈ T, G.IsNClique 3 t) : (big T 2).card = bases T 2 + bases T 3 := by
  unfold bases big
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun t _ h1 h2 => by omega), ← Finset.filter_or]
  congr 1; refine Finset.filter_congr fun t ht => ?_
  have := card_sharedIn_le hT ht; omega

omit [Fintype V] in
lemma card_big_three (hT : ∀ t ∈ T, G.IsNClique 3 t) : (big T 3).card = bases T 3 := by
  unfold bases big
  congr 1; refine Finset.filter_congr fun t ht => ?_
  have := card_sharedIn_le hT ht; omega

omit [Fintype V] in
lemma through_sub (hS : S ⊆ T) {v : V} (h : ¬Shared T v) : (through S v).card ≤ 1 := by
  have h1 : (through S v).card ≤ (through T v).card := Finset.card_le_card (Finset.filter_subset_filter _ hS)
  have h2 : ¬2 ≤ (through T v).card := fun h' => h (shared_iff.2 h')
  omega

/-- The bases with two or three shared rays. -/
theorem path_two (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (k : ℕ) :
    ∑ v with Shared T v, ((occ T 2 v + occ T 3 v) * (occ T 2 v + occ T 3 v - 1) * (2 * k + 3 - (occ T 2 v + occ T 3 v)) : ℤ) ≤
      (bases T 2 + bases T 3) * (bases T 2 + bases T 3 - 1 + k * (k + 1)) := by
  have hS : big T 2 ⊆ T := Finset.filter_subset _ _
  have h := path_sum hx hT hS k
  have p : (0:ℤ) ≤ ∑ t ∈ T \ big T 2, ∑ q ∈ t.offDiag, ((through (big T 2) q.1).card * (through (big T 2) q.2).card : ℤ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  rw [card_big_two hT] at h
  push_cast at h
  refine le_trans (le_of_eq ?_) (le_trans (le_add_of_nonneg_right p) h)
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with hv
  · rw [big_two hT]; push_cast; ring
  · have := through_sub hS hv
    interval_cases (through (big T 2) v).card <;> simp

/-- The wholly shared bases; a base with two shared rays may stand between two of them. -/
theorem path_three (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (k : ℕ) :
    ∑ v with Shared T v, ((occ T 3 v * (occ T 3 v - 1) * (2 * k + 3 - occ T 3 v) : ℤ) + if 0 < occ T 3 v then 2 * (occ T 2 v : ℤ) else 0) ≤
      bases T 3 * (bases T 3 - 1 + k * (k + 1)) + 2 * bases T 2 := by
  have hS : big T 3 ⊆ T := Finset.filter_subset _ _
  have h := path_sum hx hT hS k
  rw [card_big_three hT] at h
  simp only [big_three hT] at h
  set f : V → ℤ := fun v => if 0 < occ T 3 v then 1 else 0 with hf
  have low : ∑ t ∈ T.filter (fun t => (sharedIn T t).card = 2), (2 * ∑ v ∈ sharedIn T t, f v - 2) ≤
      ∑ t ∈ T \ big T 3, ∑ q ∈ t.offDiag, ((occ T 3 q.1 * occ T 3 q.2 : ℤ)) := by
    refine le_trans (Finset.sum_le_sum fun t ht => ?_) (Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_)
      fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    · obtain ⟨tT, h2⟩ := Finset.mem_filter.1 ht
      obtain ⟨a, b, hab, e⟩ := Finset.card_eq_two.1 h2
      have at' : a ∈ t := (Finset.mem_filter.1 (show a ∈ sharedIn T t by rw [e]; simp)).1
      have bt : b ∈ t := (Finset.mem_filter.1 (show b ∈ sharedIn T t by rw [e]; simp)).1
      have s : ({(a, b), (b, a)} : Finset (V × V)) ⊆ t.offDiag := by
        intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact Finset.mem_offDiag.2 ⟨at', bt, hab⟩
        · exact Finset.mem_offDiag.2 ⟨bt, at', hab.symm⟩
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg s fun _ _ _ => by positivity)
      rw [Finset.sum_pair (by simp [hab]), e, Finset.sum_pair hab]
      simp only [hf]
      have pa : (0:ℤ) ≤ occ T 3 a := Nat.cast_nonneg _
      have pb : (0:ℤ) ≤ occ T 3 b := Nat.cast_nonneg _
      split_ifs with h1 h2 h2
      · have h1 : (1:ℤ) ≤ occ T 3 a := by exact_mod_cast h1
        have h2 : (1:ℤ) ≤ occ T 3 b := by exact_mod_cast h2
        nlinarith
      all_goals nlinarith [mul_nonneg pa pb]
    · obtain ⟨tT, h2⟩ := Finset.mem_filter.1 ht
      exact Finset.mem_sdiff.2 ⟨tT, fun h => by have := (Finset.mem_filter.1 h).2; omega⟩
  have sw : ∑ t ∈ T.filter (fun t => (sharedIn T t).card = 2), ∑ v ∈ sharedIn T t, f v = ∑ v with Shared T v, occ T 2 v * f v := by
    rw [Finset.sum_comm' (t' := Finset.univ.filter (Shared T)) (s' := fun v => (through T v).filter fun t => (sharedIn T t).card = 2)
      (fun t v => by rw [sharedIn, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, mem_through]; have := Finset.mem_univ v; tauto)]
    exact Finset.sum_congr rfl fun v _ => by rw [Finset.sum_const, nsmul_eq_mul]; rfl
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sw, Finset.sum_const, nsmul_eq_mul] at low
  have e1 : ((T.filter fun t => (sharedIn T t).card = 2).card : ℤ) = bases T 2 := rfl
  rw [e1] at low
  have e2 : ∑ v, (occ T 3 v * (occ T 3 v - 1) * (2 * k + 3 - occ T 3 v) : ℤ) =
      ∑ v with Shared T v, (occ T 3 v * (occ T 3 v - 1) * (2 * k + 3 - occ T 3 v) : ℤ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with hv
    · rfl
    · have := through_sub hS hv
      rw [big_three hT] at this
      interval_cases occ T 3 v <;> simp
  rw [e2] at h
  rw [Finset.sum_add_distrib]
  have e3 : ∑ v with Shared T v, (if 0 < occ T 3 v then 2 * (occ T 2 v : ℤ) else 0) = 2 * ∑ v with Shared T v, occ T 2 v * f v := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by simp only [hf]; split_ifs <;> ring
  rw [e3]; linarith

/-- The number of bases is at least `a + b + c`, and `a + 2b + 3c = ∑ r = 2w - L`. -/
lemma count_one (hT : ∀ t ∈ T, G.IsNClique 3 t) : ∑ v with Shared T v, mult T v = bases T 1 + 2 * bases T 2 + 3 * bases T 3 ∧
    bases T 1 + bases T 2 + bases T 3 ≤ T.card := by
  constructor
  · rw [← one_mul (bases T 1), ← sum_occ, ← sum_occ, ← sum_occ, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv := (Finset.mem_filter.1 hv).2
    unfold mult occ
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun t ht => ?_
    have h1 : 1 ≤ (sharedIn T t).card := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨(mem_through.1 ht).2, hv⟩⟩
    have h2 := card_sharedIn_le hT (mem_through.1 ht).1
    split_ifs <;> omega
  · unfold bases
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs <;> omega

end HighMultiplicity
