import Pentagons.Global

/-! # The transfers of section 2: (4), (1), (5) -/

open Classical Finset OddHoles

namespace Pentagons
variable {V : Type} {G : SimpleGraph V} [Fintype V]

/-- What the vertex `u` gives to its private neighbour `v`. -/
noncomputable def pay (G : SimpleGraph V) (u v : V) : ℤ :=
  if Shared G u then
    if Mate G u v then if ∃ w, Shared G w ∧ G.Adj u w ∧ G.Adj v w then (rr G u : ℤ) - 2 else (rr G u - 3 : ℕ)
    else (rr G u : ℤ) - 1
  else 0

lemma pay_nonneg (u v : V) : 0 ≤ pay G u v := by
  unfold pay Shared
  split_ifs <;> omega

/-- The neighbourhood of a private vertex. -/
lemma private_nbrs (h4 : NoFourCycle G) {v : V} (hv : rr G v = 1) : ∃ x y, x ≠ y ∧ G.Adj v x ∧ G.Adj v y ∧ G.Adj x y ∧ mates G v = {x, y} := by
  obtain ⟨t, ht⟩ := card_eq_one.1 (show ({t ∈ triangles G | v ∈ t} : Finset _).card = 1 from hv)
  have ht := mem_filter.1 (ht ▸ mem_singleton_self t)
  obtain ⟨x, y, h1, h2, h3, rfl⟩ := tri_at ht.1 ht.2
  refine ⟨x, y, h3.ne, h1, h2, h3, (eq_of_subset_of_card_le (fun u hu => ?_) ?_).symm⟩
  · simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact mem_mates.2 ⟨h1, y, h2, h3⟩
    · exact mem_mates.2 ⟨h2, x, h1, h3.symm⟩
  · rw [card_mates h4, hv, card_pair h3.ne]

lemma sum_nbrs (v : V) (f : V → ℤ) : ∑ u ∈ G.neighborFinset v, f u = ∑ u ∈ mates G v, f u + ∑ u ∈ G.neighborFinset v \ mates G v, f u := by
  rw [add_comm, sum_sdiff (mates_sub v)]

lemma aa_nonneg (hr : ∀ x, 1 ≤ rr G x) (x : V) : 0 ≤ aa G x := by have := hr x; unfold aa; omega

/-- **Private vertices**: the bracket is at least minus what the vertex receives. -/
lemma private_bracket (h4 : NoFourCycle G) (hr : ∀ x, 1 ≤ rr G x) {v : V} (hv : rr G v = 1) (hd : 3 ≤ G.degree v) :
    -∑ u ∈ G.neighborFinset v, pay G u v ≤ bracket G v := by
  have hA : 0 ≤ AA G v := sum_nonneg fun u _ => aa_nonneg hr u
  have hP : 0 ≤ ∑ u ∈ G.neighborFinset v, pay G u v := sum_nonneg fun u _ => pay_nonneg u v
  have ha : aa G v = 0 := by rw [aa, hv]; rfl
  rcases Nat.lt_or_ge (G.degree v) 4 with h | h
  · have hd : G.degree v = 3 := by omega
    have he := card_extra h4 v
    rw [ee, hd, hv] at he
    obtain ⟨t, ht⟩ := card_eq_one.1 he
    have ht' := mem_sdiff.1 (ht ▸ mem_singleton_self t)
    obtain ⟨x, y, hxy, h1, h2, h3, hm⟩ := private_nbrs h4 hv
    have hb : bracket G v = 2 - (aa G x + aa G y + aa G t) := by
      rw [bracket, ha, hh, hd, AA, sum_nbrs, ht, hm, sum_pair hxy, sum_singleton]; push_cast; ring
    rw [hb, sum_nbrs, ht, hm, sum_pair hxy, sum_singleton]
    have pt : aa G t ≤ pay G t v := by
      have hn : ¬Mate G t v := fun k => ht'.2 (mem_mates.2 k.symm)
      rw [pay, ite_eq_right hn, aa]; unfold Shared
      split_ifs <;> omega
    have cx : (∃ w, Shared G w ∧ G.Adj x w ∧ G.Adj v w) ↔ Shared G y :=
      ⟨fun ⟨w, a, b, c⟩ => h4 v x h1.ne _ _ c b h2 h3 ▸ a, fun a => ⟨y, a, h3, h2⟩⟩
    have cy : (∃ w, Shared G w ∧ G.Adj y w ∧ G.Adj v w) ↔ Shared G x :=
      ⟨fun ⟨w, a, b, c⟩ => h4 v y h2.ne _ _ c b h1 h3.symm ▸ a, fun a => ⟨x, a, h3.symm, h1⟩⟩
    have mx : Mate G x v := ⟨h1.symm, y, h3, h2⟩
    have my : Mate G y v := ⟨h2.symm, x, h3.symm, h1⟩
    have pxy : aa G x + aa G y ≤ 2 + pay G x v + pay G y v := by
      simp only [pay, mx, my, cx, cy, ite_true, aa]; unfold Shared
      have := hr x; have := hr y
      split_ifs <;> omega
    linarith
  · have h1 : 0 ≤ hh G v := by unfold hh; omega
    have : 0 ≤ bracket G v := by
      rw [bracket, ha]
      rcases h1.eq_or_lt with h | h
      · rw [← h]; simp
      · have : 0 ≤ hh G v - 1 + 2 * 0 + AA G v := by linarith [Int.add_one_le_iff.2 h]
        nlinarith
    linarith

/-- `d = e + 2r` in the bracket of a shared vertex, with `R = r - 2`. -/
lemma shared_bracket (h4 : NoFourCycle G) (x : V) : bracket G x = (ee G x : ℤ) ^ 2 + (6 * ((rr G x : ℤ) - 2) + 1) * ee G x +
    6 * ((rr G x : ℤ) - 2) ^ 2 + (2 * ((rr G x : ℤ) - 2) + ee G x) * AA G x := by
  rw [bracket, hh, aa, degree_eq h4]; push_cast; ring

/-- `A ≥ z`. -/
lemma zz_le (hr : ∀ x, 1 ≤ rr G x) (x : V) : (zz G x : ℤ) ≤ AA G x := by
  have hs : ({u | Mate G x u ∧ Shared G u} : Finset V) ⊆ G.neighborFinset x := fun u hu => by
    simp only [mem_filter] at hu; simpa using hu.2.1.1
  calc (zz G x : ℤ) = ∑ u ∈ ({u | Mate G x u ∧ Shared G u} : Finset V), 1 := by rw [sum_const, zz]; simp
    _ ≤ ∑ u ∈ ({u | Mate G x u ∧ Shared G u} : Finset V), aa G u := sum_le_sum fun u hu => by
        have : 2 ≤ rr G u := (mem_filter.1 hu).2.2
        unfold aa; omega
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun u _ _ => aa_nonneg hr u

/-- **What a shared vertex gives** in all. -/
lemma pays_le (h4 : NoFourCycle G) {u : V} (hu : Shared G u) : ∑ v ∈ G.neighborFinset u, (if Shared G v then 0 else pay G u v) ≤
    ee G u * ((rr G u : ℤ) - 1) + ((rr G u : ℤ) - 2) * zz G u + 2 * rr G u * (rr G u - 3 : ℕ) := by
  have hu' : 2 ≤ rr G u := hu
  let Q : V → Prop := fun v => ¬Shared G v ∧ ∃ w, Shared G w ∧ G.Adj u w ∧ G.Adj v w
  have c : ({v ∈ mates G u | Q v} : Finset V).card ≤ zz G u := by
    have key : ∀ v ∈ ({v ∈ mates G u | Q v} : Finset V), ∃ w, Shared G w ∧ G.Adj u w ∧ G.Adj v w := fun v hv => (mem_filter.1 hv).2.2
    choose! f hf using key
    refine card_le_card_of_injOn f (fun v hv => ?_) fun v hv v' hv' h => ?_
    · have h1 := hf v hv
      have h2 := (mem_mates.1 (mem_filter.1 hv).1).1
      rw [coe_filter]
      exact ⟨mem_univ _, ⟨h1.2.1, v, h2, h1.2.2.symm⟩, h1.1⟩
    · have h1 := hf v hv
      have h2 := hf v' hv'
      rw [← h] at h2
      exact h4 u (f v) h1.2.1.ne _ _ (mem_mates.1 (mem_filter.1 hv).1).1 h1.2.2.symm (mem_mates.1 (mem_filter.1 hv').1).1 h2.2.2.symm
  have h1 : ∑ v ∈ mates G u, (if Shared G v then 0 else pay G u v) ≤
      ∑ v ∈ mates G u, ((if Q v then (rr G u : ℤ) - 2 else 0) + (rr G u - 3 : ℕ)) := sum_le_sum fun v hv => by
    simp only [pay, hu, mem_mates.1 hv, ite_true, Q]
    by_cases k1 : Shared G v <;> by_cases k2 : ∃ w, Shared G w ∧ G.Adj u w ∧ G.Adj v w <;>
      simp only [k1, k2, not_true_eq_false, not_false_eq_true, true_and, and_true, false_and, and_false, ite_true, ite_false] <;> omega
  have h2 : ∑ v ∈ G.neighborFinset u \ mates G u, (if Shared G v then 0 else pay G u v) ≤ ∑ v ∈ G.neighborFinset u \ mates G u, ((rr G u : ℤ) - 1) :=
    sum_le_sum fun v hv => by
      have : ¬Mate G u v := fun h => (mem_sdiff.1 hv).2 (mem_mates.2 h)
      simp only [pay, hu, this, ite_true, ite_false]
      split_ifs <;> omega
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_mates h4, nsmul_eq_mul, nsmul_eq_mul] at h1
  rw [sum_const, card_extra h4, nsmul_eq_mul] at h2
  rw [sum_nbrs]
  have h3 : ((({v ∈ mates G u | Q v} : Finset V).card : ℤ)) * ((rr G u : ℤ) - 2) ≤ zz G u * ((rr G u : ℤ) - 2) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast c) (by omega)
  push_cast at h1
  linarith

/-- The surplus of (4) at a shared vertex, `R = r - 2`. -/
noncomputable def surplus (G : SimpleGraph V) (x : V) : ℤ :=
  (ee G x : ℤ) ^ 2 + (5 * ((rr G x : ℤ) - 2) + zz G x) * ee G x + 6 * ((rr G x : ℤ) - 2) ^ 2 + ((rr G x : ℤ) - 2) * zz G x -
    2 * rr G x * (rr G x - 3 : ℕ)

/-- **Inequality (4).** -/
theorem total_four (h4 : NoFourCycle G) (hr : ∀ x, 1 ≤ rr G x) (hd : ∀ x, 3 ≤ G.degree x) :
    14 * (G.edgeFinset.card : ℤ) + (15 - Fintype.card V) * (triangles G).card - 24 * Fintype.card V + ∑ x with Shared G x, surplus G x ≤ total G := by
  refine le_trans ?_ (total_ge h4)
  suffices ∑ x with Shared G x, surplus G x ≤ ∑ x, bracket G x by linarith
  rw [← sum_filter_add_sum_filter_not univ (Shared G) (bracket G)]
  have h1 : -∑ v with ¬Shared G v, ∑ u ∈ G.neighborFinset v, pay G u v ≤ ∑ v with ¬Shared G v, bracket G v := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun v hv => private_bracket h4 hr ?_ (hd v)
    have h1 : ¬2 ≤ rr G v := (mem_filter.1 hv).2
    have := hr v; omega
  have h2 : ∑ v with ¬Shared G v, ∑ u ∈ G.neighborFinset v, pay G u v =
      ∑ u with Shared G u, ∑ v ∈ G.neighborFinset u, (if Shared G v then 0 else pay G u v) := by
    rw [sum_filter, sum_filter]
    simp only [SimpleGraph.neighborFinset_eq_filter, sum_filter]
    have : ∀ v, (if ¬Shared G v then ∑ u, (if G.Adj v u then pay G u v else 0) else 0) =
        ∑ u, (if ¬Shared G v then (if G.Adj v u then pay G u v else 0) else 0) := fun v => by split_ifs <;> simp
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    split_ifs with h
    · refine sum_congr rfl fun v _ => ?_
      by_cases k : G.Adj v u
      · have := k.symm; split_ifs <;> tauto
      · have : ¬G.Adj u v := fun h => k h.symm
        split_ifs <;> tauto
    · refine sum_eq_zero fun v _ => ?_
      rw [pay, ite_eq_right h]; split_ifs <;> rfl
  have h3 : ∑ x with Shared G x, surplus G x ≤ ∑ u with Shared G u, (bracket G u - ∑ v ∈ G.neighborFinset u, (if Shared G v then 0 else pay G u v)) := by
    refine sum_le_sum fun u hu => ?_
    have hu : Shared G u := (mem_filter.1 hu).2
    have hu' : 2 ≤ rr G u := hu
    have k1 := pays_le h4 hu
    have k2 := mul_le_mul_of_nonneg_left (zz_le hr u) (show (0:ℤ) ≤ 2 * ((rr G u : ℤ) - 2) + ee G u by omega)
    rw [shared_bracket h4, surplus]
    linarith
  rw [sum_sub_distrib] at h3
  linarith

/-- **Inequality (1)**: `5 C₅ ≥ 14 m + (15 - n) T - 24 n + M + 6 L`. -/
theorem five_pentagons (h4 : NoFourCycle G) (hr : ∀ x, 1 ≤ rr G x) (hd : ∀ x, 3 ≤ G.degree x) :
    14 * (G.edgeFinset.card : ℤ) + (15 - Fintype.card V) * (triangles G).card - 24 * Fintype.card V + numEnds G + 6 * beyond G ≤
      5 * (pentagons G).card := by
  have h1 := total_four h4 hr hd
  have h2 : (total G : ℤ) ≤ 5 * (pentagons G).card := by exact_mod_cast total_le h4
  suffices (numEnds G : ℤ) + 6 * beyond G ≤ ∑ x with Shared G x, surplus G x by linarith
  rw [numEnds, beyond]; push_cast
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  have hx : 2 ≤ rr G x := (mem_filter.1 hx).2
  obtain ⟨R, hR⟩ := Nat.exists_eq_add_of_le hx
  rw [surplus, hR]
  have e1 : ((2 + R : ℕ) : ℤ) - 2 = R := by push_cast; ring
  have e2 : 2 + R - 2 = R := by omega
  rw [e1, e2]
  have h3 : (ee G x : ℤ) ≤ (ee G x : ℤ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero _
  have h5 : 0 ≤ (5 * (R : ℤ) + zz G x) * ee G x := by positivity
  have h6 : 0 ≤ (R : ℤ) * zz G x := by positivity
  have h7 : 6 * (R : ℤ) ≤ 6 * (R : ℤ) ^ 2 - 2 * ((2 + R : ℕ) : ℤ) * ((2 + R - 3 : ℕ) : ℤ) := by
    rcases R with _ | R
    · simp
    · have : 2 + (R + 1) - 3 = R := by omega
      rw [this]; push_cast; nlinarith [sq_nonneg (R : ℤ)]
  linarith

/-! ### Every vertex in at most two triangles -/

/-- **Inequality (5).** -/
theorem total_flat (h4 : NoFourCycle G) (hr : ∀ x, 1 ≤ rr G x) (h2 : ∀ x, rr G x ≤ 2) (hd : ∀ x, 3 ≤ G.degree x) :
    14 * (G.edgeFinset.card : ℤ) + (15 - Fintype.card V) * (triangles G).card - 24 * Fintype.card V - twoShared G +
      ∑ x with Shared G x, (ee G x : ℤ) * (ee G x + zz G x + 1) ≤ total G := by
  refine le_trans ?_ (total_ge h4)
  suffices ∑ x with Shared G x, (ee G x : ℤ) * (ee G x + zz G x + 1) - twoShared G ≤ ∑ x, bracket G x by linarith
  rw [← sum_filter_add_sum_filter_not univ (Shared G) (bracket G)]
  have h1 : ∑ x with Shared G x, (ee G x : ℤ) * (ee G x + zz G x + 1) ≤ ∑ x with Shared G x, bracket G x := by
    refine sum_le_sum fun u hu => ?_
    have hu : 2 ≤ rr G u := (mem_filter.1 hu).2
    have e : (rr G u : ℤ) - 2 = 0 := by have := h2 u; omega
    have k2 := mul_le_mul_of_nonneg_left (zz_le hr u) (show (0:ℤ) ≤ ee G u by omega)
    rw [shared_bracket h4, e]; linarith
  -- the private vertices that lose one
  let Q : V → Prop := fun v => rr G v = 1 ∧ ∀ u ∈ mates G v, Shared G u
  have h3 : ∀ v ∈ ({v | ¬Shared G v} : Finset V), -(if Q v then 1 else 0 : ℤ) ≤ bracket G v := by
    intro v hv
    have hv' : ¬2 ≤ rr G v := (mem_filter.1 hv).2
    have hv : rr G v = 1 := by have := hr v; omega
    have ha : aa G v = 0 := by rw [aa, hv]; rfl
    have hA : 0 ≤ AA G v := sum_nonneg fun u _ => aa_nonneg hr u
    have a1 : ∀ u, aa G u ≤ 1 := fun u => by have := h2 u; unfold aa; omega
    have a2 : ∀ u, ¬Shared G u → aa G u = 0 := fun u k => by have := hr u; have : ¬2 ≤ rr G u := k; unfold aa; omega
    rcases Nat.lt_or_ge (G.degree v) 4 with h | h
    · have hd : G.degree v = 3 := by have := hd v; omega
      have he := card_extra h4 v
      rw [ee, hd, hv] at he
      obtain ⟨t, ht⟩ := card_eq_one.1 he
      obtain ⟨x, y, hxy, -, -, -, hm⟩ := private_nbrs h4 hv
      have hb : bracket G v = 2 - (aa G x + aa G y + aa G t) := by
        rw [bracket, ha, hh, hd, AA, sum_nbrs, ht, hm, sum_pair hxy, sum_singleton]; push_cast; ring
      have := a1 x; have := a1 y; have := a1 t
      rw [hb]
      by_cases k : Q v
      · rw [ite_eq_left k]; linarith
      · rw [ite_eq_right k]
        have : ¬Shared G x ∨ ¬Shared G y := by
          by_contra k'; push Not at k'
          exact k ⟨hv, fun u hu => by rw [hm] at hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl; exacts [k'.1, k'.2]⟩
        rcases this with k | k <;> have := a2 _ k <;> linarith
    · have h1 : 0 ≤ hh G v := by unfold hh; omega
      have : 0 ≤ bracket G v := by
        rw [bracket, ha]
        rcases h1.eq_or_lt with h | h
        · rw [← h]; simp
        · have : 0 ≤ hh G v - 1 + 2 * 0 + AA G v := by linarith [Int.add_one_le_iff.2 h]
          nlinarith
      split_ifs <;> linarith
  have h5 := sum_le_sum h3
  rw [sum_neg_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_filter] at h5
  have h6 : ({v | ¬Shared G v ∧ Q v} : Finset V).card ≤ twoShared G := by
    refine card_le_card_of_injOn (fun v => insert v (mates G v)) (fun v hv => ?_) fun v hv v' hv' h => ?_
    · rw [coe_filter] at hv
      obtain ⟨-, hv, h1, h2⟩ := hv
      obtain ⟨x, y, hxy, k1, k2, k3, hm⟩ := private_nbrs h4 h1
      simp only [hm] at h2 ⊢
      rw [mem_coe, mem_filter]
      refine ⟨tri_of k1 k2 k3, ?_⟩
      have : ({a ∈ ({v, x, y} : Finset V) | Shared G a} : Finset V) = {x, y} := by
        ext a; simp only [mem_filter, mem_insert, mem_singleton]
        have := h2 x (by simp); have := h2 y (by simp)
        constructor
        · rintro ⟨rfl | rfl | rfl, k⟩ <;> tauto
        · rintro (rfl | rfl) <;> tauto
      rw [this, card_pair hxy]
    · rw [coe_filter] at hv hv'
      obtain ⟨-, hv, -, h2⟩ := hv
      by_contra hne
      have : v' ∈ insert v (mates G v) := by
        have h : insert v (mates G v) = insert v' (mates G v') := h
        rw [h]; exact mem_insert_self _ _
      rcases mem_insert.1 this with k | k
      · exact hne k.symm
      · exact hv'.2.1 (h2 _ k)
  have h7 : ((({v | ¬Shared G v ∧ Q v} : Finset V).card : ℤ)) ≤ twoShared G := by exact_mod_cast h6
  linarith

end Pentagons
