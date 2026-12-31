import Mathlib

/-! # Section 2 of 079b: a small incidence count (no geometry) -/

namespace EightHinges

variable {α : Type*} [DecidableEq α]

/-- **The traces of the blocks on the hinges**, as far as the count of section 2 uses them.  `H`: the hinges; `B`: the sets
`A ∩ H` for the blocks `A`.  `two`: at least two hinges in a block; `meet`: two blocks share at most one ray; `triangle`: no
triangle of blocks; `other`: a hinge lies in a second block; `three`: a hinge lies in a block with at least three hinges. -/
structure Family (H : Finset α) (B : Finset (Finset α)) : Prop where
  sub : ∀ s ∈ B, s ⊆ H
  two : ∀ s ∈ B, 2 ≤ s.card
  meet : ∀ s ∈ B, ∀ t ∈ B, s ≠ t → ∀ u ∈ s, u ∈ t → ∀ w ∈ s, w ∈ t → u = w
  triangle : ∀ r ∈ B, ∀ s ∈ B, ∀ t ∈ B, r ≠ s → s ≠ t → r ≠ t → ∀ u v w, u ∈ r → u ∈ s → v ∈ s → v ∈ t → w ∈ t → w ∈ r →
    u = v ∨ v = w ∨ u = w
  other : ∀ u ∈ H, ∀ s ∈ B, ∃ t ∈ B, t ≠ s ∧ u ∈ t
  three : ∀ u ∈ H, ∃ s ∈ B, 3 ≤ s.card ∧ u ∈ s

variable {H : Finset α} {B : Finset (Finset α)}

/-- The other blocks through `u`. -/
def others (B : Finset (Finset α)) (s : Finset α) (u : α) : Finset (Finset α) := {t ∈ B | t ≠ s ∧ u ∈ t}

theorem mem_others {s t : Finset α} {u : α} : t ∈ others B s u ↔ t ∈ B ∧ t ≠ s ∧ u ∈ t := by simp [others]

/-- **Inequality (1)**: `h ≥ d(A) + Σ_{x ∈ A ∩ H} Σ_{B ≠ A, x ∈ B} (d(B) - 1)`. -/
theorem Family.incidence (F : Family H B) {s : Finset α} (hs : s ∈ B) :
    s.card + ∑ u ∈ s, ∑ t ∈ others B s u, (t.card - 1) ≤ H.card := by
  have e : ∑ u ∈ s, ∑ t ∈ others B s u, (t.card - 1) =
      (s.sigma fun u => (others B s u).sigma fun t => t.erase u).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.card_erase_of_mem (mem_others.1 ht).2.2]
  have le : (s.sigma fun u => (others B s u).sigma fun t => t.erase u).card ≤ (H \ s).card := by
    refine Finset.card_le_card_of_injOn (fun p => p.2.2) ?_ ?_
    · rintro ⟨u, t, v⟩ hp
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_erase, mem_others] at hp
      obtain ⟨hu, ⟨ht, ne, hut⟩, vu, hv⟩ := hp
      simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe]
      exact ⟨F.sub t ht hv, fun h => vu (F.meet t ht s hs ne v hv h u hut hu)⟩
    · rintro ⟨u, t, v⟩ hp ⟨u', t', v'⟩ hp' (h : v = v')
      subst h
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_erase, mem_others] at hp hp'
      obtain ⟨hu, ⟨ht, ne, hut⟩, vu, hv⟩ := hp
      obtain ⟨hu', ⟨ht', ne', hut'⟩, vu', hv'⟩ := hp'
      by_cases tt : t = t'
      · subst tt
        have := F.meet t ht s hs ne u hut hu u' hut' hu'
        subst this; rfl
      · exfalso
        rcases F.triangle s hs t ht t' ht' (Ne.symm ne) tt (Ne.symm ne') u v u' hu hut hv hv' hut' hu' with e | e | e
        · exact vu e.symm
        · exact vu' e
        · subst e
          exact vu (F.meet t ht t' ht' tt v hv hv' u hut hut')
  have := Finset.card_sdiff_add_card_eq_card (F.sub s hs)
  omega

/-- What the other blocks at one hinge contribute. -/
def share (B : Finset (Finset α)) (s : Finset α) (u : α) : ℕ := ∑ t ∈ others B s u, (t.card - 1)

theorem Family.share_of (F : Family H B) {s t : Finset α} {u : α} (ht : t ∈ B) (ne : t ≠ s) (hu : u ∈ t) :
    t.card - 1 ≤ share B s u :=
  Finset.single_le_sum (f := fun t : Finset α => t.card - 1) (fun _ _ => Nat.zero_le _) (mem_others.2 ⟨ht, ne, hu⟩)

theorem Family.share_of_two (F : Family H B) {s t t' : Finset α} {u : α} (ht : t ∈ B) (ne : t ≠ s) (hu : u ∈ t)
    (ht' : t' ∈ B) (ne' : t' ≠ s) (hu' : u ∈ t') (tt : t ≠ t') : (t.card - 1) + (t'.card - 1) ≤ share B s u := by
  have : ({t, t'} : Finset (Finset α)) ⊆ others B s u := by
    intro r hr
    rcases Finset.mem_insert.1 hr with rfl | hr
    · exact mem_others.2 ⟨ht, ne, hu⟩
    · rw [Finset.mem_singleton.1 hr]; exact mem_others.2 ⟨ht', ne', hu'⟩
  have := Finset.sum_le_sum_of_subset (f := fun t : Finset α => t.card - 1) this
  rwa [Finset.sum_pair tt] at this

theorem Family.one_le_share (F : Family H B) {s : Finset α} (hs : s ∈ B) {u : α} (hu : u ∈ H) : 1 ≤ share B s u := by
  obtain ⟨t, ht, ne, hut⟩ := F.other u hu s hs
  have := F.share_of ht ne hut
  have := F.two t ht
  omega

/-- Inequality (1) with one or two shares singled out. -/
theorem Family.count (F : Family H B) {s : Finset α} (hs : s ∈ B) (k : α → ℕ) (hk : ∀ u ∈ s, k u ≤ share B s u) :
    s.card + ∑ u ∈ s, k u ≤ H.card :=
  le_trans (Nat.add_le_add_left (Finset.sum_le_sum hk) _) (F.incidence hs)

theorem Family.twice (F : Family H B) {s : Finset α} (hs : s ∈ B) : 2 * s.card ≤ H.card := by
  have := F.count hs (fun _ => 1) fun u hu => F.one_le_share hs (F.sub s hs hu)
  simp at this; omega

/-- One share of size `m` at `u`: `h ≥ 2 d(A) - 1 + m`. -/
theorem Family.count_one (F : Family H B) {s : Finset α} (hs : s ∈ B) {u : α} (hu : u ∈ s) {m : ℕ} (hm : m ≤ share B s u) :
    2 * s.card + m ≤ H.card + 1 := by
  have := F.count hs (fun v => if v = u then m else 1) fun v hv => by
    split_ifs with e
    · subst e; exact hm
    · exact F.one_le_share hs (F.sub s hs hv)
  rw [← Finset.add_sum_erase s _ hu] at this
  have e : ∑ v ∈ s.erase u, (if v = u then m else 1) = s.card - 1 := by
    rw [Finset.sum_congr rfl (g := fun _ => 1) fun v hv => by rw [if_neg (Finset.ne_of_mem_erase hv)]]
    simp [Finset.card_erase_of_mem hu]
  rw [e] at this
  simp only [if_true] at this
  have := Finset.card_pos.2 ⟨u, hu⟩
  omega

/-- Two shares of size `m` at different places: `h ≥ 2 d(A) - 2 + 2 m`. -/
theorem Family.count_two (F : Family H B) {s : Finset α} (hs : s ∈ B) {u v : α} (hu : u ∈ s) (hv : v ∈ s) (uv : u ≠ v) {m : ℕ}
    (hm : m ≤ share B s u) (hm' : m ≤ share B s v) : 2 * s.card + 2 * m ≤ H.card + 2 := by
  have := F.count hs (fun w => if w = u ∨ w = v then m else 1) fun w hw => by
    split_ifs with e
    · rcases e with rfl | rfl
      exacts [hm, hm']
    · exact F.one_le_share hs (F.sub s hs hw)
  have hv' : v ∈ s.erase u := Finset.mem_erase.2 ⟨uv.symm, hv⟩
  rw [← Finset.add_sum_erase s _ hu, ← Finset.add_sum_erase _ _ hv'] at this
  have e : ∑ w ∈ (s.erase u).erase v, (if w = u ∨ w = v then m else 1) = s.card - 1 - 1 := by
    rw [Finset.sum_congr rfl (g := fun _ => 1) fun w hw => by
      have h1 := Finset.mem_erase.1 hw
      have h2 := Finset.mem_erase.1 h1.2
      rw [if_neg (by rintro (h | h); exacts [h2.1 h, h1.1 h])]]
    simp [Finset.card_erase_of_mem hu, Finset.card_erase_of_mem hv']
  rw [e] at this
  simp only [true_or, or_true, if_true] at this
  have := Finset.one_lt_card.2 ⟨u, hu, v, hv, uv⟩
  omega

/-- **The only family with at most seven hinges**: two disjoint triples joined by a matching, and no further block. -/
structure Prism (H : Finset α) (B : Finset (Finset α)) (a b : Fin 3 → α) : Prop where
  injA : Function.Injective a
  injB : Function.Injective b
  ne : ∀ i j, a i ≠ b j
  all : H = Finset.univ.image a ∪ Finset.univ.image b
  blocks : B = {Finset.univ.image a, Finset.univ.image b, {a 0, b 0}, {a 1, b 1}, {a 2, b 2}}

theorem Family.prism (F : Family H B) (ne : H.Nonempty) (h7 : H.card ≤ 7) : ∃ a b, Prism H B a b := by
  have le3 : ∀ s ∈ B, s.card ≤ 3 := fun s hs => by have := F.twice hs; omega
  -- two different triples that meet
  have key : ∀ s ∈ B, ∀ t ∈ B, s.card = 3 → t.card = 3 → s ≠ t → Disjoint s t := by
    intro s hs t ht s3 t3 st
    rw [Finset.disjoint_left]
    intro u hus hut
    have h7' : 7 ≤ H.card := by
      have := F.count_one hs hus (F.share_of ht (Ne.symm st) hut); omega
    -- a triple that meets `s` or `t` is one of them
    have only : ∀ s ∈ B, ∀ t ∈ B, s.card = 3 → t.card = 3 → s ≠ t → u ∈ s → u ∈ t → ∀ r ∈ B, r.card = 3 → r ≠ s → r ≠ t → Disjoint r s := by
      intro s hs t ht s3 t3 st hus hut r hr r3 rs rt
      rw [Finset.disjoint_left]
      intro v hvr hvs
      by_cases vu : v = u
      · subst vu
        have := F.count_one hs hus (F.share_of_two ht (Ne.symm st) hut hr rs hvr (Ne.symm rt)); omega
      · have h1 := F.share_of ht (Ne.symm st) hut
        have h2 := F.share_of hr rs hvr
        rw [t3] at h1; rw [r3] at h2
        have := F.count_two hs hus hvs (Ne.symm vu) h1 h2; omega
    have c5 : (s ∪ t).card = 5 := by
      have i1 : (s ∩ t).card = 1 := Finset.card_eq_one.2 ⟨u, by
        ext w; simp only [Finset.mem_inter, Finset.mem_singleton]
        exact ⟨fun h => F.meet s hs t ht st w h.1 h.2 u hus hut, fun h => h ▸ ⟨hus, hut⟩⟩⟩
      have := Finset.card_union_add_card_inter s t; omega
    obtain ⟨w, hw, hw'⟩ : ∃ w ∈ H, w ∉ s ∪ t := by
      by_contra k; push Not at k
      have := Finset.card_le_card (show H ⊆ s ∪ t from k); omega
    obtain ⟨r, hr, r3, hwr⟩ := F.three w hw
    have r3 : r.card = 3 := le_antisymm (le3 r hr) r3
    have rs : r ≠ s := fun e => hw' (Finset.mem_union_left _ (e ▸ hwr))
    have rt : r ≠ t := fun e => hw' (Finset.mem_union_right _ (e ▸ hwr))
    have d1 := only s hs t ht s3 t3 st hus hut r hr r3 rs rt
    have d2 := only t ht s hs t3 s3 (Ne.symm st) hut hus r hr r3 rt rs
    have := Finset.card_le_card (Finset.union_subset (F.sub r hr) (Finset.union_subset (F.sub s hs) (F.sub t ht)))
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.2 ⟨d1, d2⟩)] at this
    omega
  obtain ⟨u, hu⟩ := ne
  obtain ⟨s, hs, s3, -⟩ := F.three u hu
  have s3 : s.card = 3 := le_antisymm (le3 s hs) s3
  have h6 := F.twice hs
  obtain ⟨w, hw, hws⟩ : ∃ w ∈ H, w ∉ s := by
    by_contra k; push Not at k
    have := Finset.card_le_card (show H ⊆ s from k); omega
  obtain ⟨t, ht, t3, hwt⟩ := F.three w hw
  have t3 : t.card = 3 := le_antisymm (le3 t ht) t3
  have st : s ≠ t := fun e => hws (e ▸ hwt)
  have dst := key s hs t ht s3 t3 st
  have c6 : (s ∪ t).card = 6 := by rw [Finset.card_union_of_disjoint dst]; omega
  have all : H = s ∪ t := by
    refine (Finset.Subset.antisymm (Finset.union_subset (F.sub s hs) (F.sub t ht)) ?_).symm
    intro v hv
    by_contra hv'
    obtain ⟨r, hr, r3, hvr⟩ := F.three v hv
    have r3 : r.card = 3 := le_antisymm (le3 r hr) r3
    have rs : r ≠ s := fun e => hv' (Finset.mem_union_left _ (e ▸ hvr))
    have rt : r ≠ t := fun e => hv' (Finset.mem_union_right _ (e ▸ hvr))
    have := Finset.card_le_card (Finset.union_subset (F.sub r hr) (Finset.union_subset (F.sub s hs) (F.sub t ht)))
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.2 ⟨key r hr s hs r3 s3 rs, key r hr t ht r3 t3 rt⟩), c6] at this
    omega
  have H6 : H.card = 6 := by rw [all, c6]
  -- a block other than the triples joins them
  have pair : ∀ r ∈ B, r ≠ s → r ≠ t → ∃ u ∈ s, ∃ v ∈ t, r = {u, v} := by
    intro r hr rs rt
    have r2 : r.card = 2 := by
      have h1 := F.two r hr
      have h2 := le3 r hr
      by_contra k
      have r3 : r.card = 3 := by omega
      have := Finset.card_le_card (Finset.union_subset (F.sub r hr) (Finset.union_subset (F.sub s hs) (F.sub t ht)))
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.2 ⟨key r hr s hs r3 s3 rs, key r hr t ht r3 t3 rt⟩), c6] at this
      omega
    obtain ⟨u, v, uv, rfl⟩ := Finset.card_eq_two.1 r2
    have hu : u ∈ s ∪ t := all ▸ F.sub _ hr (by simp)
    have hv : v ∈ s ∪ t := all ▸ F.sub _ hr (by simp)
    rcases Finset.mem_union.1 hu with hu | hu <;> rcases Finset.mem_union.1 hv with hv | hv
    · exact (uv (F.meet _ hr s hs rs u (by simp) hu v (by simp) hv)).elim
    · exact ⟨u, hu, v, hv, rfl⟩
    · exact ⟨v, hv, u, hu, Finset.pair_comm _ _⟩
    · exact (uv (F.meet _ hr t ht rt u (by simp) hu v (by simp) hv)).elim
  -- exactly one such block at every hinge of `s`
  have ex : ∀ u ∈ s, ∃ v ∈ t, {u, v} ∈ B := by
    intro u hu
    obtain ⟨r, hr, rs, hur⟩ := F.other u (F.sub s hs hu) s hs
    have rt : r ≠ t := fun e => Finset.disjoint_left.1 dst hu (e ▸ hur)
    obtain ⟨u', hu', v, hv, rfl⟩ := pair r hr rs rt
    have : u = u' := F.meet _ hr s hs rs u hur hu u' (by simp) hu'
    exact ⟨v, hv, this ▸ hr⟩
  have uni : ∀ u ∈ s, ∀ v ∈ t, ∀ v' ∈ t, {u, v} ∈ B → {u, v'} ∈ B → v = v' := by
    intro u hu v hv v' hv' h h'
    by_contra k
    have n1 : ({u, v} : Finset α) ≠ s := fun e => Finset.disjoint_left.1 dst (e ▸ (by simp : v ∈ ({u, v} : Finset α))) hv
    have n2 : ({u, v'} : Finset α) ≠ s := fun e => Finset.disjoint_left.1 dst (e ▸ (by simp : v' ∈ ({u, v'} : Finset α))) hv'
    have n3 : ({u, v} : Finset α) ≠ {u, v'} := fun e => by
      have : v ∈ ({u, v'} : Finset α) := e ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact Finset.disjoint_left.1 dst hu hv
      · exact k rfl
    have h1 := F.count_one hs hu (F.share_of_two h n1 (by simp) h' n2 (by simp) n3)
    have := F.two _ h; have := F.two _ h'
    omega
  obtain ⟨a0, a1, a2, a01, a02, a12, rfl⟩ := Finset.card_eq_three.1 s3
  obtain ⟨b0, hb0, B0⟩ := ex a0 (by simp)
  obtain ⟨b1, hb1, B1⟩ := ex a1 (by simp)
  obtain ⟨b2, hb2, B2⟩ := ex a2 (by simp)
  have ab : ∀ {a b}, a ∈ ({a0, a1, a2} : Finset α) → b ∈ t → a ≠ b := fun h h' e => Finset.disjoint_left.1 dst h (e ▸ h')
  -- no triangle: the ends of the links are different
  have tri : ∀ {a a' b b' : α}, a ∈ ({a0, a1, a2} : Finset α) → a' ∈ ({a0, a1, a2} : Finset α) → a ≠ a' → b ∈ t → b' ∈ t →
      {a, b} ∈ B → {a', b'} ∈ B → b ≠ b' := by
    intro a a' b b' ha ha' aa hb hb' h h' e
    subst e
    have n1 : ({a, b} : Finset α) ≠ {a0, a1, a2} := fun e => ab (e ▸ (by simp : b ∈ ({a, b} : Finset α))) hb rfl
    have n2 : ({a', b} : Finset α) ≠ {a0, a1, a2} := fun e => ab (e ▸ (by simp : b ∈ ({a', b} : Finset α))) hb rfl
    have n3 : ({a, b} : Finset α) ≠ {a', b} := fun e => by
      have : a ∈ ({a', b} : Finset α) := e ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.elim aa (ab ha hb)
    rcases F.triangle _ hs _ h _ h' (Ne.symm n1) n3 (Ne.symm n2) a b a' ha (by simp) (by simp) (by simp) (by simp) ha' with e | e | e
    exacts [ab ha hb e, ab ha' hb e.symm, aa e]
  have b01 := tri (by simp) (by simp) a01 hb0 hb1 B0 B1
  have b02 := tri (by simp) (by simp) a02 hb0 hb2 B0 B2
  have b12 := tri (by simp) (by simp) a12 hb1 hb2 B1 B2
  have et : t = {b0, b1, b2} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    · rw [t3, Finset.card_eq_three.2 ⟨_, _, _, b01, b02, b12, rfl⟩]
  have ia : (Finset.univ : Finset (Fin 3)).image ![a0, a1, a2] = {a0, a1, a2} := by
    ext v; simp [Fin.exists_fin_succ, eq_comm]
  have ib : (Finset.univ : Finset (Fin 3)).image ![b0, b1, b2] = {b0, b1, b2} := by
    ext v; simp [Fin.exists_fin_succ, eq_comm]
  refine ⟨![a0, a1, a2], ![b0, b1, b2], ?_, ?_, ?_, by rw [ia, ib, ← et]; exact all, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [a01, a02, a12, a01.symm, a02.symm, a12.symm]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [b01, b02, b12, b01.symm, b02.symm, b12.symm]
  · intro i j
    have ha : ![a0, a1, a2] i ∈ ({a0, a1, a2} : Finset α) := by fin_cases i <;> simp
    have hb : ![b0, b1, b2] j ∈ t := by fin_cases j <;> simp [hb0, hb1, hb2]
    exact ab ha hb
  · rw [ia, ib, ← et]
    ext r
    simp only [Finset.mem_insert, Finset.mem_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · intro hr
      by_cases rs : r = {a0, a1, a2}
      · exact Or.inl rs
      by_cases rt : r = t
      · exact Or.inr (Or.inl rt)
      obtain ⟨u, hu, v, hv, rfl⟩ := pair r hr rs rt
      have hu' := hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
      rcases hu' with rfl | rfl | rfl
      · rw [uni _ hu v hv b0 hb0 hr B0]; simp
      · rw [uni _ hu v hv b1 hb1 hr B1]; simp
      · rw [uni _ hu v hv b2 hb2 hr B2]; simp
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> assumption

end EightHinges
