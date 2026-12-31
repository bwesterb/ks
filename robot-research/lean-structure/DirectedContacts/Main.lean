import DirectedContacts.Core

/-!
# Which contacts are needed at each occurrence: sections 1 and 3 of math-model 056ac

No hypothesis is left.
-/

open scoped InnerProductSpace
open Classical TriangleRules Exchange Cutting
open ActivePairs (rays)
open TwoThreefold (bases mul Together)
open CommonMate (Extra Mate Act extraDeg)

namespace DirectedContacts

/-! ### 1. Restoring a discarded base -/

section lists
variable {V : Type} {x : V → E} {v u y : V} {F F' F'' : Finset (Finset V)} {B : Finset V}

/-- **Section 1.**  Discarding a base with an active ray of directed degree zero changes nothing: `v` is impossible at one with `F` iff it
is without `B`. -/
theorem discard (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hB : Loose x v F B) :
    Forces x F v ↔ Forces x (F.erase B : Finset (Finset V)) v := by
  rw [forces_iff_not, forces_iff_not, extends_erase hx hF hB]

theorem Reduces.subset (h : Reduces x v F F') : F' ⊆ F := by
  induction h with
  | refl => exact subset_rfl
  | tail _ h ih => obtain ⟨B, -, rfl⟩ := h; exact (Finset.erase_subset _ _).trans ih

/-- **Any number of discards**, one after the other, with new counts each time. -/
theorem reduces_iff (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h : Reduces x v F F') : Forces x F v ↔ Forces x F' v := by
  induction h with
  | refl => rfl
  | tail h1 h ih =>
    obtain ⟨B, hB, rfl⟩ := h
    exact ih.trans (discard hx (fun t ht => hF t (Reduces.subset h1 ht)) hB)

/-- **First result of 056ac.**  If `v` is impossible at one, at least nine bases remain, whatever is discarded (with 027c). -/
theorem nine_remain (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hf : Forces x F v) (h : Reduces x v F F') : 9 ≤ F'.card :=
  NineRequired.basePrice_nine x v F' hx (fun t ht => hF t (h.subset ht)) ((reduces_iff hx (fun t ht => (hF t ht).1) h).1 hf)

/-- The discarded bases: at most `|F| - 9`. -/
theorem discarded_le (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hf : Forces x F v) (h : Reduces x v F F') :
    (F \ F').card + 9 ≤ F.card := by
  have := nine_remain hx hF hf h
  have := Finset.card_sdiff_add_card_eq_card h.subset
  omega

/-- **Every active ray of every base that remains has a directed contact, if only nine remain** (or if no eight of them force the zero). -/
theorem one_le_of_nine (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hf : Forces x F v) (h9 : F.card ≤ 9) (hB : B ∈ F) (hu : u ∈ B)
    (au : ⟪x v, x u⟫_ℝ ≠ 0) : 1 ≤ dirDeg x v F B u := by
  by_contra h
  have := nine_remain hx hF hf (.single ⟨B, ⟨hB, u, hu, au, by omega⟩, rfl⟩)
  rw [Finset.card_erase_of_mem hB] at this
  have := Finset.card_pos.2 ⟨B, hB⟩
  omega

/-- **Every active ray of a needed base has a directed contact.**  Any number of bases. -/
theorem one_le_of_needed (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hf : Forces x F v)
    (hn : ¬Forces x (F.erase B : Finset (Finset V)) v) (hB : B ∈ F) (hu : u ∈ B) (au : ⟪x v, x u⟫_ℝ ≠ 0) : 1 ≤ dirDeg x v F B u := by
  by_contra h
  exact hn ((discard hx hF ⟨hB, u, hu, au, by omega⟩).1 hf)

/-- A part of `F` in which nothing can be discarded survives every discard. -/
theorem stuck_subset (hs : ∀ B, ¬Loose x v F'' B) (hF : F'' ⊆ F) (h : Reduces x v F F') : F'' ⊆ F' := by
  induction h with
  | refl => exact hF
  | tail _ h ih =>
    obtain ⟨B, ⟨-, u, hu, au, h0⟩, rfl⟩ := h
    refine fun t ht => Finset.mem_erase.2 ⟨?_, ih ht⟩
    rintro rfl
    exact hs t ⟨ht, u, hu, au, Nat.le_zero.1 (h0 ▸ dirDeg_mono ih)⟩

/-- **The order of the discards does not matter**: two lists got by discarding, in which nothing more can be discarded, are equal. -/
theorem core_unique (h : Reduces x v F F') (hs : ∀ B, ¬Loose x v F' B) (h' : Reduces x v F F'') (hs' : ∀ B, ¬Loose x v F'' B) : F' = F'' :=
  (stuck_subset hs h.subset h').antisymm (stuck_subset hs' h'.subset h)

/-- Discarding ends. -/
theorem exists_core (F : Finset (Finset V)) : ∃ F', Reduces x v F F' ∧ ∀ B, ¬Loose x v F' B := by
  induction F using Finset.strongInduction with
  | H F ih =>
    by_cases h : ∃ B, Loose x v F B
    · obtain ⟨B, hB⟩ := h
      obtain ⟨F', h1, h2⟩ := ih _ (Finset.erase_ssubset hB.1)
      exact ⟨F', .head ⟨B, hB, rfl⟩ h1, h2⟩
    · exact ⟨F, .refl, not_exists.1 h⟩

end lists

/-! ### Kochen-Specker families -/

section ks
variable {V : Type} [Fintype V] {x : V → E} {p u y z w t o : V} {B C : Finset V} {L : Finset (Finset V)}

local notation "G" => orthGraph x

theorem isBase_of (hB : B ∈ bases G) : IsBase x B := SimpleGraph.mem_cliqueFinset_iff.1 hB

theorem missing_base (t : Finset V) (ht : t ∈ missing x p) : IsBase x t ∧ p ∉ t :=
  ⟨isBase_of (Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2⟩

theorem mem_missing : B ∈ missing x p ↔ B ∈ bases G ∧ p ∉ B := Finset.mem_filter

/-- In a Kochen-Specker system every ray is impossible at one with the bases that miss it. -/
theorem missing_forces (h : IsKS x) (p : V) : Forces x (missing x p) p := by
  intro c hc hp
  obtain ⟨t, ⟨h1, h2⟩, h3⟩ := Cutting.forced h p c hc hp
  exact ⟨t, Finset.mem_coe.2 (mem_missing.2 ⟨SimpleGraph.mem_cliqueFinset_iff.2 h1, h2⟩), h3⟩

theorem card_missing (p : V) : (missing x p).card + mul G p = (bases G).card := by
  have := Finset.card_filter_add_card_filter_not (s := bases G) (fun t => p ∉ t)
  simp only [not_not] at this
  rw [← this]
  unfold missing mul SixResidual.times
  congr 1

/-- **`T` bases, `p` in `r(p)` of them: at most `T - 9 - r(p)` bases can be discarded one after the other.** -/
theorem ks_discarded (h : IsKS x) (p : V) (hr : Reduces x p (missing x p) L) :
    (missing x p \ L).card + mul G p + 9 ≤ (bases G).card := by
  have := discarded_le (Cutting.IsKS.isRays' h) missing_base (missing_forces h p) hr
  have := card_missing (x := x) p
  omega

/-- **Twelve bases, `p` in two of them: at most one of the other ten can be discarded.** -/
theorem twelve_two (h : IsKS x) (h12 : (bases G).card = 12) (h2 : mul G p = 2) (hr : Reduces x p (missing x p) L) :
    (missing x p \ L).card ≤ 1 := by have := ks_discarded h p hr; omega

/-- **Twelve bases, `p` in one of them: at most two of the other eleven can be discarded, one after the other.** -/
theorem twelve_one (h : IsKS x) (h12 : (bases G).card = 12) (h1 : mul G p = 1) (hr : Reduces x p (missing x p) L) :
    (missing x p \ L).card ≤ 2 := by have := ks_discarded h p hr; omega

/-- **If `B` can be discarded, every active ray of every other base needs a directed contact in a base other than `B`.**
`T ≤ r(p) + 10`, for example twelve bases and `p` in two. -/
theorem other_contacts (h : IsKS x) (hT : (bases G).card ≤ mul G p + 10) (hB : Loose x p (missing x p) B) (hC : C ∈ missing x p)
    (hCB : C ≠ B) (hu : u ∈ C) (au : ⟪x p, x u⟫_ℝ ≠ 0) : ∃ y, Directed x p ((missing x p).erase B) C u y := by
  rw [← one_le_dirDeg]
  refine one_le_of_nine (Cutting.IsKS.isRays' h) (fun t ht => missing_base t (Finset.mem_of_mem_erase ht))
    ((discard (Cutting.IsKS.isRays' h) (fun t ht => (missing_base t ht).1) hB).1 (missing_forces h p)) ?_ (Finset.mem_erase.2 ⟨hCB, hC⟩) hu au
  rw [Finset.card_erase_of_mem hB.1]
  have := card_missing (x := x) p
  omega

/-! ### The example of section 1 -/

theorem unique_base (hm : mul G u = 1) (hB : B ∈ bases G) (hu : u ∈ B) (hC : C ∈ bases G) (hu' : u ∈ C) : C = B := by
  unfold mul SixResidual.times at hm
  exact Finset.card_le_one.1 hm.le C (Finset.mem_filter.2 ⟨hC, hu'⟩) B (Finset.mem_filter.2 ⟨hB, hu⟩)

/-- A neighbour of a private ray outside its base is an extra neighbour. -/
theorem extra_of_private (hm : mul G u = 1) (hB : B ∈ bases G) (hu : u ∈ B) (hy : y ∉ B) (h0 : ⟪x u, x y⟫_ℝ = 0) :
    Extra G u y :=
  ⟨⟨fun e => hy (e ▸ hu), h0⟩, fun ⟨_, hC, h1, h2⟩ => hy (unique_base hm hB hu hC h1 ▸ h2)⟩

/-- **The example, first half**, for every number `T` of bases.  `u` is private with the base `B` and has no extra neighbour except `t`; `w` is
another private ray of `B`; `z` is private with the base `C ≠ B` and has no extra neighbour except `w`.  Then every neighbour `p ≠ u` of `t`
with `T ≤ r(p) + 10` lies in `C`.  At `T = 12` these are the neighbours in two or more bases. -/
theorem neighbour_mem (h : IsKS x) (hB : B ∈ bases G) (hC : C ∈ bases G) (hCB : C ≠ B) (hu : u ∈ B) (hw : w ∈ B)
    (mu : mul G u = 1) (mw : mul G w = 1) (hz : z ∈ C) (mz : mul G z = 1) (ut : Extra G u t) (ut' : ∀ y, Extra G u y → y = t)
    (zw' : ∀ y, Extra G z y → y = w) (hp : (G).Adj t p) (pu : p ≠ u) (hT : (bases G).card ≤ mul G p + 10) : p ∈ C := by
  have hx := Cutting.IsKS.isRays' h
  by_contra pC
  have tB : t ∉ B := fun k => ut.2 ⟨B, hB, hu, k⟩
  have pB : p ∉ B := fun k => pu (NineRequired.separate hx (isBase_of hB) tB k hu hp.2 (by rw [real_inner_comm]; exact ut.1.2))
  -- `u` and `z` are active at `p`
  have au : ⟪x p, x u⟫_ℝ ≠ 0 := fun k =>
    hp.1 (ut' p (extra_of_private mu hB hu pB (by rw [real_inner_comm]; exact k))).symm
  have az : ⟪x p, x z⟫_ℝ ≠ 0 := fun k =>
    pB (zw' p (extra_of_private mz hC hz pC (by rw [real_inner_comm]; exact k)) ▸ hw)
  have BF : B ∈ missing x p := mem_missing.2 ⟨hB, pB⟩
  have loose : Loose x p (missing x p) B := by
    refine ⟨BF, u, hu, au, dirDeg_eq_zero.2 fun y hy => ?_⟩
    obtain ⟨h1, h2, h3, -⟩ := (directed_iff hx (fun t ht => (missing_base t ht).1) (isBase_of hB) hu).1 hy
    rw [ut' y (extra_of_private mu hB hu h3 h2), real_inner_comm] at h1
    exact h1 hp.2
  obtain ⟨y, hy⟩ := other_contacts h hT loose (mem_missing.2 ⟨hC, pC⟩) hCB hz az
  obtain ⟨-, h2, h3, D, hD, h4, -⟩ := (directed_iff hx (fun t ht => (missing_base t (Finset.mem_of_mem_erase ht)).1) (isBase_of hC) hz).1 hy
  rw [zw' y (extra_of_private mz hC hz h3 h2)] at h4
  exact (Finset.mem_erase.1 hD).1 (unique_base mw hB hw (mem_missing.1 (Finset.mem_of_mem_erase hD)).1 h4)

/-- **The example of section 1.**  Twelve bases; `u` private with only one extra neighbour `t`; `w ≠ u` a private mate of `u` and the only
extra neighbour of a private ray `z` of another base `C`.  Then every neighbour of `t` in two bases lies in `C`, and there is at most one. -/
theorem example_twelve (h : IsKS x) (h12 : (bases G).card = 12) (hB : B ∈ bases G) (hC : C ∈ bases G) (hCB : C ≠ B) (hu : u ∈ B)
    (hw : w ∈ B) (wu : w ≠ u) (mu : mul G u = 1) (mw : mul G w = 1) (hz : z ∈ C) (mz : mul G z = 1) (ut : Extra G u t)
    (ut' : ∀ y, Extra G u y → y = t) (zw' : ∀ y, Extra G z y → y = w) :
    (∀ p, (G).Adj t p → mul G p = 2 → p ∈ C) ∧ ∀ p q, (G).Adj t p → mul G p = 2 → (G).Adj t q → mul G q = 2 → p = q := by
  have hx := Cutting.IsKS.isRays' h
  have key : ∀ p, (G).Adj t p → mul G p = 2 → p ∈ C := fun p hp h2 =>
    neighbour_mem h hB hC hCB hu hw mu mw hz mz ut ut' zw' hp (by rintro rfl; omega) (by omega)
  refine ⟨key, fun p q hp mp hq mq => ?_⟩
  by_contra pq
  have pC := key p hp mp
  have qC := key q hq mq
  have uC : u ∉ C := fun k => hCB (unique_base mu hB hu hC k)
  by_cases tC : t ∈ C
  · have pz : p ≠ z := by rintro rfl; omega
    have qz : q ≠ z := by rintro rfl; omega
    have : t = z := by
      by_contra tz
      have c4 : ({t, z, p, q} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [tz, hp.1, hq.1]), Finset.card_insert_of_notMem (by simp [pz.symm, qz.symm]),
          Finset.card_pair pq]
      have := Finset.card_le_card (show ({t, z, p, q} : Finset V) ⊆ C by
        intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with rfl | rfl | rfl | rfl <;> assumption)
      rw [c4, (isBase_of hC).card_eq] at this
      omega
    subst this
    exact wu (zw' u (extra_of_private mz hC hz uC (by rw [real_inner_comm]; exact ut.1.2))).symm
  · exact pq (NineRequired.separate hx (isBase_of hC) tC pC qC hp.2 hq.2)

/-! ### 3. The directed degree at a ray with its normal to the prescribed ray in the base -/

/-- **The formula, ray by ray.**  `u ∈ B` is active for `o`, every extra neighbour of `u` is in a base, and no ray outside `B` is at a right
angle to both `u` and `o`.  The directed contacts of `u ∈ B` are the extra neighbours of `u` and its mates outside `B` in two or more bases. -/
theorem directed_formula (hx : IsRays x) (hc : ∀ y, Extra G u y → 1 ≤ mul G y) (hB : B ∈ bases G) (hu : u ∈ B) (au : ⟪x o, x u⟫_ℝ ≠ 0)
    (hn : ∀ y, y ∉ B → ⟪x u, x y⟫_ℝ = 0 → ⟪x o, x y⟫_ℝ ≠ 0) :
    Directed x o (missing x o) B u y ↔ Extra G u y ∨ (Mate G u y ∧ y ∉ B ∧ 2 ≤ mul G y) := by
  have two : ∀ {D D'}, D ∈ bases G → D' ∈ bases G → u ∈ D → y ∈ D → u ∈ D' → y ∈ D' → u ≠ y → D' = D := by
    intro D D' hD hD' a b c d ne
    refine Finset.eq_of_subset_of_card_le (fun q hq => ?_) (by rw [(isBase_of hD).card_eq, (isBase_of hD').card_eq])
    by_contra qD
    have q1 : q ≠ u := fun e => qD (e ▸ a)
    have q2 : q ≠ y := fun e => qD (e ▸ b)
    exact ne (NineRequired.separate hx (isBase_of hD) qD a b ((isBase_of hD').isClique hq c q1).2 ((isBase_of hD').isClique hq d q2).2)
  rw [directed_iff hx (fun t ht => (missing_base t ht).1) (isBase_of hB) hu]
  constructor
  · rintro ⟨-, h2, h3, D, hD, yD, uD⟩
    have adj : (G).Adj u y := ⟨fun e => h3 (e ▸ hu), h2⟩
    by_cases ht : Together G u y
    · refine Or.inr ⟨⟨adj, ht⟩, h3, ?_⟩
      obtain ⟨D', hD', a, b⟩ := ht
      exact Finset.one_lt_card.2 ⟨D, Finset.mem_filter.2 ⟨(mem_missing.1 hD).1, yD⟩, D', Finset.mem_filter.2 ⟨hD', b⟩,
        fun e => uD (e ▸ a)⟩
    · exact Or.inl ⟨adj, ht⟩
  · intro h
    obtain ⟨adj, yB, D, hD, yD, uD⟩ : (G).Adj u y ∧ y ∉ B ∧ ∃ D ∈ bases G, y ∈ D ∧ u ∉ D := by
      rcases h with h | ⟨h, yB, h2⟩
      · obtain ⟨D, hD⟩ := Finset.card_pos.1 (hc y h)
        obtain ⟨hD, yD⟩ := Finset.mem_filter.1 hD
        exact ⟨h.1, fun k => h.2 ⟨B, hB, hu, k⟩, D, hD, yD, fun k => h.2 ⟨D, hD, k, yD⟩⟩
      · obtain ⟨D, hD, D', hD', ne⟩ := Finset.one_lt_card.1 h2
        obtain ⟨hD, yD⟩ := Finset.mem_filter.1 hD
        obtain ⟨hD', yD'⟩ := Finset.mem_filter.1 hD'
        by_cases k : u ∈ D
        · exact ⟨h.1, yB, D', hD', yD', fun k' => ne (two hD' hD k' yD' k yD h.1.1)⟩
        · exact ⟨h.1, yB, D, hD, yD, k⟩
    have ay := hn y yB adj.2
    refine ⟨ay, adj.2, yB, D, mem_missing.2 ⟨hD, fun oD => ?_⟩, yD, uD⟩
    by_cases e : o = y
    · subst e; exact au (by rw [real_inner_comm]; exact adj.2)
    · exact ay ((isBase_of hD).isClique oD yD e).2

/-- The ray `n` of `B` at a right angle to `o` is the only common perpendicular of `u` and `o`. -/
theorem normal_only {n : V} (hx : IsRays x) (hB : B ∈ bases G) (oB : o ∉ B) (hu : u ∈ B) (hn : n ∈ B) (au : ⟪x o, x u⟫_ℝ ≠ 0) (h0 : ⟪x o, x n⟫_ℝ = 0) :
    ∀ y, y ∉ B → ⟪x u, x y⟫_ℝ = 0 → ⟪x o, x y⟫_ℝ ≠ 0 := by
  intro y yB h1 h2
  have oy : o ≠ y := fun e => au (by rw [e, real_inner_comm]; exact h1)
  have := CommonMate.normal_unique (v := o) (z := u) (NineRequired.bowRays hx) (fun e => oB (e ▸ hu)) (y := n) (y' := y)
    ⟨fun e => oB (e ▸ hn), h0⟩ ((isBase_of hB).isClique hu hn (by rintro rfl; exact au h0))
    ⟨oy, h2⟩ ⟨fun e => yB (e ▸ hu), h1⟩
  exact yB (this ▸ hn)

/-- **The formula of section 3.**  Every ray is in a base; `B` is a base without `o`, with a ray `n` at a right angle to `o`; `u` is another ray
of `B`, not at a right angle to `o`.  Then `d(B,u)` is the number of extra neighbours of `u` plus the number of mates of `u` outside `B` in two
or more bases.  (In the text `o` is in three bases and all other rays in one or two; that is not needed.) -/
theorem dirDeg_formula {n : V} (hx : IsRays x) (hc : ∀ y, 1 ≤ mul G y) (hB : B ∈ bases G) (oB : o ∉ B) (hu : u ∈ B) (hn : n ∈ B)
    (h0 : ⟪x o, x n⟫_ℝ = 0) (au : ⟪x o, x u⟫_ℝ ≠ 0) :
    dirDeg x o (missing x o) B u = extraDeg G u + (Finset.univ.filter fun y => Mate G u y ∧ y ∉ B ∧ 2 ≤ mul G y).card := by
  have key := fun y => directed_formula (y := y) hx (fun y _ => hc y) hB hu au
    (normal_only hx hB oB hu hn au h0)
  unfold extraDeg
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun y h1 h2 =>
    (Finset.mem_filter.1 h1).2.2 (Finset.mem_filter.1 h2).2.1.2)]
  unfold dirDeg
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
  rw [← key y]
  exact ⟨fun h => h.2, fun h => ⟨h.mem_rays, h⟩⟩

/-- **Every count is positive at a ray in `T - 9` bases** (three of twelve): an active ray `u` of such a base `B` has an extra neighbour or a mate
outside `B` in two or more bases. -/
theorem threefold_one_le {n : V} (h : IsKS x) (hc : ∀ y, 1 ≤ mul G y) (hT : (bases G).card ≤ mul G o + 9) (hB : B ∈ bases G) (oB : o ∉ B)
    (hu : u ∈ B) (hn : n ∈ B) (h0 : ⟪x o, x n⟫_ℝ = 0) (au : ⟪x o, x u⟫_ℝ ≠ 0) :
    1 ≤ extraDeg G u + (Finset.univ.filter fun y => Mate G u y ∧ y ∉ B ∧ 2 ≤ mul G y).card := by
  have hx := Cutting.IsKS.isRays' h
  rw [← dirDeg_formula hx hc hB oB hu hn h0 au]
  have := card_missing (x := x) o
  exact one_le_of_nine hx missing_base (missing_forces h o) (by omega) (mem_missing.2 ⟨hB, oB⟩) hu au

end ks

end DirectedContacts
