import LowMates.Data

/-! # Controls, by kernel computation

* `ex25`: the 25 rays of the text satisfy both assumptions of 051k, with four bases through the forced ray and one doubly shared pair.
  So the theorem is false at 25 rays, and a cover exists there (`not_coverSearch_25`).
* `ex47`: 47 rays with a colouring and a forced one all of whose mates have degree three.  So 051g is false from 47 rays on. -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut OneSide ClosedNeighbourhood LowMates.Kernel

namespace LowMates.Examples

/-! ### 25 rays -/

theorem rays25 : IsRays (ray 25 v25) := rays_of (by decide +kernel)
theorem nb25_ok : nbOK 25 v25 nb25 = true := by decide +kernel

theorem one25 : ForcedOne.AlwaysOne (ray 25 v25) 16 := alwaysOne_of rays25 nb25_ok (tr := tr25) (by decide +kernel) 16 (by decide +kernel)

theorem drop25_ok : ((List.range 25).all fun w => w == 16 || colOK 25 nb25 w (drop25.getD w 0) && !(drop25.getD w 0).testBit 16) = true := by
  decide +kernel

theorem least25 : LeastOne (ray 25 v25) 16 := by
  refine ⟨one25, fun w hw => ?_⟩
  have h := List.all_eq_true.1 drop25_ok w (List.mem_range.2 w.2)
  rw [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2⟩ := h.resolve_left fun e => hw (Fin.ext e)
  refine ⟨bits 25 (drop25.getD w 0), ?_, fun k => ?_⟩
  · have e : ({w}ᶜ : Set (Fin 25)) = {i : Fin 25 | (i : ℕ) ≠ w} := by ext i; simp [Fin.ext_iff]
    rw [e]; exact col_of nb25_ok h1
  · have k : (drop25.getD w 0).testBit 16 = true := k
    rw [h2] at k; exact absurd k (by decide)

/-- "At a right angle", as a test. -/
abbrev O25 (i j : Fin 25) : Prop := (nb25.getD i 0).testBit j = true

theorem orth25 {i j : Fin 25} : Orth (ray 25 v25) i j ↔ O25 i j := orth_of nb25_ok i j

theorem mates25_iff {a b : Fin 25} : Mates (ray 25 v25) 16 a b ↔ O25 16 a ∧ O25 16 b ∧ O25 a b :=
  ⟨fun h => ⟨orth25.1 h.left, orth25.1 h.right, orth25.1 h.orth⟩, fun h => ⟨orth25.2 h.1, orth25.2 h.2.1, orth25.2 h.2.2⟩⟩

/-- The mates have degree exactly four. -/
theorem degree25 {a b : Fin 25} (h : Mates (ray 25 v25) 16 a b) : (horizontal (ray 25 v25) a).ncard = 4 := by
  have key : ∀ a b : Fin 25, O25 16 a ∧ O25 16 b ∧ O25 a b →
      (Finset.univ.filter fun j : Fin 25 => (nb25.getD a 0).testBit j = true).card = 4 := by decide +kernel
  rw [degree_of nb25_ok]; exact key a b (mates25_iff.1 h)

theorem shared25_iff {a : Fin 25} : Shared (ray 25 v25) 16 a ↔ ∃ p q : Fin 25, p ≠ 16 ∧ q ≠ 16 ∧ O25 a p ∧ O25 a q ∧ O25 p q := by
  simp only [Shared, orth25]

theorem mates25 : mates (ray 25 v25) 16 = (({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 25)) : Set (Fin 25)) := by
  have key : ∀ a : Fin 25, (∃ b, O25 16 a ∧ O25 16 b ∧ O25 a b) ↔ a ∈ ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 25)) := by decide +kernel
  ext a
  rw [Finset.mem_coe, ← key]
  simp only [mates, Set.mem_ofPred_eq, mates25_iff]

theorem doubly25 : {a | Doubly (ray 25 v25) 16 a} = (({0, 3} : Finset (Fin 25)) : Set (Fin 25)) := by
  have key : ∀ a : Fin 25, (∃ b, (O25 16 a ∧ O25 16 b ∧ O25 a b) ∧ (∃ p q : Fin 25, p ≠ 16 ∧ q ≠ 16 ∧ O25 a p ∧ O25 a q ∧ O25 p q) ∧
      ∃ p q : Fin 25, p ≠ 16 ∧ q ≠ 16 ∧ O25 b p ∧ O25 b q ∧ O25 p q) ↔ a ∈ ({0, 3} : Finset (Fin 25)) := by decide +kernel
  ext a
  rw [Finset.mem_coe, ← key]
  simp only [Doubly, Set.mem_ofPred_eq, mates25_iff, shared25_iff]

/-- `r = 4`. -/
theorem r25 : (Cutting.through (ray 25 v25) 16).card = 4 := by
  have := mates_card (x := ray 25 v25) (u := 16) rays25
  rw [mates25, Set.ncard_coe_finset] at this
  have e : ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 25)).card = 8 := by decide
  omega

/-- `c = 1`. -/
theorem c25 : doublyCount (ray 25 v25) 16 = 1 := by
  have := doubly_card (x := ray 25 v25) (u := 16) rays25
  rw [doubly25, Set.ncard_coe_finset] at this
  have e : ({0, 3} : Finset (Fin 25)).card = 2 := by decide
  omega

theorem colourable25 : ∃ c, IsColouring (ray 25 v25) Set.univ c := by
  have h := col_of (w := 25) (S := col25) nb25_ok (by decide +kernel)
  have e : {i : Fin 25 | (i : ℕ) ≠ 25} = Set.univ := by ext i; simp [i.2.ne]
  exact ⟨_, e ▸ h⟩

/-- **The 25 rays**: a colouring exists, both assumptions of 051k hold, and `r = 4`, `c = 1`. -/
theorem ex25 : IsRays (ray 25 v25) ∧ (∃ c, IsColouring (ray 25 v25) Set.univ c) ∧ LeastOne (ray 25 v25) 16 ∧
    MatesAtMost (ray 25 v25) 16 4 ∧ (Cutting.through (ray 25 v25) 16).card = 4 ∧ doublyCount (ray 25 v25) 16 = 1 :=
  ⟨rays25, colourable25, least25, fun _ _ h => (degree25 h).le, r25, c25⟩

/-- **The search has a hit at 25 rays**: `CoverSearch 25` is false, and so is the theorem of 051k with 25 for 24. -/
theorem not_coverSearch_25 : ¬CoverSearch 25 := fun h => by
  obtain ⟨h1, -, h3, h4, h5, h6⟩ := ex25
  obtain ⟨G, hG⟩ := exists_cover h1 h4 h3
  exact h (Fin 25) _ 16 G h1 (Fintype.card_fin 25) h4 hG (by rw [h5, h6]; simp)

/-- A forced 1 with a colouring exists on 25 rays: `OneNeeds 26` is false. -/
theorem not_oneNeeds_26 : ¬ForcedOne.OneNeeds 26 := fun h => by
  have := h (Fin 25) _ 16 rays25 one25
  simp at this

/-! ### 47 rays -/

theorem rays47 : IsRays (ray 47 v47) := rays_of (by decide +kernel)
theorem nb47_ok : nbOK 47 v47 nb47 = true := by decide +kernel

/-- **47 rays**: a colouring exists, the ray 46 is 1 in all of them, and its mates have degree three. -/
theorem ex47 : IsRays (ray 47 v47) ∧ (∃ c, IsColouring (ray 47 v47) Set.univ c) ∧ ForcedOne.AlwaysOne (ray 47 v47) 46 ∧
    (∃ a b, Mates (ray 47 v47) 46 a b) ∧ MatesAtMost (ray 47 v47) 46 3 := by
  refine ⟨rays47, ?_, alwaysOne_of rays47 nb47_ok (tr := tr47) (by decide +kernel) 46 (by decide +kernel), ⟨44, 45, ?_, ?_, ?_⟩,
    fun a b h => ?_⟩
  · have h := col_of (w := 47) (S := col47) nb47_ok (by decide +kernel)
    have e : {i : Fin 47 | (i : ℕ) ≠ 47} = Set.univ := by ext i; simp [i.2.ne]
    exact ⟨_, e ▸ h⟩
  · exact (orth_of nb47_ok _ _).2 (by decide +kernel)
  · exact (orth_of nb47_ok _ _).2 (by decide +kernel)
  · exact (orth_of nb47_ok _ _).2 (by decide +kernel)
  · have key : ∀ a : Fin 47, (∃ b : Fin 47, (nb47.getD (46 : Fin 47) 0).testBit a = true ∧ (nb47.getD (46 : Fin 47) 0).testBit b = true ∧
        (nb47.getD a 0).testBit b = true) → (Finset.univ.filter fun j : Fin 47 => (nb47.getD a 0).testBit j = true).card ≤ 3 := by decide +kernel
    rw [degree_of nb47_ok]
    exact key a ⟨b, (orth_of nb47_ok _ _).1 h.left, (orth_of nb47_ok _ _).1 h.right, (orth_of nb47_ok _ _).1 h.orth⟩

/-- **051g is false for 47 rays**: `LowMatesNeed 48` does not hold. -/
theorem not_lowMatesNeed_48 : ¬LowMatesNeed 48 := fun h => by
  obtain ⟨h1, h2, h3, -, h4⟩ := ex47
  have := h (Fin 47) _ 46 h1 h2 h3 fun a b ha hb ab => h4 a b ⟨ha, hb, ab⟩
  simp at this

/-- 051g needs "a colouring exists" (or a bound on the number of rays) and "`u` is forced to 1": on the 25 rays the forced ray has mates of
degree four only. -/
theorem mates_four_25 : ∀ a b, Mates (ray 25 v25) 16 a b → (horizontal (ray 25 v25) a).ncard = 4 := fun _ _ h => degree25 h

end LowMates.Examples
