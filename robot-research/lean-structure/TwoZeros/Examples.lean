import TwoZeros.Main
import FifteenActive.Examples

/-! # Controls -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive EighteenActive OneCut

namespace TwoZeros.Examples

/-! ### The five right angles outside the bases are needed -/

/-- For each of the five pairs of `pairs20`: values that break only this right angle, with 17 and 18 both 0. -/
def pairMask : List ℕ := [9882, 66970, 6810, 35418, 542790]

/-- **None of the five right angles in no base can be left out**: there are values of the twenty rays with a 1 in every
base and no two 1s at a right angle except this one pair, and with 17 and 18 both 0. -/
theorem pair_needed : ∀ m ∈ Finset.range 5, ∃ q ∈ pairs20, pairs20[m]? = some q ∧
    okMask 20 (pairMask.getD m 0) 99 (fun i j => (i, j) == q || (j, i) == q) = true ∧
      (pairMask.getD m 0).testBit 17 = false ∧ (pairMask.getD m 0).testBit 18 = false := by decide +kernel

/-- The same in geometric words, for the right angle 14-19 (without it "the first branch could use 19"). -/
theorem extra_contact : ∃ c : Set (Fin 20), (∀ i ∈ c, ∀ j ∈ c, i < j → Orth twenty i j → i = 14 ∧ j = 19) ∧
    (∀ i j k : Fin 20, i < j → j < k → Orth twenty i j → Orth twenty i k → Orth twenty j k → i ∈ c ∨ j ∈ c ∨ k ∈ c) ∧
    17 ∉ c ∧ 18 ∉ c := by
  have hm : ∀ {O : ℕ} {i : Fin 20}, i ∈ (ofMask O : Set (Fin 20)) ↔ O.testBit i = true := Iff.rfl
  refine ⟨ofMask (pairMask.getD 4 0), ?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    rw [hm] at hi hj
    rw [twenty_orth]
    revert i j; decide +kernel
  · intro i j k
    rw [twenty_orth, twenty_orth, twenty_orth, hm, hm, hm]
    revert i j k; decide +kernel
  all_goals rw [hm]; decide +kernel

/-! ### The conclusion of the uniqueness theorem can be met -/

/-- The known twenty rays. -/
noncomputable def known (i : Fin 20) : E := ex i

theorem known_rays : IsRays known :=
  ⟨fun i => ex_ne_zero i.2, fun i j hij r => ex_not_parallel i.2 j.2 (fun e => hij (Fin.ext e)) r⟩

theorem known_isTwenty : IsTwenty known 19 := by
  refine ⟨LinearIsometryEquiv.refl ℝ E, fun i => if h : i < 20 then ⟨i, h⟩ else 0, ⟨fun _ _ => trivial, ?_, ?_⟩,
    by simp, fun i hi => ⟨1, one_ne_zero, by simp [known, hi]⟩⟩
  · intro i hi j hj e
    have hi : i < 20 := hi
    have hj : j < 20 := hj
    simpa [hi, hj] using e
  · intro w _; exact ⟨w, w.2, by simp⟩

/-- Each of the eleven contexts is part of a base, with a ray at a right angle to 19 if it has two rays. -/
theorem known_bases : ∀ s ∈ contexts, ∃ u ∈ Finset.range 20, ∃ v ∈ Finset.range 20, ∃ w ∈ Finset.range 20,
    (oZ u v = true ∧ oZ u w = true ∧ oZ v w = true) ∧ (u ∈ s ∧ u ∈ actives ∨ oZ u 19 = true) ∧
      (v ∈ s ∧ v ∈ actives ∨ oZ v 19 = true) ∧ (w ∈ s ∧ w ∈ actives ∨ oZ w 19 = true) := by decide +kernel

attribute [local irreducible] FifteenActive.oZ in
/-- **In the known twenty rays the ray 19 is 0 in every colouring**, so `forced_twenty_unique` is about something and
a forced 0 does not need 21 rays. -/
theorem known_forced : Forced known 19 := by
  intro c hc h19
  have o : ∀ i j : Fin 20, Orth known i j ↔ oZ i j = true := fun i j => inner_ex_zero
  have no : ∀ i : Fin 20, oZ i 19 = true → i ∉ c := fun i h hi =>
    hc.not_orth i hi 19 h19 (known_rays.ne_of_orth ((o _ _).2 h)) ((o _ _).2 h)
  have hit : ∀ i j k : Fin 20, oZ i j = true ∧ oZ i k = true ∧ oZ j k = true → i ∈ c ∨ j ∈ c ∨ k ∈ c := by
    rintro i j k ⟨h1, h2, h3⟩
    have o1 := (o _ _).2 h1
    have o2 := (o _ _).2 h2
    have o3 := (o _ _).2 h3
    obtain ⟨l, hl⟩ := hc.meets ![i, j, k] (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first
        | exact absurd rfl hab
        | exact o1
        | exact o2
        | exact o3
        | exact sym0 o1
        | exact sym0 o2
        | exact sym0 o3) fun _ => trivial
    fin_cases l
    exacts [Or.inl hl, Or.inr (Or.inl hl), Or.inr (Or.inr hl)]
  obtain ⟨t, ⟨s, hs, hst⟩, hn⟩ := ex_placement.isGHZ.no_choice {i | ∃ h : i.1 < 20, (⟨i.1, h⟩ : Fin 20) ∈ c} (by
    rintro a ⟨la, ha⟩ b ⟨lb, hb⟩ hab h0
    exact hc.not_orth _ ha _ hb (fun e => hab (Subtype.ext (congrArg Fin.val e))) h0)
  obtain ⟨u, hu, v, hv, w, hw, h, f⟩ := known_bases s hs
  rw [Finset.mem_range] at hu hv hw
  have one : ∀ (u : ℕ) (hu : u < 20), (u ∈ s ∧ u ∈ actives ∨ oZ u 19 = true) → (⟨u, hu⟩ : Fin 20) ∉ c := by
    rintro u hu (⟨h1, h2⟩ | h) huc
    · exact hn ⟨u, h2⟩ ((hst _).2 h1) ⟨hu, huc⟩
    · exact no _ h huc
  rcases hit ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ h with g | g | g
  exacts [one _ _ f.1 g, one _ _ f.2.1 g, one _ _ f.2.2 g]

theorem not_zeroNeeds_21 : ¬ThreeLoose.ZeroNeeds 21 := fun h => by
  have := h (Fin 20) known 19 known_rays known_forced
  simp at this

end TwoZeros.Examples
