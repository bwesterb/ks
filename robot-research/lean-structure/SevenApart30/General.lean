import SevenApart30.Main

/-!
# More than the texts say
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual
open TwelveInterior hiding pos

namespace SevenApart30

variable {V : Type} [Fintype V] {x : V → E}

/-- **One contact condition for all plane rays.**  Around a base of three shared rays, every ray `v` of the plane `i` on no axis is
orthogonal to an interior ray that is in no base together with `v`.  For the texts' `pᵢ` in the wing case this is a third
neighbour, besides the two endpoints of its side base; the search of 056g does not use it. -/
theorem outside_neighbour (h : Eleven x) {t : Finset V} {e : Fin 3 → E} {p : Fin 3 → V} (C : Centre x t e p) {i : Fin 3} {v : V}
    (hv : Pl i (at_ x e v)) : ∃ w, Interior (at_ x e w) ∧ ⟪x v, x w⟫_ℝ = 0 ∧ ∀ s ∈ allBases x, v ∈ s → w ∉ s := by
  obtain ⟨w, -, o, hwp, hw⟩ := C.escape h hv ((allBases x).filter fun s => v ∈ s) (fun s hs => by simp [hs]) (Finset.filter_subset _ _)
  have hw : ∀ s ∈ allBases x, v ∈ s → w ∉ s := fun s hs hvs => hw s (Finset.mem_filter.2 ⟨hs, hvs⟩)
  rcases C.plane_cases h hv o with a | a | a
  exacts [⟨w, a, o, hw⟩, absurd (by simp) (hw _ (C.wing h hv a o) (by simp)), absurd a hwp]

/-- With 31 or more rays no search is needed: there are at most two shared rays. -/
theorem private_large (h : Eleven x) (hn : 31 ≤ Fintype.card V) {t : Finset V} (ht : t ∈ allBases x) :
    ∃ v ∈ t, times (allBases x) v = 1 := by
  by_contra hno
  push Not at hno
  have sub : t ⊆ Finset.univ.filter fun v => times (allBases x) v = 2 := fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    have := hno v hv; have := h.one_le v; have := h.le_two v; omega⟩
  have := Finset.card_le_card sub
  have := h.shared_card
  have := (h.real t ht).1
  omega

end SevenApart30
