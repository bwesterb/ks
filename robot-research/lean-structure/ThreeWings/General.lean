import ThreeWings.Main
import ThreeWings.Numbers

/-!
# More general forms (math-model 056ad)

Already general where they stand: `spread`, `axes_steps`, `axes_bound`, `five_twice` (`Projection.lean`: every uncolourable family, any number of rays and bases);
`sources`, `one_source`, `private_active`, `ordinary_active` (`Sources.lean`: any number `T` of bases, no criticality, no bound on the rays);
`Star.form`, `no_star` (any number `H ≥ 1` of ordinary mates).  Here: consequences.
-/

open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate
open TwoHighStars (AtMostOne Interiors sharedMates)
open SixResidual (OnLine)

namespace ThreeWings

open Place

variable {V : Type} [Fintype V] {x : V → E} {o y : V}

local notation "𝔾" => orthGraph x

/-- **In every frame of rays**, with `t` bases untouched by the axis `i`: a number of signed sides of one of the other two labels exceeds such a number of the
other label by at most `t - 4`.  Any uncolourable family. -/
theorem signed_diff (h : IsKS x) {e : Fin 3 → E} {p : Fin 3 → V} (he : Orthonormal ℝ e) (hp : ∀ i, OnLine x (e i) (p i)) (i : Fin 3) (s s' : Bool) :
    signed 𝔾 (placeOf x e) p (i + 1) s + 4 ≤ signed 𝔾 (placeOf x e) p (i + 2) s' + (free 𝔾 (p i)).card ∧
    signed 𝔾 (placeOf x e) p (i + 2) s' + 4 ≤ signed 𝔾 (placeOf x e) p (i + 1) s + (free 𝔾 (p i)).card := by
  have k := axes_steps h he hp i
  simp only at k
  cases s <;> cases s' <;> omega

/-- **How many private rays point only to `o`**, for twelve bases and any number of rays: at most one if `o` has a neighbour in two bases, at most two if it has a
private neighbour (outside the set). -/
theorem few_sources (h : IsKS x) (hT : (bases 𝔾).card = 12) (oy : (𝔾).Adj o y) (S : Finset V)
    (hS : ∀ s ∈ S, s ≠ y ∧ Extra 𝔾 o s ∧ mul 𝔾 s = 1 ∧ ∀ w, Extra 𝔾 s w → w = o) : S.card + mul 𝔾 y ≤ 3 := by
  have := sources h oy S hS; omega

/-- **One, two or three ordinary mates, not two on a base**: if the searches for `H = 1, 2, 3` leave nothing, then a ray in three bases, with all others in at most two,
has an ordinary extra neighbour, or two ordinary mates on one base, or no ordinary mate. -/
theorem all_wings (I : Interiors 15) (B : LastPattern.EightBound) (N : ∀ H, 1 ≤ H → H ≤ 3 → NoForm H 15) (h : Twelve x) (h29 : 29 ≤ Fintype.card V)
    (h3 : mul 𝔾 o = 3) (low : ∀ v, v ≠ o → mul 𝔾 v ≤ 2) (hm : ∀ y, (𝔾).Adj o y → mul 𝔾 y = 2 → Together 𝔾 o y)
    (hs : ∀ t ∈ bases 𝔾, o ∈ t → ∀ y ∈ t, ∀ z ∈ t, mul 𝔾 y = 2 → mul 𝔾 z = 2 → y = z) : sharedMates 𝔾 o = 0 := by
  by_contra hz
  have S : Star x o (sharedMates 𝔾 o) := ⟨h, h29, h3, low, hm, hs, rfl⟩
  have c : sharedMates 𝔾 o ≤ 3 := by
    rw [← h3]
    have key : ∀ y ∈ Finset.univ.filter fun w => (𝔾).Adj o w ∧ Together 𝔾 o w ∧ 2 ≤ mul 𝔾 w, ∃ t ∈ (bases 𝔾).filter fun t => o ∈ t, y ∈ t := fun y hy => by
      obtain ⟨-, -, ⟨t, tb, ot, yt⟩, -⟩ := Finset.mem_filter.1 hy
      exact ⟨t, Finset.mem_filter.2 ⟨tb, ot⟩, yt⟩
    have : Nonempty V := ⟨o⟩
    choose! f hf hf' using key
    refine Finset.card_le_card_of_injOn f hf fun y hy z hz e => ?_
    have two : ∀ {y}, y ∈ (Finset.univ.filter fun w => (𝔾).Adj o w ∧ Together 𝔾 o w ∧ 2 ≤ mul 𝔾 w) → mul 𝔾 y = 2 := fun {y} hy => by
      obtain ⟨-, a, -, m⟩ := Finset.mem_filter.1 hy
      exact le_antisymm (low y a.ne') m
    obtain ⟨tb, ot⟩ := Finset.mem_filter.1 (hf y hy)
    exact hs _ tb ot y (hf' y hy) z (e ▸ hf' z hz) (two hy) (two hz)
  exact no_star I B (N _ (Nat.one_le_iff_ne_zero.2 hz) c) (Nat.one_le_iff_ne_zero.2 hz) S

end ThreeWings
