import SharedMate.Main

/-!
# The angular estimate for any list of bases (from math-model 024)

The estimate uses neither the number of rays or bases, nor the absence of a colouring, nor that all bases are listed.
-/

namespace SharedMate

open Classical TriangleRules NoFourfold PatternRule

/-- **A ray in exactly three listed bases with six private mates.**  Any finite set of distinct real rays, any list `T` of
bases of it (not necessarily all).  If `c` lies in exactly three bases of `T`, has at most two extra neighbours, and each of
its mates lies in one base of `T`, then the events of `c` and of its six mates have together a share of at most
`0.0561595 - 0.0055` and the allowances of the mates. -/
theorem three_wings {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} (hx : BowTies.IsRays x)
    (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) {c : V} (h3 : (through T c).card = 3) (hd : deg x T c ≤ 2)
    (hm : ∀ t ∈ T, c ∈ t → ∀ m ∈ t, m ≠ c → (through T m).card = 1) :
    dir.real (Kept x T c) + ∑ u ∈ ((through T c).biUnion id).erase c, dir.real (Kept x T u) ≤
      0.0561595 - 0.0055 + ∑ u ∈ ((through T c).biUnion id).erase c,
        (TwoStars.allow (deg x T u) + 0.0017 * ((2 - deg x T u : ℕ) : ℝ)) :=
  estimate (BowtieWings.rays_position hx) hT h3 hd fun t ht ct m hmt mc hs => by
    obtain ⟨s, hs, r, hr, sr, ms, mr⟩ := hs
    exact absurd (hm t ht ct m hmt mc) (Finset.one_lt_card.2 ⟨s, mem_through.2 ⟨hs, ms⟩, r, mem_through.2 ⟨hr, mr⟩, sr⟩).ne'

/-- **For every ray at once**: in such a system the mates of a ray in three bases include a ray in exactly two bases, so a
ray whose mates all lie in one base each is in at most two bases or in at least four. -/
theorem isolated_not_three {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)) (h : IsEleven x T)
    (hG : GraphUncolourable (orthGraph x) T) (v : V) (hm : ∀ t ∈ T, v ∈ t → ∀ u ∈ t, u ≠ v → (through T u).card = 1) :
    (through T v).card ≠ 3 := fun hv => by
  obtain ⟨t, ht, vt, u, ut, uv, h2⟩ := sharedMate x T h hG v hv
  have := hm t ht vt u ut uv
  omega

end SharedMate
