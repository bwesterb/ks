import TenRequired.Statement
import WeightedWinners.Select

/-! # The takeover rule -/

namespace TenRequired

open Classical

/-- **The takeover rule**, without geometry.  `T i` finite sets of points, `s` a strength without ties
between adjacent points.  If no strongest member `x` of a set `T i` has a stronger neighbour `y` in a set `T j` that misses
`x`, then an independent set meets every nonempty `T i`. -/
theorem takeover {V ι : Type*} [Finite ι] (adj : V → V → Prop) (irr : ∀ x, ¬adj x x) (symm : ∀ x y, adj x y → adj y x)
    (s : V → ℝ) (T : ι → Finset V) (tie : ∀ i j, ∀ x ∈ T i, ∀ y ∈ T j, adj x y → s x ≠ s y)
    (noblame : ∀ i j x y, x ∈ T i → (∀ z ∈ T i, s z ≤ s x) → adj x y → s x < s y → y ∈ T j → x ∈ T j) :
    ∃ D : Finset V, (∀ x ∈ D, ∀ y ∈ D, ¬adj x y) ∧ ∀ i, (T i).Nonempty → ∃ x ∈ T i, x ∈ D := by
  have := Fintype.ofFinite ι
  let U : Finset V := Finset.univ.biUnion T
  have hU : ∀ i, ∀ x ∈ T i, x ∈ U := fun i x hx => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hx⟩
  suffices H : ∀ P : Finset V, (∀ x ∈ P, ∀ z ∈ U, z ∉ P → s z ≤ s x) →
      ∃ D ⊆ P, (∀ x ∈ D, ∀ y ∈ D, ¬adj x y) ∧ ∀ i, (∃ x ∈ T i, x ∈ P) → ∃ x ∈ T i, x ∈ D by
    obtain ⟨D, -, h1, h2⟩ := H U fun x _ z hz hn => absurd hz hn
    exact ⟨D, h1, fun i ⟨x, hx⟩ => h2 i ⟨x, hx, hU i x hx⟩⟩
  intro P
  induction P using Finset.strongInduction with
  | H P ih =>
    intro up
    rcases P.eq_empty_or_nonempty with rfl | ne
    · exact ⟨∅, le_rfl, by simp, by simp⟩
    obtain ⟨x, hx, hmin⟩ := P.exists_min_image s ne
    obtain ⟨D, DP, ind, hit⟩ := ih (P.erase x) (Finset.erase_ssubset hx) (by
      intro y hy z hz hn
      by_cases e : z = x
      · subst e; exact hmin y (Finset.mem_of_mem_erase hy)
      · exact up y (Finset.mem_of_mem_erase hy) z hz fun h => hn (Finset.mem_erase.2 ⟨e, h⟩))
    by_cases ref : ∃ y ∈ D, adj x y ∧ ∃ j, y ∈ T j ∧ x ∉ T j
    · -- `x` is refused
      obtain ⟨y, yD, hxy, j, hyj, hxj⟩ := ref
      refine ⟨D, DP.trans (Finset.erase_subset _ _), ind, fun i ⟨z, hz, hzP⟩ => ?_⟩
      by_cases e : ∃ w ∈ T i, w ∈ P.erase x
      · exact hit i e
      · exfalso
        have zx : z = x := by
          by_contra hne; exact e ⟨z, hz, Finset.mem_erase.2 ⟨hne, hzP⟩⟩
        subst zx
        refine hxj (noblame i j z y hz (fun w hw => ?_) hxy ?_ hyj)
        · by_cases ew : w = z
          · rw [ew]
          · exact up z hx w (hU i w hw) fun h => e ⟨w, hw, Finset.mem_erase.2 ⟨ew, h⟩⟩
        · exact lt_of_le_of_ne (hmin y (Finset.mem_of_mem_erase (DP yD))) (tie i j z hz y hyj hxy)
    · -- `x` is accepted
      push Not at ref
      refine ⟨insert x (D.filter fun y => ¬adj x y), ?_, ?_, fun i ⟨z, hz, hzP⟩ => ?_⟩
      · intro y hy
        rcases Finset.mem_insert.1 hy with rfl | h
        · exact hx
        · exact Finset.mem_of_mem_erase (DP (Finset.mem_filter.1 h).1)
      · intro y hy z hz
        rcases Finset.mem_insert.1 hy with rfl | h1 <;> rcases Finset.mem_insert.1 hz with rfl | h2
        · exact irr _
        · exact (Finset.mem_filter.1 h2).2
        · exact fun h => (Finset.mem_filter.1 h1).2 (symm _ _ h)
        · exact ind y (Finset.mem_filter.1 h1).1 z (Finset.mem_filter.1 h2).1
      · by_cases xi : x ∈ T i
        · exact ⟨x, xi, Finset.mem_insert_self _ _⟩
        · have zx : z ≠ x := fun e => xi (e ▸ hz)
          obtain ⟨y, hy, yD⟩ := hit i ⟨z, hz, Finset.mem_erase.2 ⟨zx, hzP⟩⟩
          refine ⟨y, hy, Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨yD, fun h => xi (ref y yD h i hy)⟩)⟩

end TenRequired
