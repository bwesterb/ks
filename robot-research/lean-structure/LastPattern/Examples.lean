import LastPattern.Main
import TwoMoreLines.Examples

/-!
# Controls

* `line4_colourable`: 29 real rays whose bases are exactly line 4, with a colouring: `IsKS` cannot be dropped in `noLineFour`;
* `position_met`: the same rays are in a `Position` of the fifth form: the search is about the `Conditions`; without them it is false
  (`search_needs_conditions`);
* `forms_count`: twenty forms, ten with 16 and ten with 17 interior rays, as in the text;
* `disjoint_met`, `contactBound_two` (in `TwoMoreLines.Examples`): `DisjointBases` can be met, and contacts occur.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace LastPattern.Examples

open EndPrices
open TwoMoreLines.Examples (vec dt inner_vec Good of_good)

set_option maxRecDepth 100000

theorem forms_count : forms.length = 20 ∧ (forms.filter fun F => (F.2.map Finset.card).sum = 16).length = 10 ∧
    (forms.filter fun F => (F.2.map Finset.card).sum = 17).length = 10 ∧ forms.Nodup := by decide +kernel

/-- 29 rays with the bases of line 4 and 15 more right angles. -/
def L4 : List (ℤ × ℤ × ℤ) := [(0, 1, 0), (1, 0, 0), (0, 0, 1), (1, 0, -1), (-1, 0, -1), (0, 4, 1), (0, -1, 4), (-7, -4, -7), (2, -7, 2),
  (0, -1, 1), (1, 1, 1), (-2, 1, 1), (-2, -1, -1), (-1, 1, 1), (-1, 2, 0), (-6, -3, -1), (-2, -1, 15), (-1, 1, 0), (-3, -3, -4), (2, 2, -3),
  (-1, -2, 0), (-2, 1, 2), (-4, 2, -5), (1, 0, 3), (-12, 5, 4), (3, 8, -1), (0, 1, 2), (-10, 2, -1), (-1, -4, 2)]

theorem good4 : Good L4 (EndpointCaps.lines.getD 3 []) {0, 5, 7, 9, 14, 17, 20, 24, 26} :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Line 4 occurs for 29 real rays, with a colouring.** -/
theorem line4_colourable : ∃ x : Fin 29 → E, Cutting.IsRays x ∧ FlatFits.IsCopyOf (bases (orthGraph x)) 29 (EndpointCaps.lines.getD 3 []) ∧
    ∃ c : Set (Fin 29), Cutting.NoRightAngle x c ∧ ∀ t ∈ bases (orthGraph x), ∃ a ∈ t, a ∈ c := ⟨_, of_good good4⟩

/-! ### A position -/

def F5 : Fin 8 → Finset (Fin 4) := fun k => (forms.getD 4 (0, [])).2.getD k ∅
def A5 : Fin 3 → Fin 29 := ![1, 0, 2]
def n5 : Fin 8 → Fin 29 := ![3, 9, 9, 14, 17, 20, 23, 26]
/-- The first of the two interior rays; the second is the next one. -/
def s5 : Fin 8 → Fin 29 := ![7, 10, 12, 15, 18, 21, 24, 27]
def u5 (k : Fin 8) (c : Fin 4) : Fin 29 := if ∃ c' ∈ F5 k, c' < c then s5 k + 1 else s5 k

/-- `baseOf`, computable. -/
def b5 (k : Fin 8) : Finset (Fin 29) := (F5 k).image (u5 k) ∪ if (F5 k).card = 2 then {n5 k} else ∅

theorem b5_eq (k : Fin 8) : baseOf F5 n5 u5 k = b5 k := by
  unfold baseOf b5; congr <;> exact Subsingleton.elim _ _

theorem list5 : ∀ t, t ∈ FlatFits.triples 29 (EndpointCaps.lines.getD 3 []) ↔
    t = {A5 0, A5 1, A5 2} ∨ t = {A5 0, 5, 6} ∨ t = {A5 1, n5 0, 4} ∨ ∃ k, t = b5 k := by
  have h : FlatFits.triples 29 (EndpointCaps.lines.getD 3 []) =
      {{A5 0, A5 1, A5 2}, {A5 0, 5, 6}, {A5 1, n5 0, 4}} ∪ Finset.univ.image b5 := by decide +kernel
  intro t
  rw [h]
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and, or_assoc, eq_comm]

theorem oct5 : ∀ k, ∀ c ∈ F5 k, (∀ i, 0 < sgz c i * dt (L4.getD (A5 i) 0) (L4.getD (u5 k c) 0)) ∨
    ∀ i, 0 < -(sgz c i * dt (L4.getD (A5 i) 0) (L4.getD (u5 k c) 0)) := by decide +kernel

theorem side5 : ∀ i, ∀ k : Fin 8, (F5 k).card = 2 ∧ plane (F5 k) = i → A5 i ≠ n5 k ∧ dt (L4.getD (A5 i) 0) (L4.getD (n5 k) 0) = 0 := by decide +kernel

theorem inner_eq (i j : Fin 29) : ⟪vec L4 i, vec L4 j⟫_ℝ = ((dt (L4.getD i 0) (L4.getD j 0) : ℤ) : ℝ) := by
  simp only [vec, dt, PiLp.inner_apply, Fin.sum_univ_three]
  simp; ring

theorem u5_inj : ∀ k, ∀ c ∈ F5 k, ∀ k', ∀ c' ∈ F5 k', u5 k c = u5 k' c' → k = k' ∧ c = c' := by decide +kernel
theorem n5_inj : ∀ k k', (F5 k).card = 2 → (F5 k').card = 2 → n5 k = n5 k' → k = k' ∨ (k = 1 ∧ k' = 2) ∨ (k = 2 ∧ k' = 1) := by decide +kernel
theorem n5_ne : ∀ k, (F5 k).card = 2 → n5 k ≠ 5 ∧ n5 k ≠ 6 ∧ n5 k ≠ 4 := by decide +kernel
theorem sides5 : ((F5 1).card = 2 ∧ plane (F5 1) = 0) ∧ ((F5 2).card = 2 ∧ plane (F5 2) = 0) ∧ (F5 0).card = 2 ∧ plane (F5 0) = 1 := by decide +kernel

/-- **A position of the fifth form exists.** -/
theorem position_met : Position (vec L4) 0 F5 (fun i => vec L4 (A5 i)) A5 5 6 4 n5 u5 := by
  obtain ⟨hx, -, -⟩ := of_good good4
  have hb : ∀ t, t ∈ bases (orthGraph (vec L4)) ↔ t ∈ FlatFits.triples 29 (EndpointCaps.lines.getD 3 []) := fun t => by
    rw [mem_bases]
    have adj : ∀ i j, (orthGraph (vec L4)).Adj i j ↔ i ≠ j ∧ dt (L4.getD i 0) (L4.getD j 0) = 0 := fun i j => by rw [← inner_vec]; rfl
    constructor
    · intro ht
      obtain ⟨i, j, k, ij, ik, jk, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
      exact good4.tri i j ((adj _ _).1 ij).2 k ((adj _ _).1 ik).2 ((adj _ _).1 jk).2
    · intro ht
      have : ∀ t ∈ FlatFits.triples 29 (EndpointCaps.lines.getD 3 []), ∃ i j k : Fin 29, t = {i, j, k} ∧ (i ≠ j ∧ dt (L4.getD i 0) (L4.getD j 0) = 0) ∧
          (i ≠ k ∧ dt (L4.getD i 0) (L4.getD k 0) = 0) ∧ (j ≠ k ∧ dt (L4.getD j 0) (L4.getD k 0) = 0) := by
        intro t ht
        obtain ⟨p, hp, rfl⟩ : ∃ p ∈ EndpointCaps.lines.getD 3 [], ({Fin.ofNat 29 p.1, Fin.ofNat 29 p.2.1, Fin.ofNat 29 p.2.2} : Finset (Fin 29)) = t := by
          simpa [FlatFits.triples] using ht
        refine ⟨_, _, _, rfl, ?_⟩
        revert p; decide +kernel
      obtain ⟨i, j, k, rfl, a, b, c⟩ := this t ht
      exact SimpleGraph.is3Clique_iff.2 ⟨i, j, k, (adj _ _).2 a, (adj _ _).2 b, (adj _ _).2 c, rfl⟩
  refine
    { ne_zero := hx.ne_zero
      not_parallel := hx.not_parallel
      axis := fun i => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
      octant := fun k c hc => ?_
      side := fun i k hk => ?_
      bases_iff := fun t => ?_
      isolated := rfl
      isolated_sides := ⟨mem_sides.2 sides5.1, mem_sides.2 sides5.2.1⟩
      marked_side := mem_sides.2 sides5.2.2
      u_inj := u5_inj
      n_inj := n5_inj
      n_ne := n5_ne }
  · have cast : ∀ i, SixResidual.sg c i * ⟪vec L4 (A5 i), vec L4 (u5 k c)⟫_ℝ = ((sgz c i * dt (L4.getD (A5 i) 0) (L4.getD (u5 k c) 0) : ℤ) : ℝ) := fun i => by
      rw [inner_eq, sg_eq]; push_cast; rfl
    rcases oct5 k c hc with h | h
    · exact ⟨1, fun i => by rw [cast, one_mul]; exact_mod_cast h i⟩
    · exact ⟨-1, fun i => by rw [cast, neg_one_mul]; exact_mod_cast h i⟩
  · obtain ⟨h1, h2⟩ := side5 i k (mem_sides.1 hk)
    exact ⟨h1, (inner_vec L4 _ _).2 h2⟩
  · rw [hb, list5]
    simp only [b5_eq]
    convert Iff.rfl

/-- **Without the conditions the search is false.** -/
theorem search_needs_conditions : ¬∀ F ∈ forms, ∀ {V : Type} [Fintype V] (x : V → E) (f : Fin 3 → E) (a : Fin 3 → V) (p q e : V)
    (n : Fin 8 → V) (u : Fin 8 → Fin 4 → V), ¬Position x F.1 (fun k => F.2.getD k ∅) f a p q e n u := fun h =>
  h (forms.getD 4 (0, [])) (by decide +kernel) _ _ _ _ _ _ _ _ position_met

end LastPattern.Examples
