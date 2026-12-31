import SixPaths.Main
import Exchange.Examples

/-!
# Controls

* `ck_six`: the 31 rays of Conway and Kochen with an explicit proper labelling with four labels: the kernel checks six explicit paths
  (1, 3, 1, 3, 1, 1 contacts).  `ck_section_three`: a proper labelling with three labels of all rays but one exists there, so the hypotheses of
  sections 3 and 4 can be met.
* `no_path`: a colourable list of bases, both kinds of end bases present, and no path.
* `square_needed`: without `NoSquare` next bases of a path can have a common point.
-/

open TriangleRules hiding cross
open BowTies hiding cross

namespace SixPaths.Examples

open Exchange.Examples (ck ck_isKS ck_orth z dot)

/-- The graph of the 31 rays, from whole numbers. -/
def ckG : SimpleGraph (Fin 31) where
  Adj i j := i ≠ j ∧ dot (z i) (z j) = 0
  symm := ⟨fun i j h => ⟨h.1.symm, by have := h.2; unfold dot at *; linarith⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel ckG.Adj := fun i j => inferInstanceAs (Decidable (i ≠ j ∧ dot (z i) (z j) = 0))

theorem ckG_eq : orthGraph ck = ckG := by
  ext i j; exact and_congr_right fun _ => ck_orth

/-! ### Four labels: six explicit paths -/

def lab4 (i : Fin 31) : Fin 4 := [2, 0, 0, 0, 2, 2, 0, 2, 2, 2, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 0, 0, 1, 2, 3, 1, 2, 1].getD i.1 0

theorem lab4_proper : ∀ i j, ckG.Adj i j → lab4 i ≠ lab4 j := by decide +kernel

/-- The data of a path: the points `a`, the points `b`, the bases. -/
abbrev Data := List (Fin 31) × List (Fin 31) × List (Finset (Fin 31))

def paths : List ((Fin 4 × Fin 4) × Data) :=
  [((0, 1), [24], [28], [{0, 24, 27}, {4, 19, 28}]),
   ((0, 2), [10, 3, 11], [0, 14, 4], [{10, 18, 21}, {0, 3, 15}, {11, 14, 25}, {4, 19, 28}]),
   ((0, 3), [10], [19], [{0, 10, 20}, {4, 19, 28}]),
   ((1, 2), [21, 16, 20], [14, 9, 0], [{10, 18, 21}, {3, 14, 16}, {9, 12, 20}, {0, 24, 27}]),
   ((1, 3), [25], [27], [{11, 14, 25}, {0, 24, 27}]),
   ((2, 3), [7], [18], [{1, 7, 15}, {10, 18, 21}])]

/-- The conditions of `IsPath`, checked by the kernel. -/
def Ok (i j : Fin 4) (d : Data) : Prop :=
  0 < d.1.length ∧ (∀ m < d.1.length + 1, (d.2.2.getD m ∅).card = 3 ∧ ∀ u ∈ d.2.2.getD m ∅, ∀ w ∈ d.2.2.getD m ∅, u ≠ w → ckG.Adj u w) ∧
    (∀ m < d.1.length, lab4 (d.1.getD m 0) = i ∧ d.1.getD m 0 ∈ d.2.2.getD m ∅) ∧
    (∀ m < d.1.length, lab4 (d.2.1.getD m 0) = j ∧ d.2.1.getD m 0 ∈ d.2.2.getD (m + 1) ∅) ∧
    (∀ u ∈ d.2.2.getD 0 ∅, lab4 u ≠ j) ∧ (∀ u ∈ d.2.2.getD d.1.length ∅, lab4 u ≠ i) ∧
    (∀ m < d.1.length, ckG.Adj (d.1.getD m 0) (d.2.1.getD m 0)) ∧
    (∀ m < d.1.length, ∀ m' < d.1.length, d.1.getD m 0 = d.1.getD m' 0 → m = m') ∧
    ∀ m < d.1.length, ∀ m' < d.1.length, d.2.1.getD m 0 = d.2.1.getD m' 0 → m = m'

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
instance (i j : Fin 4) (d : Data) : Decidable (Ok i j d) := by unfold Ok; infer_instance

theorem Ok.isPath {i j : Fin 4} {d : Data} (h : Ok i j d) :
    IsPath ckG (allBases ckG) (cls lab4 i) (cls lab4 j) d.1.length (d.1.getD · 0) (d.2.1.getD · 0) (d.2.2.getD · ∅) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨⟨h1, fun m hm => ?_, h3, h4, h5, h6, h7⟩, h8, h9⟩
  obtain ⟨c, q⟩ := h2 m (by omega)
  exact (SimpleGraph.isNClique_iff _).2 ⟨fun u hu w hw ne => q u hu w hw ne, c⟩

theorem paths_ok : ∀ q ∈ paths, Ok q.1.1 q.1.2 q.2 := by decide +kernel

/-- **Conway and Kochen, one labelling**: `lab4` is proper and all six pairs of labels have the listed paths. -/
theorem ck_six : (∀ i j, (orthGraph ck).Adj i j → lab4 i ≠ lab4 j) ∧ paths.map (·.1) = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] ∧
    ∀ q ∈ paths, IsPath (orthGraph ck) (allBases (orthGraph ck)) (cls lab4 q.1.1) (cls lab4 q.1.2) q.2.1.length (q.2.1.getD · 0)
      (q.2.2.1.getD · 0) (q.2.2.2.getD · ∅) := by
  rw [ckG_eq]
  exact ⟨lab4_proper, by decide, fun q hq => (paths_ok q hq).isPath⟩

/-! ### Three labels without the ray 0 -/

def lab3 (i : Fin 31) : Fin 3 := [0, 0, 0, 0, 2, 2, 0, 2, 1, 1, 0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 0, 1, 2].getD i.1 0

theorem lab3_proper : ∀ i j : Fin 31, i ≠ 0 → j ≠ 0 → ckG.Adj i j → lab3 i ≠ lab3 j := by decide +kernel

/-- **The hypotheses of sections 3 and 4 are met** by the 31 rays without the ray `(0, 0, 1)`; so there are the cycles and the rings with all turns. -/
theorem ck_section_three : IsKS ck ∧ ProperOff (orthGraph ck) 0 lab3 ∧ 3 ≤ (oddCycles (orthGraph ck) 0).ncard ∧
    ∀ i j : Fin 3, i ≠ j → ∃ k a b F, PathP (orthGraph ck) 0 lab3 i j k a b F := by
  have hl : ProperOff (orthGraph ck) 0 lab3 := by rw [ckG_eq]; exact fun i j => lab3_proper i j
  refine ⟨ck_isKS, hl, ?_, fun i j hij => exists_P (uncolourable_of_isKS ck_isKS) hl hij⟩
  have := (section_three ck_isKS hl).2.2.1
  omega

/-! ### Without the hypotheses -/

/-- Two disjoint triangles without an edge between them. -/
def two : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧ (i.1 < 3 ↔ j.1 < 3)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel two.Adj := fun i j => inferInstanceAs (Decidable (i ≠ j ∧ (i.1 < 3 ↔ j.1 < 3)))

/-- **A colourable list without a path**: the bases `012` and `345`, `A = {0}`, `B = {3}`.  Both classes are independent and meet every base, `012` has
no point of `B` and `345` none of `A`; only the hypothesis "no selection" fails, and there is no path. -/
theorem no_path : let T : Set (Finset (Fin 6)) := {{0, 1, 2}, {3, 4, 5}}
    Cliques two T ∧ Independent two {0} ∧ Independent two {3} ∧ (∀ t ∈ T, ∃ u ∈ t, u ∈ ({0} : Set (Fin 6)) ∨ u ∈ ({3} : Set (Fin 6))) ∧
      ¬Uncolourable two T ∧ ¬∃ k a b F, IsPath two T {0} {3} k a b F := by
  refine ⟨?_, ?_, ?_, ?_, fun h => ?_, ?_⟩
  · rintro t (rfl | rfl) u hu w hw ne
    · exact (by decide : ∀ u ∈ ({0, 1, 2} : Finset (Fin 6)), ∀ w ∈ ({0, 1, 2} : Finset (Fin 6)), u ≠ w → two.Adj u w) u hu w hw ne
    · exact (by decide : ∀ u ∈ ({3, 4, 5} : Finset (Fin 6)), ∀ w ∈ ({3, 4, 5} : Finset (Fin 6)), u ≠ w → two.Adj u w) u hu w hw ne
  · rintro _ rfl _ rfl h; exact h.1 rfl
  · rintro _ rfl _ rfl h; exact h.1 rfl
  · rintro t (rfl | rfl)
    · exact ⟨0, by decide, Or.inl rfl⟩
    · exact ⟨3, by decide, Or.inr rfl⟩
  · obtain ⟨t, ht, hn⟩ := h {0, 3} (by
      rintro _ (rfl | rfl) _ (rfl | rfl) o <;> revert o <;> decide)
    rcases ht with rfl | rfl
    · exact hn 0 (by decide) (Or.inl rfl)
    · exact hn 3 (by decide) (Or.inr rfl)
  · rintro ⟨k, a, b, F, h⟩
    have o := h.contact 0 h.pos
    rw [show a 0 = 0 from (h.inA 0 h.pos).1, show b 0 = 3 from (h.inB 0 h.pos).1] at o
    revert o; decide

/-- **Next bases of a path need not be disjoint in a graph with rings of four**: all four points joined, the bases `{0, 2, 3}` and `{1, 2, 3}`, and the
path `0 → 1` between them.  (Four pairwise orthogonal rays exist in dimension four.) -/
theorem square_needed : IsPath (⊤ : SimpleGraph (Fin 4)) {{0, 2, 3}, {1, 2, 3}} {0} {1} 1 (fun _ => 0) (fun _ => 1)
      (fun i => if i = 0 then {0, 2, 3} else {1, 2, 3}) ∧
    ¬Disjoint ({0, 2, 3} : Finset (Fin 4)) {1, 2, 3} := by
  refine ⟨⟨⟨one_pos, fun i _ => ?_, fun i hi => ?_, fun i _ => ?_, ?_, ?_, fun _ _ => by simp⟩, fun i hi j hj _ => by omega, fun i hi j hj _ => by omega⟩, by decide⟩
  · split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · obtain rfl : i = 0 := by omega
    exact ⟨rfl, by simp⟩
  · exact ⟨rfl, by simp⟩
  · simp
  · simp

end SixPaths.Examples
