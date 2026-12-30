import FlatFits.Classify
import FlatFits.Examples

/-!
# Main theorems of the library FlatFits (math-model 022)
-/

open scoped InnerProductSpace
open TriangleRules SimpleGraph Finset

namespace FlatFits

/-- **1a. The four obstructions, for graphs.**  If the graph of bases `H` contains A, B, C or D (as a
subgraph, not necessarily induced), its edges have no placement as nonzero vectors on different
lines with edges at a common base orthogonal. -/
theorem main_graph {B : Type*} (H : SimpleGraph B) (h : HasObstruction H) :
    ¬∃ x : H.edgeSet → E, IsEmbedding H.lineGraph x :=
  fun ⟨x, hx⟩ => no_placement_of_obstruction h x hx

/-- **1b. The four obstructions, for systems of bases.**  No placement, further right angles
allowed. -/
theorem main_system {V : Type*} (T : Finset (Finset V)) (hT : Flat T)
    (h : HasObstruction (baseGraph T)) : ¬∃ x : V → E, Places x T :=
  fun ⟨x, hx⟩ => no_flat_system hT h x hx

/-- **2a. The table of loose bases, lower bound.**  `w ≤ 13`, `3T - n ≥ w`: at least
`minTouched w = 0, 2, 3, 4, 5, 5, 6, 7, 7, 8, 9, 9, 10, 10` bases are not loose.  `n` counts all
vertices; rays in no base are allowed. -/
theorem main_table {V : Type*} [Fintype V] (T : Finset (Finset V)) (hT : Flat T)
    (h : ∃ x : V → E, Places x T) {w : ℕ} (hw : w ≤ 13) (hn : Fintype.card V + w ≤ 3 * T.card) :
    (loose T).card + minTouched w ≤ T.card := by
  obtain ⟨x, hx⟩ := h; exact table_bound hx hT hw hn

/-- **2b. The table is sharp**, for every number `L` of loose bases, with every ray in a base and no
further right angle. -/
theorem main_sharp {w : ℕ} (hw : w ≤ 13) (L : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (T : Finset (Finset V)), Flat T ∧ T.card = minTouched w + L ∧
      Fintype.card V + w = 3 * T.card ∧ (loose T).card = L ∧ ∃ x : V → E, Faithful x T := by
  obtain ⟨V, _, T, hf, hc, hn, hl, h3, hv, x, hx⟩ := example_exists hw L
  have hx := hx.faithful h3 hv
  have := table_bound hx.toPlaces hf hw hn.le
  exact ⟨V, inferInstance, T, hf, hc, hn, by omega, x, hx⟩

/-- **2c. At most four loose bases** with 13 bases on 29 rays, and with 14 bases on 29 or 30. -/
theorem main_four {V : Type*} [Fintype V] (T : Finset (Finset V)) (hT : Flat T)
    (h : ∃ x : V → E, Places x T) (hn : (Fintype.card V = 29 ∧ T.card = 13) ∨
      (Fintype.card V = 29 ∧ T.card = 14) ∨ (Fintype.card V = 30 ∧ T.card = 14)) :
    (loose T).card ≤ 4 := by
  obtain ⟨x, hx⟩ := h; exact loose_le_four hx hT hn

/-- **2d. The listed systems on 29 rays.**  Of the 486 lines of `flat11.txt`, `flat12.txt`, `flat13.txt`
all but line 92 of `flat13.txt` have a faithful placement; that one has none.  (That the lists are
complete is not proved.) -/
theorem main_lists : (flat11.length = 7 ∧ flat12.length = 53 ∧ flat13a.length = 91 ∧
      flat13b.length = 334) ∧
    (∀ ts ∈ flat11 ++ flat12 ++ flat13a ++ flat13b,
      Flat (triples 29 ts) ∧ ∃ x : Fin 29 → E, Faithful x (triples 29 ts)) ∧
    Flat (triples 29 flat13line92) ∧ ¬∃ x : Fin 29 → E, Places x (triples 29 flat13line92) :=
  ⟨by decide +kernel, placed_29, line92.1, fun ⟨x, hx⟩ => line92.2 x hx⟩

/-- **3. From connected cores to everything.**  Triples with pairwise at most one common ray, every
ray in a triple.  If each connected part in which every triple shares rays with at least two others
has a faithful placement, so has the whole system. -/
theorem main_cores {V : Type*} (T : Finset (Finset V)) (hT : Linear T) (hv : ∀ v, Covered T v)
    (hc : ∀ C ⊆ T, C.Nonempty → MinTwo C → Connected C → ∃ x, FaithfulOn x C) :
    ∃ x : V → E, Faithful x T := by
  obtain ⟨x, hx⟩ := placement_of_cores hT hc
  exact ⟨x, hx.faithful hT.three hv⟩

/-- **4. The 98 cores** have faithful placements, 97 in whole numbers and one over `ℚ(√11)`. -/
theorem main_98 : (cores.length = 97 ∧ ∀ c ∈ cores, ∃ _ : NeZero c.1,
      Flat (triples c.1 c.2.1) ∧ ∃ x : Fin c.1 → E, Faithful x (triples c.1 c.2.1)) ∧
    Flat (triples 18 rootCore) ∧ ∃ x : Fin 18 → E, Faithful x (triples 18 rootCore) :=
  ⟨placed_cores, placed_root⟩

/-- **5. The classification**, with completeness of the computer enumeration as a hypothesis. -/
theorem main_classification (hE : EnumerationComplete) {V : Type} (T : Finset (Finset V))
    (hL : Linear T) (hF : Flat T) (hv : ∀ v, Covered T v) (h13 : sharedCount T ≤ 13) :
    ((∃ x : V → E, Places x T) ↔ NoShortRing (baseGraph T) ∧ ¬HasObstruction (baseGraph T)) ∧
    ((∃ x : V → E, Places x T) → ∃ x : V → E, Faithful x T) :=
  classification_of_enumeration hE hL hF hv h13

end FlatFits
