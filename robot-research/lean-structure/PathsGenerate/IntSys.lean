import PathsGenerate.Main
import Fields.Moving

/-! # Systems of rays in whole numbers: right angles, octants and explicit paths, for the kernel -/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies hiding cross
open FrameRings SixPaths Fields

namespace PathsGenerate.IntSys

variable {n : ℕ}

def zdot (u v : Fin 3 → ℤ) : ℤ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

theorem inner_int (u v : Fin 3 → ℤ) : ⟪intRay u, intRay v⟫_ℝ = (zdot u v : ℝ) := by rw [inner_intRay, Fin.sum_univ_three]; rfl

/-- The rays of a list of whole-number vectors. -/
noncomputable def sys (z : Fin n → Fin 3 → ℤ) (v : Fin n) : E := intRay (z v)

/-- The graph of all right angles, from the whole numbers. -/
def zG (z : Fin n → Fin 3 → ℤ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ zdot (z i) (z j) = 0
  symm := ⟨fun i j h => ⟨h.1.symm, by have := h.2; unfold zdot at *; linarith⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (z : Fin n → Fin 3 → ℤ) : DecidableRel (zG z).Adj := fun i j => inferInstanceAs (Decidable (i ≠ j ∧ zdot (z i) (z j) = 0))

theorem graph_eq (z : Fin n → Fin 3 → ℤ) : orthGraph (sys z) = zG z := by
  ext i j
  exact and_congr_right fun _ => by unfold sys; rw [inner_int]; exact_mod_cast Iff.rfl

theorem isRays {z : Fin n → Fin 3 → ℤ} (h0 : ∀ v, zdot (z v) (z v) ≠ 0) (h : ∀ v w, v ≠ w → crossSq (z v) (z w) ≠ 0) : IsRays (sys z) where
  ne_zero v e := h0 v (by
    have := inner_int (z v) (z v)
    rw [show intRay (z v) = 0 from e, inner_zero_left] at this; exact_mod_cast this.symm)
  not_parallel v w hvw r := by
    refine not_parallel_of_cross (u := fun i => (z v i : ℝ)) (v := fun i => (z w i : ℝ)) ?_ r
    have := h v w hvw
    unfold crossSq at this ⊢; beta_reduce; exact_mod_cast this

/-- The octant (up to sign) in the numbering of `SixPaths.octant`. -/
def zoct (f : Fin 3 → Fin 3 → ℤ) (u : Fin 3 → ℤ) : Fin 4 :=
  if 0 < zdot u (f 0) * zdot u (f 2) then (if 0 < zdot u (f 1) * zdot u (f 2) then 0 else 1) else if 0 < zdot u (f 1) * zdot u (f 2) then 2 else 3

/-- A frame of whole-number vectors. -/
noncomputable def axes (f : Fin 3 → Fin 3 → ℤ) (i : Fin 3) : E := intRay (f i)

theorem octant_int (f : Fin 3 → Fin 3 → ℤ) (u : Fin 3 → ℤ) : octant (axes f) (intRay u) = zoct f u := by
  have h : ∀ i, (0 < ⟪intRay u, axes f i⟫_ℝ * ⟪intRay u, axes f 2⟫_ℝ) ↔ 0 < zdot u (f i) * zdot u (f 2) := fun i => by
    unfold axes; rw [inner_int, inner_int]; exact_mod_cast Iff.rfl
  unfold octant zoct
  simp only [h]

theorem off_int {f : Fin 3 → Fin 3 → ℤ} {u : Fin 3 → ℤ} (h : ∀ j, zdot u (f j) ≠ 0) : Off (axes f) (intRay u) := fun j => by
  unfold axes; rw [inner_int]; exact_mod_cast h j

theorem isAxes {f : Fin 3 → Fin 3 → ℤ} (h : ∀ i j, zdot (f i) (f j) = 0 ↔ i ≠ j) : IsAxes (axes f) where
  ne_zero i e := (h i i).not.2 (by simp) (by
    have := inner_int (f i) (f i)
    rw [show intRay (f i) = 0 from e, inner_zero_left] at this; exact_mod_cast this.symm)
  orth i j hij := by unfold axes; rw [inner_int, (h i j).2 hij]; norm_num

/-! ### Explicit paths -/

/-- The data of a path: the points `a`, the points `b`, the bases. -/
abbrev Data (n : ℕ) := List (Fin n) × List (Fin n) × List (Finset (Fin n))

def Data.k (d : Data n) : ℕ := d.1.length
def Data.a [NeZero n] (d : Data n) (m : ℕ) : Fin n := d.1.getD m 0
def Data.b [NeZero n] (d : Data n) (m : ℕ) : Fin n := d.2.1.getD m 0
def Data.F (d : Data n) (m : ℕ) : Finset (Fin n) := d.2.2.getD m ∅

/-- The conditions of `IsPath` with the bases taken from `T`. -/
def Ok [NeZero n] (G : SimpleGraph (Fin n)) (T : List (Finset (Fin n))) (l : Fin n → Fin 4) (i j : Fin 4) (d : Data n) : Prop :=
  0 < d.k ∧ (∀ m < d.k + 1, d.F m ∈ T) ∧ (∀ m < d.k, l (d.a m) = i ∧ d.a m ∈ d.F m) ∧ (∀ m < d.k, l (d.b m) = j ∧ d.b m ∈ d.F (m + 1)) ∧
    (∀ u ∈ d.F 0, l u ≠ j) ∧ (∀ u ∈ d.F d.k, l u ≠ i) ∧ (∀ m < d.k, G.Adj (d.a m) (d.b m)) ∧
    (∀ m < d.k, ∀ m' < d.k, d.a m = d.a m' → m = m') ∧ ∀ m < d.k, ∀ m' < d.k, d.b m = d.b m' → m = m'

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
instance [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : List (Finset (Fin n))) (l : Fin n → Fin 4) (i j : Fin 4) (d : Data n) :
    Decidable (Ok G T l i j d) := by unfold Ok; infer_instance

theorem Ok.isPath [NeZero n] {G : SimpleGraph (Fin n)} {T : List (Finset (Fin n))} {l : Fin n → Fin 4} {i j : Fin 4} {d : Data n} (h : Ok G T l i j d) :
    IsPath G {t | t ∈ T} (cls l i) (cls l j) d.k d.a d.b d.F := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨⟨h1, fun m hm => h2 m (by omega), h3, h4, h5, h6, h7⟩, h8, h9⟩

/-- All members of a list are bases of the graph. -/
def Bases (G : SimpleGraph (Fin n)) (T : List (Finset (Fin n))) : Prop := ∀ t ∈ T, t.card = 3 ∧ ∀ u ∈ t, ∀ w ∈ t, u ≠ w → G.Adj u w

instance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : List (Finset (Fin n))) : Decidable (Bases G T) :=
  List.decidableBAll (fun t : Finset (Fin n) => t.card = 3 ∧ ∀ u ∈ t, ∀ w ∈ t, u ≠ w → G.Adj u w) T

theorem Bases.clique {G : SimpleGraph (Fin n)} {T : List (Finset (Fin n))} (h : Bases G T) {t : Finset (Fin n)} (ht : t ∈ T) : G.IsNClique 3 t :=
  (SimpleGraph.isNClique_iff _).2 ⟨fun u hu w hw ne => (h t ht).2 u hu w hw ne, (h t ht).1⟩

end PathsGenerate.IntSys
