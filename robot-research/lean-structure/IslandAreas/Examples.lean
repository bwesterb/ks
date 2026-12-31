import IslandAreas.Main
import EveryDirection.Examples
import OverlapIslands.Examples
import SixResidual.Peres

/-!
# Controls

The rows of the table are not empty.  `b` counts, not the number of rays: known systems with more than 30 rays have `b ≤ 30`.
* `peres13`: thirteen of the sixteen bases of the 33 rays of Peres have no colouring; `b = 30`.  So row 13, first column, holds
  for a real list: at least 23 islands.
* `peres14`, `peres15`, `peres16`: with one, two, all three of the other bases: `b = 28, 26, 24`.
* `ck17`: the 31 rays of Conway and Kochen, 17 bases, `b = 22`: last column of row 17.
* `copies12`: without "no cap" the table is false: twelve triples on nine rays, `b ≤ 30`, area 0.
* `bad_fails`: the checker refuses a certificate with a larger constant, and a bound that is 0.0001 too large.
-/

namespace IslandAreas.Examples

/-! ### Computable copies of `mult` and `load` -/

def multD {n : ℕ} (T : Finset (Finset (Fin n))) (v : Fin n) : ℕ := (T.filter fun t => v ∈ t).card
def loadD {n : ℕ} (T : Finset (Finset (Fin n))) : ℤ :=
  (T.biUnion id).card - ∑ v ∈ T.biUnion id, ((multD T v - 1).choose 2 : ℤ)

lemma load_eq {n : ℕ} (T : Finset (Finset (Fin n))) : load T = loadD T := by
  unfold load loadD mult multD OverlapIslands.rays
  congr!

lemma rays_eq {n : ℕ} (T : Finset (Finset (Fin n))) : (OverlapIslands.rays T).card = (T.biUnion id).card := by
  unfold OverlapIslands.rays
  congr!

open Set
open scoped InnerProductSpace
open Classical TriangleRules OneMistake Islands EveryDirection
open StarBases (sh)
open OverlapIslands (rays)

/-! ### Peres -/

open SixResidual.Peres in
lemma peres_uncol {T : Finset (Finset (Fin 33))} (h1 : T13 ⊆ T) (h2 : T ⊆ T16) : Uncolourable ray T where
  ne_zero := ray_ne
  triples t ht := by
    obtain ⟨c, -, o⟩ := realizes h2 t ht
    exact ⟨fun v hv w hw hne => ⟨hne, o v hv w hw hne⟩, c⟩
  uncol c hc := uncol_of h1 c fun v hv w hw hne o => hc v hv w hw ⟨hne, o⟩

open SixResidual.Peres in
/-- The thirteen bases and the first `k` of the other three. -/
def P (k : ℕ) : Finset (Finset (Fin 33)) := ((required ++ optional.take k).map set3).toFinset

open SixResidual.Peres in
lemma P_uncol (k : Fin 4) : Uncolourable ray (P k) := by
  have h : ∀ k : Fin 4, T13 ⊆ P k ∧ P k ⊆ T16 := by decide +kernel
  exact peres_uncol (h k).1 (h k).2

lemma P_numbers : ∀ k : Fin 4, (P k).card = 13 + k ∧ loadD (P k) = 30 - 2 * (k.val : ℤ) ∧ ((P k).biUnion id).card = 33 := by
  decide +kernel

open SixResidual.Peres in
theorem peres13 : Uncolourable ray (P 0) ∧ (P 0).card = 13 ∧ (rays (P 0)).card = 33 ∧ load (P 0) = 30 ∧
    0.462704 < sh (single ray (P 0)) ∧ 23 ≤ (islands ray (P 0)).ncard := by
  obtain ⟨h1, h2, h3⟩ := P_numbers 0
  have u := P_uncol 0
  have h := noCap_of_uncolourable u
  have l : load (P 0) = 30 := by rw [load_eq]; exact h2
  exact ⟨u, h1, by rw [rays_eq]; exact h3, l, sharper.2.1 ray _ h h1 0 (l.le.trans (by norm_num)), (islandTable.2.1 ray _ h h1 0 (l.le.trans (by norm_num))).2⟩

open SixResidual.Peres in
theorem peres14 : Uncolourable ray (P 1) ∧ (P 1).card = 14 ∧ load (P 1) = 28 ∧ 0.357321 < sh (single ray (P 1)) ∧
    18 ≤ (islands ray (P 1)).ncard := by
  obtain ⟨h1, h2, -⟩ := P_numbers 1
  have u := P_uncol 1
  have h := noCap_of_uncolourable u
  have l : load (P 1) = 28 := by rw [load_eq]; exact h2
  exact ⟨u, h1, l, sharper.2.2.1 ray _ h h1 2 (l.le.trans (by norm_num)), (islandTable.2.2.1 ray _ h h1 2 (l.le.trans (by norm_num))).2⟩

open SixResidual.Peres in
theorem peres15 : Uncolourable ray (P 2) ∧ (P 2).card = 15 ∧ load (P 2) = 26 ∧ 0.251737 < sh (single ray (P 2)) ∧
    13 ≤ (islands ray (P 2)).ncard := by
  obtain ⟨h1, h2, -⟩ := P_numbers 2
  have u := P_uncol 2
  have h := noCap_of_uncolourable u
  have l : load (P 2) = 26 := by rw [load_eq]; exact h2
  exact ⟨u, h1, l, sharper.2.2.2.1 ray _ h h1 4 (l.le.trans (by norm_num)), (islandTable.2.2.2.1 ray _ h h1 4 (l.le.trans (by norm_num))).2⟩

open SixResidual.Peres in
theorem peres16 : Uncolourable ray (P 3) ∧ (P 3).card = 16 ∧ load (P 3) = 24 ∧ 0.145895 < sh (single ray (P 3)) ∧
    8 ≤ (islands ray (P 3)).ncard := by
  obtain ⟨h1, h2, -⟩ := P_numbers 3
  have u := P_uncol 3
  have h := noCap_of_uncolourable u
  have l : load (P 3) = 24 := by rw [load_eq]; exact h2
  exact ⟨u, h1, l, sharper.2.2.2.2.1 ray _ h h1 6 (l.le.trans (by norm_num)), (islandTable.2.2.2.2.1 ray _ h h1 6 (l.le.trans (by norm_num))).2⟩

/-! ### Conway and Kochen -/

open Exchange.Examples (ck z dot tris base_iff)

/-- The seventeen listed bases are all. -/
theorem ck_bases : bases ck = EveryDirection.Examples.sets := by
  refine (Finset.eq_of_subset_of_card_le (fun t ht => ?_) ?_)
  · obtain ⟨a, b, d, rfl, h1, h2, h3, h4, h5, h6⟩ := base_iff (mem_bases.1 ht)
    have key : ∀ a b : Fin 31, a ≠ b → dot (z a) (z b) = 0 → ∀ d : Fin 31, a ≠ d → b ≠ d → dot (z a) (z d) = 0 → dot (z b) (z d) = 0 →
        ({a, b, d} : Finset (Fin 31)) ∈ EveryDirection.Examples.sets := by decide +kernel
    exact key a b h1 h4 d h2 h3 h5 h6
  · rw [EveryDirection.Examples.sets_card]; exact EveryDirection.Examples.ck_card

lemma ck_load : loadD EveryDirection.Examples.sets = 22 := by decide +kernel

theorem ck17 : Uncolourable ck (bases ck) ∧ (bases ck).card = 17 ∧ load (bases ck) = 22 ∧ 0.039914 < sh (single ck (bases ck)) ∧
    2 ≤ (islands ck (bases ck)).ncard := by
  have u := Islands.Examples.ck_uncolourable
  have h := noCap_of_uncolourable u
  have c : (bases ck).card = 17 := by rw [ck_bases]; exact EveryDirection.Examples.sets_card
  have l : load (bases ck) = 22 := by rw [ck_bases, load_eq]; exact ck_load
  exact ⟨u, c, l, sharper.2.2.2.2.2 ck _ h c 8 (l.le.trans (by norm_num)), (islandTable.2.2.2.2.2 ck _ h c 8 (l.le.trans (by norm_num))).2⟩

/-! ### Without the hypothesis -/

open OverlapIslands.Examples (nine tripl)

/-- Twelve triples on nine rays, three on each axis. -/
def twelve : Finset (Finset (Fin 3 × Fin 3)) :=
  (Finset.univ : Finset (Fin 12)).image fun i => tripl ![⟨i.val % 3, by omega⟩, ⟨i.val / 3 % 3, by omega⟩, ⟨i.val / 9 % 3, by omega⟩]

theorem copies12 : (∀ v, nine v ≠ 0) ∧ (∀ t ∈ twelve, (orthGraph nine).IsNClique 3 t) ∧ twelve.card = 12 ∧ load twelve ≤ 30 ∧
    sh (single nine twelve) = 0 := by
  have c12 : twelve.card = 12 := by decide +kernel
  have tri : ∀ t ∈ twelve, (orthGraph nine).IsNClique 3 t := by
    intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    have o : ∀ a b c d : Fin 3, b ≠ d → (orthGraph nine).Adj (a, b) (c, d) := by
      intro a b c d h
      exact ⟨fun k => h (congrArg Prod.snd k), by simp [nine, EuclideanSpace.inner_single_left, h]⟩
    exact SimpleGraph.is3Clique_iff.2 ⟨_, _, _, o _ _ _ _ (by decide), o _ _ _ _ (by decide), o _ _ _ _ (by decide), rfl⟩
  have e : single nine twelve = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp => ?_
    have h1 : (failing twelve (cap nine p)).card = 1 := hp
    by_cases h : ∀ j : Fin 3, ¬Exchange.Near p (EuclideanSpace.single j 1)
    · have : failing twelve (cap nine p) = twelve := by
        ext t; rw [mem_failing]
        exact ⟨fun k => k.1, fun k => ⟨k, fun v _ => h v.2⟩⟩
      rw [this, c12] at h1; omega
    · push Not at h
      obtain ⟨j, hj⟩ := h
      obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < (failing twelve (cap nine p)).card)
      obtain ⟨h2, h3⟩ := mem_failing.1 ht
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h2
      have : ∀ (f : Fin 3 → Fin 3) (j : Fin 3), (f j, j) ∈ tripl f := by
        intro f j; fin_cases j <;> simp [tripl]
      exact h3 _ (this _ j) hj
  refine ⟨fun v => by simp [nine], tri, c12, ?_, by rw [e]; simp [StarBases.sh]⟩
  refine (loadFacts twelve fun t ht => (tri t ht).card_eq).2.1.trans ?_
  have : (rays twelve).card ≤ 9 := (Finset.card_le_univ _).trans (by simp)
  omega

/-- The certificate for 17 bases with a larger constant. -/
def bad : Data := { data17 with c := { data17.c with U := data17.c.U + 100000000 } }

theorem bad_fails : data17.ok = true ∧ bad.ok = false ∧
    data17.good 17 (9 * 17 - 2 * 30) ((plans17 0).1 + 1 / 10000) (plans17 0).2.1 (plans17 0).2.2 = false :=
  ⟨data17_ok, by decide +kernel, by decide +kernel⟩

end IslandAreas.Examples
