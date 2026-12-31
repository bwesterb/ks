import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-!
# Cores of multigraphs

A multigraph on the points `W` is given by its symmetric table `μ a b` = number of links from `a` to `b` (a loop at `a` would
count 2 in `μ a a`).  A **core** is a nonempty finite set `X` of points in which every point has degree at least two inside `X`.
Every core contains a cycle and the points of a cycle form a core, so "two disjoint cycles" = "two disjoint cores", and "no cycle
in `S`" = "no core in `S`".  Cores need no walks.
-/

open Classical Finset

namespace TwoRings

variable {W : Type*}

/-- The degree of `v` inside `S`. -/
def deg (μ : W → W → ℕ) (S : Finset W) (v : W) : ℕ := ∑ u ∈ S, μ v u

/-- **A core**: a nonempty set in which every point has degree at least two. -/
structure IsCore (μ : W → W → ℕ) (X : Finset W) : Prop where
  nonempty : X.Nonempty
  two : ∀ v ∈ X, 2 ≤ deg μ X v

/-- `S` contains no core: no cycle inside `S`. -/
def NoCore (μ : W → W → ℕ) (S : Finset W) : Prop := ∀ X ⊆ S, ¬IsCore μ X

variable {μ : W → W → ℕ} {S X Y : Finset W} {u v w a b c : W}

theorem deg_mono (h : X ⊆ Y) (v : W) : deg μ X v ≤ deg μ Y v := sum_le_sum_of_subset h

theorem deg_insert (h : a ∉ X) (v : W) : deg μ (insert a X) v = μ v a + deg μ X v := sum_insert h

theorem deg_erase (h : a ∈ X) (v : W) : deg μ (X.erase a) v + μ v a = deg μ X v := by
  unfold deg; rw [sum_erase_add _ _ h]

theorem le_deg (h : a ∈ X) (v : W) : μ v a ≤ deg μ X v := single_le_sum (f := fun u => μ v u) (fun _ _ => Nat.zero_le _) h

theorem two_le_deg (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) (h1 : 1 ≤ μ v a) (h2 : 1 ≤ μ v b) : 2 ≤ deg μ X v := by
  have := deg_erase (μ := μ) ha v
  have := le_deg (μ := μ) (mem_erase.2 ⟨hab.symm, hb⟩) v
  omega

theorem exists_of_deg (h : 1 ≤ deg μ X v) : ∃ u ∈ X, 1 ≤ μ v u := by
  by_contra hn
  push Not at hn
  have : deg μ X v = 0 := sum_eq_zero fun u hu => by have := hn u hu; omega
  omega

theorem NoCore.mono (h : NoCore μ Y) (hXY : X ⊆ Y) : NoCore μ X := fun Z hZ => h Z (hZ.trans hXY)

theorem NoCore.low (h : NoCore μ S) (hX : X ⊆ S) (hne : X.Nonempty) : ∃ v ∈ X, deg μ X v ≤ 1 := by
  by_contra hn
  push Not at hn
  exact h X hX ⟨hne, fun v hv => hn v hv⟩

theorem not_noCore : ¬NoCore μ S ↔ ∃ X ⊆ S, IsCore μ X := by unfold NoCore; push Not; rfl

/-- **Counting**: if the degrees inside `X` have sum at least `2|X| - 1`, then `X` contains a core. -/
theorem core_of_sum (hs : ∀ a b, μ a b = μ b a) (h0 : ∀ a, μ a a = 0) (hne : X.Nonempty) (h : 2 * X.card ≤ ∑ v ∈ X, deg μ X v + 1) :
    ∃ Y ⊆ X, IsCore μ Y := by
  induction X using Finset.strongInduction with
  | H X ih =>
    by_cases hc : IsCore μ X
    · exact ⟨X, Subset.rfl, hc⟩
    · obtain ⟨v, hv, hd⟩ : ∃ v ∈ X, deg μ X v ≤ 1 := by
        by_contra hn
        push Not at hn
        exact hc ⟨hne, fun v hv => hn v hv⟩
      have e1 : ∑ u ∈ X, deg μ X u = ∑ u ∈ X.erase v, deg μ (X.erase v) u + ∑ u ∈ X.erase v, μ u v + deg μ X v := by
        rw [← sum_erase_add _ _ hv, ← sum_add_distrib]
        congr 1
        exact sum_congr rfl fun u _ => (deg_erase hv u).symm
      have e2 : ∑ u ∈ X.erase v, μ u v + μ v v = deg μ X v := by
        rw [← deg_erase hv v]; congr 1; exact sum_congr rfl fun u _ => hs _ _
      have e3 := card_erase_add_one hv
      have hne' : (X.erase v).Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro he
        rw [he] at e1 e2 e3
        rw [h0] at e2
        simp only [sum_empty, card_empty] at e1 e2 e3
        omega
      obtain ⟨Y, hY, hYc⟩ := ih _ (erase_ssubset hv) hne' (by omega)
      exact ⟨Y, hY.trans (erase_subset _ _), hYc⟩

/-- In a set without a core with at least two points, a second point besides `u` has degree at most 1. -/
theorem NoCore.second (hs : ∀ a b, μ a b = μ b a) (h0 : ∀ a, μ a a = 0) (h : NoCore μ S) (hu : u ∈ S) (hne : S ≠ {u}) :
    ∃ v ∈ S, v ≠ u ∧ deg μ S v ≤ 1 := by
  by_contra hn
  push Not at hn
  have hS : S.Nonempty := ⟨u, hu⟩
  have h1 : 2 * (S.erase u).card ≤ ∑ v ∈ S.erase u, deg μ S v := by
    have := card_nsmul_le_sum (S.erase u) (fun v => deg μ S v) 2 fun v hv => hn v (mem_of_mem_erase hv) (ne_of_mem_erase hv)
    simpa [mul_comm] using this
  have e3 := card_erase_add_one hu
  have h2 := sum_erase_add S (fun v => deg μ S v) hu
  by_cases hd : deg μ S u = 0
  · -- isolated: the rest is a core
    refine h _ (erase_subset u S) ⟨?_, fun v hv => ?_⟩
    · rw [nonempty_iff_ne_empty]; intro e; exact hne (by rw [← insert_erase hu, e]; rfl)
    · have := deg_erase (μ := μ) hu v
      have h3 : μ v u ≤ deg μ S u := by rw [hs]; exact le_deg (mem_of_mem_erase hv) u
      have := hn v (mem_of_mem_erase hv) (ne_of_mem_erase hv)
      omega
  · obtain ⟨Y, hY, hYc⟩ := core_of_sum hs h0 hS (by omega)
    exact h Y hY hYc

/-- In a smallest core of a simple graph every point has degree exactly two. -/
theorem min_core_deg (hs : ∀ a b, μ a b = μ b a) (hX : IsCore μ X) (hmin : ∀ Y ⊆ X, IsCore μ Y → X.card ≤ Y.card)
    (h0 : ∀ a, μ a a = 0) (h1 : ∀ a b, μ a b ≤ 1) : ∀ v ∈ X, deg μ X v = 2 := by
  -- deleting a point `v` of degree `d` leaves a sum of degrees at least `2|X| - 2d + (excess)`
  have del : ∀ v ∈ X, ∑ u ∈ X, deg μ X u + 1 < 2 * X.card - 2 + 2 * deg μ X v ∨ X.card ≤ 1 := by
    intro v hv
    by_contra hcon
    push Not at hcon
    obtain ⟨g1, g2⟩ := hcon
    have e1 : ∑ u ∈ X, deg μ X u = ∑ u ∈ X.erase v, deg μ (X.erase v) u + ∑ u ∈ X.erase v, μ u v + deg μ X v := by
      rw [← sum_erase_add _ _ hv, ← sum_add_distrib]
      congr 1
      exact sum_congr rfl fun u _ => (deg_erase hv u).symm
    have e2 : ∑ u ∈ X.erase v, μ u v + μ v v = deg μ X v := by
      rw [← deg_erase hv v]; congr 1; exact sum_congr rfl fun u _ => hs _ _
    have e3 := card_erase_add_one hv
    obtain ⟨Y, hY, hYc⟩ := core_of_sum (X := X.erase v) hs h0 (card_pos.1 (by omega)) (by rw [h0] at e2; omega)
    have := hmin Y (hY.trans (erase_subset _ _)) hYc
    have := card_le_card hY
    omega
  have one : 1 < X.card := by
    by_contra hc
    obtain ⟨v, hv⟩ := hX.nonempty
    have hc1 : X.card = 1 := by have := card_pos.2 hX.nonempty; omega
    obtain ⟨a, ha⟩ := card_eq_one.1 hc1
    have this : X = {v} := by rw [ha] at hv ⊢; rw [mem_singleton.1 hv]
    have h2 := hX.two v hv
    rw [this] at h2
    simp [deg, h0] at h2
  have lo : 2 * X.card ≤ ∑ v ∈ X, deg μ X v := by
    have := card_nsmul_le_sum X (fun v => deg μ X v) 2 hX.two
    simpa [mul_comm] using this
  by_contra hn
  push Not at hn
  obtain ⟨a, ha, h2⟩ := hn
  have ha3 : 3 ≤ deg μ X a := by have := hX.two a ha; omega
  -- some point has degree two, else delete any point
  by_cases hall : ∃ v ∈ X, deg μ X v = 2
  · obtain ⟨v, hv, hv2⟩ := hall
    have := del v hv
    have lt : 2 * X.card < ∑ v ∈ X, deg μ X v := by
      have := sum_lt_sum (s := X) (f := fun _ => 2) (g := fun v => deg μ X v) hX.two ⟨a, ha, ha3⟩
      simpa [mul_comm] using this
    omega
  · push Not at hall
    have h3 : ∀ v ∈ X, 3 ≤ deg μ X v := fun v hv => by have := hX.two v hv; have := hall v hv; omega
    have hc : IsCore μ (X.erase a) := ⟨card_pos.1 (by have := card_erase_add_one ha; omega), fun v hv => by
      have := deg_erase (μ := μ) ha v
      have := h3 v (mem_of_mem_erase hv)
      have := h1 v a
      omega⟩
    have := hmin _ (erase_subset _ _) hc
    have := card_erase_add_one ha
    omega

/-- **Exchange**: all degrees in `C` are two, `u` is not in `C`.  If `u` has enough neighbours in `C`, then `C + u` without the two points
`a`, `b` still contains a core; it is smaller than `C`. -/
theorem core_exchange (sy : ∀ a b, μ a b = μ b a) (h0 : ∀ a, μ a a = 0) {C : Finset W} (dC : ∀ v ∈ C, deg μ C v = 2) (uC : u ∉ C)
    (ha : a ∈ C) (hb : b ∈ C) (hba : b ≠ a) (hn : 3 + μ a u + μ b u ≤ deg μ C u + μ a b) :
    ∃ Y, IsCore μ Y ∧ Y.card < C.card ∧ ∀ w ∈ Y, w = u ∨ w ∈ C := by
  have hb' : b ∈ C.erase a := mem_erase.2 ⟨hba, hb⟩
  set D := (C.erase a).erase b with hD
  have DC : D ⊆ C := (erase_subset _ _).trans (erase_subset _ _)
  have uD : u ∉ D := fun h => uC (DC h)
  have e0 : ∀ v, deg μ D v + μ v a + μ v b = deg μ C v := fun v => by
    have := deg_erase (μ := μ) ha v; have := deg_erase (μ := μ) hb' v; rw [← hD] at this; omega
  have e1 : ∑ v ∈ D, deg μ (insert u D) v = ∑ v ∈ D, μ v u + ∑ v ∈ D, deg μ D v := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => deg_insert uD v
  have flip : ∀ w, ∑ v ∈ D, μ v w = deg μ D w := fun w => sum_congr rfl fun v _ => sy _ _
  have e2 : ∑ v ∈ D, deg μ D v + deg μ D a + deg μ D b = D.card * 2 := by
    rw [← flip a, ← flip b, ← sum_add_distrib, ← sum_add_distrib, sum_congr rfl fun v hv => (e0 v).trans (dC v (DC hv))]
    simp
  have ea := e0 a
  have eb := e0 b
  have eu := e0 u
  rw [dC a ha, h0] at ea
  rw [dC b hb, h0, sy b a] at eb
  rw [sy u a, sy u b] at eu
  obtain ⟨Y, hY, cY⟩ := core_of_sum (X := insert u D) sy h0 ⟨u, mem_insert_self _ _⟩ (by
    rw [sum_insert uD, card_insert_of_notMem uD, deg_insert uD, h0, e1, flip]
    omega)
  refine ⟨Y, cY, ?_, fun w hw => (mem_insert.1 (hY hw)).imp_right fun h => DC h⟩
  have h1 := card_le_card hY
  have h2 := card_erase_add_one ha
  have h3 := card_erase_add_one hb'
  rw [← hD] at h3
  rw [card_insert_of_notMem uD] at h1
  omega

end TwoRings
