import FiveUntouched.Statement
import Exchange.Examples

/-!
# Controls: the 31 rays of Conway and Kochen

The ray `(0,0,1)` (number 0) lies in exactly three bases and leaves exactly four untouched.

* `ck_four`, `ck_through`: so the hypotheses of `single_orbit` and `two_shared` can be met.
* `not_31`: with 31 in place of 30 both theorems on five untouched bases are false.
* `ck_sharp`: exactly two of the three bases have all rays shared, so "two" in `two_shared` cannot be replaced by three.
-/

open scoped InnerProductSpace
open TriangleRules Exchange.Examples

namespace FiveUntouched.Examples

def B17 : Finset (Finset (Fin 31)) := 
  {{0, 3, 15}, {0, 10, 20}, {0, 24, 27}, {1, 7, 15}, {2, 4, 15}, {2, 21, 26}, {3, 13, 30}, {3, 14, 16}, {3, 17, 29}, {4, 19, 28}, {5, 6, 15}, {8, 11, 20}, {9, 12, 20}, {9, 16, 23}, {10, 18, 21}, {10, 19, 22}, {11, 14, 25}}

/-- Orthogonality of the 31 rays, as a yes/no function. -/
def ob (a b : Fin 31) : Bool := decide (dot (z a) (z b) = 0)

/-- Every orthogonal triple is in the list, one first ray at a time. -/
def allB : Bool := (List.finRange 31).all fun a => ((List.finRange 31).filter fun b => a != b && ob a b).all fun b =>
  ((List.finRange 31).filter fun d => a != d && (b != d && (ob a d && ob b d))).all fun d => decide (({a, b, d} : Finset (Fin 31)) ∈ B17)

theorem allB_ok : allB = true := by decide +kernel

theorem mem_B17 {a b d : Fin 31} (h1 : a ≠ b) (h2 : a ≠ d) (h3 : b ≠ d) (h4 : dot (z a) (z b) = 0) (h5 : dot (z a) (z d) = 0)
    (h6 : dot (z b) (z d) = 0) : ({a, b, d} : Finset (Fin 31)) ∈ B17 := by
  have h := List.all_eq_true.1 allB_ok a (List.mem_finRange a)
  have h := List.all_eq_true.1 h b (List.mem_filter.2 ⟨List.mem_finRange b, by simp [ob, h1, h4]⟩)
  exact of_decide_eq_true (List.all_eq_true.1 h d (List.mem_filter.2 ⟨List.mem_finRange d, by simp [ob, h2, h3, h5, h6]⟩))

/-- The triples as a list. -/
def L17 : List (Fin 31 × Fin 31 × Fin 31) := tris

theorem B17_eq : B17 = (L17.map fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin 31))).toFinset := by decide +kernel

theorem L17_ok : (L17.all fun t => t.1 != t.2.1 && (t.1 != t.2.2 && (t.2.1 != t.2.2 &&
    (ob t.1 t.2.1 && (ob t.1 t.2.2 && ob t.2.1 t.2.2))))) = true := by decide +kernel

theorem dot_comm' (p q : ℤ × ℤ × ℤ) : dot p q = dot q p := by unfold dot; ring

theorem good_B17 : ∀ t ∈ B17, t.card = 3 ∧ ∀ u ∈ t, ∀ w ∈ t, u ≠ w → dot (z u) (z w) = 0 := by
  intro t ht
  rw [B17_eq, List.mem_toFinset, List.mem_map] at ht
  obtain ⟨⟨a, b, d⟩, hm, rfl⟩ := ht
  have h := List.all_eq_true.1 L17_ok _ hm
  simp only [Bool.and_eq_true, bne_iff_ne, ob, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨Finset.card_eq_three.2 ⟨a, b, d, h1, h2, h3, rfl⟩, fun u hu w hw huw => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
  rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
    first | exact absurd rfl huw | assumption | rwa [dot_comm']

theorem ck_mem {t : Finset (Fin 31)} : t ∈ bases ck ↔ t ∈ B17 := by
  have hb : t ∈ bases ck ↔ (orthGraph ck).IsNClique 3 t := by
    unfold bases; exact @SimpleGraph.mem_cliqueFinset_iff (_) (_) (_) (_) (_) (_) (_)
  rw [hb]
  constructor
  · intro h
    obtain ⟨a, b, d, e, h1, h2, h3, h4, h5, h6⟩ := base_iff h
    rw [e]
    exact mem_B17 h1 h2 h3 h4 h5 h6
  · intro h
    obtain ⟨h1, h2⟩ := good_B17 t h
    exact ⟨fun u hu w hw huw => ⟨huw, ck_orth.2 (h2 u hu w hw huw)⟩, h1⟩

theorem ck_untouched {t : Finset (Fin 31)} : t ∈ untouched ck 0 ↔ t ∈ B17.filter fun t => ∀ u ∈ t, dot (z 0) (z u) ≠ 0 := by
  have hu : t ∈ untouched ck 0 ↔ t ∈ bases ck ∧ ∀ u ∈ t, ⟪ck 0, ck u⟫_ℝ ≠ 0 := by
    unfold untouched; exact @Finset.mem_filter _ _ (_) _ _
  rw [hu, Finset.mem_filter, ck_mem]
  exact and_congr_right fun _ => forall₂_congr fun u _ => not_congr ck_orth

theorem ck_four : (untouched ck 0).card = 4 := by
  rw [Finset.ext fun t => ck_untouched (t := t)]; decide +kernel

open Classical in
theorem ck_shared (u : Fin 31) : ({t ∈ bases ck | u ∈ t}).card = (B17.filter fun t => u ∈ t).card := by
  congr 1; ext t; rw [Finset.mem_filter, Finset.mem_filter, ck_mem]

open Classical in
theorem ck_through : ({t ∈ bases ck | (0 : Fin 31) ∈ t}).card = 3 := by rw [ck_shared]; decide +kernel

open Classical in
/-- 31 rays, a ray in three bases, only four untouched. -/
theorem not_31 : IsKS ck ∧ Fintype.card (Fin 31) = 31 ∧ ({t ∈ bases ck | (0 : Fin 31) ∈ t}).card ≤ 3 ∧ ¬5 ≤ (untouched ck 0).card :=
  ⟨ck_isKS, by simp, ck_through.le, by rw [ck_four]; decide⟩

open Classical in
theorem ck_sharp : ({t ∈ bases ck | (0 : Fin 31) ∈ t ∧ ∀ u ∈ t, 2 ≤ ({s ∈ bases ck | u ∈ s}).card}).card = 2 := by
  have : ({t ∈ bases ck | (0 : Fin 31) ∈ t ∧ ∀ u ∈ t, 2 ≤ ({s ∈ bases ck | u ∈ s}).card}) =
      B17.filter fun t => (0 : Fin 31) ∈ t ∧ ∀ u ∈ t, 2 ≤ (B17.filter fun s => u ∈ s).card := by
    ext t; rw [Finset.mem_filter, Finset.mem_filter, ck_mem]; simp only [ck_shared]
  rw [this]; decide +kernel

end FiveUntouched.Examples
