import SevenAndThree.Main

/-!
# Controls

1. The seven bases exist: real rays with the 21 contacts of the table (so the theorems are not empty).
2. `repair` fails for five new bases, already as a statement about graphs: five bases on a five-cycle.
-/

open scoped InnerProductSpace
open TriangleRules ThirtyContacts

namespace SevenAndThree.Examples

/-! ### 1 -/

theorem root : ∃ t : ℝ, 1 < t ∧ t ^ 3 + t ^ 2 - t - 2 = 0 := by
  have c : ContinuousOn (fun t : ℝ => t ^ 3 + t ^ 2 - t - 2) (Set.Icc 1 2) := by fun_prop
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc (by norm_num) c (show (0 : ℝ) ∈ Set.Icc _ _ by norm_num)
  refine ⟨t, lt_of_le_of_ne ht.1 fun k => ?_, e⟩
  subst k; norm_num at e

/-- Axes with the metric of the text. -/
theorem axes {t : ℝ} (ht : 1 < t) (e : t ^ 3 + t ^ 2 - t - 2 = 0) : Cubic (!₂[√t, 0, 0] : E) (!₂[0, √t, 0] : E) (!₂[0, 0, 1] : E) t 1 := by
  have t0 : 0 < t := by linarith
  have s := Real.mul_self_sqrt t0.le
  refine ⟨⟨t0, by nlinarith, one_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩, e⟩ <;> simp only [PiLp.inner_apply, Fin.sum_univ_three] <;> simp
  · linear_combination s - t * e
  · linarith

theorem coord_ne : ∀ i : Fin 21, (coord i).1 ≠ (0, 0, 0) ∨ (coord i).2.1 ≠ (0, 0, 0) ∨ (coord i).2.2 ≠ (0, 0, 0) := by decide +kernel
theorem separate : ∀ i j : Fin 21, i ≠ j → ∃ k : Fin 21, edge k i = true ∧ edge k j = false := by decide +kernel
theorem in_base : ∀ i : Fin 7, ∀ a b : Fin 3, num i a = num i b → a = b := by decide
theorem num_inj : ∀ i j : Fin 7, ∀ a b : Fin 3, num i a = num j b → i = j ∧ a = b := by decide +kernel

/-- **The seven bases exist.** -/
theorem exists_seven : ∃ (x : Fin 21 → E), RealRays x ∧ SevenContacts x num ∧ AsShown x num := by
  obtain ⟨t, ht, e⟩ := root
  have h := axes ht e
  set X : E := !₂[√t, 0, 0]; set Y : E := !₂[0, √t, 0]; set Z : E := !₂[0, 0, 1]
  let x : Fin 21 → E := fun i => pt X Y Z (ev t (coord i).1) (ev t (coord i).2.1) (ev t (coord i).2.2)
  have has : ∀ i, Has X Y Z t (x i) (coord i) := fun i => ⟨1, one_ne_zero, by rw [one_smul]⟩
  have inner : ∀ i j, ⟪x i, x j⟫_ℝ = 0 ↔ edge i j = true := fun i j => (Has.dot h (has i) (has j)).trans (edge_dot i j).symm
  have base : ∀ i a b, a ≠ b → ⟪x (num i a), x (num i b)⟫_ℝ = 0 := fun i a b ab => (inner _ _).2 ((edge_table i i a b).2 (Or.inl ⟨rfl, ab⟩))
  have shown' : AsShown x num := fun i j ij => (inner _ _).2 ((edge_table i j _ _).2 (Or.inr ⟨ij, rfl, rfl⟩))
  refine ⟨x, ⟨fun i => ?_, fun i j ij r k => ?_⟩, ⟨base, num_inj, fun i j ij => ⟨_, _, shown' i j ij⟩⟩, shown'⟩
  · refine h.axes.ne ?_
    rcases coord_ne i with k | k | k
    · exact Or.inl fun z => k (ev_zero e z)
    · exact Or.inr (Or.inl fun z => k (ev_zero e z))
    · exact Or.inr (Or.inr fun z => k (ev_zero e z))
  · obtain ⟨k', h1, h2⟩ := separate i j ij
    have := (inner k' i).2 h1
    have z : ⟪x k', x j⟫_ℝ = 0 := by rw [k, real_inner_smul_right, this, mul_zero]
    rw [inner, h2] at z; exact absurd z (by decide)

/-! ### 2 -/

/-- Rays `0, …, 4` in a five-cycle; `5 + i` is the third ray of the base on `i`, `i + 1`; the old ray `10 + i` is at a right angle to `5 + i`. -/
def ringEdges : List (Fin 15 × Fin 15) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 1), (6, 1), (6, 2), (7, 2), (7, 3), (8, 3), (8, 4), (9, 4), (9, 0), (5, 10), (6, 11), (7, 12), (8, 13), (9, 14)]

def ring : SimpleGraph (Fin 15) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ ringEdges ∨ (v, u) ∈ ringEdges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel ring.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ((u, v) ∈ ringEdges ∨ (v, u) ∈ ringEdges)))

def ringBases : Fin 5 → Finset (Fin 15) := ![{0, 1, 5}, {1, 2, 6}, {2, 3, 7}, {3, 4, 8}, {4, 0, 9}]
def ringOld : Set (Fin 15) := {v | 10 ≤ v.val}

theorem spoke : ∀ i : Fin 5, ring.Adj ⟨5 + i.val, by omega⟩ ⟨10 + i.val, by omega⟩ := by decide

/-- **Four cannot be replaced by five in `repair`**: all its other conditions hold here, but no selection with the old rays hits all five bases. -/
theorem five_fail : NoSquare ring ∧ (∀ i, ring.IsNClique 3 (ringBases i)) ∧ Function.Injective ringBases ∧ Independent ring ringOld ∧ Choice ring ringBases ringOld ![0, 1, 2, 3, 4] ∧
    ¬∃ S : Set (Fin 15), ringOld ⊆ S ∧ Independent ring S ∧ ∀ i, ∃ v ∈ ringBases i, v ∈ S := by
  refine ⟨by unfold NoSquare; decide +kernel, fun i => ?_, by decide, ?_, ⟨by decide, ?_, by decide +kernel⟩, ?_⟩
  · rw [SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff]; revert i; simp only [Set.Pairwise, Finset.mem_coe]; decide +kernel
  · have : ∀ v : Fin 15, 10 ≤ v.val → ∀ w : Fin 15, 10 ≤ w.val → ¬ring.Adj v w := by decide +kernel
    exact this
  · have : ∀ i : Fin 5, ∀ o : Fin 15, 10 ≤ o.val → ¬ring.Adj ((![0, 1, 2, 3, 4] : Fin 5 → Fin 15) i) o := by decide +kernel
    exact this
  · rintro ⟨S, h1, h2, h3⟩
    have n : ∀ i : Fin 5, (⟨5 + i.val, by omega⟩ : Fin 15) ∉ S := fun i k => h2 _ k ⟨10 + i.val, by omega⟩ (h1 (by change 10 ≤ 10 + i.val; omega)) (spoke i)
    have a := h3 0; have b := h3 1; have c := h3 2; have d := h3 3; have e := h3 4
    have n0 : (5 : Fin 15) ∉ S := n 0; have n1 : (6 : Fin 15) ∉ S := n 1; have n2 : (7 : Fin 15) ∉ S := n 2; have n3 : (8 : Fin 15) ∉ S := n 3; have n4 : (9 : Fin 15) ∉ S := n 4
    simp only [ringBases, Matrix.cons_val, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left] at a b c d e
    have p01 : ¬(0 ∈ S ∧ 1 ∈ S) := fun k => h2 0 k.1 1 k.2 (by decide)
    have p12 : ¬(1 ∈ S ∧ 2 ∈ S) := fun k => h2 1 k.1 2 k.2 (by decide)
    have p23 : ¬(2 ∈ S ∧ 3 ∈ S) := fun k => h2 2 k.1 3 k.2 (by decide)
    have p34 : ¬(3 ∈ S ∧ 4 ∈ S) := fun k => h2 3 k.1 4 k.2 (by decide)
    have p40 : ¬(4 ∈ S ∧ 0 ∈ S) := fun k => h2 4 k.1 0 k.2 (by decide)
    simp only [n0, n1, n2, n3, n4, or_false] at a b c d e
    clear h1 h2 h3 n n0 n1 n2 n3 n4
    rcases a with a | a
    · have b := b.resolve_left fun k => p01 ⟨a, k⟩
      have d := d.resolve_right fun k => p40 ⟨k, a⟩
      exact p23 ⟨b, d⟩
    · have e := e.resolve_right fun k => p01 ⟨k, a⟩
      have c := c.resolve_left fun k => p12 ⟨a, k⟩
      exact p34 ⟨c, e⟩
