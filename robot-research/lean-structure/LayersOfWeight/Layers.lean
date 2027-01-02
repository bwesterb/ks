import LayersOfWeight.Curve
import FifteenOff.Weights

/-!
# From circles to layers (math-model 107zh, section 1)

The statements are in terms of `edges x P`, the number of the right angles between the rays of `P`.
-/

open scoped InnerProductSpace
open TriangleRules Finset FifteenOff WeightedCircle
open Classical

namespace LayersOfWeight

variable {V : Type} [Fintype V] {x : V → E} {w : V → ℕ}

/-- The number of the right angles between the rays of `P`. -/
noncomputable def edges (x : V → E) (P : Finset V) : ℕ := SeventyTwo.angles fun v : P => x v

omit [Fintype V] in
theorem ord_edges (x : V → E) (P : Finset V) : ord x P = 2 * edges x P := by
  have s := (orthGraph fun v : P => x v).sum_degrees_eq_twice_card_edges
  have e : ord x P = ∑ v, (orthGraph fun v : P => x v).degree v := by
    unfold ord; rw [← sum_coe_sort P]
    refine sum_congr rfl fun a _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine card_bij' (fun b hb => ⟨b, (mem_filter.1 hb).1⟩) (fun b _ => b.1) (fun b hb => ?_) (fun b hb => ?_) (fun _ _ => rfl) fun _ _ => rfl
    · rw [SimpleGraph.mem_neighborFinset]
      have := (mem_filter.1 hb).2
      exact ⟨fun e => this.1 (congrArg Subtype.val e), this.2⟩
    · rw [SimpleGraph.mem_neighborFinset] at hb
      exact mem_filter.2 ⟨b.2, fun e => hb.1 (Subtype.ext e), hb.2⟩
  rw [e, s]; rfl

/-- **The layer `j`**: the rays of weight more than `j` (`X_(j+1)` of the text). -/
noncomputable def layer (w : V → ℕ) (j : ℕ) : Finset V := {v | j < w v}

theorem layers_total {N : ℕ} (hN : ∀ v, w v ≤ N) : ∑ j ∈ range N, #(layer w j) = ∑ v, w v := by
  simp only [layer, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← card_filter, show (range N).filter (fun j => j < w v) = range (w v) by
    ext j; simp only [mem_filter, mem_range]; have := hN v; omega, card_range]

/-- **(2)**: `∑ n v = 2 ∑ e (X_j)`. -/
theorem layers_pairs (h0 : ∀ v, x v ≠ 0) {N : ℕ} (hN : ∀ v, w v ≤ N) : ∑ v, len x w v = 2 * ∑ j ∈ range N, edges x (layer w j) := by
  rw [mul_sum, ← sum_congr rfl fun j _ => ord_edges x (layer w j)]
  have e : ∀ j, ord x (layer w j) = ∑ v, ∑ y ∈ nbrs x v, if j < w v ∧ j < w y then 1 else 0 := by
    intro j
    unfold ord layer
    rw [sum_filter]
    refine sum_congr rfl fun v _ => ?_
    split_ifs with h
    · rw [card_filter, sum_filter, nbrs, sum_filter]
      refine sum_congr rfl fun y _ => ?_
      by_cases o : ⟪x v, x y⟫_ℝ = 0
      · have : v ≠ y := by rintro rfl; exact h0 v (inner_self_eq_zero.1 o)
        simp [h, o, this]
      · simp [o]
    · simp [h]
  rw [sum_congr rfl fun j _ => e j, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  unfold len
  refine sum_congr rfl fun y _ => ?_
  rw [← card_filter, show (range N).filter (fun j => j < w v ∧ j < w y) = range (min (w v) (w y)) by
    ext j; simp only [mem_filter, mem_range]; have := hN v; omega, card_range]

theorem one_term (x : V → E) (w : V → ℕ) (v : V) (h : 0 < w v) :
    (w v : ℝ) * pp (len x w v / w v) = (w v : ℝ) - len x w v * Independent.ft ((min (w v) (len x w v) : ℕ) * Real.pi / len x w v) := by
  have h' : (0:ℝ) < w v := Nat.cast_pos.2 h
  unfold pp
  rcases le_or_gt (w v) (len x w v) with k | k
  · have k' : (w v : ℝ) ≤ len x w v := Nat.cast_le.2 k
    rw [ite_eq_left ((one_le_div h').2 k'), min_eq_left k, show Real.pi / (len x w v / w v : ℝ) = w v * Real.pi / len x w v by
      have : (len x w v : ℝ) ≠ 0 := by linarith
      field_simp]
    field_simp
  · have k' : (len x w v : ℝ) < w v := Nat.cast_lt.2 k
    rw [ite_eq_right (not_le.2 ((div_lt_one h').2 k')), min_eq_right k.le]
    rcases Nat.eq_zero_or_pos (len x w v) with z | z
    · rw [z]; simp
    · have z' : (0:ℝ) < len x w v := Nat.cast_pos.2 z
      rw [show (len x w v : ℝ) * Real.pi / len x w v = Real.pi by field_simp, ft_pi]; field_simp

/-- **(1), first inequality**: an independent set of weight at least `∑ w v p (n v / w v)`. -/
theorem first (h0 : ∀ v, x v ≠ 0) (w : V → ℕ) : ∃ S, FifteenOff.Indep x S ∧ ∑ v, (w v : ℝ) * pp (len x w v / w v) ≤ ∑ v ∈ S, (w v : ℝ) := by
  obtain ⟨S, iS, hS⟩ := weighted_circle_equal x h0 w
  refine ⟨S, iS, le_trans (le_of_eq (sum_congr rfl fun v _ => ?_)) hS⟩
  rcases Nat.eq_zero_or_pos (w v) with z | z
  · have : len x w v = 0 := by unfold len; rw [z]; simp
    rw [this, z]; simp
  · exact one_term x w v z

/-- **(1), second inequality** (Jensen). -/
theorem second (x : V → E) (w : V → ℕ) (hW : 0 < ∑ v, w v) :
    ((∑ v, w v : ℕ) : ℝ) * pp ((∑ v, len x w v : ℕ) / (∑ v, w v : ℕ)) ≤ ∑ v, (w v : ℝ) * pp (len x w v / w v) := by
  have W0 : (0:ℝ) < (∑ v, w v : ℕ) := Nat.cast_pos.2 hW
  obtain ⟨A, B, -, e, h⟩ := support (d := ((∑ v, len x w v : ℕ) : ℝ) / (∑ v, w v : ℕ)) (by positivity)
  rw [e]
  have t : ∀ v, A * w v - B * len x w v ≤ (w v : ℝ) * pp (len x w v / w v) := by
    intro v
    rcases Nat.eq_zero_or_pos (w v) with z | z
    · have : len x w v = 0 := by unfold len; rw [z]; simp
      rw [this, z]; simp
    · have h' : (0:ℝ) < w v := Nat.cast_pos.2 z
      have := mul_le_mul_of_nonneg_left (h (len x w v / w v) (by positivity)) h'.le
      refine le_trans (le_of_eq ?_) this
      field_simp
  refine le_trans (le_of_eq ?_) (sum_le_sum fun v _ => t v)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum]
  field_simp

/-- **The layer bound**: with `m` right angles counted over the layers, an independent set of weight at least `W p (2 m / W)`. -/
theorem layer_bound (h0 : ∀ v, x v ≠ 0) (w : V → ℕ) (hW : 0 < ∑ v, w v) {N : ℕ} (hN : ∀ v, w v ≤ N) :
    ∃ S, FifteenOff.Indep x S ∧ ((∑ v, w v : ℕ) : ℝ) * pp ((2 * ∑ j ∈ range N, edges x (layer w j) : ℕ) / (∑ v, w v : ℕ)) ≤ ∑ v ∈ S, (w v : ℝ) := by
  obtain ⟨S, iS, hS⟩ := first h0 w
  have := second x w hW
  rw [layers_pairs h0 hN] at this
  exact ⟨S, iS, this.trans hS⟩

end LayersOfWeight
