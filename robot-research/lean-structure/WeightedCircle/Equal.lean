import WeightedCircle.Main

/-!
# The bound by equal gaps (077f, end of section 2)
-/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical

namespace WeightedCircle

open TriangleRules (E)
open Independent Polygon

variable {V : Type} [Fintype V] {ψ : ℕ → ℝ} {n r : ℕ}

/-- **`f` is concave** on `[0, π]`. -/
theorem ft_concave : ConcaveOn ℝ (Icc 0 Real.pi) ft := by
  have hπ := Real.pi_pos
  have e : ∀ t ∈ Icc 0 Real.pi, ft t = 2 / Real.pi * ∫ s in (0:ℝ)..(t / 2), gg s := fun t ht => by
    rw [int_gg (by linarith [ht.1]) (by linarith [ht.2])]; rfl
  have d : ∀ t : ℝ, HasDerivAt (fun t => 2 / Real.pi * ∫ s in (0:ℝ)..(t / 2), gg s) (2 / Real.pi * (gg (t / 2) * (1 / 2))) t := by
    intro t
    have h := intervalIntegral.integral_hasDerivAt_right (gg_cont.intervalIntegrable 0 (t / 2)) (gg_cont.stronglyMeasurableAtFilter _ _) gg_cont.continuousAt
    exact (h.comp t ((hasDerivAt_id t).div_const 2)).const_mul _
  refine ConcaveOn.congr ?_ fun t ht => (e t ht).symm
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) (fun t _ => (d t).continuousAt.continuousWithinAt)
    (fun t _ => (d t).differentiableAt.differentiableWithinAt) ?_
  intro s hs t ht st
  rw [interior_Icc] at hs ht
  rw [(d s).deriv, (d t).deriv]
  have := gg_mono (abs_cos_le (s := s / 2) (y := t / 2) (by linarith [hs.1]) (by linarith) (by linarith [ht.2, hs.2]))
  gcongr

/-- **`L ≤ n f (min (r, n) π / n)`.** -/
theorem loss_equal (T : n ≠ 0 → Turn ψ n) (r : ℕ) : loss ψ n r ≤ n * ft ((min r n : ℕ) * Real.pi / n) := by
  by_cases n0 : n = 0
  · subst n0; simp [loss]
  have T := T n0
  have np : (0:ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero n0)
  unfold loss
  set m := min r n with hm
  have mn : m ≤ n := min_le_right _ _
  have tot : ∑ i ∈ Finset.range n, (ψ (i + m) - ψ i) = m * Real.pi := by
    have : ∀ m : ℕ, ∑ i ∈ Finset.range n, (ψ (i + m) - ψ i) = m * Real.pi := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 : ∑ i ∈ Finset.range n, (ψ (i + (m + 1)) - ψ (i + m)) = Real.pi := by
          have := Finset.sum_range_sub (fun i => ψ (i + m)) n
          simp only [show ∀ i, i + 1 + m = i + (m + 1) from fun i => by ring] at this
          rw [this, show n + m = 0 + m + n by ring, T.turn]; ring
        have h2 : ∑ i ∈ Finset.range n, (ψ (i + (m + 1)) - ψ i) = ∑ i ∈ Finset.range n, (ψ (i + (m + 1)) - ψ (i + m)) + ∑ i ∈ Finset.range n, (ψ (i + m) - ψ i) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [h2, h1, ih]; push_cast; ring
    exact this m
  have J := ft_concave.le_map_sum (t := Finset.range n) (w := fun _ => 1 / (n:ℝ)) (p := fun i => ψ (i + m) - ψ i) (fun _ _ => by positivity)
    (by simp [np.ne']) fun i _ => ⟨by linarith [T.mono (show i ≤ i + m by omega)], by linarith [T.mono (show i + m ≤ i + n by omega), T.turn i]⟩
  simp only [smul_eq_mul] at J
  rw [← Finset.mul_sum, ← Finset.mul_sum, tot, show 1 / (n:ℝ) * (m * Real.pi) = m * Real.pi / n by ring] at J
  rw [one_div, inv_mul_le_iff₀ np] at J
  exact J

/-- **Without the lists**: a set without a right angle of weight at least `∑ (w v - n v f (min (w v, n v) π / n v))`, `n v = ∑ min (w v, w y)` over the
neighbours `y` of `v`. -/
theorem weighted_circle_equal (x : V → E) (h0 : ∀ v, x v ≠ 0) (w : V → ℕ) :
    ∃ S : Finset V, Indep x S ∧
      ∑ v, ((w v : ℝ) - len x w v * ft ((min (w v) (len x w v) : ℕ) * Real.pi / len x w v)) ≤ ∑ v ∈ S, (w v : ℝ) := by
  choose b c ψ σ C using exists_list x h0 w
  obtain ⟨S, iS, hS⟩ := weighted_circle x h0 w b c ψ σ C
  exact ⟨S, iS, (Finset.sum_le_sum fun v _ => sub_le_sub_left (loss_equal (C v).turn _) _).trans hS⟩

end WeightedCircle
