import ModularRank.Main
import EvenBases.Examples

/-!
# Controls

1. `family_met`: a list with every ray in two bases on 27 real rays: the hypotheses of `densityTwo` and `sparseIdentities` can be met.  It is dependent over ℝ (`dependent`), so `Indep` is a real condition.
2. `one_base`: `fiveLess` is false without "every ray in at least two bases".
3. `diagonals`: four different lines with `Σ P = (4/3) I`: in `sparseIdentities` the number `a` must be an integer.
4. `two_possible`: two different choices of `a` do occur, so `twoChoices` is sharp.
5. `seven_attained`: the average 2/3 at `p = 7` is attained.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays)

namespace ModularRank.Examples

open EvenBases

theorem family_met : ∃ (x : Label → E) (T : Finset (Finset Label)), RealRays x ∧ Bases x T ∧ T.Nonempty ∧ (used T).card = 27 ∧ ∀ v ∈ used T, 2 ≤ mult T v := by
  obtain ⟨x, hx, h, c, m, -⟩ := EvenBases.Examples.exists_family
  exact ⟨x, eighteen, hx, h.base, h.nonempty, c, fun v _ => (m v).ge⟩

/-- The difference of the two partitions into nine bases is a real relation: the coefficients are 1 and -1, as `EqualAbs` says. -/
theorem dependent : ¬Indep ℝ eighteen := fun h => by
  have key : ∀ v, rel eighteen (fun t => if t ∈ (univ.image U) then (1 : ℤ) else -1) v = 0 := by decide +kernel
  have := h (fun t => ((if t ∈ (univ.image U) then (1 : ℤ) else -1 : ℤ) : ℝ)) (fun v => by rw [← rel_cast, key, Int.cast_zero]) (U 0) (EvenBases.U_mem 0)
  rw [ite_eq_left (mem_image_of_mem _ (mem_univ _))] at this; simp at this

/-- The three axes. -/
noncomputable def ax (i : Fin 3) : E := EuclideanSpace.single i 1

theorem ax_inner (i j : Fin 3) : ⟪ax i, ax j⟫_ℝ = if i = j then 1 else 0 := by
  rw [ax, ax, EuclideanSpace.inner_single_left]; simp [Pi.single_apply]

theorem ax_rays : RealRays ax := by
  refine ⟨fun v k => ?_, fun v w vw r e => ?_⟩
  · have := ax_inner v v; rw [k] at this; simp at this
  · have := ax_inner w w; nth_rw 1 [e] at this; rw [real_inner_smul_left, ax_inner, ite_eq_right vw] at this; simp at this

theorem ax_adj {i j : Fin 3} (h : i ≠ j) : (orthGraph ax).Adj i j := ⟨h, by rw [ax_inner, ite_eq_right h]⟩

theorem one_base : ∃ (x : Fin 3 → E) (T : Finset (Finset (Fin 3))), RealRays x ∧ Bases x T ∧ T.Nonempty ∧ Indep ℝ T ∧ ¬T.card + 5 ≤ (used T).card := by
  refine ⟨ax, {univ}, ax_rays, fun t ht => ?_, singleton_nonempty _, fun c hc t ht => ?_, by decide⟩
  · rw [mem_singleton] at ht; subst ht
    exact ⟨fun i _ j _ ij => ax_adj ij, rfl⟩
  · rw [mem_singleton] at ht; subst ht
    have := hc 0
    rwa [rel, show ({univ} : Finset (Finset (Fin 3))).filter (fun t => (0 : Fin 3) ∈ t) = {univ} by decide, sum_singleton] at this

/-- The four diagonals of a cube. -/
noncomputable def diag : Fin 4 → E := ![!₂[1, 1, 1], !₂[1, 1, -1], !₂[1, -1, 1], !₂[-1, 1, 1]]

theorem diagonals : FrameIdentity diag univ (fun _ => 1) (4 / 3) ∧ ∀ i j, i ≠ j → ⟪diag i, diag j⟫_ℝ ≠ 0 := by
  have n : ∀ i, ‖diag i‖ ^ 2 = 3 := fun i => by
    rw [← real_inner_self_eq_norm_sq, inner_eq]; fin_cases i <;> simp [diag] <;> norm_num
  refine ⟨fun w w' => ?_, fun i j ij => ?_⟩
  · simp only [n, Fin.sum_univ_four, inner_eq]
    simp [diag]; ring
  · rw [inner_eq]; fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | (simp [diag]; try norm_num)

/-- Two different `a` for the same `x`, `y`, `z`: all rays on the axes. -/
theorem two_possible : ∃ (x : Fin 3 → E) (p q r : Fin 3) (a b c : Fin 2 → Fin 3), RealRays x ∧ p ≠ q ∧ p ≠ r ∧ Function.Injective a ∧
    ∀ i, ((orthGraph x).Adj (a i) (b i) ∧ (orthGraph x).Adj (a i) (c i) ∧ (orthGraph x).Adj (b i) (c i)) ∧ (orthGraph x).Adj (a i) p ∧ (orthGraph x).Adj (b i) q ∧ (orthGraph x).Adj (c i) r := by
  refine ⟨ax, 2, 1, 0, ![0, 1], ![2, 0], ![1, 2], ax_rays, by decide, by decide, by decide, fun i => ?_⟩
  have all : ∀ i : Fin 2, ((![0, 1] : Fin 2 → Fin 3) i ≠ (![2, 0] : Fin 2 → Fin 3) i ∧ (![0, 1] : Fin 2 → Fin 3) i ≠ (![1, 2] : Fin 2 → Fin 3) i ∧ (![2, 0] : Fin 2 → Fin 3) i ≠ (![1, 2] : Fin 2 → Fin 3) i) ∧
      (![0, 1] : Fin 2 → Fin 3) i ≠ 2 ∧ (![2, 0] : Fin 2 → Fin 3) i ≠ 1 ∧ (![1, 2] : Fin 2 → Fin 3) i ≠ 0 := by decide
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := all i
  exact ⟨⟨ax_adj h1, ax_adj h2, ax_adj h3⟩, ax_adj h4, ax_adj h5, ax_adj h6⟩

/-- `1 + 1 + 5 = 7`: two of three pairs of scalars give `|u| = 1`; the sum is `4 N / 3 = 4`. -/
theorem seven_attained : ∑ l : ZMod 7, |Lifts.X (l * 1) + Lifts.X (l * 1) + Lifts.X (l * 5)| = 7 * 4 := by decide +kernel

end ModularRank.Examples
