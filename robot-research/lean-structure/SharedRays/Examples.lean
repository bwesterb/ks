import SharedRays.Main

/-! # Controls -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SevenApart

namespace SharedRays

/-- Thirty integer vectors: six centres (0 to 5) and the other rays of two bases through each. -/
def co : Fin 30 → Fin 3 → ℤ := ![![0, 0, 1], ![0, 1, -2], ![0, 1, -1], ![0, 1, 2], ![1, -2, 2], ![1, -1, -2], ![0, 1, 0], ![1, 0, 0], ![1, -1, 0], ![1, 1, 0], ![1, -2, -1], ![5, 2, 1], ![1, 2, 1], ![5, -2, -1], ![1, -1, -1], ![2, 1, 1], ![1, 1, 1], ![2, -1, -1], ![1, -2, 1], ![5, 2, -1], ![1, 2, -1], ![5, -2, 1], ![0, 1, 1], ![4, 1, -1], ![2, 0, -1], ![2, 5, 4], ![0, 2, -1], ![5, 1, 2], ![2, 0, 1], ![1, 5, -2]]

/-- The twelve bases. -/
def exF : Finset (Finset (Fin 30)) := {{0, 6, 7}, {0, 8, 9}, {1, 10, 11}, {1, 12, 13}, {2, 14, 15}, {2, 16, 17}, {3, 18, 19}, {3, 20, 21}, {4, 22, 23}, {4, 24, 25}, {5, 26, 27}, {5, 28, 29}}

noncomputable def ex (i : Fin 30) : E := !₂[((co i 0 : ℤ) : ℝ), ((co i 1 : ℤ) : ℝ), ((co i 2 : ℤ) : ℝ)]

def dot (i j : Fin 30) : ℤ := co i 0 * co j 0 + co i 1 * co j 1 + co i 2 * co j 2

theorem ex_inner (i j : Fin 30) : ⟪ex i, ex j⟫_ℝ = (dot i j : ℝ) := by
  simp [ex, dot, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem ex_rays : IsRays ex where
  ne_zero i h := by
    have h1 := ex_inner i i
    rw [h, inner_zero_left] at h1
    have h2 : ∀ i, dot i i ≠ 0 := by decide +kernel
    exact h2 i (by exact_mod_cast h1.symm)
  not_parallel i j n r h := by
    have cs : ∀ i j, i ≠ j → dot i j ^ 2 ≠ dot i i * dot j j := by decide +kernel
    apply cs i j n
    have h1 := ex_inner i j
    have h2 := ex_inner j j
    have h3 := ex_inner i i
    rw [h, real_inner_smul_right, h3] at h1
    rw [h, real_inner_smul_right, real_inner_smul_left, h3] at h2
    have : ((dot i j : ℤ) : ℝ) ^ 2 = (dot i i : ℝ) * (dot j j : ℝ) := by rw [← h1, ← h2]; ring
    exact_mod_cast this

theorem ex_base : ∀ t ∈ exF, IsBase ex t := by
  intro t ht
  have h1 : ∀ t ∈ exF, t.card = 3 ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → dot a b = 0 := by
    intro t ht
    simp only [exF, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  refine ⟨fun a ha b hb n => ⟨n, ?_⟩, (h1 t ht).1⟩
  rw [ex_inner, (h1 t ht).2 a ha b hb n]; norm_num

theorem ex_mult (v : Fin 30) : mult exF v = (exF.filter fun t => v ∈ t).card := by unfold mult; congr

/-- The six centres. -/
def centres : Finset (Fin 30) := {0, 1, 2, 3, 4, 5}

/-- **A violation without a witness of at most five rays** (against "A violation has a witness of at most five shared
rays" in the text).  Twelve bases of thirty distinct rays; the six centres are shared, no two at a right angle, and have
weight `6 > 12 - 7`.  But every selection of at most five rays has weight at most `12 - 7`.  (The list has a colouring.) -/
theorem six_needed : IsRays ex ∧ (∀ t ∈ exF, IsBase ex t) ∧ exF.card = 12 ∧ Sel ex centres ∧ (∀ s ∈ centres, 2 ≤ mult exF s) ∧
    exF.card < ∑ s ∈ centres, (mult exF s - 1) + 7 ∧
    ∀ R : Finset (Fin 30), R.card ≤ 5 → ∑ s ∈ R, (mult exF s - 1) + 7 ≤ exF.card := by
  have c12 : exF.card = 12 := by decide +kernel
  have m2 : ∀ s ∈ centres, mult exF s = 2 := by
    intro s hs; rw [ex_mult]; revert s; decide +kernel
  have le : ∀ v, mult exF v ≤ 2 := by intro v; rw [ex_mult]; revert v; decide +kernel
  refine ⟨ex_rays, ex_base, c12, ?_, fun s hs => (m2 s hs).ge, ?_, fun R hR => ?_⟩
  · intro a ha b hb n e
    rw [ex_inner] at e
    have : ∀ a ∈ centres, ∀ b ∈ centres, a ≠ b → dot a b ≠ 0 := by decide +kernel
    exact this a ha b hb n (by exact_mod_cast e)
  · rw [Finset.sum_congr rfl fun s hs => by rw [m2 s hs], c12]; decide +kernel
  · have : ∑ s ∈ R, (mult exF s - 1) ≤ R.card := by
      rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun s _ => by have := le s; omega
    omega

/-- **Uncolourable is needed** in the bound: the same list. -/
theorem uncol_needed : ∃ S, Sel ex S ∧ ¬∑ s ∈ S, (mult exF s - 1) + 7 ≤ exF.card :=
  ⟨centres, six_needed.2.2.2.1, not_le.2 six_needed.2.2.2.2.2.1⟩

end SharedRays
