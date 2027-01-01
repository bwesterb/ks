import EveryRay.Main
import EveryRay.Gap

/-! # Controls -/

open scoped InnerProductSpace
open Classical

namespace EveryRay

open TriangleRules

/-- Six rays: the axes and three rays of the plane `z = 0`, pairwise more than 45 degrees apart. -/
def co : Fin 6 → Fin 3 → ℚ := ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0], ![3/5, 4/5, 0], ![-5/13, 12/13, 0], ![24/25, -7/25, 0]]

noncomputable def six (i : Fin 6) : E := !₂[((co i 0 : ℚ) : ℝ), ((co i 1 : ℚ) : ℝ), ((co i 2 : ℚ) : ℝ)]

def dot (i j : Fin 6) : ℚ := co i 0 * co j 0 + co i 1 * co j 1 + co i 2 * co j 2

theorem six_inner (i j : Fin 6) : ⟪six i, six j⟫_ℝ = (dot i j : ℝ) := by
  simp [six, dot, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem six_adj (i j : Fin 6) : (orthGraph six).Adj i j ↔ i ≠ j ∧ dot i j = 0 := by
  rw [orthGraph_adj, six_inner]; norm_cast

theorem six_rays : IsRays six where
  unit i := by
    have : ‖six i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, six_inner]
      have : dot i i = 1 := by revert i; decide +kernel
      rw [this]; norm_num
    nlinarith [norm_nonneg (six i)]
  not_parallel i j n r h := by
    have self : ∀ i, dot i i = 1 := by decide +kernel
    have lt : ∀ i j, i ≠ j → dot i j ^ 2 < 1 := by decide +kernel
    have h1 := six_inner i j
    have h2 := six_inner j j
    have h3 := six_inner i i
    rw [self] at h2 h3
    rw [h, real_inner_smul_right, h3] at h1
    rw [h, real_inner_smul_right, real_inner_smul_left, h3] at h2
    have h4 := lt i j n
    have h5 : ((dot i j : ℚ) : ℝ) ^ 2 < 1 := by exact_mod_cast h4
    rw [← h1] at h5
    push_cast at h2 h5
    nlinarith

theorem extra_iff {V : Type} [Fintype V] {x : V → E} {u y : V} :
    y ∈ extra x u ↔ (orthGraph x).Adj u y ∧ ∀ z, (orthGraph x).Adj u z → ¬(orthGraph x).Adj y z := by
  rw [mem_extra]
  refine ⟨fun h => ⟨h.1, fun z uz yz => h.2 _ (base_mem h.1 uz yz) (by simp)⟩, fun h => ⟨h.1, fun B hB yB => ?_⟩⟩
  obtain ⟨q, q', rfl, a, b, c⟩ := base_eq hB
  simp only [Finset.mem_insert, Finset.mem_singleton] at yB
  rcases yB with rfl | rfl | rfl
  · exact h.1.ne rfl
  · exact h.2 _ b c
  · exact h.2 _ a c.symm

theorem of_closePairs {V : Type} [Fintype V] {x : V → E} {u : V} {s : Finset V} (h : s ∈ closePairs x u) :
    s ∈ (extra x u).powersetCard 2 ∧ ∀ y ∈ s, ∀ z ∈ s, Close x y z := Finset.mem_filter.1 h

theorem of_ties {V : Type} [Fintype V] {x : V → E} {u : V} {q : V × Finset V} (h : q ∈ ties x u) :
    q ∈ extra x u ×ˢ basesAt x u ∧ ∀ z ∈ q.2, z ≠ u → ⟪x q.1, x z⟫_ℝ ^ 2 = 1 / 2 := Finset.mem_filter.1 h

theorem six_extra : extra six 0 = {3, 4, 5} := by
  ext y
  rw [extra_iff]
  simp only [six_adj, Finset.mem_insert, Finset.mem_singleton]
  revert y; decide +kernel

theorem six_base : basesAt six 0 = {{0, 1, 2}} := by
  ext B
  rw [Finset.mem_singleton]
  constructor
  · intro hB
    obtain ⟨q, q', rfl, a, b, c⟩ := base_eq hB
    rw [six_adj] at a b c
    have : ∀ q q' : Fin 6, (0 ≠ q ∧ dot 0 q = 0) → (0 ≠ q' ∧ dot 0 q' = 0) → (q ≠ q' ∧ dot q q' = 0) →
      (q = 1 ∧ q' = 2) ∨ (q = 2 ∧ q' = 1) := by decide +kernel
    rcases this q q' a b c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · ext; simp
    · ext; simp; tauto
  · rintro rfl
    convert base_mem ((six_adj 0 1).2 (by decide +kernel)) ((six_adj 0 2).2 (by decide +kernel)) ((six_adj 1 2).2 (by decide +kernel))

theorem six_close : closePairs six 0 = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun s hs => ?_
  obtain ⟨hs, hc⟩ := of_closePairs hs
  rw [six_extra] at hs
  obtain ⟨hs, h2⟩ := Finset.mem_powersetCard.1 hs
  obtain ⟨a, b, n, rfl⟩ := Finset.card_eq_two.1 h2
  have h3 := hc a (by simp) b (by simp)
  unfold Close at h3
  rw [six_inner] at h3
  have : ∀ a ∈ ({3, 4, 5} : Finset (Fin 6)), ∀ b ∈ ({3, 4, 5} : Finset (Fin 6)), a ≠ b → dot a b ^ 2 < 1 / 2 := by decide +kernel
  have h4 := this a (hs (by simp)) b (hs (by simp)) n
  have h5 : ((dot a b : ℚ) : ℝ) ^ 2 < 1 / 2 := by
    have : ((dot a b ^ 2 : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.2 h4
    push_cast at this; exact this
  linarith

/-- **Exceptional rays exist**: ray 0 is one (one base, three extra neighbours, no two within 45 degrees). -/
theorem six_exceptional : Exceptional six 0 := by
  refine ⟨by rw [six_base]; rfl, ?_, ?_, ?_, ?_⟩
  · rw [six_extra]; decide
  · rw [six_extra]; decide
  · rw [six_extra, six_close]; decide
  · simp [six_close]

/-- **The term `-2D` is needed**: at this ray the sum (3) is less than `4d - 12`. -/
theorem six_short : ((∑ p ∈ nb six 0, arm six p 0 : ℕ) : ℤ) < 4 * (nb six 0).card - 12 := by
  rw [six_rays.surplus_eq, six_rays.surplus_exceptional six_exceptional]
  have : ties six 0 = ∅ := by
    refine Finset.eq_empty_of_forall_notMem ?_
    rintro ⟨y, B⟩ hq
    obtain ⟨hq, hc⟩ := of_ties hq
    rw [Finset.mem_product, six_extra, six_base, Finset.mem_singleton] at hq
    obtain ⟨hy, rfl⟩ := hq
    have h1 := hc 1 (by simp) (by decide)
    rw [six_inner] at h1
    have : ∀ y ∈ ({3, 4, 5} : Finset (Fin 6)), dot y 1 ^ 2 ≠ 1 / 2 := by decide +kernel
    have h2 : ((dot y 1 ^ 2 : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by push_cast; exact h1
    exact this y hy (Rat.cast_injective h2)
  rw [this]; simp

/-- The rays of one basis. -/
noncomputable def three (i : Fin 3) : E := six ⟨i, by omega⟩

/-- The hypotheses of the main theorem can be met: one basis, `a = 1`. -/
theorem three_ok : IsRays three ∧ Covered three ∧ ∀ S, Indep three S → S.card ≤ 1 := by
  have adj : ∀ i j : Fin 3, i ≠ j → (orthGraph three).Adj i j := by
    intro i j n
    refine ⟨n, ?_⟩
    have := (six_adj ⟨i, by omega⟩ ⟨j, by omega⟩).2 (by revert i j; decide +kernel)
    exact this.2
  refine ⟨⟨fun i => six_rays.unit _, fun i j n r => six_rays.not_parallel _ _ (by simpa [Fin.ext_iff] using n) r⟩, ?_, ?_⟩
  · intro v
    refine ⟨{0, 1, 2}, ?_, by revert v; decide⟩
    convert (mem_basesAt.1 (base_mem (adj 0 1 (by decide)) (adj 0 2 (by decide)) (adj 1 2 (by decide)))).1
  · intro S hS
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra n
    exact hS a ha b hb (adj a b n)

end EveryRay
