import EighteenActive.Nonflat
import FrameForest.Main

/-! # Main theorems, part B (math-model 034c): `FrameForest.main_few` without flatness

`Gen G S v` (from `FrameForest`): `v` is obtained from `S` by repeatedly taking the common perpendicular
of two different rays that are already there.  `k G v`: the number of bases through `v`.  No hypothesis
about an enumeration. -/

open scoped InnerProductSpace
open Classical TriangleRules FrameForest

namespace EighteenActive

variable {V : Type} [Fintype V] {x : V → E}

/-- There are a base `a, b, c` and a set `S` of at most `n - 20` rays, none at a right angle to `a`, `b` or
`c`, such that every ray is obtained from `a, b, c` and `S` by repeatedly taking the common
perpendicular of two different rays. -/
def FewStarts (x : V → E) : Prop :=
  ∃ a b c : V, ⟪x a, x b⟫_ℝ = 0 ∧ ⟪x a, x c⟫_ℝ = 0 ∧ ⟪x b, x c⟫_ℝ = 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ∃ S : Finset V, S.card + 20 ≤ Fintype.card V ∧
      (∀ v ∈ S, ⟪x a, x v⟫_ℝ ≠ 0 ∧ ⟪x b, x v⟫_ℝ ≠ 0 ∧ ⟪x c, x v⟫_ℝ ≠ 0) ∧
      ∀ v, Gen (orthGraph x) ({a, b, c} ∪ S) v

lemma fewStarts_of (h : ∃ b, IsFrame (orthGraph x) b ∧ Good20 x b) : FewStarts x := by
  obtain ⟨b, hb, S, h1, h2, h3⟩ := h
  refine ⟨b 0, b 1, b 2, (hb _ _ (by decide)).2, (hb _ _ (by decide)).2, (hb _ _ (by decide)).2,
    hb.inj.ne (by decide), hb.inj.ne (by decide), hb.inj.ne (by decide), S, h2, fun v hv => ?_, fun v => ?_⟩
  · have := (inner_iff hb).1 (h1 v hv); exact ⟨this 0, this 1, this 2⟩
  · have e : Set.range b = {b 0, b 1, b 2} := by
      ext v; simp [Fin.exists_fin_succ, eq_comm]
    rw [← e]; exact h3 v

/-- **Nonflat structures** (math-model 034c), for a ray-critical *list*: `H` are listed right angles, `T`
listed bases, without colouring, and every ray is needed for the list (`SevenStarts.RayCritical`).
Multiplicities and the number of bases count all bases of the rays, listed or not.  At least 29 rays, 11,
12 or 13 bases, some ray in three or more. -/
theorem nonflat_few {H : SimpleGraph V} {T : Finset (Finset V)} (hx : BowTies.IsRays x)
    (hH : H ≤ orthGraph x) (hc : SevenStarts.RayCritical H T) (h3 : ∃ v, 3 ≤ k (orthGraph x) v)
    (hn : 29 ≤ Fintype.card V)
    (hT : (bases (orthGraph x)).card = 11 ∨ (bases (orthGraph x)).card = 12 ∨
      (bases (orthGraph x)).card = 13) : FewStarts x := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hr := hc.rich.mono hH
  refine fewStarts_of (nonflat_frame hx (fun v => ?_) (fun v => ?_) (SevenStarts.uncol_mono hc hH) h3 hn hT)
  · obtain ⟨a, b, h1, h2, h3⟩ := hr.in_triangle v
    exact ⟨_, tri_mem_bases h1 h2 h3, by simp⟩
  · obtain ⟨a, b, h1, h2, h3⟩ := hr.in_triangle v
    obtain ⟨w, h4, h5, h6⟩ := hr.three v a b
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_eq_three.2 ⟨a, b, w, h3.ne, h5.symm, h6.symm, rfl⟩]
    refine Finset.card_le_card fun u hu => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rw [SimpleGraph.mem_neighborFinset]
    rcases hu with rfl | rfl | rfl <;> assumption

/-- **Few starting rays, any multiplicities** (math-model 033b with 034c).  `x` a Kochen-Specker system in
space, every ray needed, 29 or 30 rays, 11, 12 or 13 bases.  This is `FrameForest.main_few` without the
hypothesis that every ray lies in at most two bases. -/
theorem few_any (hx : IsKS x) (hc : ∀ q, Needed (orthGraph x) q)
    (hn : Fintype.card V = 29 ∨ Fintype.card V = 30)
    (hT : (bases (orthGraph x)).card = 11 ∨ (bases (orthGraph x)).card = 12 ∨
      (bases (orthGraph x)).card = 13) : FewStarts x := by
  have hr : BowTies.IsRays x := ⟨hx.ne_zero, hx.not_parallel⟩
  have hcr : Critical (orthGraph x) := ⟨hx.uncol, hc⟩
  by_cases h3 : ∃ v, 3 ≤ k (orthGraph x) v
  · exact nonflat_few hr le_rfl (SevenStarts.listed_of_critical hcr) h3 (by omega) hT
  · push Not at h3
    exact fewStarts_of (few_frame hr hcr (fun v => Nat.le_of_lt_succ (h3 v)) hn hT)

/-- **The same for a smallest system**: every ray is then needed. -/
theorem few_smallest (hx : IsSmallestKS x) (hn : Fintype.card V = 29 ∨ Fintype.card V = 30)
    (hT : (bases (orthGraph x)).card = 11 ∨ (bases (orthGraph x)).card = 12 ∨
      (bases (orthGraph x)).card = 13) : FewStarts x := few_any hx.ks hx.needed hn hT

/-- **Inequality (1)** of math-model 034c, with `f(s)` for the number of pairs of shared rays at a right
angle: any number of rays and bases, at most nine shared rays, some ray in three or more bases. -/
theorem inequality (hx : BowTies.IsRays x) (hc : ∀ v, ∃ t ∈ bases (orthGraph x), v ∈ t)
    (hG : GraphUncolourable (orthGraph x) (bases (orthGraph x))) (h3 : ∃ v, 3 ≤ k (orthGraph x) v)
    (hs : (shared (orthGraph x)).card ≤ 9) :
    67 + 2 * (shared (orthGraph x)).card ≤
      ∑ t ∈ bases (orthGraph x), D (orthGraph x) t + 2 * ff (shared (orthGraph x)).card := by
  have h1 := sixty_seven hx hc hG h3
  have h2 := pairs_ff (nf_square (noSquare hx)) hs
  omega

end EighteenActive
