import EqualPairs.Main
import EqualPairs.Odd

/-! Controls: the hypotheses of the theorems are needed, and the statements are not empty. -/

open TriangleRules Finset
open SevenAndThree (RealRays)
open EvenBases (mult used row)
open ParityBlocks

namespace EqualPairs

/-- `Rigid` is not empty: every configuration is a placement of its own list. -/
theorem placed_self (i : Fin 8) : ∃ x, Placed (config i).bases x := by
  obtain ⟨θ, h⟩ := (eightExist i).1
  have d := (eightExist i).2 θ h
  exact ⟨_, d.rays, fun v w vw => (d.right v w fun e => by
    have := near_right (D := config i) vw; rw [e, (checked i).loop] at this; exact absurd this (by decide)).2 (near_right vw)⟩

/-- **Uncolourable is needed in `TwoColumns`**: in each of the eight configurations the rows of the sixteen bases become dependent when the two terminals are deleted. -/
theorem terminals_deleted (i : Fin 8) : ¬LinearIndependent (ZMod 2) fun t : fam (config i).bases => rowOff 0 1 t.1 := by
  obtain ⟨θ, h⟩ := (eightExist i).1
  have d := (eightExist i).2 θ h
  rw [Fintype.not_linearIndependent_iff]
  refine ⟨fun _ => 1, ?_, ⟨_, (card_pos.1 (by rw [d.sixteen]; decide)).choose_spec⟩, one_ne_zero⟩
  funext u
  have s := congrFun d.sum u.1
  rw [Finset.sum_apply] at s
  simp only [one_smul, Finset.sum_apply]
  change ∑ t : fam (config i).bases, row t.1 u.1 = 0
  rw [Finset.sum_coe_sort (fam (config i).bases) fun t => row t u.1, s, row, if_neg]
  simp [u.2.1, u.2.2]

/-- **Uncolourable is needed for two free bits**: in the configurations the bits of the terminals are equal in every colouring. -/
theorem terminals_equal (i : Fin 8) : ∃ x : Fin 25 → E, RealRays x ∧ (colourings x).Nonempty ∧ ∀ S ∈ colourings x, 0 ∈ S ↔ 1 ∈ S := by
  obtain ⟨θ, h⟩ := (eightExist i).1
  have d := (eightExist i).2 θ h
  refine ⟨_, d.rays, ?_, d.equal⟩
  have : 0 < (config i).ones := (by decide : ∀ i, 0 < (config i).ones) i
  rw [← d.ones] at this
  obtain ⟨S, hS⟩ := Set.nonempty_of_ncard_ne_zero this.ne'
  exact ⟨S, hS.1⟩

/-- **List 16 has two placements**: both roots of `θ² - 10 θ + 18` give a positive form; so `root_one` leaves it out with reason. -/
theorem two_roots : ∃ a b, a ≠ b ∧ list16.Root a ∧ list16.Root b := by
  have s := Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)
  have s1 : √7 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have s0 : 0 < √7 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨5 + √7, 5 - √7, by intro h; linarith, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> simp [list16, Config.form, ev] <;> nlinarith

/-- **Coverage is needed for "more than one"**: a vertex in no triangle has an odd cover by a single colouring. -/
theorem free_cover : OddCover (⊥ : SimpleGraph (Fin 1)) 1 := ⟨[{0}], rfl, fun c hc => by
  rw [List.mem_singleton] at hc; subst hc
  exact ⟨fun v _ w _ h => h, fun t ht => by
    obtain ⟨a, b, c, h, -⟩ := SimpleGraph.is3Clique_iff.1 ht; exact h.elim⟩, fun v => by fin_cases v; simp [times]⟩

/-- **An odd number is needed**: with no colourings at all there is no odd cover, and two colourings never cover a base. -/
theorem not_two {V : Type} [DecidableEq V] {G : SimpleGraph V} {t : Finset V} (ht : G.IsNClique 3 t) : ¬OddCover G 2 := fun ⟨L, l, hc, ho⟩ => by
  have s := sum_times ht L hc
  have g : t.card • 1 ≤ ∑ v ∈ t, times L v := card_nsmul_le_sum _ _ _ fun v _ => (ho v).pos
  rw [s, l, ht.2] at g; simp at g

end EqualPairs
