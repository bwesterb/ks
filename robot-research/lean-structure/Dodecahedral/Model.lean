import Dodecahedral.Statement
import SevenAndThree.Shapes

/-!
# The placement (057zzal, section 1)

READ THIS.  `theArrangement`: for both roots `s` the 30 vectors `a × b + s (b - a)` are on different lines, with exactly 60 right angles and exactly the 20 bases.  Nothing is assumed.  A dot is an integer
combination of `1, p, s, ps`, and `EvenBases.Dodecahedron.ev_zero` says that it is zero only if the four coefficients are zero.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays same noSquare)
open EvenBases.Dodecahedron

-- this linter evaluates the bases, which takes minutes
set_option linter.constructorNameAsVariable false

namespace Dodecahedral

/-- Two different rays of a common base. -/
def Co (v w : Fin 30) : Prop := ∃ k i j, i ≠ j ∧ face k i = v ∧ face k j = w
instance : DecidableRel Co := fun v w => inferInstanceAs (Decidable (∃ k i j, i ≠ j ∧ face k i = v ∧ face k j = w))

/-- The four rays in a common base with a ray. -/
def mates : Fin 30 → Fin 4 → Fin 30 :=
  ![![1, 2, 10, 11], ![0, 3, 10, 19], ![0, 4, 11, 22], ![1, 4, 19, 28], ![2, 3, 22, 28], ![6, 7, 14, 15], ![5, 8, 14, 24], ![5, 9, 15, 26], ![6, 9, 24, 28], ![7, 8, 26, 28], ![0, 1, 12, 20], ![0, 2, 13, 23], ![10, 13, 20, 29], ![11, 12, 23, 29], ![5, 6, 16, 25], ![5, 7, 17, 27], ![14, 17, 25, 29], ![15, 16, 27, 29], ![19, 20, 24, 25], ![1, 3, 18, 24], ![10, 12, 18, 25], ![22, 23, 26, 27], ![2, 4, 21, 26], ![11, 13, 21, 27], ![6, 8, 18, 19], ![14, 16, 18, 20], ![7, 9, 21, 22], ![15, 17, 21, 23], ![3, 4, 8, 9], ![12, 13, 16, 17]]
theorem mates_of : ∀ k i j, i ≠ j → ∃ n, mates (face k i) n = face k j := by decide +kernel
theorem of_mates : ∀ v n, Co v (mates v n) := by decide +kernel
theorem co_iff (v w : Fin 30) : Co v w ↔ ∃ n, mates v n = w :=
  ⟨fun ⟨k, i, j, ij, h1, h2⟩ => by obtain ⟨n, e⟩ := mates_of k i j ij; exact ⟨n, by rw [← h1, ← h2, e]⟩, fun ⟨n, e⟩ => e ▸ of_mates v n⟩

theorem P_sq : P ^ 2 = P + 1 := by have r : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
                                   rw [P]; linear_combination r / 4
theorem P_neg : P < 0 := by have r : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
                            rw [P]; nlinarith [Real.sqrt_nonneg 5]
theorem root_sq : root ^ 2 = -P := Real.sq_sqrt (by linarith [P_neg])

section
variable {s : ℝ} (hs : s ^ 2 = -P)
include hs

omit hs in
theorem place_apply (v : Fin 30) (i : Fin 3) : place s v i = ev P s (ray v i) := by fin_cases i <;> rfl

theorem place_dot (v w : Fin 30) : ⟪place s v, place s w⟫_ℝ = ev P s (dotQ (ray v) (ray w)) := by
  simp only [dotQ, ev_add, ev_mul P_sq hs, ← place_apply, PiLp.inner_apply, Fin.sum_univ_three]
  simp; ring

theorem place_lines (v w : Fin 30) (vw : v ≠ w) (c : ℝ) : place s w ≠ c • place s v := fun e => by
  obtain ⟨i, hi⟩ := different v w vw
  refine hi (ev_zero hs ?_)
  change ev P s _ = 0
  rw [crossQ, ev_sub, ev_mul P_sq hs, ev_mul P_sq hs, ← place_apply, ← place_apply, ← place_apply, ← place_apply, e]
  simp only [PiLp.smul_apply, smul_eq_mul]; ring

omit hs in
theorem norm_four : ∀ v, dotQ (ray v) (ray v) = (4, 0, 0, 0) := by decide +kernel

theorem place_norm (v : Fin 30) : ⟪place s v, place s v⟫_ℝ = 4 := by rw [place_dot hs, norm_four]; simp [ev]

omit hs in
/-- **Exactly the right angles of the bases.** -/
theorem dot_zero' : ∀ v w : Fin 30, v ≠ w → (dotQ (ray v) (ray w) = 0 ↔ ∃ n, mates v n = w) := by decide +kernel
omit hs in
theorem dot_zero (v w : Fin 30) (vw : v ≠ w) : dotQ (ray v) (ray w) = 0 ↔ Co v w := (dot_zero' v w vw).trans (co_iff v w).symm

theorem place_adj (v w : Fin 30) : (orthGraph (place s)).Adj v w ↔ v ≠ w ∧ Co v w := by
  refine and_congr_right fun vw => ?_
  rw [place_dot hs, ← dot_zero v w vw]
  exact ⟨fun e => ev_zero hs e, fun e => by rw [e]; simp [ev]⟩

theorem placement_place : Placement (place s) := by
  refine ⟨⟨fun v e => ?_, place_lines hs⟩, fun k i j ij => ?_⟩
  · have := place_norm hs v; rw [e, inner_zero_left] at this; norm_num at this
  · exact ((place_adj hs _ _).2 ⟨(faces k i j ij).1, k, i, j, ij, rfl, rfl⟩).2

end

theorem four_mates' : ∀ v : Fin 30, (univ.filter fun w => v ≠ w ∧ ∃ n, mates v n = w).card = 4 := by decide +kernel
theorem four_mates (v : Fin 30) : (univ.filter fun w => v ≠ w ∧ Co v w).card = 4 := by
  rw [← four_mates' v]; congr 1; ext w; simp only [mem_filter, mem_univ, true_and, co_iff]

attribute [local irreducible] twenty
theorem mem_twenty' {t : Finset (Fin 30)} : t ∈ twenty ↔ ∃ k, univ.image (face k) = t := by unfold twenty; simp

/-- **Section 1.** -/
theorem theArrangement : TheArrangement := fun s hs => by
  have pl := placement_place hs
  have base : ∀ t ∈ twenty, (orthGraph (place s)).IsNClique 3 t := fun t ht => by
    obtain ⟨k, rfl⟩ := mem_twenty'.1 ht
    refine ⟨fun a ha b hb ab => ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 ha); obtain ⟨j, -, rfl⟩ := mem_image.1 (mem_coe.1 hb)
      exact ⟨ab, pl.2 k i j fun e => ab (by rw [e])⟩
    · rw [card_image_of_injective _ fun i j e => by_contra fun q => (faces k i j q).1 e]; rfl
  refine ⟨pl, ?_, fun t => ⟨fun ht => ?_, base t⟩, card_twenty, fun v => mult_twenty v⟩
  · classical
    have d := SimpleGraph.sum_degrees_eq_twice_card_edges (orthGraph (place s))
    have deg : ∀ v ∈ univ, (orthGraph (place s)).degree v = 4 := fun v _ => by
      have a : (orthGraph (place s)).neighborFinset v = univ.filter fun w => v ≠ w ∧ Co v w := by
        ext w; rw [SimpleGraph.mem_neighborFinset, mem_filter, place_adj hs]; simp
      exact (SimpleGraph.card_neighborFinset_eq_degree _ v).symm.trans ((congrArg card a).trans (four_mates v))
    rw [sum_congr rfl deg, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at d
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]; omega
  · obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
    obtain ⟨-, k, i, j, -, h1, h2⟩ := (place_adj hs a b).1 ab
    have m : univ.image (face k) ∈ twenty := mem_twenty'.2 ⟨k, rfl⟩
    rw [same (noSquare pl.1.1 pl.1.2) ht (base _ m) ab.1 (by simp) (by simp) (h1 ▸ mem_image_of_mem _ (mem_univ i)) (h2 ▸ mem_image_of_mem _ (mem_univ j))]; exact m

end Dodecahedral
