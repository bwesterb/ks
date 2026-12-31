import ThreePoles.Main
import TouchingIslands.Examples

/-!
# Controls

* `ck_frame`, `ck_frame'`: good frames exist in an uncolourable system (31 rays of Conway and Kochen, all their 17 bases).  In the first the axes are
  the directions (0,1,-2), (1,2,1), (5,-2,-1) and the three classes miss three different bases; in the second they are (1,-3,-2), (5,-1,4), (1,1,-1)
  and the ray 0 = (0,0,1) lies in all three missed bases.  So all theorems of `Main.lean` for any number of bases apply to it: `ck_pattern`.
* `one_base`: without "no colouring" the theorem `frame_uncolourable` is false.  One base, a frame in its gap: all three classes miss the same base,
  its three rays are unlabelled and see no label.
-/

open scoped InnerProductSpace
open Classical TriangleRules OneMistake Exchange.Examples
open TouchingIslands.Examples (failing_at ck_system)

namespace ThreePoles.Examples

/-- The unit vectors in three whole-number directions. -/
noncomputable def fr (a : Fin 3 → ℤ × ℤ × ℤ) (i : Fin 3) : E := StarBases.un (vec (a i))

lemma cap_un {V : Type} (x : V → E) {q : E} (hq : q ≠ 0) : cap x (StarBases.un q) = cap x q := by
  have r0 : ‖q‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 hq)
  ext v
  refine ⟨fun h => ?_, fun h => TouchingIslands.smul_near r0 h⟩
  have := TouchingIslands.smul_near (norm_ne_zero_iff.2 hq) h
  rwa [StarBases.un, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hq), one_smul] at this

lemma vec_ne {a : ℤ × ℤ × ℤ} (h : dot a a ≠ 0) : vec a ≠ 0 := by
  intro e
  have : (dot a a : ℝ) = 0 := by rw [← norm_vec, e]; simp
  exact h (by exact_mod_cast this)

lemma fr_orthonormal {a : Fin 3 → ℤ × ℤ × ℤ} (h : ∀ i, dot (a i) (a i) ≠ 0) (h' : ∀ i j, i ≠ j → dot (a i) (a j) = 0) : Orthonormal ℝ (fr a) :=
  ⟨fun i => StarBases.norm_un (vec_ne (h i)), fun i j ij => by
    simp only [fr, StarBases.un, real_inner_smul_left, real_inner_smul_right, inner_vec, h' i j ij, Int.cast_zero, mul_zero]⟩

lemma goodFrame_of {V : Type} {x : V → E} {T : Finset (Finset V)} {a : Fin 3 → ℤ × ℤ × ℤ} (h : ∀ i, dot (a i) (a i) ≠ 0)
    (h' : ∀ i j, i ≠ j → dot (a i) (a j) = 0) (B : Fin 3 → Finset V) (hB : ∀ i, failing T (cap x (vec (a i))) = {B i}) : GoodFrame x T (fr a) :=
  ⟨fr_orthonormal h h', fun i => by rw [fr, cap_un x (vec_ne (h i)), hB, Finset.card_singleton]⟩

/-- **A good frame of an uncolourable system.** -/
theorem ck_frame : GoodFrame ck (bases ck) (fr ![(0, 1, -2), (1, 2, 1), (5, -2, -1)]) := by
  refine goodFrame_of (by decide) (by decide) ![{3, 14, 16}, {9, 16, 23}, {8, 11, 20}] fun i => ?_
  fin_cases i
  · exact failing_at (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact failing_at (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact failing_at (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **A second one**: ray 0 lies in the three missed bases. -/
theorem ck_frame' : GoodFrame ck (bases ck) (fr ![(1, -3, -2), (5, -1, 4), (1, 1, -1)]) := by
  refine goodFrame_of (by decide) (by decide) ![{0, 24, 27}, {0, 10, 20}, {0, 3, 15}] fun i => ?_
  fin_cases i
  · exact failing_at (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact failing_at (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact failing_at (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The theorems apply to both frames. -/
theorem ck_pattern {p : Fin 3 → E} (h : GoodFrame ck (bases ck) p) : Pattern (orthGraph ck) (bases ck) (labels ck (bases ck) p) ∧
    SeesAll (orthGraph ck) (bases ck) (labels ck (bases ck) p) ∧ DisjointBlockers (orthGraph ck) (bases ck) (labels ck (bases ck) p) :=
  ⟨(frame_pattern ck_system.uncol.triples h).1, frame_uncolourable ck_system.rays ck_system.uncol.triples ck_system.uncol.uncol h⟩

/-! ### One base -/

/-- The coordinate axes. -/
noncomputable def ax (i : Fin 3) : E := vec (![(1, 0, 0), (0, 1, 0), (0, 0, 1)] i)

/-- **"No colouring" cannot be left out**: a list of one base, a good frame, and an unlabelled ray that sees no label at all. -/
theorem one_base : ∃ (T : Finset (Finset (Fin 3))) (p : Fin 3 → E), BowTies.IsRays ax ∧ (∀ t ∈ T, (orthGraph ax).IsNClique 3 t) ∧ GoodFrame ax T p ∧
    (∀ i, labels ax T p i = ∅) ∧ ¬SeesAll (orthGraph ax) T (labels ax T p) := by
  let a : Fin 3 → ℤ × ℤ × ℤ := ![(1, 2, 2), (2, 1, -2), (2, -2, 1)]
  have far : ∀ i v, v ∉ cap ax (vec (a i)) := by
    intro i v hv
    have hv : Exchange.Near (vec (a i)) (ax v) := hv
    unfold ax at hv
    unfold Exchange.Near at hv
    rw [norm_vec, norm_vec, inner_vec] at hv
    have hv : dot (a i) (a i) * dot (![(1, 0, 0), (0, 1, 0), (0, 0, 1)] v) (![(1, 0, 0), (0, 1, 0), (0, 0, 1)] v) <
        2 * dot (a i) (![(1, 0, 0), (0, 1, 0), (0, 0, 1)] v) ^ 2 := by exact_mod_cast hv
    revert hv
    fin_cases i <;> fin_cases v <;> decide
  have o : ∀ i j : Fin 3, i ≠ j → (orthGraph ax).Adj i j := fun i j ij => ⟨ij, by
    rw [ax, ax, inner_vec]
    have : ∀ i j : Fin 3, i ≠ j → dot (![(1, 0, 0), (0, 1, 0), (0, 0, 1)] i) (![(1, 0, 0), (0, 1, 0), (0, 0, 1)] j) = 0 := by decide
    rw [this i j ij, Int.cast_zero]⟩
  have ne : ∀ v, ax v ≠ 0 := fun v => vec_ne (by revert v; decide)
  have hR : BowTies.IsRays ax := ⟨ne, fun v w vw r e => by
    have k := (o v w vw).2
    rw [e, real_inner_smul_right, real_inner_self_eq_norm_sq] at k
    rcases mul_eq_zero.1 k with k | k
    · subst k; exact ne w (by rw [e, zero_smul])
    · exact ne v (by simpa using k)⟩
  have hf : ∀ i, failing {Finset.univ} (cap ax (vec (a i))) = {Finset.univ} := fun i => by
    ext t
    rw [mem_fail, Finset.mem_singleton]
    exact ⟨fun k => k.1, fun k => ⟨k, fun v _ => far i v⟩⟩
  have g : GoodFrame ax {Finset.univ} (fr a) := goodFrame_of (by decide) (by decide) (fun _ => Finset.univ) hf
  have em : ∀ i, labels ax {Finset.univ} (fr a) i = ∅ := fun i => by
    rw [Set.eq_empty_iff_forall_notMem]
    intro v hv
    have : v ∈ cap ax (fr a i) := hv.2
    rw [fr, cap_un ax (vec_ne (by fin_cases i <;> decide))] at this
    exact far i v this
  refine ⟨{Finset.univ}, fr a, hR, fun t ht => ?_, g, em, fun k => ?_⟩
  · rw [Finset.mem_singleton] at ht
    subst ht
    exact ⟨fun v _ w _ vw => o v w vw, by simp⟩
  · obtain ⟨w, hw, -⟩ := k 0 (mem_unlabelled.2 ⟨⟨Finset.univ, by simp, by simp⟩, fun i => by rw [em]; exact Set.notMem_empty _⟩) 0
    rw [em] at hw
    exact hw

end ThreePoles.Examples

