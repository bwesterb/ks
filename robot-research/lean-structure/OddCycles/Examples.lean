import OddCycles.Main
import Exchange.Examples

/-!
# Controls

* `ring_met`: a ring of five rays with an exceptional direction, so `holding` is not always empty.
* `odd_needed`: for a ring of even length the diameter bound is false (two exceptional directions can be orthogonal).
* `cycle_met`: a list of five bases (as sets) with an odd cycle, so `oddCycles` and `oddRings` are not always empty.
* `inequality_met`: the hypotheses of inequality (2) can be met: the system of Conway and Kochen, 31 rays.
* `uncolourable_needed`: without "no colouring" the main theorem is false.

No system that meets all hypotheses of the main theorem is known to this file.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace OddCycles.Examples

/-- Five rays in a ring. -/
def ring5 : ZMod 5 → E := fun i => (![!₂[-3, 2, 2], !₂[2, 0, 3], !₂[0, 1, 0], !₂[-1, 0, 2], !₂[2, 2, 1]] : Fin 5 → E) i

/-- **An odd ring with an exceptional direction**, `(0,1,1)`. -/
theorem ring_met : ∃ (x : ZMod 5 → E) (p : E), OddRing 5 x ∧ p ≠ 0 ∧ p ∈ holding x := by
  have nz : ∀ i, ring5 i ≠ 0 := by
    intro i h
    have h0 := congrArg (fun v : E => ‖v‖ ^ 2) h
    fin_cases i <;> norm_num [ring5, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h0
  have sq : ∀ i, ‖ring5 i‖ ^ 2 = (![17, 13, 1, 5, 9] : Fin 5 → ℝ) i := by
    intro i; fin_cases i <;> norm_num [ring5, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have p2 : ‖(!₂[0, 1, 1] : E)‖ ^ 2 = 2 := by norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  refine ⟨fun i => ‖ring5 i‖⁻¹ • ring5 i, !₂[0, 1, 1], ⟨by decide, fun i => norm_smul_inv_norm (𝕜 := ℝ) (nz i), fun i => ?_⟩, ?_, fun i => ?_⟩
  · have : ⟪ring5 i, ring5 (i + 1)⟫_ℝ = 0 := by
      fin_cases i
      · change ⟪(!₂[-3, 2, 2] : E), !₂[2, 0, 3]⟫_ℝ = 0; norm_num [PiLp.inner_apply, Fin.sum_univ_three]
      · change ⟪(!₂[2, 0, 3] : E), !₂[0, 1, 0]⟫_ℝ = 0; norm_num [PiLp.inner_apply, Fin.sum_univ_three]
      · change ⟪(!₂[0, 1, 0] : E), !₂[-1, 0, 2]⟫_ℝ = 0; norm_num [PiLp.inner_apply, Fin.sum_univ_three]
      · change ⟪(!₂[-1, 0, 2] : E), !₂[2, 2, 1]⟫_ℝ = 0; norm_num [PiLp.inner_apply, Fin.sum_univ_three]
      · change ⟪(!₂[2, 2, 1] : E), !₂[-3, 2, 2]⟫_ℝ = 0; norm_num [PiLp.inner_apply, Fin.sum_univ_three]
    rw [real_inner_smul_left, real_inner_smul_right, this]; simp
  · intro h; rw [h] at p2; norm_num at p2
  · show ‖(!₂[0, 1, 1] : E)‖ ^ 2 < 3 * ⟪(!₂[0, 1, 1] : E), ‖ring5 i‖⁻¹ • ring5 i⟫_ℝ ^ 2
    rw [real_inner_smul_right, mul_pow, inv_pow, sq, p2]
    fin_cases i <;> norm_num [ring5, PiLp.inner_apply, Fin.sum_univ_three]

/-- **"Odd" is needed**: a ring of two orthogonal rays has two orthogonal exceptional directions. -/
theorem odd_needed : ∃ (x : ZMod 2 → E) (p q : E), (∀ i, ‖x i‖ = 1) ∧ (∀ i, ⟪x i, x (i + 1)⟫_ℝ = 0) ∧ p ≠ 0 ∧ q ≠ 0 ∧
    p ∈ holding x ∧ q ∈ holding x ∧ ⟪p, q⟫_ℝ = 0 := by
  have a2 : ‖(!₂[1, 1, 0] : E)‖ ^ 2 = 2 := by norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have b2 : ‖(!₂[1, -1, 0] : E)‖ ^ 2 = 2 := by norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  refine ⟨fun i => (![!₂[1, 0, 0], !₂[0, 1, 0]] : Fin 2 → E) i, !₂[1, 1, 0], !₂[1, -1, 0], fun i => ?_, fun i => ?_, fun h => ?_, fun h => ?_,
    fun i => ?_, fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  · fin_cases i
    · change ⟪(!₂[1, 0, 0] : E), !₂[0, 1, 0]⟫_ℝ = 0; norm_num [PiLp.inner_apply, Fin.sum_univ_three]
    · change ⟪(!₂[0, 1, 0] : E), !₂[1, 0, 0]⟫_ℝ = 0; norm_num [PiLp.inner_apply, Fin.sum_univ_three]
  · rw [h] at a2; norm_num at a2
  · rw [h] at b2; norm_num at b2
  · rw [a2]; fin_cases i <;> norm_num [PiLp.inner_apply, Fin.sum_univ_three]
  · rw [b2]; fin_cases i <;> norm_num [PiLp.inner_apply, Fin.sum_univ_three]
  · norm_num [PiLp.inner_apply, Fin.sum_univ_three]

/-- One equality test for all statements on sets of these. -/
noncomputable local instance (priority := 10000) : DecidableEq (ZMod 5 × Bool) := fun a b => propDecidable (a = b)

/-- Five bases in a ring, each with one ray of its own. -/
noncomputable def base5 (i : ZMod 5) : Finset (ZMod 5 × Bool) := {(i, false), (i + 1, false), (i, true)}

lemma base5_cycle : IsOddCycle (Finset.univ.image base5) 5 base5 fun i => (i, false) where
  one_lt := by norm_num
  odd := ⟨2, rfl⟩
  bases_inj i j h := by
    have : (i, true) ∈ base5 j := by rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    simp only [base5, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Bool.true_eq_false, and_false, and_true, false_or] at this
    exact this
  rays_inj i j h := congrArg Prod.fst h
  mem i := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  left i := Finset.mem_insert_self _ _
  right i := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

/-- **Odd cycles exist** (as sets; nothing about rays in space). -/
theorem cycle_met : ∃ (V : Type) (T : Finset (Finset V)), T.card = 5 ∧ (∀ A ∈ T, A.card = 3) ∧ 1 ≤ (oddRings T).card ∧ 1 ≤ (oddCycles T).card := by
  have hB := base5_cycle
  have r : 1 ≤ (oddRings (Finset.univ.image base5)).card := Finset.card_pos.2 ⟨Finset.univ.image fun i : ZMod 5 => (i, false),
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun u hu => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
      exact Finset.mem_biUnion.2 ⟨base5 i, hB.mem i, hB.left i⟩, 5, _, _, hB, fun u => by
        rw [Finset.mem_image]; exact ⟨fun ⟨i, _, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, Finset.mem_univ _, h.symm⟩⟩⟩⟩
  refine ⟨_, _, ?_, fun A hA => ?_, r, r.trans rings_le_cycles⟩
  · rw [Finset.card_image_of_injective _ hB.bases_inj, Finset.card_univ, ZMod.card]
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hA
    have : i ≠ i + 1 := (by decide : ∀ i : Fin 5, i ≠ i + 1) i
    exact Finset.card_eq_three.2 ⟨_, _, _, fun h => this (congrArg Prod.fst h), fun h => Bool.noConfusion (congrArg Prod.snd h),
      fun h => Bool.noConfusion (congrArg Prod.snd h), rfl⟩

lemma met_of_ks {V : Type} [Fintype V] (x : V → E) (h : IsKS x) : ∃ T : Finset (Finset V), BowTies.IsRays x ∧ Turns.Bases x T ∧
    GraphUncolourable (orthGraph x) T ∧ 1000000 + 254 * heavy x T ≤ 29090 * TwoAverages.numContacts x T + 4854 * (oddCycles T).card :=
  have b : Turns.Bases x ((orthGraph x).cliqueFinset 3) := fun _ ht => SimpleGraph.mem_cliqueFinset_iff.1 ht
  ⟨_, h.isRays, b, h.uncol, cycleInequality _ _ h.isRays b h.uncol⟩

/-- **The hypotheses of inequality (2) can be met**; the conclusion for this system. -/
theorem inequality_met : ∃ (x : Fin 31 → E) (T : Finset (Finset (Fin 31))), BowTies.IsRays x ∧ Turns.Bases x T ∧ GraphUncolourable (orthGraph x) T ∧
    1000000 + 254 * heavy x T ≤ 29090 * TwoAverages.numContacts x T + 4854 * (oddCycles T).card :=
  ⟨_, met_of_ks _ Exchange.Examples.ck_isKS⟩

lemma no_contacts {V : Type} (x : V → E) : TwoAverages.numContacts x ∅ = 0 := by
  unfold TwoAverages.numContacts
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro P hP
  rw [Finset.mem_powersetCard, Finset.subset_empty] at hP
  exact absurd hP.2 (by rw [hP.1]; simp)

lemma bases_empty {V : Type} (x : V → E) : Turns.Bases x ∅ := fun t ht => absurd ht (Finset.notMem_empty t)

/-- **"No colouring" is needed**: the empty list. -/
theorem uncolourable_needed : ¬∀ {V : Type} (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T →
    3 * T.card ≤ (T.biUnion id).card + 10 → 35 ≤ TwoAverages.numContacts x T := by
  intro h
  let x : Empty → E := fun v => v.elim
  have := h x ∅ ⟨fun v => v.elim, fun v => v.elim⟩ (bases_empty x) (Nat.zero_le _)
  rw [no_contacts] at this
  omega

end OddCycles.Examples
