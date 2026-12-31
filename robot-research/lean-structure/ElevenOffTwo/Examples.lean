import ElevenOffTwo.Main
import OutsideTwoPlanes.Examples

/-! # Controls: what the three searches assume can be met except for the size, and uncolourability is needed -/

open scoped InnerProductSpace
open Classical TriangleRules FifteenActive TwoThreefold OutsideTwoPlanes
open Exchange.Examples (ck ck_isKS)

namespace ElevenOffTwo.Examples

/-- Every ray-critical family with two nonorthogonal rays gives a small family with all that is common to the three searches. -/
theorem facts_of {V : Type} [Fintype V] {x : V → E} (hc : OneCut.RayCritical x) {v w : V} (vw : v ≠ w) (o : ⟪x v, x w⟫_ℝ ≠ 0) :
    ∃ (W : Type) (_ : Fintype W) (y : W → E), Base y (x v) (x w) ∧ Side y (x v) (x w) ∧ Side y (x w) (x v) ∧
      (singles y (x v) (x w)).card + (common y (x v) (x w)).card + max (pairs y (x v) (x w)).card (pairs y (x w) (x v)).card + 3 ≤ (off y (x v) (x w)).card ∧
      (off y (x v) (x w)).card = (off x (x v) (x w)).card := by
  obtain ⟨W, _, y, B, e⟩ := enlarge hc ⟨⟨hc.ks.ne_zero, hc.ks.not_parallel⟩, o, hc.ks.not_parallel v w vw⟩ ⟨v, 1, (one_smul _ _).symm⟩ ⟨w, 1, (one_smul _ _).symm⟩
  have h1 := B.blocks
  have h2 := B.blocks'
  exact ⟨_, inferInstance, small y (x v) (x w), B.toSmall.1, B.side, B.side', by omega, B.toSmall.2.trans e⟩

/-- **The common part of the three searches can be met** (from the 31 rays of Conway and Kochen): `Base` and `Side` at both centres do not contradict each other.  So each of the three hypotheses really
rests on the size of `F` and on what comes with it. -/
theorem met : ∃ (W : Type) (_ : Fintype W) (y : W → E) (X Y : E), Base y X Y ∧ Side y X Y ∧ Side y Y X := by
  obtain ⟨T, hT⟩ := TwoRings.exists_critical_sub ck_isKS
  obtain ⟨v⟩ : Nonempty T := by
    by_contra n
    rw [not_nonempty_iff] at n
    have := orthogonal hT.ks (X := EuclideanSpace.single 0 1) (Y := EuclideanSpace.single 1 1) (fun h => by simpa using congrFun (congrArg WithLp.ofLp h) 0) (fun h => by simpa using congrFun (congrArg WithLp.ofLp h) 1) (by simp [EuclideanSpace.inner_single_left])
    simp [Finset.eq_empty_of_isEmpty] at this
  obtain ⟨u, hu, -⟩ := other hT v v v
  have := orthogonal hT.ks (hT.ks.ne_zero v) (hT.ks.ne_zero u) hu
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) this)
  obtain ⟨⟨h1, h2⟩, -⟩ := mem_off.1 hw
  obtain ⟨W, _, y, b, s, s', -⟩ := facts_of hT (v := v) (w := w) (by rintro rfl; exact h2 1 (one_smul _ _).symm) (by rw [real_inner_comm]; exact h1)
  exact ⟨W, inferInstance, y, _, _, b, s, s'⟩

/-- **Uncolourability is needed**: three rays at right angles, two directions, and no ray to count. -/
theorem uncolourable_needed : ∃ (x : Fin 3 → E) (X Y : E), Cutting.IsRays x ∧ X ≠ 0 ∧ Y ≠ 0 ∧ (∀ r : ℝ, Y ≠ r • X) ∧ (Finset.univ.filter fun v => Active x X v ∧ Active x Y v).card = 0 := by
  have ne : ∀ i j : Fin 3, i ≠ j → ∀ r : ℝ, (EuclideanSpace.single j (1 : ℝ) : E) ≠ r • EuclideanSpace.single i 1 := fun i j n r h => by
    have := congrFun (congrArg WithLp.ofLp h) j
    simp [n.symm] at this
  have nz : ∀ i : Fin 3, (EuclideanSpace.single i (1 : ℝ) : E) ≠ 0 := fun i h => by
    have := congrFun (congrArg WithLp.ofLp h) i
    simp at this
  refine ⟨fun i => EuclideanSpace.single i 1, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, ⟨nz, ne⟩, nz 0, nz 1, ne 0 1 (by decide), Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun v _ h => ?_)⟩
  have k : v = 0 := by
    by_contra n
    exact h.1.1 (by simp [EuclideanSpace.inner_single_left, n])
  subst k
  exact h.2.1 (by simp [EuclideanSpace.inner_single_left])

end ElevenOffTwo.Examples
