import DenseFifteen.Main
import DenseFifteen.ExRays

/-!
# Controls

* `eleven_exist` (`ExRays.lean`): the eighteen rays with the eleven bases exist, all different; so `EqualEleven` is not empty.
* `hypotheses_met`: 15 bases on 30 different rays, each ray in one or two of them, four bases loose: all hypotheses of the theorem except "no colouring".
  So the theorem is false without that hypothesis (`uncolourable_needed`): geometry alone does not give it.
* `eleven_sharp`: the entry 15 of the table is attained.
-/

open scoped InnerProductSpace

set_option maxRecDepth 100000

namespace DenseFifteen.Examples

open TriangleRules FourLoose
open FlatBudget (Flat numShared sharedIn)

/-! ### The hypotheses can be met -/

/-- The 15 bases. -/
def T₀ : Finset (Finset (Fin 30)) := {{0, 5, 9}, {0, 1, 11}, {1, 2, 7}, {2, 3, 6}, {3, 4, 10}, {4, 8, 12}, {5, 6, 13}, {7, 8, 14}, {9, 10, 15}, {11, 12, 16}, {15, 16, 17},
  {18, 19, 20}, {21, 22, 23}, {24, 25, 26}, {27, 28, 29}}

/-- The four loose ones. -/
def L₀ : Finset (Finset (Fin 30)) := {{18, 19, 20}, {21, 22, 23}, {24, 25, 26}, {27, 28, 29}}

lemma card₀ : T₀.card = 15 := by decide +kernel
lemma rays₀ : (T₀.biUnion id).card = 30 := by decide +kernel
lemma two₀ : ∀ v, (T₀.filter fun t => v ∈ t).card ≤ 2 := by decide +kernel
lemma cardL₀ : L₀.card = 4 := by decide +kernel
lemma sub₀ : L₀ ⊆ T₀ := by decide +kernel
lemma dis₀ : ∀ t ∈ L₀, ∀ s ∈ T₀, s = t ∨ (t ∩ s).card = 0 := by
  intro t ht s hs
  simp only [L₀, T₀, Finset.mem_insert, Finset.mem_singleton] at ht hs
  rcases ht with rfl | rfl | rfl | rfl <;>
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (by decide +kernel)
lemma loose₀ : ∀ t ∈ L₀, ∀ v ∈ t, ∀ s ∈ T₀, v ∈ s → s = t := fun t ht _ hv s hs hv' =>
  (dis₀ t ht s hs).resolve_right fun d => absurd (Finset.card_pos.2 ⟨_, Finset.mem_inter.2 ⟨hv, hv'⟩⟩) (by omega)

/-- **All hypotheses except "no colouring" can be met**, on 30 rays with 15 bases and four loose bases. -/
theorem hypotheses_met : ∃ (x : Fin 30 → E) (T : Finset (Finset (Fin 30))), BowTies.IsRays x ∧ (∀ t ∈ T, (orthGraph x).IsNClique 3 t) ∧ Flat T ∧
    T.card = 15 ∧ (T.biUnion id).card = 30 ∧ 4 ≤ (loose T).card := by
  obtain ⟨z, z0, zp, zo⟩ := eleven_exist
  obtain ⟨y, y0, yo, ys, yp⟩ := more_bases 4 (Set.range z) (Set.finite_range z) (by rintro _ ⟨i, rfl⟩; exact z0 i)
  let x : Fin 30 → E := fun i => if h : i.1 < 18 then z ⟨i.1, h⟩ else y (Fin.ofNat 4 ((i.1 - 18) / 3)) (Fin.ofNat 3 (i.1 - 18))
  have x1 : ∀ i : Fin 30, ∀ h : i.1 < 18, x i = z ⟨i.1, h⟩ := fun i h => dif_pos h
  have x2 : ∀ i : Fin 30, ¬i.1 < 18 → x i = y (Fin.ofNat 4 ((i.1 - 18) / 3)) (Fin.ofNat 3 (i.1 - 18)) := fun i h => dif_neg h
  have hx : BowTies.IsRays x := by
    refine ⟨fun i => ?_, fun i j ij => ?_⟩
    · by_cases h : i.1 < 18
      · rw [x1 i h]; exact z0 _
      · rw [x2 i h]; exact y0 _ _
    · by_cases h : i.1 < 18 <;> by_cases h' : j.1 < 18
      · rw [x1 i h, x1 j h']; exact zp _ _ fun e => ij (Fin.ext (Fin.mk.inj_iff.1 e))
      · rw [x1 i h, x2 j h']; exact ys _ ⟨_, rfl⟩ _ _
      · rw [x2 i h, x1 j h']; exact FlatFits.par_symm (z0 _) (ys _ ⟨_, rfl⟩ _ _)
      · rw [x2 i h, x2 j h']
        refine yp _ _ _ _ fun e => ij (Fin.ext ?_)
        simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at e
        omega
  have old : ∀ i j k : Fin 18, (i, j, k) ∈ elevenBases → ∀ a b c : Fin 30, a.1 = i → b.1 = j → c.1 = k → ⟪x a, x b⟫_ℝ = 0 ∧ ⟪x a, x c⟫_ℝ = 0 ∧ ⟪x b, x c⟫_ℝ = 0 := by
    intro i j k h a b c ha hb hc
    have q := zo _ h
    rw [x1 a (by omega), x1 b (by omega), x1 c (by omega)]
    have e1 : (⟨a.1, by omega⟩ : Fin 18) = i := Fin.ext ha
    have e2 : (⟨b.1, by omega⟩ : Fin 18) = j := Fin.ext hb
    have e3 : (⟨c.1, by omega⟩ : Fin 18) = k := Fin.ext hc
    rw [e1, e2, e3]; exact q
  have new : ∀ a : Fin 4, ∀ i j k : Fin 30, i.1 = 18 + 3 * a → j.1 = 19 + 3 * a → k.1 = 20 + 3 * a → ⟪x i, x j⟫_ℝ = 0 ∧ ⟪x i, x k⟫_ℝ = 0 ∧ ⟪x j, x k⟫_ℝ = 0 := by
    intro a i j k hi hj hk
    have q : ∀ (i : Fin 30) (l : Fin 3), i.1 = 18 + 3 * a + l → x i = y a l := fun i l h => by
      rw [x2 i (by omega)]
      congr 1
      · congr 1; exact Fin.ext (by simp only [Fin.val_ofNat]; omega)
      · exact Fin.ext (by simp only [Fin.val_ofNat]; omega)
    rw [q i 0 (by simpa using hi), q j 1 (by simp; omega), q k 2 (by simp; omega)]
    exact ⟨yo a _ _ (by decide), yo a _ _ (by decide), yo a _ _ (by decide)⟩
  have cl : ∀ i j k : Fin 30, i ≠ j → i ≠ k → j ≠ k → ⟪x i, x j⟫_ℝ = 0 ∧ ⟪x i, x k⟫_ℝ = 0 ∧ ⟪x j, x k⟫_ℝ = 0 → (orthGraph x).IsNClique 3 {i, j, k} :=
    fun i j k ij ik jk ⟨h1, h2, h3⟩ => SimpleGraph.is3Clique_triple_iff.2 ⟨⟨ij, h1⟩, ⟨ik, h2⟩, ⟨jk, h3⟩⟩
  refine ⟨x, T₀, hx, fun t ht => ?_, fun v => ?_, card₀, rays₀, ?_⟩
  · simp only [T₀, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cl _ _ _ (by decide) (by decide) (by decide) (old 0 5 9 (by decide) _ _ _ rfl rfl rfl)
    · exact cl _ _ _ (by decide) (by decide) (by decide) (old 0 1 11 (by decide) _ _ _ rfl rfl rfl)
    · exact cl _ _ _ (by decide) (by decide) (by decide) (old 1 2 7 (by decide) _ _ _ rfl rfl rfl)
    · exact cl _ _ _ (by decide) (by decide) (by decide) (old 2 3 6 (by decide) _ _ _ rfl rfl rfl)
    · exact cl _ _ _ (by decide) (by decide) (by decide) (old 3 4 10 (by decide) _ _ _ rfl rfl rfl)
    · exact cl _ _ _ (by decide) (by decide) (by decide) (old 4 8 12 (by decide) _ _ _ rfl rfl rfl)
    · exact cl _ _ _ (by decide) (by decide) (by decide) (old 5 6 13 (by decide) _ _ _ rfl rfl rfl)
    · exact cl _ _ _ (by decide) (by decide) (by decide) (old 7 8 14 (by decide) _ _ _ rfl rfl rfl)
    · exact cl _ _ _ (by decide) (by decide) (by decide) (old 9 10 15 (by decide) _ _ _ rfl rfl rfl)
    · exact cl _ _ _ (by decide) (by decide) (by decide) (old 11 12 16 (by decide) _ _ _ rfl rfl rfl)
    · exact cl _ _ _ (by decide) (by decide) (by decide) (old 15 16 17 (by decide) _ _ _ rfl rfl rfl)
    · exact cl _ _ _ (by decide) (by decide) (by decide) (new 0 _ _ _ rfl rfl rfl)
    · exact cl _ _ _ (by decide) (by decide) (by decide) (new 1 _ _ _ rfl rfl rfl)
    · exact cl _ _ _ (by decide) (by decide) (by decide) (new 2 _ _ _ rfl rfl rfl)
    · exact cl _ _ _ (by decide) (by decide) (by decide) (new 3 _ _ _ rfl rfl rfl)
  · convert two₀ v using 2
    ext t; simp [NoFourfold.through]
  · have s : L₀ ⊆ loose T₀ := fun t ht => by
      refine Finset.mem_filter.2 ⟨sub₀ ht, Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun v hv => ?_)⟩
      obtain ⟨h1, s, hs, s', hs', n, a, b⟩ := SixCycles.mem_sharedIn.1 hv
      exact n ((loose₀ t ht v h1 s hs a).trans (loose₀ t ht v h1 s' hs' b).symm)
    exact cardL₀ ▸ Finset.card_le_card s

open Classical in
/-- **"No colouring" is needed**: without it a list of 15 bases on 30 rays can have more than three loose bases. -/
theorem uncolourable_needed : ¬∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → (∀ t ∈ T, (orthGraph x).IsNClique 3 t) → Flat T →
    (T.biUnion id).card ≤ 30 → 15 ≤ T.card → (loose T).card ≤ 3 := fun h => by
  obtain ⟨x, T, h1, h2, h3, h4, h5, h6⟩ := hypotheses_met
  have := h x T h1 h2 h3 (by convert h5.le) h4.ge
  omega

open Classical in
/-- **The entry 15 of the table is sharp**: eleven bases on 18 rays. -/
theorem eleven_sharp : ∃ (x : Fin 30 → E) (T : Finset (Finset (Fin 30))), BowTies.IsRays x ∧ (∀ t ∈ T, (orthGraph x).IsNClique 3 t) ∧ Flat T ∧
    T.card = 11 ∧ (T.biUnion id).card = 18 ∧ numShared T = 15 := by
  obtain ⟨x, T, h1, h2, h3, h4, h5, h6⟩ := hypotheses_met
  obtain ⟨L, hL, c4⟩ := Finset.exists_subset_card_eq h6
  have LT : L ⊆ T := hL.trans (Finset.filter_subset _ _)
  have cT := Finset.card_sdiff_add_card_eq_card LT
  have F' : Flat (T \ L) := flat_sub h3 Finset.sdiff_subset
  have h2' : ∀ t ∈ T \ L, (orthGraph x).IsNClique 3 t := fun t ht => h2 t (Finset.mem_sdiff.1 ht).1
  have w : ((T \ L).biUnion id).card + 3 * L.card = (T.biUnion id).card := by convert without h2 h3 hL
  have c : ((T \ L).biUnion id).card + numShared (T \ L) = 3 * (T \ L).card := by convert (SinksCandidates.cover_count h2' F').1
  exact ⟨x, T \ L, h1, h2', F', by omega, by omega, by omega⟩

end DenseFifteen.Examples
