import AbsoluteDegree.Chart
import StarBases.Main
import BowTies.Main

/-! Independent interiors from a cap, coordinates in a frame, bound (1). -/

open Classical TriangleRules MeasureTheory
open scoped InnerProductSpace
open NoFourfold (NoSquare)
open BowTies (IsRays)
open StarBases (cap Near c45 sh)
open TenBases (ballMeasure)

namespace AbsoluteDegree

variable {V : Type} [Fintype V] {x : V → E} {e : Fin 3 → V}

/-- **An independent set from a cap**: some open cap of 45 degrees holds at least the average number. -/
theorem exists_independent (hx : ∀ v, x v ≠ 0) (A : Finset V) :
    ∃ S ⊆ A, (∀ v ∈ S, ∀ w ∈ S, ⟪x v, x w⟫_ℝ ≠ 0) ∧ (1 - c45) * A.card ≤ S.card := by
  let f : E → ℝ := fun p => ∑ v ∈ A, (cap (x v)).indicator 1 p
  have hi : ∀ v, Integrable ((cap (x v)).indicator (1 : E → ℝ)) ballMeasure := fun v =>
    (integrable_const (1 : ℝ)).indicator (StarBases.measurableSet_cap _)
  have hf : Integrable f ballMeasure := integrable_finsetSum _ fun v _ => hi v
  have hu : ballMeasure.real Set.univ = 4 / 3 * Real.pi := by
    have := StarBases.sh_univ
    unfold StarBases.sh at this
    rwa [div_eq_one_iff_eq StarBases.ball_pos.ne'] at this
  have hne : ballMeasure ≠ 0 := by
    intro h; rw [h] at hu; simp at hu
  obtain ⟨p, hp⟩ := exists_average_le hne hf
  have havg : ⨍ q, f q ∂ballMeasure = (1 - c45) * A.card := by
    rw [average_eq, hu, integral_finsetSum _ fun v _ => hi v]
    have h1 : ∀ v ∈ A, ∫ q, (cap (x v)).indicator (1 : E → ℝ) q ∂ballMeasure =
        (1 - c45) * (4 / 3 * Real.pi) := by
      intro v _
      rw [integral_indicator_one (StarBases.measurableSet_cap _)]
      have := StarBases.sh_cap (hx v)
      unfold StarBases.sh at this
      rwa [div_eq_iff StarBases.ball_pos.ne'] at this
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, smul_eq_mul]
    have := StarBases.ball_pos.ne'
    field_simp
  rw [havg] at hp
  refine ⟨A.filter fun v => Near p (x v), Finset.filter_subset _ _, fun v hv w hw => ?_, ?_⟩
  · exact StarBases.near_not_orth (hx v) (hx w) (Finset.mem_filter.1 hv).2 (Finset.mem_filter.1 hw).2
  · refine hp.trans (le_of_eq ?_)
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : Near p (x v)
    · rw [if_pos h, Set.indicator_of_mem (show p ∈ cap (x v) from h)]; rfl
    · rw [if_neg h, Set.indicator_of_notMem (show p ∉ cap (x v) from h)]

/-- Coordinates in the frame of a base. -/
theorem exists_frame (hx : IsRays x) (he : Frame (orthGraph x) e) :
    ∃ R : E ≃ₗᵢ[ℝ] E, InFrame (orthGraph x) e fun v c => R (x v) c := by
  let b : Fin 3 → E := fun c => ‖x (e c)‖⁻¹ • x (e c)
  have hn : ∀ c, ‖x (e c)‖ ≠ 0 := fun c => norm_ne_zero_iff.2 (hx.ne_zero _)
  have hb : Orthonormal ℝ b := by
    refine ⟨fun c => norm_smul_inv_norm (𝕜 := ℝ) (hx.ne_zero _), fun c d hcd => ?_⟩
    simp only [b, inner_smul_left, inner_smul_right, (he c d hcd).2, mul_zero]
  let B : OrthonormalBasis (Fin 3) ℝ E := OrthonormalBasis.mk hb (by
    rw [hb.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)])
  have hB : ∀ c, B c = b c := fun c => by simp [B]
  have hR : ∀ v c, B.repr v c = ‖x (e c)‖⁻¹ * ⟪x (e c), v⟫_ℝ := by
    intro v c
    rw [B.repr_apply_apply, hB]; simp [b, inner_smul_left]
  refine ⟨B.repr, fun v w => ?_, fun a c hca => ?_, fun a => ?_⟩
  · have h1 : ⟪x v, x w⟫_ℝ = ∑ c, B.repr (x v) c * B.repr (x w) c := by
      rw [← B.repr.inner_map_map, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun c _ => by simp [mul_comm]
    rw [← h1]; exact Iff.rfl
  · show B.repr _ c = 0
    rw [hR, (he c a hca).2, mul_zero]
  · show B.repr _ a ≠ 0
    rw [hR]
    exact mul_ne_zero (inv_ne_zero (hn a)) (inner_self_ne_zero.2 (hx.ne_zero _))

theorem c45_eq : c45 = 1 / √2 := by
  unfold c45; rw [Real.sqrt_div (by norm_num), Real.sqrt_one]

/-- A chart whose variables are numbered. -/
theorem number {W : Finset (V × Fin 3)} {Φ : V → Fin 3 → MvPolynomial W ℚ} {a : W → ℝ}
    {R : E ≃ₗᵢ[ℝ] E} (h2 : ∀ v w, (orthGraph x).Adj v w → (∑ c, Φ v c * Φ w c).totalDegree ≤ 2)
    (h3 : ∀ v, ∃ s : ℝ, s ≠ 0 ∧ ∀ c, MvPolynomial.aeval a (Φ v c) = s * R (x v) c)
    (h4 : ∀ b c, Φ (e b) c = if c = b then 1 else 0) :
    ∃ (s : V → ℝ) (Φ' : V → Fin 3 → MvPolynomial (Fin W.card) ℚ) (a' : Fin W.card → ℝ),
      QuadraticChart x e W.card R s Φ' a' := by
  choose s hs hs' using h3
  let g := W.equivFin
  refine ⟨s, fun v c => MvPolynomial.rename g (Φ v c), fun k => a (g.symm k), hs, fun v c => ?_,
    fun v w h => ?_, fun b c => ?_⟩
  · rw [MvPolynomial.aeval_rename, ← hs' v c]
    congr 2
    ext q; simp
  · have : ∑ c, MvPolynomial.rename g (Φ v c) * MvPolynomial.rename g (Φ w c) =
        MvPolynomial.rename g (∑ c, Φ v c * Φ w c) := by simp
    rw [this]
    exact (MvPolynomial.totalDegree_rename_le _ _).trans (h2 v w h)
  · rw [h4]; split_ifs <;> simp

/-- **Section 1.** -/
theorem chart_theorem : ChartTheorem := by
  intro V _ x hx hG e he i
  obtain ⟨R, hR⟩ := exists_frame hx he
  set G := orthGraph x with hGdef
  let A := (interior G e).filter fun y => ¬∃ c, c ≠ i ∧ ∃ v ∈ chosen G e c, G.Adj v y
  obtain ⟨S, hSA, hSi, hSc⟩ := exists_independent (x := x) hx.ne_zero A
  have hAI : A ⊆ interior G e := Finset.filter_subset _ _
  have hA : (interior G e).card ≤ A.card + ff G e i := by
    have h1 : interior G e ⊆ A ∪ (Finset.univ.erase i).biUnion fun c =>
        (chosen G e c).biUnion fun v => (interior G e).filter fun y => G.Adj v y := by
      intro y hy
      by_cases h : ∃ c, c ≠ i ∧ ∃ v ∈ chosen G e c, G.Adj v y
      · obtain ⟨c, hc, v, hv, hvy⟩ := h
        refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, Finset.mem_erase.2
          ⟨hc, Finset.mem_univ _⟩, Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_filter.2 ⟨hy, hvy⟩⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hy, h⟩)
    refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
    refine Nat.add_le_add_left (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c _ => ?_)) _
    exact Finset.card_biUnion_le
  obtain ⟨W, Φ, a, h1, h2, h3, h4⟩ := chart hG he hR i (hSA.trans hAI)
    (fun v hv w hw h => hSi v hv w hw h.2)
    (fun y hy c hc v hv h => (Finset.mem_filter.1 (hSA hy)).2 ⟨c, hc, v, hv, h⟩)
  obtain ⟨s, Φ', a', hQ⟩ := number (x := x) (e := e) (R := R) h2 h3 h4
  refine ⟨W.card, R, s, Φ', a', hQ, ?_⟩
  have h5 := card_all hG.sq he
  have h6 : ∑ c, (chosen G e c).card + rr G e = ∑ c, (plane G e c).card := by
    unfold rr
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => card_plane_eq c
  have h7 : ((interior G e).card : ℤ) - ff G e i - S.card ≤
      ⌊((interior G e).card - ff G e i : ℝ) / √2⌋ := by
    rw [Int.le_floor]
    push_cast
    have r1 : ((interior G e).card : ℝ) ≤ A.card + ff G e i := by exact_mod_cast hA
    have r2 := StarBases.c45_lt
    have r3 := StarBases.c45_gt
    have r4 : ((interior G e).card - ff G e i : ℝ) / √2 = c45 * ((interior G e).card - ff G e i) := by
      rw [c45_eq]; ring
    rw [r4]
    have r5 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    by_cases h : ((interior G e).card - ff G e i : ℝ) ≤ 0
    · nlinarith
    · push Not at h
      have : (1 - c45) * ((interior G e).card - ff G e i : ℝ) ≤ (1 - c45) * A.card :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
  omega

/-- The graph of a ray-critical system. -/
theorem hyp_of_critical (hx : OneCut.RayCritical x) : Hyp (orthGraph x) := by
  have hc : Critical (orthGraph x) := ⟨hx.ks.uncol, hx.needed⟩
  refine ⟨fun a b c d h1 h2 h3 h4 => ?_, hc.in_triangle, fun v => ?_⟩
  · by_contra h
    push Not at h
    exact BowTies.no_ring_of_four ⟨hx.ks.ne_zero, hx.ks.not_parallel⟩ h.1 h.2 h1.2 h2.2 h3.2 h4.2
  · obtain ⟨a, b, h1, h2, h3⟩ := hc.in_triangle v
    obtain ⟨y, h4, h5, h6⟩ := hc.third h1 h2 h3
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have : ({a, b, y} : Finset V) ⊆ (orthGraph x).neighborFinset v := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    refine le_trans (le_of_eq ?_) (Finset.card_le_card this)
    exact (Finset.card_eq_three.2 ⟨a, b, y, h3.ne, h5.symm, h6.symm, rfl⟩).symm

/-- **Sections 2 and 3.** -/
theorem variables_theorem : VariablesTheorem := by
  intro V _ x hx hn
  have hG := hyp_of_critical hx
  have hr : IsRays x := ⟨hx.ks.ne_zero, hx.ks.not_parallel⟩
  have hpos : TakeOver.Position (orthGraph x) x := ⟨hx.ks.ne_zero, fun _ _ h => h.2⟩
  obtain ⟨e, he, i, hgood⟩ := exists_good (x := x) hpos hG hx.needed
    hx.ks.uncol hn
  obtain ⟨N, R, s, Φ, a, hQ, hN⟩ := chart_theorem x hr hG e he i
  refine ⟨e, N, R, s, Φ, a, he, hQ, ?_⟩
  have h1 : ⌊((interior (orthGraph x) e).card - ff (orthGraph x) e i : ℝ) / √2⌋ <
      10 + (rr (orthGraph x) e : ℤ) := by
    rw [Int.floor_lt]
    push_cast
    have h2 : (1.414 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    rw [div_lt_iff₀ (by positivity)]
    unfold Good at hgood
    have h3 : (1000 * (interior (orthGraph x) e).card : ℝ) <
      1000 * ff (orthGraph x) e i + 1414 * (10 + rr (orthGraph x) e) := by exact_mod_cast hgood
    have h4 : (0 : ℝ) ≤ rr (orthGraph x) e := Nat.cast_nonneg _
    nlinarith
  omega

end AbsoluteDegree
