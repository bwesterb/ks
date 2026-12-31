import FourTests.Nudge

/-! Section 4: what is proved without homology. -/

open Matrix Filter Topology

namespace FourTests

/-- The test seen from the frame `P`. -/
def Test.move (T : Test) (P : M3) : Test := ⟨Pᵀ *ᵥ T.x, T.label, T.t⟩

theorem move_score (T : Test) (P U : M3) : (T.move P).score U = T.score (P * U) := by
  obtain ⟨x, i, t⟩ := T
  fin_cases i <;> simp [Test.move, Test.score, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.mul_apply] <;> ring

theorem move_unit {T : Test} {P : M3} (hP : P ∈ SO3) (h : T.x ⬝ᵥ T.x = 1) : (T.move P).x ⬝ᵥ (T.move P).x = 1 := by
  show (Pᵀ *ᵥ T.x) ⬝ᵥ (Pᵀ *ᵥ T.x) = 1
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, (transpose_mem hP).1, Matrix.vecMul_one, h]

theorem score_one (T : Test) : T.score 1 = T.x T.label := by
  obtain ⟨x, i, t⟩ := T
  fin_cases i <;> simp [Test.score, dotProduct, Fin.sum_univ_three, Matrix.one_apply]

/-- No direction improves all the active tests: at most four of them balance. -/
theorem balance {ι : Type} [Fintype ι] (v : ι → Fin 3 → ℝ) (A : Finset ι) (h : ¬ ∃ d, ∀ j ∈ A, 0 < v j ⬝ᵥ d) :
    ∃ J ⊆ A, J.card ≤ 4 ∧ ∃ p : ι → ℝ, (∀ j, 0 ≤ p j) ∧ (∀ j ∉ J, p j = 0) ∧ ∑ j, p j = 1 ∧ ∑ j, p j • v j = 0 := by
  classical
  have mem : (0 : Fin 3 → ℝ) ∈ convexHull ℝ (v '' A) := by
    by_contra hn
    have cl : IsClosed (convexHull ℝ (v '' A)) := (A.finite_toSet.image v).isClosed_convexHull ℝ
    obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) cl hn
    refine h ⟨fun k => f (Pi.single k 1), fun j hj => ?_⟩
    have := h2 _ (subset_convexHull ℝ _ ⟨j, hj, rfl⟩)
    rw [map_zero] at h1
    have e : f (v j) = v j ⬝ᵥ fun k => f (Pi.single k 1) := by
      conv_lhs => rw [pi_eq_sum_univ (v j), map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul]; congr 2; funext l; simp [Pi.single_apply, eq_comm]
    rw [← e]; linarith
  rw [convexHull_eq_union] at mem
  simp only [Set.mem_iUnion] at mem
  obtain ⟨s, hs, ha, h0⟩ := mem
  have card : s.card ≤ 4 := by
    have := ha.card_le_finrank_succ
    have k := (Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : s → Fin 3 → ℝ))))
    simp at this k; omega
  obtain ⟨w, w0, w1, w2⟩ := (Finset.mem_convexHull').1 h0
  have ne : Nonempty ι := by
    rcases s.eq_empty_or_nonempty with e | ⟨y, hy⟩
    · rw [e, Finset.sum_empty] at w1; exact absurd w1 zero_ne_one
    · obtain ⟨j, -⟩ := hs hy; exact ⟨j⟩
  choose! g hg using fun y (hy : y ∈ s) => hs hy
  have inj : Set.InjOn g s := fun a ha b hb e => by rw [← (hg a ha).2, ← (hg b hb).2, e]
  refine ⟨s.image g, fun j hj => ?_, Finset.card_image_le.trans card, fun j => if j ∈ s.image g then w (v j) else 0, fun j => ?_, fun j hj => if_neg hj, ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hj; exact (hg y hy).1
  · dsimp only
    split_ifs with hj
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hj; rw [(hg y hy).2]; exact w0 y hy
    · exact le_rfl
  · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_image inj, ← w1]
    exact Finset.sum_congr rfl fun y hy => by rw [(hg y hy).2]
  · simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_image inj, ← w2]
    exact Finset.sum_congr rfl fun y hy => by rw [(hg y hy).2]

theorem fourFrom45 : FourFrom45 := by
  classical
  intro ι _ T hT ⟨R₀, hR₀, h₀⟩ h4
  by_contra hno
  -- raise the thresholds from `c` to `t` as far as possible
  let τ : ℝ → ι → ℝ := fun s j => c + s * ((T j).t - c)
  let A : Set (ℝ × M3) := {z | z ∈ Set.Icc (0 : ℝ) 1 ×ˢ SO3 ∧ ∀ j, τ z.1 j ≤ (T j).score z.2}
  have hA : IsCompact A := by
    refine (isCompact_Icc.prod compact_SO3).inter_right (t := {z : ℝ × M3 | ∀ j, τ z.1 j ≤ (T j).score z.2}) ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (by fun_prop) ((score_continuous _).comp continuous_snd)
  obtain ⟨⟨s, R⟩, ⟨⟨hs, hR⟩, hpass⟩, hmax⟩ := hA.exists_isMaxOn ⟨(0, R₀), ⟨⟨by simp, hR₀⟩, fun j => by simp only [τ]; linarith [h₀ j]⟩⟩ (f := Prod.fst) continuous_fst.continuousOn
  simp only at hs hR hpass
  have hτ : ∀ j, c ≤ τ s j ∧ τ s j ≤ (T j).t := fun j => by
    have := (hT j).low; have h1 := mul_nonneg hs.1 (sub_nonneg.2 this); have h2 := mul_le_mul_of_nonneg_right hs.2 (sub_nonneg.2 this)
    constructor <;> simp only [τ] <;> linarith
  -- no frame passes all the raised tests strictly
  have stuck : ¬ ∃ U ∈ SO3, ∀ j, τ s j < (T j).score U := by
    rintro ⟨U, hU, hp⟩
    rcases hs.2.eq_or_lt with e | hlt
    · exact hno ⟨U, hU, fun j => by have := hp j; simp only [τ, e] at this; linarith⟩
    have ev : ∀ᶠ r in 𝓝[>] s, ∀ j, τ r j < (T j).score U := by
      rw [eventually_all]; intro j
      have : ContinuousAt (fun r => τ r j) s := by simp only [τ]; fun_prop
      exact (this.eventually (gt_mem_nhds (hp j))).filter_mono nhdsWithin_le_nhds
    obtain ⟨r, ⟨h1, h2⟩, h3⟩ := ((ev.and ((gt_mem_nhds hlt).filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
    have := hmax (show (r, U) ∈ A from ⟨⟨⟨hs.1.trans (le_of_lt h3), h2.le⟩, hU⟩, fun j => (h1 j).le⟩)
    exact absurd h3 (not_lt.2 this)
  let N : ι → Test := fun j => { (T j).move R with t := τ s j }
  have Ns : ∀ j U, (N j).score U = (T j).score (R * U) := fun j U => move_score _ _ _
  have N1 : ∀ j, (N j).x (N j).label = (T j).score R := fun j => by rw [← score_one, Ns, Matrix.mul_one]
  let B : Finset ι := {j | (N j).x (N j).label = τ s j}
  obtain ⟨J, hJ, card, p, p0, pJ, p1, bal⟩ := balance (fun j => cr (N j).label (N j).x) B (by
    rintro ⟨d, hd⟩
    obtain ⟨U, hU, hp⟩ := nudge (T := N) d (fun j => by
      have h1 : τ s j ≤ (N j).x (N j).label := by rw [N1]; exact hpass j
      rcases h1.eq_or_lt with e | hlt
      · exact .inr ⟨h1, hd j (by simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; exact e.symm)⟩
      · exact .inl hlt)
    exact stuck ⟨R * U, mul_mem hR hU, fun j => by have := hp j; rwa [Ns] at this⟩)
  obtain ⟨U, hU, hp⟩ := h4 J card
  have hRR : R * Rᵀ = 1 := by simpa using (transpose_mem hR).1
  have act : ∀ j, p j ≠ 0 → j ∈ J ∧ (N j).x (N j).label = τ s j := fun j hj => by
    have : j ∈ J := by by_contra h; exact hj (pJ j h)
    exact ⟨this, by simpa [B] using hJ this⟩
  have best := critical (T := N) (p := p) (fun j => move_unit hR (hT j).unit) p0 (fun j hj => by rw [(act j hj).2]; exact (hτ j).1) bal (Rᵀ * U) (mul_mem (transpose_mem hR) hU)
  simp only [Ns, ← Matrix.mul_assoc, hRR, Matrix.one_mul] at best
  obtain ⟨j₀, -, hj₀⟩ : ∃ j ∈ Finset.univ, 0 < p j := by
    by_contra hn; push Not at hn
    have := Finset.sum_nonpos hn; linarith
  have each : ∀ j, p j ≠ 0 → (N j).x (N j).label < (T j).score U := fun j hj => by
    rw [(act j hj).2]; exact (hτ j).2.trans_lt (hp j (act j hj).1)
  refine absurd best (not_le.2 (Finset.sum_lt_sum (fun j _ => ?_) ⟨j₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (each j₀ hj₀.ne') hj₀⟩))
  by_cases e : p j = 0
  · simp [e]
  · exact mul_le_mul_of_nonneg_left (each j e).le (p0 j)

/-- One label: Helly's theorem in dimension three. -/
theorem four_one_label {ι : Type} [Fintype ι] {T : ι → Test} (hT : ∀ j, 0 ≤ (T j).t) (h1 : ¬ TwoLabels T) (h4 : Sublists 4 T) : ∃ R ∈ SO3, Passes T R := by
  classical
  rcases isEmpty_or_nonempty ι with h | ⟨⟨j₀⟩⟩
  · exact ⟨1, one_mem, fun j => h.elim j⟩
  have hl : ∀ j, (T j).label = (T j₀).label := fun j => by by_contra hn; exact h1 ⟨_, _, hn⟩
  set i := (T j₀).label
  let F : ι → Set (Fin 3 → ℝ) := fun j => {y | y ⬝ᵥ y ≤ 1 ∧ (T j).t < (T j).x ⬝ᵥ y}
  have cF : ∀ j, Convex ℝ (F j) := by
    rintro j y ⟨h1, h2⟩ z ⟨h3, h4⟩ a b ha hb hab
    constructor
    · have e : (a • y + b • z) ⬝ᵥ (a • y + b • z) = a * (y ⬝ᵥ y) + b * (z ⬝ᵥ z) - a * b * ((y - z) ⬝ᵥ (y - z)) := by
        obtain rfl : b = 1 - a := by linarith
        simp only [dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have : 0 ≤ (y - z) ⬝ᵥ (y - z) := Finset.sum_nonneg fun k _ => mul_self_nonneg _
      have := mul_nonneg (mul_nonneg ha hb) this
      rw [e]; nlinarith
    · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      rcases ha.eq_or_lt with rfl | ha
      · obtain rfl : b = 1 := by linarith
        simpa using h4
      · have k1 := mul_lt_mul_of_pos_left h2 ha; have k2 := mul_le_mul_of_nonneg_left h4.le hb
        have : a * (T j).t + b * (T j).t = (T j).t := by rw [← add_mul, hab, one_mul]
        linarith
  have H := Convex.helly_theorem' (𝕜 := ℝ) (F := F) (s := Finset.univ) (fun j _ => cF j) (fun I _ hI => by
    obtain ⟨R, hR, hp⟩ := h4 I (by simpa using hI)
    refine ⟨R.col i, Set.mem_iInter₂.2 fun j hj => ⟨?_, ?_⟩⟩
    · have := congrFun (congrFun hR.1 i) i
      simp [Matrix.mul_apply] at this
      simp [dotProduct, Matrix.col, this]
    · have := hp j hj; unfold Test.score at this; rwa [hl j] at this)
  obtain ⟨y, hy⟩ := H
  have hy : ∀ j, y ∈ F j := fun j => Set.mem_iInter₂.1 hy j (Finset.mem_univ j)
  have h0 : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have hyy : 0 < y ⬝ᵥ y := by
    refine lt_of_le_of_ne h0 fun e => ?_
    have c := cauchy (T j₀).x y
    rw [← e, mul_zero] at c
    nlinarith [(hy j₀).2, hT j₀]
  have hr := Real.sqrt_pos.2 hyy
  have hr2 : √(y ⬝ᵥ y) * √(y ⬝ᵥ y) = y ⬝ᵥ y := Real.mul_self_sqrt h0
  have hr1 : √(y ⬝ᵥ y) ≤ 1 := by nlinarith [(hy j₀).1, Real.sqrt_nonneg (y ⬝ᵥ y)]
  obtain ⟨R, hR, hc⟩ := exists_col i (y := (√(y ⬝ᵥ y))⁻¹ • y) (by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, hr2, inv_mul_cancel₀ hyy.ne'])
  refine ⟨R, hR, fun j => ?_⟩
  unfold Test.score; rw [hl j, hc, dotProduct_smul, smul_eq_mul]
  refine (hy j).2.trans_le ?_
  have : 1 ≤ (√(y ⬝ᵥ y))⁻¹ := (one_le_inv₀ hr).2 hr1
  nlinarith [(hy j).2, hT j]

/-- **Everything in section 4 rests on the case of thresholds exactly `c`.** -/
theorem fourSuffice_of (H : FourAt45) : FourSuffice := by
  intro ι _ T hT h4
  by_cases h2 : TwoLabels T
  · refine fourFrom45 ι T hT ?_ h4
    obtain ⟨R, hR, hp⟩ := H ι (fun j => { T j with t := c }) (fun j => ⟨(hT j).unit, rfl⟩) h2 (fun J hJ => by
      obtain ⟨R, hR, hp⟩ := h4 J hJ
      exact ⟨R, hR, fun j hj => (hT j).low.trans_lt (hp j hj)⟩)
    exact ⟨R, hR, fun j => hp j⟩
  · exact four_one_label (fun j => c_pos.le.trans (hT j).low) h2 h4

theorem fourAt45_iff : FourAt45 ↔ FourSuffice :=
  ⟨fourSuffice_of, fun H ι _ T hT _ h4 => H ι T (fun j => ⟨(hT j).1, (hT j).2.ge, (hT j).2.trans_lt c_lt_one⟩) h4⟩

/-- Helly's theorem in the nine-dimensional space of matrices, and the equivalence of frames and averages. -/
theorem tenSuffice : TenSuffice := by
  classical
  intro ι _ T hT h10
  rw [oneFrame ι T hT]
  rcases isEmpty_or_nonempty ι with h | ⟨⟨j₀⟩⟩
  · exact ⟨1, subset_convexHull ℝ _ one_mem, fun j => h.elim j⟩
  let F : ι → Set M3 := fun j => {W | W ∈ Averages ∧ (T j).t < (T j).score W}
  have cF : ∀ j, Convex ℝ (F j) := by
    rintro j U ⟨h1, h2⟩ V ⟨h3, h4⟩ a b ha hb hab
    refine ⟨convex_convexHull ℝ _ h1 h3 ha hb hab, ?_⟩
    rw [score_comb]
    rcases ha.eq_or_lt with rfl | ha
    · obtain rfl : b = 1 := by linarith
      simpa using h4
    · have k1 := mul_lt_mul_of_pos_left h2 ha; have k2 := mul_le_mul_of_nonneg_left h4.le hb
      have : a * (T j).t + b * (T j).t = (T j).t := by rw [← add_mul, hab, one_mul]
      linarith
  have fr : Module.finrank ℝ M3 = 9 := by rw [Module.finrank_matrix]; simp
  obtain ⟨W, hW⟩ := Convex.helly_theorem' (𝕜 := ℝ) (F := F) (s := Finset.univ) (fun j _ => cF j) (fun I _ hI => by
    obtain ⟨R, hR, hp⟩ := h10 I (by rw [fr] at hI; exact hI)
    exact ⟨R, Set.mem_iInter₂.2 fun j hj => ⟨subset_convexHull ℝ _ hR, hp j hj⟩⟩)
  have hW : ∀ j, W ∈ F j := fun j => Set.mem_iInter₂.1 hW j (Finset.mem_univ j)
  exact ⟨W, (hW j₀).1, fun j => (hW j).2⟩

end FourTests
