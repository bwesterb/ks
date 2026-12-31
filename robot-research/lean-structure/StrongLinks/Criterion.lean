import StrongLinks.Winners
import StrongLinks.Harmonic
import SevenAndThree.Shapes

/-!
# 056bp26, section 1: the extension criterion

READ THIS.  `extend_five`: any old selections `c k` without right angles, given by labels `P k` of old rays; if some strategy on the sphere satisfies `δ + 5 C(f) ≤ A` for every base `f` of space and
`A < 0.715925`, then some old selection extends to at most five further bases, common rays allowed.  Nothing else is assumed.
-/

open scoped InnerProductSpace
open Classical TriangleRules MeasureTheory Finset SevenAndThree
open TakeOver (share)

namespace StrongLinks

theorem measurable_wins (f : Fin 3 → E) (a : Fin 3) : MeasurableSet {p : E | Wins f a p} := by
  have : {p : E | Wins f a p} = ⋂ b, ⋂ _ : b ≠ a, {p | ⟪p, f b⟫_ℝ ^ 2 < ⟪p, f a⟫_ℝ ^ 2} := by ext p; simp [Wins]
  rw [this]
  exact MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ => measurableSet_lt (by fun_prop) (by fun_prop)

theorem measurable_bad {κ : Type} (o : κ → E) (P : Set κ) (f : Fin 3 → E) : MeasurableSet (Bad o P f) := by
  have : Bad o P f = {_p | ∀ i ∈ P, ∀ a, ∀ r : ℝ, f a ≠ r • o i} ∩ ⋃ a, ({p | Wins f a p} ∩ {_p | ∃ i ∈ P, ⟪f a, o i⟫_ℝ = 0}) := by
    ext p; simp only [Bad, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion]
  rw [this]
  exact (MeasurableSet.const _).inter (MeasurableSet.iUnion fun a => (measurable_wins f a).inter (MeasurableSet.const _))

variable {K : ℕ} {q : E → Fin K → ℝ}

theorem Strategy.le_one (h : Strategy q) (p : E) (c : Fin K) : q p c ≤ 1 :=
  (single_le_sum (fun c _ => h.nonneg p c) (mem_univ c)).trans (h.sum_le p)

theorem Strategy.integrable (h : Strategy q) (c : Fin K) : Integrable (fun p => q p c) PatternRule.dir :=
  (integrable_const (1 : ℝ)).mono' (h.meas c).aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg p c)]; exact h.le_one p c)

theorem badProb_nonneg {κ : Type} {o : κ → E} {P : Fin K → Set κ} (h : Strategy q) (f : Fin 3 → E) : 0 ≤ badProb o P q f :=
  sum_nonneg fun c _ => integral_nonneg fun p => h.nonneg p c

/-- **The union bound**: a direction and an old colouring outside all bad events and outside a further set `Z`. -/
theorem good_direction {κ : Type} {o : κ → E} {P : Fin K → Set κ} {A B : ℝ} (h : Strategy q) (hq : ∀ f : Fin 3 → E, Orthonormal ℝ f → giveUp q + 5 * badProb o P q f ≤ A) {ι : Type*} [Fintype ι]
    (h5 : Fintype.card ι ≤ 5) (f : ι → Fin 3 → E) (hf : ∀ i, Orthonormal ℝ (f i)) {Z : Set E} (zm : MeasurableSet Z) (hZ : PatternRule.dir.real Z ≤ B) (AB : A + B < 1) {good : E → Prop}
    (hg : ∀ᵐ p ∂PatternRule.dir, good p) : ∃ p c, good p ∧ p ∉ Z ∧ ∀ i, p ∉ Bad o (P c) (f i) := by
  by_contra no
  push Not at no
  have : IsProbabilityMeasure PatternRule.dir := inferInstance
  have ib : ∀ i c, Integrable ((Bad o (P c) (f i)).indicator fun p => q p c) PatternRule.dir := fun i c => (h.integrable c).indicator (measurable_bad _ _ _)
  have iz : Integrable (Z.indicator fun _ => (1 : ℝ)) PatternRule.dir := (integrable_const _).indicator zm
  have key : ∑ c, ∫ p, q p c ∂PatternRule.dir ≤ ∑ i, badProb o P q (f i) + PatternRule.dir.real Z := by
    calc ∑ c, ∫ p, q p c ∂PatternRule.dir = ∫ p, ∑ c, q p c ∂PatternRule.dir := (integral_finsetSum _ fun c _ => h.integrable c).symm
      _ ≤ ∫ p, (∑ i, ∑ c, (Bad o (P c) (f i)).indicator (fun p => q p c) p) + Z.indicator (fun _ => (1 : ℝ)) p ∂PatternRule.dir := by
          refine integral_mono_ae (integrable_finsetSum _ fun c _ => h.integrable c) ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun c _ => ib i c).add iz) ?_
          filter_upwards [hg] with p gp
          have pos : ∀ i c, 0 ≤ (Bad o (P c) (f i)).indicator (fun p => q p c) p := fun i c => Set.indicator_nonneg (fun p _ => h.nonneg p c) p
          by_cases z : p ∈ Z
          · rw [Set.indicator_of_mem z]
            have := h.sum_le p
            have := sum_nonneg fun i (_ : i ∈ (univ : Finset ι)) => sum_nonneg fun c (_ : c ∈ (univ : Finset (Fin K))) => pos i c
            linarith
          · rw [Set.indicator_of_notMem z, add_zero, sum_comm]
            refine sum_le_sum fun c _ => ?_
            obtain ⟨i, hi⟩ := no p c gp z
            calc q p c = (Bad o (P c) (f i)).indicator (fun p => q p c) p := (Set.indicator_of_mem hi (fun p => q p c)).symm
              _ ≤ _ := single_le_sum (f := fun i => (Bad o (P c) (f i)).indicator (fun p => q p c) p) (fun i _ => pos i c) (mem_univ i)
      _ = _ := by
          rw [integral_add (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun c _ => ib i c) iz, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun c _ => ib i c, integral_indicator zm]
          congr 1
          · refine sum_congr rfl fun i _ => ?_
            rw [integral_finsetSum _ fun c _ => ib i c]
            exact sum_congr rfl fun c _ => integral_indicator (measurable_bad _ _ _)
          · simp
  -- the sum over at most five bases
  have up : giveUp q + ∑ i, badProb o P q (f i) ≤ A := by
    rcases isEmpty_or_nonempty ι with e | ⟨⟨i0⟩⟩
    · have := hq (EuclideanSpace.basisFun (Fin 3) ℝ) (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal
      have := badProb_nonneg (o := o) (P := P) h (EuclideanSpace.basisFun (Fin 3) ℝ)
      rw [univ_eq_empty, sum_empty]; linarith
    · obtain ⟨j, -, hj⟩ := exists_max_image univ (fun i => badProb o P q (f i)) ⟨i0, mem_univ _⟩
      have s := sum_le_card_nsmul univ _ _ hj
      rw [card_univ, nsmul_eq_mul] at s
      have n := badProb_nonneg (o := o) (P := P) h (f j)
      have : (Fintype.card ι : ℝ) * badProb o P q (f j) ≤ 5 * badProb o P q (f j) := mul_le_mul_of_nonneg_right (by exact_mod_cast h5) n
      linarith [hq _ (hf j)]
  unfold giveUp at up
  linarith

variable {V : Type} {x : V → E}

/-- Almost every direction has no ties between rays at right angles, for a finite set of rays. -/
theorem no_ties (h0 : ∀ v, x v ≠ 0) (R : Finset V) : ∀ᵐ p ∂PatternRule.dir, ∀ v ∈ R, ∀ u ∈ R, (orthGraph x).Adj v u → share p (x v) ≠ share p (x u) := by
  refine TakeOver.dir_ac.ae_le ?_
  change ∀ᵐ p ∂(volume : Measure E), _
  rw [Filter.eventually_all_finset]; intro v _
  rw [Filter.eventually_all_finset]; intro u _
  by_cases a : (orthGraph x).Adj v u
  · have := TakeOver.ties_null (h0 v) (h0 u) a.2
    rw [ae_iff]; simpa [a] using this
  · simp [a]

theorem measurable_clash (P : Finset (Finset V)) : MeasurableSet (Clash x P) := by
  have : Clash x P = ⋃ A ∈ P, ⋃ B ∈ P, ⋃ a ∈ A, ⋃ b ∈ B, (TwoWinners.Both x ((A, B), a, b) ∩ {_p | Disjoint A B ∧ (orthGraph x).Adj a b}) := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨A, hA, B, hB, AB, a, b, wa, wb, ab⟩; exact ⟨A, hA, B, hB, a, wa.1, b, wb.1, ⟨wa, wb⟩, AB, ab⟩
    · rintro ⟨A, hA, B, hB, a, -, b, -, ⟨wa, wb⟩, AB, ab⟩; exact ⟨A, hA, B, hB, AB, a, b, wa, wb, ab⟩
  rw [this]
  exact Finset.measurableSet_biUnion _ fun A _ => Finset.measurableSet_biUnion _ fun B _ => Finset.measurableSet_biUnion _ fun a _ => Finset.measurableSet_biUnion _ fun b _ =>
    (TwoWinners.measurable_Both _).inter (MeasurableSet.const _)

/-- **The extension criterion of 056bp26**, for five further bases.  The labels `κ` name old rays `l i`; `P k` is the old selection `k`. -/
theorem extend_five (hx : RealRays x) {κ : Type} (l : κ → V) {P : Fin K → Set κ} (hP : ∀ k, Independent (orthGraph x) (l '' P k)) {A : ℝ} (cert : Certified (fun i => ‖x (l i)‖⁻¹ • x (l i)) P A)
    (hA : A < 0.715925) {N : Finset (Finset V)} (hN : N.card ≤ 5) (bN : ∀ B ∈ N, (orthGraph x).IsNClique 3 B) :
    ∃ k S, l '' P k ⊆ S ∧ Independent (orthGraph x) S ∧ ∀ B ∈ N, ∃ v ∈ B, v ∈ S := by
  have h0 := hx.1
  obtain ⟨q, hq, bound⟩ := cert
  choose b hb using fun B : N => Turns.exists_list (bN B.1 B.2)
  have on : ∀ B : N, Orthonormal ℝ fun a => Turns.nx x (b B a) := fun B => ⟨fun a => Turns.nx_norm h0 _, fun a a' ne => Turns.nx_zero ((hb B).orth a a' ne)⟩
  obtain ⟨p, k, gp, nz, nb⟩ := good_direction (B := 0.284075) hq bound (ι := N) (by rw [Fintype.card_coe]; exact hN) _ on (measurable_clash N) (clash_five ⟨h0, hx.2⟩ bN hN) (by linarith) (no_ties h0 (N.biUnion id))
  have inN : ∀ B : N, ∀ a ∈ B.1, a ∈ N.biUnion id := fun B a ha => mem_biUnion.2 ⟨B.1, B.2, ha⟩
  -- the winners at `p`
  have wex : ∀ B : N, ∃ w ∈ B.1, ∀ a ∈ B.1, a ≠ w → share p (x a) < share p (x w) := fun B => by
    obtain ⟨w, hw, m⟩ := B.1.exists_max_image (fun v => share p (x v)) (card_pos.1 (by rw [(bN _ B.2).card_eq]; norm_num))
    exact ⟨w, hw, fun a ha ne => (m a ha).lt_of_ne (gp a (inN B a ha) w (inN B w hw) ((bN _ B.2).isClique ha hw ne))⟩
  choose w mem win using wex
  have noSq : NoSquare (orthGraph x) := SevenAndThree.noSquare hx.1 hx.2
  have free : ∀ B : N, (∃ a ∈ B.1, a ∈ l '' P k) ∨ Available (orthGraph x) (l '' P k) (w B) := fun B => by
    by_contra no
    push Not at no
    obtain ⟨n1, n2⟩ := no
    unfold Available at n2; push Not at n2
    obtain ⟨o, ⟨i, hi, rfl⟩, ad⟩ := n2
    obtain ⟨a, ha⟩ := ((hb B).mem _).1 (mem B)
    refine nb B ⟨fun j hj c r e => ?_, a, fun c ca => ?_, i, hi, ?_⟩
    · -- a common line is a common ray
      have ne : b B c ≠ l j := fun e' => n1 (b B c) (((hb B).mem _).2 ⟨c, rfl⟩) ⟨j, hj, e'.symm⟩
      have n0 := norm_ne_zero_iff.2 (h0 (b B c))
      refine hx.2 (l j) (b B c) ne.symm (‖x (b B c)‖ * (r * ‖x (l j)‖⁻¹)) ?_
      have := congrArg (fun z => ‖x (b B c)‖ • z) e
      simpa only [Turns.nx, smul_inv_smul₀ n0, smul_smul] using this
    · have := win B (b B c) (((hb B).mem _).2 ⟨c, rfl⟩) (by rw [← ha]; exact (hb B).inj.ne ca)
      rw [← ha, TwoWinners.share_nx, TwoWinners.share_nx] at this; exact this
    · rw [← ha] at ad; exact Turns.nx_zero (x := x) ad.2
  obtain ⟨S, h1, -, h3, h4⟩ := restore noSq (F := fun B : N => B.1) (fun B => bN _ B.2) (hP k) (fun v => share p (x v)) mem win free
    (fun B C a => gp _ (inN B _ (mem B)) _ (inN C _ (mem C)) a) (fun B C _ _ d a => nz ⟨B.1, B.2, C.1, C.2, d, w B, w C, ⟨mem B, win B⟩, ⟨mem C, win C⟩, a⟩)
  exact ⟨k, S, h1, h3, fun B hB => h4 ⟨B, hB⟩⟩

end StrongLinks
