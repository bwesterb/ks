import ThirtySixContacts.Statement
import TwoWinners.Gap

/-!
# The gap formula for any number of rays in the plane orthogonal to `a`

`beaten_share`: the probability that some ray at the angles `S` beats `a`, as the mean over the azimuth.  `list_int`: the
integral of the strongest blocker over an interval is the sum over the gaps.  `gapFormula`: equality, for any finite set.
-/

open MeasureTheory Set Real
open scoped InnerProductSpace
open TriangleRules (E)

namespace ThirtySixContacts

open Polygon Mates
open WeightedWinners (wave continuous_wave)
open TenRequired (gapf)
open TwoWinners (gapF)
open PatternRule (dir)
open TwoAverages (Az ht_sq polar)
open SharedWinner (ht ht_mem)

/-! ### `f` as an integral -/

lemma continuous_gapF : Continuous gapF := by unfold gapF; fun_prop

lemma gapf_eq {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π) : gapF t = gapf t := by
  have hπ := pi_pos
  have cf : Continuous gapf := continuous_iff_continuousAt.2 fun y => (TwoAverages.hasDerivAt_gapf y).continuousAt
  have d : ∀ x ∈ Ioo 0 π, HasDerivAt (fun x => gapF x - gapf x) 0 x := fun x hx => by
    have h := ((TwoWinners.hasDerivAt_gf hx.1 hx.2).div_const π).sub (TwoAverages.hasDerivAt_gapf x)
    rw [sub_self] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    show gapF y - gapf y = TwoWinners.gf y / π - gapf y
    rw [TwoWinners.gf_eq hy.1.le hy.2.le]
  have key : gapF t - gapf t = gapF 0 - gapf 0 := by
    rcases h0.eq_or_lt with rfl | h0
    · rfl
    have cc : ContinuousOn (fun x => gapF x - gapf x) (Icc 0 t) := (continuous_gapF.sub cf).continuousOn
    obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope _ _ h0 cc fun x hx => d x ⟨hx.1, hx.2.trans_le h1⟩
    have : t - 0 ≠ 0 := by linarith
    rw [eq_div_iff this, zero_mul] at e
    linarith
  have z1 : gapF 0 = 0 := by unfold gapF; simp
  have z2 : gapf 0 = 0 := by unfold TenRequired.gapf; simp
  linarith

/-! ### The mean over the azimuth -/

/-- The height below which the strongest ray at the angles `S` beats `a`. -/
noncomputable def topS (S : Finset ℝ) (ne : S.Nonempty) (u : ℝ) : ℝ := S.sup' ne fun t => |wave 1 (u - t)|

variable {S : Finset ℝ} (ne : S.Nonempty)

lemma continuous_topS : Continuous (topS S ne) :=
  Continuous.finset_sup'_apply _ fun t _ => ((continuous_wave 1).comp (by fun_prop)).abs

lemma wave_flip (s : ℝ) : |wave 1 (s + π)| = |wave 1 s| := WeightedWinners.wave_per 1 s

lemma topS_per (u : ℝ) : topS S ne (u + π) = topS S ne u := by
  unfold topS; congr 1; ext t
  rw [show u + π - t = u - t + π by ring, wave_flip]

lemma wave_le_one (s : ℝ) : |wave 1 s| ≤ 1 := by
  unfold WeightedWinners.wave
  have p := WeightedWinners.root_pos (1 * cos s)
  rw [abs_div, abs_of_pos p, div_le_one p, ← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (by linarith)

lemma topS_mem (u : ℝ) : 0 ≤ topS S ne u ∧ topS S ne u ≤ 1 := by
  obtain ⟨t, ht⟩ := id ne
  exact ⟨(abs_nonneg _).trans (Finset.le_sup' (fun t => |wave 1 (u - t)|) ht), Finset.sup'_le _ _ fun t _ => wave_le_one _⟩

lemma measurable_beat (a b c : E) (t : ℝ) : MeasurableSet {p : E | ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c t⟫_ℝ ^ 2} :=
  measurableSet_lt (by fun_prop) (by fun_prop)

theorem beaten_share {a b c : E} (h : Frame a b c) :
    π * dir.real {p | ∃ t ∈ S, ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c t⟫_ℝ ^ 2} = ∫ u in (0:ℝ)..π, topS S ne u := by
  have hπ := pi_pos
  have ct := continuous_topS ne
  have mA : MeasurableSet {p : E | ∃ t ∈ S, ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c t⟫_ℝ ^ 2} := by
    have : {p : E | ∃ t ∈ S, ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c t⟫_ℝ ^ 2} = ⋃ t ∈ S, {p | ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c t⟫_ℝ ^ 2} := by ext; simp
    rw [this]; exact Finset.measurableSet_biUnion _ fun t _ => measurable_beat a b c t
  have H := polar h mA (P := {q | q.1 < topS S ne q.2}) (measurableSet_lt measurable_fst (ct.measurable.comp measurable_snd))
    (fun z u => by simp only [mem_ofPred_eq, topS_per]) (by
      intro p hp α hα
      have n : (0:ℝ) < ‖p‖ ^ 2 := by have := norm_pos_iff.2 hp; positivity
      obtain ⟨z0, z1⟩ := ht_mem h.na p
      simp only [mem_ofPred_eq, topS, Finset.lt_sup'_iff]
      refine exists_congr fun t => and_congr_right fun _ => ?_
      rw [ht_sq hp, hα t, mul_lt_mul_iff_right₀ n, WeightedWinners.height_lt z0 z1]
      unfold WeightedWinners.wave
      rw [one_mul, ← cos_neg (t - α), neg_sub])
  have e : ∀ u, volume {z | z ∈ Icc 0 1 ∧ (z, u) ∈ {q : ℝ × ℝ | q.1 < topS S ne q.2}} = ENNReal.ofReal (topS S ne u) := by
    intro u
    have : {z | z ∈ Icc 0 1 ∧ (z, u) ∈ {q : ℝ × ℝ | q.1 < topS S ne q.2}} = Ico 0 (topS S ne u) := by
      ext z
      simp only [mem_ofPred_eq, mem_Icc, mem_Ico]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans (topS_mem ne u).2⟩, h.2⟩⟩
    rw [this, Real.volume_Ico, sub_zero]
  simp only [e] at H
  rw [← ofReal_integral_eq_lintegral_ofReal ct.integrableOn_Ioc (.of_forall fun u => (topS_mem ne u).1)] at H
  have := congrArg ENNReal.toReal H
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hπ.le, ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Ioc fun u _ => (topS_mem ne u).1), ← intervalIntegral.integral_of_le hπ.le] at this

/-! ### Ties -/

lemma at_norm {a b c : E} (h : Frame a b c) (t : ℝ) : ‖at' b c t‖ = 1 ∧ ⟪a, at' b c t⟫_ℝ = 0 := by
  have bb := inner_self_one h.nb
  have cc := inner_self_one h.nc
  have cb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.bc
  constructor
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq]
    unfold at'
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, bb, cc, cb, h.bc]
    linear_combination cos_sq_add_sin_sq t
  · unfold at'
    simp only [inner_add_right, real_inner_smul_right, h.ab, h.ac]; ring

lemma tie_null {a b c : E} (h : Frame a b c) (t : ℝ) : dir {p : E | ⟪p, a⟫_ℝ ^ 2 = ⟪p, at' b c t⟫_ℝ ^ 2} = 0 := by
  have ne : ∀ v : E, ‖v‖ = 1 → v ≠ 0 := fun v h => by rintro rfl; simp at h
  obtain ⟨n, o⟩ := at_norm h t
  have := TakeOver.dir_ac (TakeOver.ties_null (ne a h.na) (ne _ n) o)
  simpa [TakeOver.share, h.na, n] using this

lemma measurable_Wins (a b c : E) (S : Finset ℝ) : MeasurableSet (Wins a b c S) := by
  have : Wins a b c S = ⋂ t ∈ S, {p | ⟪p, at' b c t⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2} := by ext; simp [Wins]
  rw [this]
  exact Finset.measurableSet_biInter _ fun t _ => measurableSet_lt (by fun_prop) (by fun_prop)

/-- Winning against `A` and losing to one of `U`: the difference of two probabilities.  Any finite sets. -/
theorem win_lose {a b c : E} (h : Frame a b c) (A U : Finset ℝ) :
    dir.real {p | p ∈ Wins a b c A ∧ ∃ t ∈ U, ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c t⟫_ℝ ^ 2} =
      dir.real (Wins a b c A) - dir.real (Wins a b c (U ∪ A)) := by
  have sub : Wins a b c (U ∪ A) ⊆ Wins a b c A := fun p hp t ht => hp t (Finset.mem_union_right _ ht)
  rw [← measureReal_sdiff sub (measurable_Wins a b c _)]
  refine measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_)
  have nt : ∀ᵐ p ∂dir, ∀ t ∈ U, ⟪p, a⟫_ℝ ^ 2 ≠ ⟪p, at' b c t⟫_ℝ ^ 2 := by
    refine (ae_ball_iff (p := fun p t _ => ⟪p, a⟫_ℝ ^ 2 ≠ ⟪p, at' b c t⟫_ℝ ^ 2) U.countable_toSet).2 fun t _ => ?_
    rw [ae_iff]; simpa using tie_null h t
  filter_upwards [nt] with p hp
  simp only [mem_ofPred_eq, mem_sdiff, Wins, Finset.mem_union]
  refine and_congr_right fun hA => ⟨?_, fun hn => ?_⟩
  · rintro ⟨t, ht, l⟩ hn
    exact absurd (hn t (Or.inl ht)) (not_lt.2 l.le)
  · by_contra hc
    push Not at hc
    refine hn fun t ht => ?_
    rcases ht with ht | ht
    · exact lt_of_le_of_ne (hc t ht) (hp t ht).symm
    · exact hA t ht

theorem wins_share {a b c : E} (h : Frame a b c) :
    π * dir.real (Wins a b c S) = π - ∫ u in (0:ℝ)..π, topS S ne u := by
  rw [← beaten_share ne h]
  have := win_lose h ∅ S
  have e : Wins a b c ∅ = univ := by ext; simp [Wins]
  rw [e, probReal_univ, Finset.union_empty] at this
  simp only [mem_univ, true_and] at this
  rw [this]; ring

/-! ### The sum over the gaps -/

lemma wave_cos {s t : ℝ} (h : |cos s| ≤ |cos t|) : |wave 1 s| ≤ |wave 1 t| := by
  have e : ∀ t, |wave 1 t| = wave 1 (arccos |cos t|) := fun t => by
    unfold WeightedWinners.wave
    rw [cos_arccos (by linarith [abs_nonneg (cos t)]) (abs_cos_le_one t), one_mul, one_mul, sq_abs, abs_div,
      abs_of_pos (WeightedWinners.root_pos _)]
  rw [e t]
  exact TenRequired.abs_wave_le (by rw [cos_arccos (by linarith [abs_nonneg (cos t)]) (abs_cos_le_one t)]; exact h)

/-- `|cos|` on `[α, π - β]` is at most one of the values at `α`, `β`. -/
lemma cos_between {α β θ : ℝ} (a0 : 0 ≤ α) (b0 : 0 ≤ β) (h1 : α ≤ θ) (h2 : θ ≤ π - β) :
    |wave 1 θ| ≤ |wave 1 α| ∨ |wave 1 θ| ≤ |wave 1 β| := by
  have hπ := pi_pos
  rcases le_total θ (π / 2) with h | h
  · left; refine wave_cos ?_
    rw [abs_of_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h)]
    exact (cos_le_cos_of_nonneg_of_le_pi a0 (by linarith) h1).trans (le_abs_self _)
  · right; refine wave_cos ?_
    rw [abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le h (by linarith)), ← cos_pi_sub]
    exact (cos_le_cos_of_nonneg_of_le_pi b0 (by linarith) (by linarith)).trans (le_abs_self _)

lemma wave_symm (s t : ℝ) : |wave 1 (s - t)| = |wave 1 (t - s)| := by rw [← TenRequired.wave_neg, neg_sub]

/-- One gap: `B` is the larger of the two waves of the ends. -/
lemma gap_exact {B : ℝ → ℝ} (cB : Continuous B) {l r : ℝ} (h : l ≤ r) (hr : r ≤ l + π)
    (H1 : ∀ u, l ≤ u → u ≤ r → |wave 1 (u - l)| ≤ B u ∧ |wave 1 (u - r)| ≤ B u)
    (H2 : ∀ u, l ≤ u → u ≤ r → B u ≤ |wave 1 (u - l)| ∨ B u ≤ |wave 1 (u - r)|) :
    ∫ u in l..r, B u = π * gapf (r - l) := by
  have hπ := pi_pos
  have ab : ∀ s, 0 ≤ s → s ≤ π / 2 → |wave 1 s| = wave 1 s := fun s s0 s1 => by
    refine abs_of_nonneg ?_
    unfold WeightedWinners.wave
    exact div_nonneg (by rw [one_mul]; exact cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) s1) (sqrt_nonneg _)
  set d := (l + r) / 2 with hd
  have i1 : ∫ u in l..d, B u = ∫ u in l..d, wave 1 (u - l) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by linarith)] at hu
    have u1 : u ≤ r := by linarith [hu.2]
    show B u = wave 1 (u - l)
    rw [← ab (u - l) (by linarith [hu.1]) (by linarith [hu.2])]
    refine le_antisymm ?_ (H1 u hu.1 u1).1
    rcases H2 u hu.1 u1 with k | k
    · exact k
    · rw [wave_symm u r] at k
      rcases cos_between (α := u - l) (β := u - l) (θ := r - u) (by linarith [hu.1]) (by linarith [hu.1]) (by linarith [hu.2])
        (by linarith [hu.1]) with f | f <;> exact k.trans f
  have i2 : ∫ u in d..r, B u = ∫ u in d..r, wave 1 (r - u) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by linarith)] at hu
    have u1 : l ≤ u := by linarith [hu.1]
    show B u = wave 1 (r - u)
    rw [← ab (r - u) (by linarith [hu.2]) (by linarith [hu.1])]
    refine le_antisymm ?_ (by rw [wave_symm]; exact (H1 u u1 hu.2).2)
    rcases H2 u u1 hu.2 with k | k
    · rcases cos_between (α := r - u) (β := r - u) (θ := u - l) (by linarith [hu.2]) (by linarith [hu.2]) (by linarith [hu.1])
        (by linarith [hu.1]) with f | f <;> exact k.trans f
    · rwa [wave_symm u r] at k
  rw [intervalIntegral.integral_comp_sub_right (fun u => wave 1 u) l] at i1
  rw [intervalIntegral.integral_comp_sub_left (fun u => wave 1 u) r] at i2
  rw [← intervalIntegral.integral_add_adjacent_intervals (cB.intervalIntegrable l d) (cB.intervalIntegrable d r), i1, i2,
    sub_self, sub_self, show d - l = (r - l) / 2 by rw [hd]; ring, show r - d = (r - l) / 2 by rw [hd]; ring]
  unfold TenRequired.gapf
  field_simp; ring

/-- **The integral over consecutive gaps.** -/
lemma list_int {B : ℝ → ℝ} (cB : Continuous B) {r : ℝ} (xs : List ℝ) : ∀ l, l ≤ r → r ≤ l + π → (l :: xs).Pairwise (· < ·) →
    (∀ x ∈ xs, x < r) → (∀ u, l ≤ u → u ≤ r → ∀ c, c = l ∨ c = r ∨ c ∈ xs → |wave 1 (u - c)| ≤ B u) →
    (∀ u, l ≤ u → u ≤ r → ∃ c, (c = l ∨ c = r ∨ c ∈ xs) ∧ B u ≤ |wave 1 (u - c)|) →
    ∫ u in l..r, B u = π * gapSum gapf l xs r := by
  induction xs with
  | nil =>
    intro l h hr _ _ H1 H2
    refine gap_exact cB h hr (fun u a b => ⟨H1 u a b l (by simp), H1 u a b r (by simp)⟩) fun u a b => ?_
    obtain ⟨c, hc, k⟩ := H2 u a b
    rcases hc with rfl | rfl | hc
    · exact Or.inl k
    · exact Or.inr k
    · exact absurd hc (List.not_mem_nil)
  | cons x xs ih =>
    intro l h hr pw hx H1 H2
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 pw
    obtain ⟨p3, -⟩ := List.pairwise_cons.1 p2
    have lx := p1 x (by simp)
    have xr := hx x (by simp)
    have one := gap_exact cB lx.le (by linarith) (fun u a b => ⟨H1 u a (by linarith) l (by simp), H1 u a (by linarith) x (by simp)⟩)
      fun u a b => by
        obtain ⟨c, hc, k⟩ := H2 u a (by linarith)
        have big : x ≤ c → c ≤ r → B u ≤ |wave 1 (u - l)| ∨ B u ≤ |wave 1 (u - x)| := fun h1 h2 => by
          rw [wave_symm u c] at k
          rcases cos_between (α := x - u) (β := u - l) (θ := c - u) (by linarith) (by linarith) (by linarith) (by linarith) with f | f
          · right; rw [wave_symm u x]; exact k.trans f
          · left; exact k.trans f
        rcases hc with rfl | rfl | hc
        · exact Or.inl k
        · exact big xr.le le_rfl
        · rcases List.mem_cons.1 hc with rfl | hc
          · exact Or.inr k
          · exact big (p3 c hc).le (hx c (List.mem_cons_of_mem _ hc)).le
    have rest := ih x xr.le (by linarith) p2 (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      (fun u a b c hc => H1 u (by linarith) b c (by
        rcases hc with rfl | rfl | hc
        · simp
        · simp
        · right; right; exact List.mem_cons_of_mem _ hc))
      fun u a b => by
        obtain ⟨c, hc, k⟩ := H2 u (by linarith) b
        rcases hc with rfl | rfl | hc
        · rcases cos_between (α := u - x) (β := r - u) (θ := u - c) (by linarith) (by linarith) (by linarith) (by linarith) with f | f
          · exact ⟨x, by simp, k.trans f⟩
          · exact ⟨r, by simp, by rw [wave_symm u r]; exact k.trans f⟩
        · exact ⟨c, by simp, k⟩
        · rcases List.mem_cons.1 hc with rfl | hc
          · exact ⟨c, by simp, k⟩
          · exact ⟨c, by simp [hc], k⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (cB.intervalIntegrable l x) (cB.intervalIntegrable x r), one, rest]
    simp only [gapSum]; ring

lemma gapSum_congr {g g' : ℝ → ℝ} {r D : ℝ} (hg : ∀ t, 0 ≤ t → t ≤ D → g t = g' t) (xs : List ℝ) : ∀ l, l ≤ r → r ≤ l + D →
    (l :: xs).Pairwise (· < ·) → (∀ x ∈ xs, x < r) → gapSum g l xs r = gapSum g' l xs r := by
  induction xs with
  | nil => intro l h1 h2 _ _; exact hg _ (by linarith) (by linarith)
  | cons x xs ih =>
    intro l h1 h2 pw hx
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 pw
    have lx := p1 x (by simp)
    have xr := hx x (by simp)
    simp only [gapSum]
    rw [hg _ (by linarith) (by linarith), ih x xr.le (by linarith) p2 fun y hy => hx y (List.mem_cons_of_mem _ hy)]

/-- **The gap formula for a list.** -/
theorem gap_list {a b c : E} (h : Frame a b c) {l : ℝ} {xs : List ℝ} (pw : (l :: xs).Pairwise (· < ·)) (hx : ∀ x ∈ xs, x < l + π) :
    dir.real (Wins a b c (l :: xs).toFinset) = 1 - gapSum gapF l xs (l + π) := by
  have hπ := pi_pos
  have ne : (l :: xs).toFinset.Nonempty := ⟨l, by simp⟩
  have w := wins_share ne h
  have per : ∫ u in (0:ℝ)..π, topS _ ne u = ∫ u in l..(l + π), topS _ ne u := TwoAverages.period (topS_per ne) l
  have fl : ∀ u, |wave 1 (u - (l + π))| = |wave 1 (u - l)| := fun u => by rw [← wave_flip (u - (l + π))]; congr 2; ring
  rw [per, list_int (continuous_topS ne) (r := l + π) xs l (by linarith) le_rfl pw hx (fun u _ _ c hc => by
      have key : ∀ c ∈ (l :: xs).toFinset, |wave 1 (u - c)| ≤ topS _ ne u := fun c hc => Finset.le_sup' (fun t => |wave 1 (u - t)|) hc
      rcases hc with rfl | rfl | hc
      · exact key c (by simp)
      · rw [fl]; exact key l (by simp)
      · exact key c (by simp [hc])) (fun u _ _ => by
      obtain ⟨c, hc, k⟩ := Finset.exists_mem_eq_sup' ne fun t => |wave 1 (u - t)|
      refine ⟨c, ?_, k.le⟩
      simp only [List.mem_toFinset, List.mem_cons] at hc
      tauto), ← gapSum_congr (D := π) (fun t h0 h1 => gapf_eq h0 h1) xs l (by linarith) le_rfl pw hx] at w
  have : π * dir.real (Wins a b c (l :: xs).toFinset) = π * (1 - gapSum gapF l xs (l + π)) := by rw [w]; ring
  exact mul_left_cancel₀ hπ.ne' this

/-- **The gap formula.** -/
theorem gapFormula : GapFormula := by
  intro a b c h S ne hS
  have srt := S.sortedLT_sort.pairwise
  have mem : ∀ x, x ∈ S.sort (· ≤ ·) ↔ x ∈ S := fun x => Finset.mem_sort _
  have eS : (S.sort (· ≤ ·)).toFinset = S := Finset.sort_toFinset _ _
  unfold GG
  generalize S.sort (· ≤ ·) = L at *
  cases L with
  | nil => rw [← eS] at ne; simp at ne
  | cons x xs =>
    have := gap_list h srt fun y hy => by
      have := hS y ((mem y).1 (List.mem_cons_of_mem _ hy)) x ((mem x).1 (by simp)); linarith
    rw [eS] at this; exact this

end ThirtySixContacts
