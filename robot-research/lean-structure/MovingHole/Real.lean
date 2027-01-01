import MovingHole.Claim
import RestoredHoles.Main

/-! # The averages for real rays, and the theorem without repairs (107f, section 2) -/

open MeasureTheory Finset TriangleRules FrameCover SeventyTwo HoleLimits RestoredHoles
open scoped InnerProductSpace ENNReal
open scoped Classical

namespace MovingHole

/-- The bound for the chance that a given neighbour erases a ray (half the chance of a conflict). -/
noncomputable def qq : ℝ := 0.025093855

theorem ell_half (c : Fin 3 → ℝ) : ell c ≤ Real.pi / 2 := by
  unfold ell ellpq; simp only; split_ifs
  · exact (Real.arctan_lt_pi_div_two _).le
  · exact Real.pi_div_two_pos.le

theorem Q_half {U : ℝ → ℝ} (T : MoreLoss U) (a : ℝ) : Q a ≤ qq := by
  have h : Q a ≤ Q (Real.pi / 2) := by
    rw [Q_eq, Q_eq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact integral_mono (int_min a) (int_min _) fun p => by
      have := ell_half fun i => p i
      simp only; rw [min_eq_right this]; exact min_le_right _ _
  have := T.bound (Real.pi / 2) Real.pi_div_two_pos.le
  have := T.at90
  unfold qq; linarith

variable {V : Type} [Fintype V] {x : V → E}

/-- The frames in which `w` erases `v`. -/
def By (x : V → E) (v w : V) : Set (Fin 3 → E) := {e | Beats (coo e (x w)) (coo e (x v))}

theorem meas_By (x : V → E) (v w : V) : MeasurableSet (By x v w) := by
  have hm : Measurable fun e : Fin 3 → E => (coo e (x w), coo e (x v)) := by unfold coo; fun_prop
  exact hm meas_beats

/-- One neighbour erases a ray with chance at most `qq`. -/
theorem by_le {U : ℝ → ℝ} (T : MoreLoss U) (hx : Rays x) {μ : Measure (Fin 3 → E)} (hμ : Uniform μ) {v w : V} (a : (orthGraph x).Adj v w) :
    μ (By x v w) ≤ ENNReal.ofReal qq := by
  obtain ⟨f, g, h, H⟩ := ex_axis (hx.ne_zero v)
  obtain ⟨β, r, r0, e⟩ := ex_angle H (hx.ne_zero w) a.2
  have eq : By x v w = ErB (x v) f g {β} := by
    ext z; simp only [By, ErB, Set.mem_ofPred_eq, mem_singleton, exists_eq_left]
    rw [e, coo_smul, beats_smul r0]
  have := erase_le hμ H {β} (gp := fun φ => rep (φ - φ)) fun φ hφ => ⟨(rep_mem _).1, φ, hφ, rfl⟩
  rw [eq]
  refine this.trans ?_
  rw [image_singleton, sum_singleton]
  exact ENNReal.ofReal_le_ofReal (Q_half T _)

theorem er_le {U : ℝ → ℝ} (T : MoreLoss U) (hx : Rays x) {μ : Measure (Fin 3 → E)} (hμ : Uniform μ) (v : V) :
    ∑ w ∈ (orthGraph x).neighborFinset v, μ (By x v w) ≤ ENNReal.ofReal (deg x v * qq) := by
  calc _ ≤ ∑ w ∈ (orthGraph x).neighborFinset v, ENNReal.ofReal qq := sum_le_sum fun w hw => by_le T hx hμ ((SimpleGraph.mem_neighborFinset _ _ _).1 hw)
    _ = _ := by rw [sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]; rfl

theorem Er_by (v : V) {μ : Measure (Fin 3 → E)} : μ (Er x v) ≤ ∑ w ∈ (orthGraph x).neighborFinset v, μ (By x v w) := by
  have : Er x v = ⋃ w ∈ (orthGraph x).neighborFinset v, By x v w := by ext e; simp [Er, By]
  rw [this]; exact measure_biUnion_finset_le _ _

/-- The erasures in the frame `e`. -/
def er (x : V → E) (e : Fin 3 → E) (v w : V) : Prop := (orthGraph x).Adj v w ∧ e ∈ By x v w

theorem er_pos {e : Fin 3 → E} {v : V} : 0 < Ce (er x e) v ↔ e ∈ Er x v := by
  unfold Ce; rw [card_pos]
  exact ⟨fun ⟨w, h⟩ => ⟨w, (mem_filter.1 h).2⟩, fun ⟨w, h⟩ => ⟨w, mem_filter.2 ⟨mem_univ _, h⟩⟩⟩

/-- `lab` gives every ray the index of a largest coordinate. -/
def Lab (x : V → E) (e : Fin 3 → E) (lab : V → Fin 3) : Prop := ∀ v, |coo e (x v) (lab v)| = mx (coo e (x v))

theorem ex_lab (x : V → E) (e : Fin 3 → E) : ∃ lab, Lab x e lab := by
  choose lab hlab using fun v => ex_mx (coo e (x v)); exact ⟨lab, fun v => (hlab v).symm⟩

/-- In every frame (ties included). -/
theorem frame {e : Fin 3 → E} {lab : V → Fin 3} (h : Lab x e lab) : Frame (orthGraph x) lab (er x e) where
  one v w a l := by
    have h1 := h v; have h2 := h w; rw [← l] at h2
    rcases le_total (nn (coo e (x w)) * mx (coo e (x v))) (nn (coo e (x v)) * mx (coo e (x w))) with k | k
    · exact Or.inl ⟨a, ⟨_, h1, h2⟩, k⟩
    · exact Or.inr ⟨a.symm, ⟨_, h2, h1⟩, k⟩

/-- **A flat Kochen-Specker system**: every ray in one or two bases. -/
structure Flat (x : V → E) : Prop where
  ks : IsKS x
  covered : ∀ v, Covered x v
  two : ∀ v, mult x v ≤ 2

theorem Flat.rays (F : Flat x) : Rays x := ⟨F.ks.ne_zero, F.ks.not_parallel⟩

theorem Flat.two_holes (F : Flat x) (A : Finset V) (d : V → Fin 3) (h : Proper (orthGraph x) A d) : 2 ≤ #A := by
  have h1 := weight_three F.ks (H := A) ⟨d, fun v w hv hw a => h v w hv hw a⟩
  have h2 : ∑ v ∈ A, mult x v ≤ ∑ _v ∈ A, 2 := sum_le_sum fun v _ => F.two v
  rw [sum_const, smul_eq_mul] at h2; omega

/-- The rays with at least six neighbours. -/
noncomputable def Hi (x : V → E) : Finset V := {v | 6 ≤ deg x v}

/-- **The mean of the claim.**  If a repaired labelling in every frame (given by `Ho` and `c`) never has exactly two holes and a move, then the mean number of holes, the chances to
erase the rays with at most five neighbours and the mean numbers of erasing conflicts of the others sum to at least six. -/
theorem mean_six (F : Flat x) {μ : Measure (Fin 3 → E)} (hμ : Uniform μ) (Ho : (Fin 3 → E) → Finset V)
    (h : ∀ᵐ e ∂μ, ∃ lab c, Lab x e lab ∧ Repaired (orthGraph x) lab (er x e) (Ho e) c ∧ ¬(#(Ho e) = 2 ∧ ∃ a b, Move (orthGraph x) (Ho e) c a b)) :
    6 ≤ ∫⁻ e, (#(Ho e) : ℝ≥0∞) ∂μ + (∑ v ∈ univ.filter (fun v => v ∉ Hi x), μ (Er x v) + ∑ v ∈ Hi x, ∑ w ∈ (orthGraph x).neighborFinset v, μ (By x v w)) := by
  have := hμ.prob
  let S : (Fin 3 → E) → ℝ≥0∞ := fun e => ∑ v ∈ univ.filter (fun v => v ∉ Hi x), (Er x v).indicator 1 e + ∑ v ∈ Hi x, ∑ w ∈ (orthGraph x).neighborFinset v, (By x v w).indicator 1 e
  have mS1 : Measurable fun e => ∑ v ∈ univ.filter (fun v => v ∉ Hi x), (Er x v).indicator (1 : (Fin 3 → E) → ℝ≥0∞) e :=
    Finset.measurable_sum _ fun v _ => measurable_one.indicator (meas_Er x v)
  have mS2 : Measurable fun e => ∑ v ∈ Hi x, ∑ w ∈ (orthGraph x).neighborFinset v, (By x v w).indicator (1 : (Fin 3 → E) → ℝ≥0∞) e :=
    Finset.measurable_sum _ fun v _ => Finset.measurable_sum _ fun w _ => measurable_one.indicator (meas_By x v w)
  have eS : ∫⁻ e, S e ∂μ = ∑ v ∈ univ.filter (fun v => v ∉ Hi x), μ (Er x v) + ∑ v ∈ Hi x, ∑ w ∈ (orthGraph x).neighborFinset v, μ (By x v w) := by
    simp only [S]
    rw [lintegral_add_left mS1, lintegral_finsetSum _ fun v _ => measurable_one.indicator (meas_Er x v),
      lintegral_finsetSum _ fun v _ => Finset.measurable_sum _ fun w _ => measurable_one.indicator (meas_By x v w)]
    congr 1
    · exact sum_congr rfl fun v _ => lintegral_indicator_one (meas_Er x v)
    · refine sum_congr rfl fun v _ => ?_
      rw [lintegral_finsetSum _ fun w _ => measurable_one.indicator (meas_By x v w)]
      exact sum_congr rfl fun w _ => lintegral_indicator_one (meas_By x v w)
  have mS : Measurable S := mS1.add mS2
  rw [← eS, ← lintegral_add_right _ mS]
  calc (6 : ℝ≥0∞) = ∫⁻ _, 6 ∂μ := by rw [lintegral_const, measure_univ, mul_one]
    _ ≤ _ := by
      refine lintegral_mono_ae ?_
      filter_upwards [h] with e he
      obtain ⟨lab, c, hl, r, no⟩ := he
      have f := frame hl
      have val : S e = ((∑ v ∈ univ.filter (fun v => v ∉ Hi x), (if 0 < Ce (er x e) v then 1 else 0) + ∑ v ∈ Hi x, Ce (er x e) v : ℕ) : ℝ≥0∞) := by
        simp only [S]; push_cast
        congr 1
        · refine sum_congr rfl fun v _ => ?_
          by_cases k : e ∈ Er x v
          · rw [Set.indicator_of_mem k, if_pos (er_pos.2 k)]; rfl
          · rw [Set.indicator_of_notMem k, if_neg fun q => k (er_pos.1 q)]
        · refine sum_congr rfl fun v _ => ?_
          have : Ce (er x e) v = #{w ∈ (orthGraph x).neighborFinset v | e ∈ By x v w} := by
            unfold Ce; congr 1; ext w; simp only [mem_filter, mem_univ, true_and, SimpleGraph.mem_neighborFinset]; rfl
          rw [this, card_filter]; push_cast
          exact sum_congr rfl fun w _ => by simp [Set.indicator]
      rw [val]
      have key : 6 ≤ #(Ho e) + (∑ v ∈ univ.filter (fun v => v ∉ Hi x), (if 0 < Ce (er x e) v then 1 else 0) + ∑ v ∈ Hi x, Ce (er x e) v) := by
        have hl := holes_le r (Hi x)
        have h2 := F.two_holes _ _ r.proper
        by_cases e2 : #(Ho e) = 2
        · rw [← add_assoc]
          exact claim f r F.two_holes (fun v _ k => mem_filter.2 ⟨mem_univ _, k⟩) fun m => no ⟨e2, m⟩
        · omega
      exact_mod_cast key

/-- The line of section 2. -/
theorem line {d : ℕ} (hd : 2 ≤ d) : (d ≤ 5 → min ((6 - d) * ka + (d - 4) * kb) (d * qq) + min ((6 - d) * ka + (d - 4) * kb) (d * qq) ≤ 4 * ka + (d - 4) * (kb + 3 * qq - 2 * ka)) ∧
    (6 ≤ d → (6 - d) * ka + (d - 4) * kb + d * qq ≤ 4 * ka + (d - 4) * (kb + 3 * qq - 2 * ka)) := by
  constructor
  · intro h
    have l := min_le_left ((6 - d) * ka + (d - 4) * kb) (d * qq)
    have r := min_le_right ((6 - d) * ka + (d - 4) * kb) (d * qq)
    revert l r
    generalize min ((6 - d) * ka + (d - 4) * kb) (d * qq) = m
    unfold ka kb qq
    interval_cases d <;> push_cast <;> intro l r <;> linarith
  · intro h
    have : (6 : ℝ) ≤ d := by exact_mod_cast h
    unfold ka kb qq; linarith

theorem deg_two {v : V} (h : Covered x v) : 2 ≤ deg x v := by
  obtain ⟨w, u, h1, h2, h3⟩ := h
  rw [deg, ← SimpleGraph.card_neighborFinset_eq_degree, ← card_pair h3.ne]
  exact card_le_card fun z hz => by
    rw [SimpleGraph.mem_neighborFinset]
    rcases mem_insert.1 hz with rfl | hz
    · exact h1
    · rw [mem_singleton.1 hz]; exact h2

/-- **The theorem without repairs**: with at most 64 right angles on 29 rays, or 63 on 30, some frame has exactly two erased rays, and its labels admit a move. -/
def Plain : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → (Fintype.card V = 29 ∧ angles x ≤ 64 ∨ Fintype.card V = 30 ∧ angles x ≤ 63) →
  ∃ (e : Fin 3 → E) (lab : V → Fin 3), Orthonormal ℝ e ∧ Lab x e lab ∧ #{v | e ∈ Er x v} = 2 ∧ Proper (orthGraph x) {v | e ∈ Er x v} lab ∧
    ∃ a b, Move (orthGraph x) {v | e ∈ Er x v} lab a b

theorem plain {U : ℝ → ℝ} (T : MoreLoss U) : Plain := by
  intro V _ x F hn
  by_contra no
  obtain ⟨μ, hμ⟩ := exists_uniform
  have := hμ.prob
  have same : ∀ e, ({v | 0 < Ce (er x e) v} : Finset V) = ({v | e ∈ Er x v} : Finset V) := fun e => by ext v; simp [er_pos]
  have h6 := mean_six F hμ (fun e => {v | e ∈ Er x v}) <| by
    filter_upwards [hμ.orthonormal] with e he
    obtain ⟨lab, hl⟩ := ex_lab x e
    have r := (frame hl).plain
    rw [same] at r
    exact ⟨lab, lab, hl, r, fun ⟨h2, m⟩ => no ⟨e, lab, he, hl, h2, r.proper, m⟩⟩
  have e1 : ∫⁻ e, (#({v | e ∈ Er x v} : Finset V) : ℝ≥0∞) ∂μ = ∑ v, μ (Er x v) := by
    have : ∀ e, (#({v | e ∈ Er x v} : Finset V) : ℝ≥0∞) = ∑ v, (Er x v).indicator 1 e := fun e => by
      rw [card_filter]; push_cast; exact sum_congr rfl fun v _ => by simp [Set.indicator]
    simp only [this]
    rw [lintegral_finsetSum _ fun v _ => measurable_one.indicator (meas_Er x v)]
    exact sum_congr rfl fun v _ => lintegral_indicator_one (meas_Er x v)
  have hx := F.rays
  let ln : V → ℝ := fun v => 4 * ka + ((deg x v : ℝ) - 4) * (kb + 3 * qq - 2 * ka)
  have pc : ∀ v, μ (Er x v) ≤ ENNReal.ofReal ((6 - deg x v) * ka + (deg x v - 4) * kb) := fun v => by
    have := cost_le hμ T.toLossTable hx v
    unfold cost at this; rwa [if_neg fun k => k.2 (F.covered v), add_zero] at this
  have pq : ∀ v, μ (Er x v) ≤ ENNReal.ofReal (deg x v * qq) := fun v => (Er_by v).trans (er_le T hx hμ v)
  have pm : ∀ v, μ (Er x v) ≤ ENNReal.ofReal (min ((6 - deg x v) * ka + (deg x v - 4) * kb) (deg x v * qq)) := fun v => by
    rcases le_total ((6 - (deg x v : ℝ)) * ka + (deg x v - 4) * kb) (deg x v * qq) with h | h
    · rw [min_eq_left h]; exact pc v
    · rw [min_eq_right h]; exact pq v
  have c0 : ∀ v, 0 ≤ (6 - (deg x v : ℝ)) * ka + (deg x v - 4) * kb := fun v => by
    have : (0 : ℝ) ≤ deg x v := by positivity
    have : (2 : ℝ) ≤ deg x v := by exact_mod_cast deg_two (F.covered v)
    unfold ka kb; linarith
  have q0 : ∀ v, 0 ≤ (deg x v : ℝ) * qq := fun v => by unfold qq; positivity
  have tot : ∑ v, μ (Er x v) + (∑ v ∈ univ.filter (fun v => v ∉ Hi x), μ (Er x v) + ∑ v ∈ Hi x, ∑ w ∈ (orthGraph x).neighborFinset v, μ (By x v w)) ≤ ENNReal.ofReal (∑ v, ln v) := by
    have l0 : ∀ v, 0 ≤ ln v := fun v => by
      have l := line (deg_two (F.covered v))
      rcases Nat.lt_or_ge (deg x v) 6 with h | h
      · exact (add_nonneg (le_min (c0 v) (q0 v)) (le_min (c0 v) (q0 v))).trans (l.1 (by omega))
      · exact (add_nonneg (c0 v) (q0 v)).trans (l.2 h)
    rw [ENNReal.ofReal_sum_of_nonneg fun v _ => l0 v]
    have sp : ∑ v ∈ univ.filter (fun v => v ∉ Hi x), μ (Er x v) + ∑ v ∈ Hi x, ∑ w ∈ (orthGraph x).neighborFinset v, μ (By x v w) =
        ∑ v, if v ∈ Hi x then ∑ w ∈ (orthGraph x).neighborFinset v, μ (By x v w) else μ (Er x v) := sum_split _ _ _
    rw [sp, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have l := line (deg_two (F.covered v))
    split_ifs with hv
    · have h : 6 ≤ deg x v := (mem_filter.1 hv).2
      refine (add_le_add (pc v) (er_le T hx hμ v)).trans ?_
      rw [← ENNReal.ofReal_add (c0 v) (q0 v)]; exact ENNReal.ofReal_le_ofReal (l.2 h)
    · have h : ¬6 ≤ deg x v := fun k => hv (mem_filter.2 ⟨mem_univ _, k⟩)
      refine (add_le_add (pm v) (pm v)).trans ?_
      rw [← ENNReal.ofReal_add (le_min (c0 v) (q0 v)) (le_min (c0 v) (q0 v))]; exact ENNReal.ofReal_le_ofReal (l.1 (by omega))
  rw [e1] at h6
  have h7 := h6.trans tot
  have sm : ∑ v, ln v = Fintype.card V * (4 * ka) + (2 * angles x - 4 * Fintype.card V) * (kb + 3 * qq - 2 * ka) := by
    have hs : (∑ v, (deg x v : ℝ)) = 2 * angles x := by exact_mod_cast sum_deg
    simp only [ln]; rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul, sum_sub_distrib, hs, sum_const, card_univ, nsmul_eq_mul]; ring
  have lt : ∑ v, ln v < 6 := by
    rw [sm]
    rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h2 : (angles x : ℝ) ≤ 64 := by exact_mod_cast h2
      rw [h1]; unfold ka kb qq; push_cast; linarith
    · have h2 : (angles x : ℝ) ≤ 63 := by exact_mod_cast h2
      rw [h1]; unfold ka kb qq; push_cast; linarith
  have : ENNReal.ofReal (∑ v, ln v) < 6 := by
    rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by simp]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 lt
  exact absurd h7 (not_le.2 this)

end MovingHole
