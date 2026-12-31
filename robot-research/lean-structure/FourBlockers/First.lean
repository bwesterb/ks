import FourBlockers.Statement
import ThreeForced.Three
import FlatBudget.Pair

/-!
# 057m, section 3: the first two sectors

`first_sector`: `x ⟂ e`; `x` wins one of its bases and `e` wins its base, with a fixed relative sign: at most half of the two one-sided costs.
`small_loss`: the cost at `e` when `x` is near a mate of `e` (057j section 4: `420000 β`).
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace FourBlockers

open TriangleRules (E)
open StarBases Polygon Mates PatternRule
open TakeOver FlatBudget
open SharedWinner hiding ht
open Independent (ht an)
open OddCycleMean (pt_eq)

theorem share_unit {p a : E} (ha : ‖a‖ = 1) : share p a = ⟪p, a⟫_ℝ ^ 2 := by unfold share; rw [ha]; simp

theorem half_of_sign {e v : E} (hev : ⟪e, v⟫_ℝ = 0) {A : Set E} (hA : ∀ p, refl e p ∈ A ↔ p ∈ A) :
    2 * dir.real {p | p ∈ A ∧ 0 < ⟪p, e⟫_ℝ * ⟪p, v⟫_ℝ} ≤ dir.real A := by
  set S : Set E := {p | 0 < ⟪p, e⟫_ℝ * ⟪p, v⟫_ℝ} with hS
  have mS : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  have h1 : refl e ⁻¹' (A ∩ S) ⊆ A \ S := by
    rintro p ⟨h1, h2⟩
    refine ⟨(hA p).1 h1, fun h3 => ?_⟩
    have h2 : 0 < ⟪refl e p, e⟫_ℝ * ⟪refl e p, v⟫_ℝ := h2
    have h3 : 0 < ⟪p, e⟫_ℝ * ⟪p, v⟫_ℝ := h3
    rw [inner_refl_self, inner_refl_orth hev] at h2
    linarith
  have h2 : dir.real (refl e ⁻¹' (A ∩ S)) = dir.real (A ∩ S) := by rw [dir_real, dir_real, sh_refl]
  have h3 := measureReal_mono (μ := dir) h1 (measure_ne_top _ _)
  have h4 := measureReal_inter_add_sdiff (μ := dir) (s := A) mS (measure_ne_top _ _)
  have h5 : {p | p ∈ A ∧ 0 < ⟪p, e⟫_ℝ * ⟪p, v⟫_ℝ} = A ∩ S := rfl
  rw [h5]; linarith

/-- The cost at a winner with `r` bases. -/
noncomputable def cost (r : ℕ) : ℝ := if r = 1 then 155524 else 234944

theorem winner_loss {x e : E} (hx : ‖x‖ = 1) (he : ‖e‖ = 1) (xe : ⟪x, e⟫_ℝ = 0) {r : ℕ} {B : Fin r → E × E} (hB : Bases12 x B) :
    10 ^ 7 * dir.real {p | p ∈ RayWins x B ∧ ⟪p, x⟫_ℝ ^ 2 < ⟪p, e⟫_ℝ ^ 2} ≤ cost r := by
  have n0 : ∀ {v : E}, ‖v‖ = 1 → v ≠ 0 := by rintro v hv rfl; simp at hv
  have A : Around (ι := Fin r) (κ := Unit) x B (fun _ => e) :=
    ⟨n0 hx, fun k => n0 (hB.frame k).nb, fun k => n0 (hB.frame k).nc, fun k => (hB.frame k).ab, fun k => (hB.frame k).ac, fun k => (hB.frame k).bc,
      fun _ => n0 he, fun _ => xe⟩
  have e1 : {p | p ∈ RayWins x B ∧ ⟪p, x⟫_ℝ ^ 2 < ⟪p, e⟫_ℝ ^ 2} ⊆ LS x B (fun _ : Unit => e) := by
    rintro p ⟨⟨k, h1, h2⟩, h3⟩
    refine ⟨⟨k, ?_, ?_⟩, (), ?_⟩
    · rw [share_unit hx, share_unit (hB.frame k).nb]; exact h1
    · rw [share_unit hx, share_unit (hB.frame k).nc]; exact h2
    · rw [share_unit hx, share_unit he]; exact h3
  have h := measureReal_mono (μ := dir) e1 (measure_ne_top _ _)
  unfold cost
  have : Nonempty (Fin r) := by rcases hB.one_two with rfl | rfl <;> exact ⟨0⟩
  rcases hB.one_two with hr | hr
  · have := one_one A (by rw [Fintype.card_fin, hr]); rw [ite_eq_left hr]; linarith
  · have := two_one A (by rw [Fintype.card_fin, hr]); rw [ite_eq_right (by omega)]; linarith

/-- The first axis of a frame wins its base and is beaten by `x`. -/
def Lost (a b c x : E) : Set E := {p | (⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) ∧ ⟪p, a⟫_ℝ ^ 2 < ⟪p, x⟫_ℝ ^ 2}

theorem lost_flat {a b c x : E} (h : Frame a b c) (hx : ‖x‖ = 1) (xa : ⟪x, a⟫_ℝ = 0) : 10 ^ 7 * dir.real (Lost a b c x) ≤ 155524 := by
  have := winner_loss (r := 1) (B := fun _ => (b, c)) h.na hx (by rw [real_inner_comm]; exact xa) ⟨Or.inl rfl, fun _ => h⟩
  unfold cost at this
  rw [ite_eq_left rfl] at this
  have sub : Lost a b c x ⊆ {p | p ∈ RayWins a (r := 1) (fun _ => (b, c)) ∧ ⟪p, a⟫_ℝ ^ 2 < ⟪p, x⟫_ℝ ^ 2} := fun p hp => ⟨⟨0, hp.1⟩, hp.2⟩
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono sub (measure_ne_top _ _)) (by norm_num)) this

theorem tie_null {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) : dir.real {p : E | ⟪p, a⟫_ℝ ^ 2 = ⟪p, b⟫_ℝ ^ 2} = 0 := by
  have n0 : ∀ {v : E}, ‖v‖ = 1 → v ≠ 0 := by rintro v hv rfl; simp at hv
  have : {p : E | ⟪p, a⟫_ℝ ^ 2 = ⟪p, b⟫_ℝ ^ 2} = {p | share p a = share p b} := by
    ext p; simp only [mem_ofPred_eq, share_unit ha, share_unit hb]
  rw [this, measureReal_def, dir_ac (ties_null (n0 ha) (n0 hb) hab)]; rfl

/-- **One of the first two sectors.**  `L`: a bound for the cost at the axis `a`. -/
theorem first_sector {a b c x : E} (h : Frame a b c) (hx : ‖x‖ = 1) (xa : ⟪x, a⟫_ℝ = 0) {r : ℕ} {B : Fin r → E × E} (hB : Bases12 x B) {L : ℝ}
    (hL : 10 ^ 7 * dir.real (Lost a b c x) ≤ L) {J : Set E}
    (hJ : ∀ p ∈ J, p ∈ RayWins x B ∧ ⟪p, b⟫_ℝ ^ 2 ≤ ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 ≤ ⟪p, a⟫_ℝ ^ 2 ∧ 0 < ⟪p, a⟫_ℝ * ⟪p, x⟫_ℝ) :
    10 ^ 7 * dir.real J ≤ (cost r + L) / 2 := by
  have ax : ⟪a, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact xa
  set A := {p | p ∈ RayWins x B ∧ ⟪p, x⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2}
  have h1 := winner_loss hx h.na xa hB
  -- the reflections
  have r1 := half_of_sign (e := x) (v := a) xa (A := A) fun p => by
    have e2 : ∀ k, ⟪refl x p, (B k).1⟫_ℝ = ⟪p, (B k).1⟫_ℝ ∧ ⟪refl x p, (B k).2⟫_ℝ = ⟪p, (B k).2⟫_ℝ := fun k =>
      ⟨inner_refl_orth (hB.frame k).ab p, inner_refl_orth (hB.frame k).ac p⟩
    simp only [A, RayWins, mem_ofPred_eq, inner_refl_self, inner_refl_orth xa, fun k => (e2 k).1, fun k => (e2 k).2, neg_sq]
  have r2 := half_of_sign (e := a) (v := x) ax (A := Lost a b c x) fun p => by
    simp only [Lost, mem_ofPred_eq, inner_refl_self, inner_refl_orth ax, inner_refl_orth h.ab, inner_refl_orth h.ac, neg_sq]
  have hs : J ⊆ ({p | p ∈ A ∧ 0 < ⟪p, x⟫_ℝ * ⟪p, a⟫_ℝ} ∪ {p | p ∈ Lost a b c x ∧ 0 < ⟪p, a⟫_ℝ * ⟪p, x⟫_ℝ}) ∪
      ({p | ⟪p, a⟫_ℝ ^ 2 = ⟪p, x⟫_ℝ ^ 2} ∪ ({p | ⟪p, b⟫_ℝ ^ 2 = ⟪p, a⟫_ℝ ^ 2} ∪ {p | ⟪p, c⟫_ℝ ^ 2 = ⟪p, a⟫_ℝ ^ 2})) := by
    intro p hp
    obtain ⟨w, h2, h3, h4⟩ := hJ p hp
    rcases lt_trichotomy (⟪p, a⟫_ℝ ^ 2) (⟪p, x⟫_ℝ ^ 2) with g | g | g
    · rcases h2.eq_or_lt with h2 | h2
      · exact Or.inr (Or.inr (Or.inl h2))
      rcases h3.eq_or_lt with h3 | h3
      · exact Or.inr (Or.inr (Or.inr h3))
      exact Or.inl (Or.inr ⟨⟨⟨h2, h3⟩, g⟩, h4⟩)
    · exact Or.inr (Or.inl g)
    · exact Or.inl (Or.inl ⟨⟨w, g⟩, by rwa [mul_comm]⟩)
  have m1 := (measureReal_mono (μ := dir) hs (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have m2 := measureReal_union_le (μ := dir) {p | p ∈ A ∧ 0 < ⟪p, x⟫_ℝ * ⟪p, a⟫_ℝ} {p | p ∈ Lost a b c x ∧ 0 < ⟪p, a⟫_ℝ * ⟪p, x⟫_ℝ}
  have m3 := measureReal_union_le (μ := dir) {p : E | ⟪p, a⟫_ℝ ^ 2 = ⟪p, x⟫_ℝ ^ 2} ({p | ⟪p, b⟫_ℝ ^ 2 = ⟪p, a⟫_ℝ ^ 2} ∪ {p | ⟪p, c⟫_ℝ ^ 2 = ⟪p, a⟫_ℝ ^ 2})
  have m4 := measureReal_union_le (μ := dir) {p : E | ⟪p, b⟫_ℝ ^ 2 = ⟪p, a⟫_ℝ ^ 2} {p | ⟪p, c⟫_ℝ ^ 2 = ⟪p, a⟫_ℝ ^ 2}
  rw [tie_null h.na hx ax] at m3
  rw [tie_null h.nb h.na (by rw [real_inner_comm]; exact h.ab), tie_null h.nc h.na (by rw [real_inner_comm]; exact h.ac)] at m4
  linarith

set_option maxHeartbeats 800000 in
/-- **The cost at an axis with a blocker near another axis**: `x = β b + γ c`, `0 ≤ β ≤ 1/5`. -/
theorem small_loss {a b c x : E} (h : Frame a b c) (hx : ‖x‖ = 1) (xa : ⟪x, a⟫_ℝ = 0) (x0 : 0 < ⟪x, b⟫_ℝ) (x1 : ⟪x, b⟫_ℝ ≤ 1 / 5) (xc : 0 < ⟪x, c⟫_ℝ) :
    10 ^ 7 * dir.real (Lost a b c x) ≤ 83600 := by
  have hπ := Real.pi_pos
  have xn := h.norm_sq x
  rw [hx, xa] at xn
  set β := ⟪x, b⟫_ℝ with hβ
  set γ := ⟪x, c⟫_ℝ with hγ
  obtain ⟨ω, ω0, ω1, ω2, s1, c1⟩ : ∃ ω : ℝ, 0 ≤ ω ∧ ω ≤ 2016 / 10000 ∧ ω ≤ Real.pi / 2 ∧ Real.sin ω = β ∧ Real.cos ω = γ := by
    refine ⟨Real.arcsin β, Real.arcsin_nonneg.2 x0.le, ?_, Real.arcsin_le_pi_div_two _, Real.sin_arcsin (by linarith) (by linarith), ?_⟩
    · rw [Real.arcsin_le_iff_le_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith [Real.pi_gt_three]⟩]
      have := (abs_le.1 (Real.sin_bound (x := 2016 / 10000) (by norm_num [abs_of_pos]))).1
      rw [abs_of_pos (by norm_num)] at this
      norm_num at this; linarith
    · rw [Real.cos_arcsin, show 1 - β ^ 2 = γ ^ 2 by linarith, Real.sqrt_sq xc.le]
  set A : Set E := {p | p ∈ Lost a b c x ∧ 0 < ⟪p, a⟫_ℝ ∧ 0 < ⟪p, x⟫_ℝ} with hA
  have ax : ⟪a, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact xa
  -- four copies
  have cov : Lost a b c x ⊆ (A ∪ {p | -p ∈ A}) ∪ (refl a ⁻¹' A ∪ {p | -p ∈ refl a ⁻¹' A}) := by
    intro p hp
    have nr : ∀ q, q ∈ Lost a b c x → -q ∈ Lost a b c x := fun q hq => by simpa only [Lost, mem_ofPred_eq, inner_neg_left, neg_sq] using hq
    have rr : ∀ q, q ∈ Lost a b c x → refl a q ∈ Lost a b c x := fun q hq => by
      simpa only [Lost, mem_ofPred_eq, inner_refl_self, inner_refl_orth ax, inner_refl_orth h.ab, inner_refl_orth h.ac, neg_sq] using hq
    have a0 : ⟪p, a⟫_ℝ ≠ 0 := fun h0 => by
      have := hp.1.1; rw [h0] at this; nlinarith [sq_nonneg ⟪p, b⟫_ℝ]
    have x0 : ⟪p, x⟫_ℝ ≠ 0 := fun h0 => by
      have := hp.2; rw [h0] at this; nlinarith [sq_nonneg ⟪p, a⟫_ℝ]
    rcases a0.lt_or_gt with ha | ha <;> rcases x0.lt_or_gt with hx | hx
    · exact Or.inl (Or.inr ⟨nr p hp, by rw [inner_neg_left]; linarith, by rw [inner_neg_left]; linarith⟩)
    · exact Or.inr (Or.inl ⟨rr p hp, by rw [inner_refl_self]; linarith, by rw [inner_refl_orth ax]; exact hx⟩)
    · exact Or.inr (Or.inr ⟨rr _ (nr p hp), by rw [inner_refl_self, inner_neg_left]; linarith, by rw [inner_refl_orth ax, inner_neg_left]; linarith⟩)
    · exact Or.inl (Or.inl ⟨hp, ha, hx⟩)
  have m1 := (measureReal_mono (μ := dir) cov (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have m2 := measureReal_union_le (μ := dir) A {p | -p ∈ A}
  have m3 := measureReal_union_le (μ := dir) (refl a ⁻¹' A) {p | -p ∈ refl a ⁻¹' A}
  have q1 : dir.real {p | -p ∈ A} = dir.real A := by rw [dir_real, dir_real, sh_neg]
  have q2 : dir.real (refl a ⁻¹' A) = dir.real A := by rw [dir_real, dir_real, sh_refl]
  have q3 : dir.real {p | -p ∈ refl a ⁻¹' A} = dir.real A := by rw [dir_real, sh_neg, ← dir_real, q2]
  rw [q1] at m2
  rw [q2, q3] at m3
  -- one copy, in slices of length `ω`
  have F : Frame a c b := ⟨h.na, h.nc, h.nb, h.ac, h.ab, by rw [real_inner_comm]; exact h.bc⟩
  let κ : ℝ → ℝ := fun t => Real.arccos (t / √(1 - t ^ 2))
  have mκ : Measurable κ := Real.measurable_arccos.comp (by fun_prop)
  let P : Set (ℝ × ℝ) := {q | q.1 ∈ Icc (57735 / 100000 : ℝ) (70711 / 100000) ∧ κ q.1 ≤ q.2 ∧ q.2 ≤ κ q.1 + ω}
  have mP : MeasurableSet P := (measurable_fst measurableSet_Icc).inter
    ((measurableSet_le (mκ.comp measurable_fst) measurable_snd).inter (measurableSet_le measurable_snd ((mκ.comp measurable_fst).add_const ω)))
  have sl := Islands.sh_slices F (A := A) mP (w := fun _ => ω) (s := 57735 / 100000) (t := 70711 / 100000) (by norm_num) continuousOn_const (fun _ _ => ω0)
    (fun q hq => hq.1) (fun y _ => by
      refine (measure_mono (t := Icc (κ y) (κ y + ω)) fun z hz => hz.2).trans ?_
      rw [Real.volume_Icc, add_sub_cancel_left]) (fun p hp => ?_)
  · rw [intervalIntegral.integral_const, smul_eq_mul] at sl
    have e4 : (10 : ℝ) ^ 7 * dir.real (Lost a b c x) ≤ 10 ^ 7 * (4 * sh A) := by rw [← dir_real]; linarith
    refine e4.trans ?_
    have e5 : sh A ≤ 1 / (4 * Real.pi) * ((70711 / 100000 - 57735 / 100000) * (2016 / 10000)) :=
      sl.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have e6 : (10 : ℝ) ^ 7 * (4 * (1 / (4 * Real.pi) * ((70711 / 100000 - 57735 / 100000) * (2016 / 10000)))) =
        (10 ^ 7 * ((70711 / 100000 - 57735 / 100000) * (2016 / 10000))) / Real.pi := by field_simp
    have e7 : (10 ^ 7 * ((70711 / 100000 - 57735 / 100000) * (2016 / 10000))) / Real.pi ≤ 83600 := by
      rw [div_le_iff₀ hπ]; linarith [Real.pi_gt_d4]
    linarith
  · obtain ⟨⟨⟨l1, l2⟩, l3⟩, a0, x2⟩ := hp
    have p0 : p ≠ 0 := by rintro rfl; simp at a0
    have np := norm_pos_iff.2 p0
    obtain ⟨e1, e2, e3⟩ := pt_eq F p0
    have hbd : an c b p ∈ Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc _
    set t := ht a p with ht'
    set η := an c b p with hη
    set ρ := √(1 - t ^ 2) with hρ
    have r0 : 0 ≤ ρ := Real.sqrt_nonneg _
    have t0 : 0 < t := by rw [e1] at a0; exact (mul_pos_iff_of_pos_left np).1 a0
    have px : ⟪p, x⟫_ℝ = ‖p‖ * (ρ * Real.cos (η - ω)) := by
      rw [ThreeForced.inner_frame h p x, xa, ← hβ, ← hγ, e2, e3, Real.cos_sub, s1, c1]; ring
    have k1 : t < ρ * Real.cos (η - ω) := by
      have : ⟪p, a⟫_ℝ < ⟪p, x⟫_ℝ := lt_of_pow_lt_pow_left₀ 2 x2.le l3
      rw [px, e1] at this; exact lt_of_mul_lt_mul_left this np.le
    have r1 : 0 < ρ := lt_of_le_of_ne r0 fun h0 => by rw [← h0] at k1; linarith
    have r2 : ρ ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (Real.sqrt_pos.1 r1).le
    have k2 : (ρ * Real.cos η) ^ 2 < t ^ 2 := by
      rw [e1, e2] at l2
      exact lt_of_mul_lt_mul_left ((mul_pow _ _ 2).symm.trans_lt (l2.trans_eq (mul_pow _ _ 2))) (sq_nonneg _)
    have k3 : (ρ * Real.sin η) ^ 2 < t ^ 2 := by
      rw [e1, e3] at l1
      exact lt_of_mul_lt_mul_left ((mul_pow _ _ 2).symm.trans_lt (l1.trans_eq (mul_pow _ _ 2))) (sq_nonneg _)
    have k4 : t < ρ := k1.trans_le (by have := Real.cos_le_one (η - ω); nlinarith)
    have k5 : 1 / 3 ≤ t ^ 2 := by
      have : (ρ * Real.cos η) ^ 2 + (ρ * Real.sin η) ^ 2 = ρ ^ 2 := by rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
      linarith
    have k6 : t ^ 2 ≤ 1 / 2 := by have := pow_lt_pow_left₀ k4 t0.le two_ne_zero; linarith
    -- the azimuth
    have c2 : t / ρ < 1 := (div_lt_one r1).2 k4
    have c3 : 0 < t / ρ := div_pos t0 r1
    have cκ : ρ * Real.cos (κ t) = t := by
      show ρ * Real.cos (Real.arccos (t / ρ)) = t
      rw [Real.cos_arccos (by linarith) c2.le]; field_simp
    have κ0 : 0 ≤ κ t := Real.arccos_nonneg _
    have κ1 : κ t ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 c3.le
    have w1 : -(Real.pi / 2) ≤ η := by
      by_contra hn
      push Not at hn
      have a1 : Real.cos η ≤ 0 := by
        rw [← Real.cos_neg]; exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [hbd.1])
      have a2 : Real.sin η ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) hbd.1.le
      rw [Real.cos_sub, s1, c1] at k1
      have : Real.cos η * γ + Real.sin η * β ≤ 0 := by
        have := mul_nonneg (neg_nonneg.2 a1) xc.le; have := mul_nonneg (neg_nonneg.2 a2) x0.le; linarith
      nlinarith
    have w2 : |η - ω| < κ t := by
      by_contra hn
      push Not at hn
      have a3 : |η - ω| ≤ Real.pi := abs_le.2 ⟨by linarith, by linarith [hbd.2]⟩
      have := Real.cos_le_cos_of_nonneg_of_le_pi κ0 a3 hn
      rw [Real.cos_abs] at this
      nlinarith
    have w3 : κ t < |η| := by
      by_contra hn
      push Not at hn
      have := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg η) (by linarith) hn
      rw [Real.cos_abs] at this
      have a4 : t ≤ ρ * Real.cos η := by nlinarith
      have := pow_le_pow_left₀ t0.le a4 2
      linarith
    obtain ⟨w4, w5⟩ := abs_lt.1 w2
    have w6 : κ t ≤ η := by
      rcases abs_cases η with ⟨g, -⟩ | ⟨g, -⟩ <;> rw [g] at w3 <;> linarith
    exact ⟨a0, ⟨⟨le_of_sq_le_sq (le_trans (by norm_num) k5) t0.le, le_of_sq_le_sq (k6.trans (by norm_num)) (by norm_num)⟩, w6, by linarith⟩⟩

end FourBlockers
