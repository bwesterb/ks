import OddCycles.Ring

/-!
# Section 1 of 045b: the share of the sphere

A supporting plane `⟪p, c⟫ = 0` of the region at one of its points `p₀`, polar coordinates around `p₀`, and "Pythagoras" for two
points of the region at azimuths that differ by a right angle: `cos ρ cos σ = cos (distance) > 2√2/3`.  (The text projects to a
plane and uses the isodiametric inequality; the bound here is a little better.)
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace OddCycles

open TriangleRules (E)
open TwoAverages (Cand Az polar az_azim measurable_cand)
open Polygon StarBases Mates SharedWinner PatternRule

variable {k : ℕ}

/-- Successful with positive inner products. -/
def KK (y : ZMod k → E) (p : E) : Prop := ∀ i, ‖p‖ < √3 * ⟪p, y i⟫_ℝ

/-- A supporting plane. -/
lemma support (ho : Odd k) {y : ZMod k → E} (ny : ∀ i, ‖y i‖ = 1) (orth : ∀ i, ⟪y i, y (i + 1)⟫_ℝ = 0) {p₁ : E} (h1 : KK y p₁) :
    ∃ p₀ c : E, ‖p₀‖ = 1 ∧ ‖c‖ = 1 ∧ ⟪p₀, c⟫_ℝ = 0 ∧ (∀ p, KK y p → 0 ≤ ⟪p, c⟫_ℝ) ∧ ∀ p, KK y p → DD * ‖p‖ ≤ ⟪p, p₀⟫_ℝ := by
  have r3 : 0 < √3 := by positivity
  let C : Set E := {p | ‖p‖ = 1 ∧ ∀ i, ‖p‖ ≤ √3 * ⟪p, y i⟫_ℝ}
  have norm : ∀ p, KK y p → 0 < ‖p‖ ∧ ‖p‖⁻¹ • p ∈ C := by
    intro p h
    have p0 : 0 < ‖p‖ := norm_pos_iff.2 fun h0 => by have := h 0; simp [h0] at this
    have n : ‖‖p‖⁻¹ • p‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p0.ne']
    refine ⟨p0, n, fun i => ?_⟩
    rw [n, real_inner_smul_left, mul_left_comm, inv_mul_eq_div, one_le_div p0]
    exact (h i).le
  have cC : IsCompact C := by
    refine (isCompact_sphere (0:E) 1).of_isClosed_subset ?_ fun p hp => by simpa using hp.1
    refine (isClosed_eq continuous_norm continuous_const).inter ?_
    show IsClosed {p : E | ∀ i, ‖p‖ ≤ √3 * ⟪p, y i⟫_ℝ}
    rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)
  have pos : ∀ p ∈ C, ∀ i, 0 < ⟪p, y i⟫_ℝ := fun p hp i => by
    have := hp.2 i; rw [hp.1] at this
    by_contra h; push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos r3.le h; linarith
  obtain ⟨w, nw, yw⟩ := exists_perp (y 0)
  obtain ⟨p₀, h0, hm⟩ := cC.exists_isMinOn ⟨_, (norm p₁ h1).2⟩ (f := fun p => ⟪p, w⟫_ℝ / ⟪p, y 0⟫_ℝ)
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => (pos p hp 0).ne')
  set m := ⟪p₀, w⟫_ℝ / ⟪p₀, y 0⟫_ℝ with hmm
  let n := w - m • y 0
  have n0 : n ≠ 0 := fun h => by
    have : ⟪w, n⟫_ℝ = 1 := by
      simp only [n, inner_sub_right, real_inner_smul_right, real_inner_comm (y 0) w, yw, real_inner_self_eq_norm_sq, nw]; ring
    rw [h, inner_zero_right] at this; norm_num at this
  have nn := norm_pos_iff.2 n0
  refine ⟨p₀, ‖n‖⁻¹ • n, h0.1, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nn.ne'], ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have := (pos p₀ h0 0).ne'
    simp only [n, real_inner_smul_right, inner_sub_right, hmm]
    field_simp; ring
  · obtain ⟨p0, hC⟩ := norm p hp
    have h := hm hC
    have hy := pos _ hC 0
    simp only [mem_ofPred_eq, ← hmm] at h
    rw [real_inner_smul_left] at hy
    rw [real_inner_smul_left, real_inner_smul_left, mul_div_mul_left _ _ (inv_ne_zero p0.ne'),
      le_div_iff₀ (pos_of_mul_pos_right hy (inv_nonneg.2 p0.le))] at h
    simp only [n, real_inner_smul_right, inner_sub_right]
    exact mul_nonneg (inv_nonneg.2 nn.le) (by linarith)
  · have lim : ∀ ε : ℝ, 0 < ε → DD * ‖p‖ * ‖p₀ + ε • p₁‖ ≤ ⟪p, p₀ + ε • p₁⟫_ℝ := by
      intro ε he
      refine (oriented ho ny orth hp fun i => ?_).le
      have a := h0.2 i
      have b := mul_lt_mul_of_pos_left (h1 i) he
      rw [inner_add_left, real_inner_smul_left]
      have := norm_add_le p₀ (ε • p₁)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos he] at this
      linarith
    have t1 : Filter.Tendsto (fun ε : ℝ => DD * ‖p‖ * ‖p₀ + ε • p₁‖) (nhdsWithin 0 (Ioi 0)) (nhds (DD * ‖p‖ * ‖p₀ + (0:ℝ) • p₁‖)) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    have t2 : Filter.Tendsto (fun ε : ℝ => ⟪p, p₀ + ε • p₁⟫_ℝ) (nhdsWithin 0 (Ioi 0)) (nhds ⟪p, p₀ + (0:ℝ) • p₁⟫_ℝ) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    have := le_of_tendsto_of_tendsto t1 t2 (by filter_upwards [self_mem_nhdsWithin] with ε he using lim ε he)
    simpa [h0.1] using this

/-- The direction at height `z` and azimuth `u`. -/
noncomputable def pt (a b c : E) (z u : ℝ) : E := z • a + √(1 - z ^ 2) • at' b c u

section
variable {a b c : E}

lemma pt_pole (h : Frame a b c) (z u : ℝ) : ⟪pt a b c z u, a⟫_ℝ = z := by
  have := (h.turn u).ab
  rw [pt, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm a (at' b c u), this,
    real_inner_self_eq_norm_sq, h.na]; ring

lemma pt_side (h : Frame a b c) (z u : ℝ) : ⟪pt a b c z u, c⟫_ℝ = √(1 - z ^ 2) * Real.sin u := by
  rw [pt, inner_add_left, real_inner_smul_left, real_inner_smul_left, h.ac, at', inner_add_left, real_inner_smul_left,
    real_inner_smul_left, h.bc, real_inner_self_eq_norm_sq, h.nc]; ring

lemma pt_pi (z u : ℝ) : pt a b c z (u + Real.pi) = z • a - √(1 - z ^ 2) • at' b c u := by
  rw [pt, at', at', Real.cos_add_pi, Real.sin_add_pi]; module

lemma pt_two_pi (z u : ℝ) : pt a b c z (u + Real.pi + Real.pi) = pt a b c z u := by
  rw [pt, pt, at', at', add_assoc, ← two_mul, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma pt_right (h : Frame a b c) (z z' u : ℝ) : ⟪pt a b c z u, pt a b c z' (u + Real.pi / 2)⟫_ℝ = z * z' := by
  have t := h.turn u
  have ca : ⟪at' b c u, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact t.ab
  simp only [pt, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, t.ac, t.bc, ca,
    real_inner_self_eq_norm_sq, h.na]
  ring

lemma pt_norm (h : Frame a b c) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (u : ℝ) : ‖pt a b c z u‖ = 1 := by
  have t := h.turn u
  have ca : ⟪at' b c u, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact t.ab
  refine Polygon.norm_one ?_
  simp only [pt, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, t.ab, ca,
    real_inner_self_eq_norm_sq, norm_smul, h.na, t.nb, mul_one, Real.norm_eq_abs, sq_abs, mul_zero, add_zero, zero_add]
  have := Real.mul_self_sqrt (show 0 ≤ 1 - z ^ 2 by nlinarith [hz.1, hz.2])
  linear_combination this

lemma refl_pt (h : Frame a b c) (z u : ℝ) : refl a (pt a b c z u) = -pt a b c z (u + Real.pi) := by
  rw [pt_pi, pt, map_add, map_smul, map_smul, refl_self, refl_orth (h.turn u).ab]; module

/-- Coordinates of a direction. -/
lemma pt_of_az (h : Frame a b c) {p : E} (hp : p ≠ 0) {α : ℝ} (hα : Az a b c p α) :
    ∃ r : ℝ, r ≠ 0 ∧ (p = r • pt a b c (ht a p) α ∨ p = r • pt a b c (ht a p) (α + Real.pi)) := by
  have n := norm_pos_iff.2 hp
  have t := h.turn α
  have hz := ht_mem h.na p
  have r2 : √(1 - ht a p ^ 2) ^ 2 = 1 - ht a p ^ 2 := Real.sq_sqrt (by nlinarith [hz.1, hz.2])
  have e1 : ⟪p, at' b c α⟫_ℝ ^ 2 = (‖p‖ * √(1 - ht a p ^ 2)) ^ 2 := by
    rw [hα α, sub_self, Real.cos_zero, mul_pow, r2]; ring
  have e2 : ⟪p, at' b c (α + Real.pi / 2)⟫_ℝ = 0 := by
    have := hα (α + Real.pi / 2)
    rw [add_sub_cancel_left, Real.cos_pi_div_two] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 (by rw [this]; ring)
  have e3 : ⟪p, a⟫_ℝ = ‖p‖ * ht a p ∨ ⟪p, a⟫_ℝ = -(‖p‖ * ht a p) := by
    have := TwoAverages.ht_sq (a := a) hp
    rw [← mul_pow] at this
    exact sq_eq_sq_iff_eq_or_eq_neg.1 this
  have ex : p = ⟪p, a⟫_ℝ • a + ⟪p, at' b c α⟫_ℝ • at' b c α := by
    refine ext_inner_left ℝ fun w => ?_
    rw [norm_sq_frame t.na t.nb t.nc t.ab t.ac t.bc w p, e2, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    ring
  rw [pt_pi]
  rcases e3 with e3 | e3 <;> rcases sq_eq_sq_iff_eq_or_eq_neg.1 e1 with e | e <;> rw [e3, e] at ex
  · exact ⟨‖p‖, n.ne', Or.inl (by rw [pt]; exact ex.trans (by module))⟩
  · exact ⟨‖p‖, n.ne', Or.inr (ex.trans (by module))⟩
  · exact ⟨-‖p‖, by simpa using hp, Or.inr (ex.trans (by module))⟩
  · exact ⟨-‖p‖, by simpa using hp, Or.inl (by rw [pt]; exact ex.trans (by module))⟩

end

lemma hold_smul {x : ZMod k → E} {r : ℝ} (hr : r ≠ 0) (p : E) : Hold x (r • p) ↔ Hold x p := by
  refine forall_congr' fun i => ?_
  unfold Cand
  rw [norm_smul, mul_pow, real_inner_smul_left, mul_pow, Real.norm_eq_abs, sq_abs, mul_left_comm,
    mul_lt_mul_iff_right₀ (by positivity)]

lemma hold_neg {x : ZMod k → E} (p : E) : Hold x (-p) ↔ Hold x p := by
  rw [← neg_one_smul ℝ]; exact hold_smul (by norm_num) p

lemma measurable_hold (x : ZMod k → E) (hk : k ≠ 0) : MeasurableSet {p | Hold x p} := by
  have : NeZero k := ⟨hk⟩
  unfold Hold
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i => measurable_cand _

/-- The bound for the two slices at azimuths that differ by a right angle. -/
lemma two_slices {D : ℝ} (D0 : 0 < D) (D1 : D ≤ 1) {S S' : Set ℝ} (h1 : ∀ z ∈ S, z ≤ 1 ∧ D ≤ z) (h2 : ∀ z ∈ S', z ≤ 1 ∧ D ≤ z)
    (h : ∀ z ∈ S, ∀ z' ∈ S', D ≤ z * z') : volume S + volume S' ≤ ENNReal.ofReal (2 - 2 * √D) := by
  let i := sInf (insert 1 S); let i' := sInf (insert 1 S')
  have bd : ∀ {S : Set ℝ}, (∀ z ∈ S, z ≤ 1 ∧ D ≤ z) → D ≤ sInf (insert 1 S) ∧ sInf (insert 1 S) ≤ 1 ∧ S ⊆ Icc (sInf (insert 1 S)) 1 := by
    intro S hS
    have b : BddBelow (insert 1 S) := ⟨D, by rintro z (rfl | hz); exacts [D1, (hS z hz).2]⟩
    refine ⟨le_csInf (insert_nonempty _ _) ?_, csInf_le b (mem_insert _ _), fun z hz => ⟨csInf_le b (mem_insert_of_mem _ hz), (hS z hz).1⟩⟩
    rintro z (rfl | hz); exacts [D1, (hS z hz).2]
  obtain ⟨a1, a2, a3⟩ := bd h1
  obtain ⟨b1, b2, b3⟩ := bd h2
  have all : ∀ z ∈ insert 1 S, ∀ z' ∈ insert 1 S', D ≤ z * z' := by
    rintro z (rfl | hz) z' (rfl | hz')
    · simpa using D1
    · simpa using (h2 z' hz').2
    · simpa using (h1 z hz).2
    · exact h z hz z' hz'
  have low : D ≤ i * i' := by
    have z0 : ∀ z ∈ insert 1 S, 0 < z := by rintro z (rfl | hz); exacts [one_pos, D0.trans_le (h1 z hz).2]
    have s1 : ∀ z ∈ insert 1 S, D ≤ z * i' := fun z hz => by
      rw [← div_le_iff₀' (z0 z hz)]
      exact le_csInf (insert_nonempty _ _) fun z' hz' => by rw [div_le_iff₀' (z0 z hz)]; exact all z hz z' hz'
    have i0 : 0 < i' := D0.trans_le b1
    rw [← div_le_iff₀ i0]
    exact le_csInf (insert_nonempty _ _) fun z hz => by rw [div_le_iff₀ i0]; exact s1 z hz
  have am : 2 * √D ≤ i + i' := by
    have : √D ≤ (i + i') / 2 := by
      rw [Real.sqrt_le_left (by linarith [D0.trans_le a1, D0.trans_le b1])]
      nlinarith [sq_nonneg (i - i')]
    linarith
  calc volume S + volume S' ≤ volume (Icc i 1) + volume (Icc i' 1) := add_le_add (measure_mono a3) (measure_mono b3)
    _ = ENNReal.ofReal ((1 - i) + (1 - i')) := by
      rw [Real.volume_Icc, Real.volume_Icc, ENNReal.ofReal_add (by linarith) (by linarith)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

/-- **The share of the sphere** that keeps an odd ring above the threshold is at most `(1 - √(2√2/3))/2 = 0.01451`. -/
theorem share_le (ho : Odd k) {x : ZMod k → E} (nx : ∀ i, ‖x i‖ = 1) (orth : ∀ i, ⟪x i, x (i + 1)⟫_ℝ = 0) :
    dir.real {p | Hold x p} ≤ (1 - √DD) / 2 := by
  have D0 := DD_pos; have D1 := DD_lt.le
  have hπ := Real.pi_pos
  set S := {p | Hold x p} with hS
  by_cases ne : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 ne, measureReal_empty]
    have := Real.sqrt_le_one.2 D1; linarith
  obtain ⟨p₁, h1⟩ := ne
  have ny := turned_norm nx p₁
  have oy := turned_orth orth p₁
  set y := turned x p₁ with hy
  have sd : ∀ p ∈ S, KK y p ∨ KK y (-p) := fun p hp =>
    (side ho nx orth h1 hp).imp_right fun h i => by rw [norm_neg]; exact h i
  obtain ⟨p₂, h2⟩ : ∃ p, KK y p := (sd p₁ h1).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  obtain ⟨a, c, na, nc, ac, plus, near⟩ := support ho ny oy h2
  obtain ⟨b, hb⟩ := exists_third na nc ac
  have fr : Frame a b c := ⟨na, hb.na, nc, by rw [real_inner_comm]; exact hb.ab, ac, hb.ac⟩
  have mS : MeasurableSet S := measurable_hold x ho.pos.ne'
  have mR : MeasurableSet (refl a ⁻¹' S) := (refl a).continuous.measurable mS
  let P : Set (ℝ × ℝ) := {q | pt a b c q.1 q.2 ∈ S ∨ pt a b c q.1 (q.2 + Real.pi) ∈ S}
  have mP : MeasurableSet P := by
    have m1 : Measurable fun q : ℝ × ℝ => pt a b c q.1 q.2 := by unfold pt at'; fun_prop
    have m2 : Measurable fun q : ℝ × ℝ => pt a b c q.1 (q.2 + Real.pi) := by unfold pt at'; fun_prop
    exact (m1 mS).union (m2 mS)
  -- positive side for points of height ≥ 0
  have pk : ∀ z ∈ Icc (0:ℝ) 1, ∀ u, pt a b c z u ∈ S → KK y (pt a b c z u) := by
    intro z hz u h
    refine (sd _ h).resolve_right fun h' => ?_
    have := near _ h'
    rw [norm_neg, pt_norm fr hz, inner_neg_left, pt_pole fr] at this
    linarith [hz.1]
  have kz : ∀ z ∈ Icc (0:ℝ) 1, ∀ u, KK y (pt a b c z u) → DD ≤ z := by
    intro z hz u h
    have := near _ h
    rwa [pt_norm fr hz, pt_pole fr, mul_one] at this
  let f : ℝ → ℝ≥0∞ := fun u => volume {z | z ∈ Icc (0:ℝ) 1 ∧ (z, u) ∈ P}
  have mf : Measurable f := by
    have m : MeasurableSet ((Icc (0:ℝ) 1 ×ˢ univ) ∩ P) := (measurableSet_Icc.prod MeasurableSet.univ).inter mP
    have := measurable_measure_prodMk_right (μ := (volume : Measure ℝ)) m
    convert this using 1
    ext u; simp only [f]; congr 1; ext z; simp
  -- a slice
  let I : ℝ → Set ℝ := fun u => {z | z ∈ Icc (0:ℝ) 1 ∧ KK y (pt a b c z u)}
  have sl : ∀ u, 0 < u → u < Real.pi → f u ≤ volume (I u) := by
    intro u u0 u1
    have : {z | z ∈ Icc (0:ℝ) 1 ∧ (z, u) ∈ P} ⊆ I u ∪ {1} := by
      rintro z ⟨hz, h | h⟩
      · exact Or.inl ⟨hz, pk z hz u h⟩
      · right
        have := plus _ (pk z hz _ h)
        rw [pt_side fr, Real.sin_add_pi] at this
        have s := Real.sin_pos_of_pos_of_lt_pi u0 u1
        have r := Real.sqrt_nonneg (1 - z ^ 2)
        have r0 : √(1 - z ^ 2) = 0 := by
          by_contra h
          have := mul_pos (lt_of_le_of_ne r (Ne.symm h)) s
          linarith
        rw [Real.sqrt_eq_zero (by nlinarith [hz.1, hz.2])] at r0
        have : (z - 1) * (z + 1) = 0 := by linear_combination -r0
        rcases mul_eq_zero.1 this with h | h
        · exact mem_singleton_iff.2 (by linarith)
        · linarith [hz.1]
    refine (measure_mono this).trans ((measure_union_le _ _).trans ?_)
    rw [Real.volume_singleton, add_zero]
  have pair : ∀ u, 0 < u → u < Real.pi / 2 → f u + f (u + Real.pi / 2) ≤ ENNReal.ofReal (2 - 2 * √DD) := by
    intro u u0 u1
    refine (add_le_add (sl u u0 (by linarith)) (sl _ (by linarith) (by linarith))).trans ?_
    refine two_slices D0 D1 (fun z hz => ⟨hz.1.2, kz z hz.1 _ hz.2⟩) (fun z hz => ⟨hz.1.2, kz z hz.1 _ hz.2⟩) fun z hz z' hz' => ?_
    have := oriented ho ny oy hz.2 hz'.2
    rw [pt_norm fr hz.1, pt_norm fr hz'.1, pt_right fr] at this
    linarith
  have int : ∫⁻ u in Ioc 0 Real.pi, f u ≤ ENNReal.ofReal (Real.pi * (1 - √DD)) := by
    have sp : Ioc (0:ℝ) Real.pi = Ioc 0 (Real.pi / 2) ∪ Ioc (Real.pi / 2) Real.pi := (Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
    rw [sp, lintegral_union measurableSet_Ioc (by rw [disjoint_left]; rintro u ⟨-, h⟩ ⟨h', -⟩; linarith)]
    have sh : ∫⁻ u in Ioc (Real.pi / 2) Real.pi, f u = ∫⁻ u in Ioc 0 (Real.pi / 2), f (u + Real.pi / 2) := by
      have mp := measurePreserving_add_right (volume : Measure ℝ) (Real.pi / 2)
      rw [← mp.setLIntegral_comp_preimage measurableSet_Ioc mf]
      congr 2; ext u; simp only [mem_preimage, mem_Ioc]
      constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
    rw [sh, ← lintegral_add_left mf, setLIntegral_congr Ioo_ae_eq_Ioc.symm]
    calc _ ≤ ∫⁻ _ in Ioo 0 (Real.pi / 2), ENNReal.ofReal (2 - 2 * √DD) := setLIntegral_mono' measurableSet_Ioo fun u hu => pair u hu.1 hu.2
      _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by have := Real.sqrt_le_one.2 D1; linarith)]
        congr 1; ring
  have pol := polar fr (A := S ∪ refl a ⁻¹' S) (mS.union mR) (P := P) mP
    (fun z u => by simp only [P, mem_ofPred_eq, pt_two_pi]; tauto) (fun p hp α hα => by
      obtain ⟨r, r0, h | h⟩ := pt_of_az fr hp hα
      · have e1 : p ∈ S ↔ pt a b c (ht a p) α ∈ S := by conv_lhs => rw [h]
                                                        exact hold_smul r0 _
        have e2 : refl a p ∈ S ↔ pt a b c (ht a p) (α + Real.pi) ∈ S := by
          conv_lhs => rw [h, map_smul, refl_pt fr]
          exact (hold_smul r0 _).trans (hold_neg _)
        exact or_congr e1 e2
      · have e1 : p ∈ S ↔ pt a b c (ht a p) (α + Real.pi) ∈ S := by conv_lhs => rw [h]
                                                                    exact hold_smul r0 _
        have e2 : refl a p ∈ S ↔ pt a b c (ht a p) α ∈ S := by
          conv_lhs => rw [h, map_smul, refl_pt fr, pt_two_pi]
          exact (hold_smul r0 _).trans (hold_neg _)
        exact (or_congr e1 e2).trans or_comm)
  -- the two halves overlap in a plane only
  have dj : AEDisjoint dir S (refl a ⁻¹' S) := by
    refine measure_mono_null (t := {p : E | ⟪p, c⟫_ℝ = 0}) (fun p ⟨h, h'⟩ => ?_)
      (TakeOver.dir_ac (TakeOver.hyperplane_null (by rw [← norm_ne_zero_iff, nc]; norm_num)))
    have n' : ∀ q, ⟪refl a q, c⟫_ℝ = ⟪q, c⟫_ℝ := fun q => by
      rw [inner_refl, refl_orth ac]
    have a' : ∀ q, ⟪refl a q, a⟫_ℝ = -⟪q, a⟫_ℝ := fun q => by
      rw [inner_refl, refl_self, inner_neg_right]
    have n0 : ∀ q, KK y q → 0 < ⟪q, a⟫_ℝ := fun q hq => by
      refine lt_of_lt_of_le (mul_pos D0 (norm_pos_iff.2 fun h0 => ?_)) (near q hq)
      have := hq 0; simp [h0] at this
    have neg : ∀ q r : E, ⟪-q, r⟫_ℝ = -⟪q, r⟫_ℝ := fun q r => inner_neg_left q r
    show ⟪p, c⟫_ℝ = 0
    rcases sd _ h with g | g <;> rcases sd _ h' with g' | g' <;>
      · have p1 := plus _ g; have p2 := plus _ g'; have q1 := n0 _ g; have q2 := n0 _ g'
        simp only [neg, n', a'] at p1 p2 q1 q2
        linarith
  have half : dir (refl a ⁻¹' S) = dir S := (dir_preserving (refl a)).measure_preimage mS.nullMeasurableSet
  rw [measure_union₀ mR.nullMeasurableSet dj, half, ← two_mul] at pol
  have fin := pol.le.trans int
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top fin
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hπ.le, ENNReal.toReal_ofReal
    (mul_nonneg hπ.le (by have := Real.sqrt_le_one.2 D1; linarith)), ENNReal.toReal_ofNat] at this
  have := le_of_mul_le_mul_left this hπ
  rw [measureReal_def]; linarith

/-- In numbers: better than the bound (1) of the text. -/
theorem share_num : (1 - √DD) / 2 < 0.014509 ∧ (0.014509 : ℝ) < (3 * √2 - 4) / 16 := by
  have h2 : (1.41421356:ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  constructor
  · have : (0.970983:ℝ) < √DD := by
      rw [Real.lt_sqrt (by norm_num)]; unfold DD; norm_num at h2 ⊢; linarith
    linarith
  · linarith

end OddCycles
