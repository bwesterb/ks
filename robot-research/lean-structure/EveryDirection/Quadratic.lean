import EveryDirection.Rule

/-!
# The density `3 (p·q)²` (section 1 of the text) and the mass of a set of given area (section 2)
-/

open MeasureTheory Set
open Polygon PatternRule
open scoped InnerProductSpace ENNReal
open Classical TriangleRules OneMistake Islands Exchange

namespace EveryDirection

open StarBases (gap g c45 c45_sq c45_gt c45_lt un norm_un)

variable {V : Type} {x : V → E} {T Q : Finset (Finset V)}

lemma wt_dens (p q : E) : wt p q = dens [0, 3] p q := by unfold wt dens; simp [pq]; ring

lemma tot_wt : tot [0, 3] 0 = 1 := by decide +kernel

lemma sel_wt (s : ℝ) : sel [0, 3] s = ca + cb * s := by
  have h1 : capK IA [0, 3] 0 = [1, 0] := by decide +kernel
  have h2 : capK IB [0, 3] 0 = [5 / 4, -3 / 4] := by decide +kernel
  unfold sel ca cb; rw [h1, h2]; simp [pq]; ring

lemma wt_nonneg (p q : E) : 0 ≤ wt p q := by unfold wt; positivity
lemma wt_int {p : E} (hp : ‖p‖ = 1) : Integrable (wt p) dir := by
  rw [show wt p = dens [0, 3] p from funext (wt_dens p)]; exact dens_int _ hp

lemma gapMean_wt (h0 : ∀ v, x v ≠ 0) {t : Finset V} (ht : (orthGraph x).IsNClique 3 t) {p : E} (hp : ‖p‖ = 1) :
    gapMean [0, 3] x p t = g := by
  unfold gapMean
  simp only [sel_wt, tot_wt]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, cs_sum h0 ht hp, Finset.sum_const, ht.card_eq]
  unfold ca cb g; simp; ring

/-- **(1).** -/
theorem sameCost : SameCost := by
  intro p hp
  simp only [wt_dens]
  refine ⟨by rw [mean_dens _ hp, tot_wt]; simp, fun y hy => ?_, fun a b c a0 b0 c0 ab ac bc => ?_⟩
  · have := cap_dens [0, 3] hp (norm_un hy)
    rw [StarBases.cap_un hy, cs_un hp, sel_wt] at this; exact this
  · let y : Fin 3 → E := ![a, b, c]
    have h0 : ∀ v, y v ≠ 0 := by intro v; fin_cases v <;> simpa [y]
    have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ab
    have ca' : ⟪c, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ac
    have cb' : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact bc
    have ht : (orthGraph y).IsNClique 3 Finset.univ := by
      refine ⟨?_, by simp⟩
      intro v _ w _ hne
      refine ⟨hne, ?_⟩
      fin_cases v <;> fin_cases w <;> simp_all [y]
    have h := (gap_val h0 [0, 3] hp ht).2
    rw [gapMean_wt h0 ht hp] at h
    rw [← h, ← integral_indicator (StarBases.measurableSet_gap a b c)]
    refine integral_congr_ae (.of_forall fun q => ?_)
    have e : q ∈ gap a b c ↔ ∀ v ∈ (Finset.univ : Finset (Fin 3)), ¬Near q (y v) := by
      constructor
      · rintro ⟨h1, h2, h3⟩ v -; fin_cases v; exacts [h1, h2, h3]
      · intro h; exact ⟨h 0 (by simp), h 1 (by simp), h 2 (by simp)⟩
    simp only []
    by_cases k : q ∈ gap a b c
    · rw [indicator_of_mem k, ite_eq_left (e.1 k), one_mul]
    · rw [indicator_of_notMem k, ite_eq_right (e.not.1 k), zero_mul]

/-- **(3).** -/
theorem generalRule : GeneralRule := by
  intro V x T Q P Z h hQ hP hZ p hp
  have r := rule h hQ hP hZ (k := [0, 3]) (fun s hs => by simp [pq]; exact hs.1) hp
  simp only [tot_wt, sel_wt] at r
  rw [Finset.sum_congr rfl fun t ht => gapMean_wt h.ne_zero (h.triples t ht) hp,
    Finset.sum_congr rfl fun t ht => gapMean_wt h.ne_zero (hQ t ht) hp, Finset.sum_const, Finset.sum_const] at r
  simp only [wt_dens]
  refine le_trans (le_of_eq ?_) r
  rw [Finset.sum_congr rfl fun y _ => show 1 - ca - cb * cs p y = ((1:ℚ):ℝ) - (ca + cb * cs p y) by push_cast; ring]
  simp only [nsmul_eq_mul]; push_cast; ring

lemma region_empty (x : V → E) (T : Finset (Finset V)) : region x T ∅ ∅ ∅ = single x T := by
  ext q; simp [region]

/-- **The matrix form.** -/
theorem matrixForm : MatrixForm := by
  intro V x T h v
  by_cases hv : v = 0
  · subst hv; simp
  have nv := norm_pos_iff.2 hv
  have r := generalRule x T ∅ ∅ ∅ h (fun _ h => by simp at h) (by simp) (by simp) (un v) (norm_un hv)
  rw [region_empty] at r
  simp only [Finset.card_empty, Nat.cast_zero, add_zero, Finset.sum_empty, sub_zero] at r
  have e : ∀ q, wt (un v) q = (3 / ‖v‖ ^ 2) * (⟪v, q⟫_ℝ ^ 2 / ‖q‖ ^ 2) := fun q => by
    unfold wt un; rw [inner_smul_left, conj_trivial]; field_simp
  simp only [e] at r
  rw [integral_const_mul, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at r
  linarith

/-! ### The mass of a set -/

lemma top_wt {p : E} (hp : ‖p‖ = 1) {d : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1) :
    ∫ q in capT d p, wt p q ∂dir = 1 - d ^ 3 ∧ dir.real (capT d p) = 1 - d := by
  constructor
  · have := top_pow hp 1 d0 d1
    unfold wt; rw [integral_const_mul]; simp only [pow_one] at this; rw [this]; push_cast; ring
  · have := top_pow hp 0 d0 d1
    simpa using this

lemma mem_capT {p : E} {d : ℝ} (_d0 : 0 ≤ d) {q : E} (hq : q ≠ 0) : q ∈ capT d p ↔ d ^ 2 < ⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2 := by
  have := norm_pos_iff.2 hq
  rw [lt_div_iff₀ (by positivity), real_inner_comm]; rfl

/-- **A set of area at most `u` has mass at most `1 - (1-u)³`** for the density `3 (p·q)²`. -/
theorem mass_le {A : Set E} (mA : MeasurableSet A) {u : ℝ} (hA : dir.real A ≤ u) (u1 : u ≤ 1) {p : E} (hp : ‖p‖ = 1) :
    ∫ q in A, wt p q ∂dir ≤ 1 - (1 - u) ^ 3 := by
  have u0 : 0 ≤ u := measureReal_nonneg.trans hA
  obtain ⟨h1, h2⟩ := top_wt hp (d := 1 - u) (by linarith) (by linarith)
  have mC := measurable_capT (1 - u) p
  have iw := wt_int hp
  have i1 : Integrable (fun q => A.indicator (fun _ => 3 * (1 - u) ^ 2) q) dir := (integrable_const _).indicator mA
  have i2 : Integrable (fun q => (capT (1 - u) p).indicator (fun q => wt p q - 3 * (1 - u) ^ 2) q) dir :=
    (iw.sub (integrable_const _)).indicator mC
  have key : ∀ᵐ q ∂dir, A.indicator (wt p) q ≤ A.indicator (fun _ => 3 * (1 - u) ^ 2) q +
      (capT (1 - u) p).indicator (fun q => wt p q - 3 * (1 - u) ^ 2) q := by
    filter_upwards [OddCycleMean.dir_ne] with q hq
    have m := mem_capT (p := p) (d := 1 - u) (by linarith) hq
    have w0 := wt_nonneg p q
    by_cases a : q ∈ A <;> by_cases c : q ∈ capT (1 - u) p <;> simp only [a, c, indicator_of_mem, indicator_of_notMem, not_false_iff]
    · linarith
    · have := not_lt.1 (m.not.1 c); unfold wt; linarith
    · have := m.1 c; unfold wt; linarith
    · linarith
  have := integral_mono_ae (iw.indicator mA) (i1.add i2) key
  rw [integral_indicator mA, integral_add' i1 i2, integral_indicator mA, integral_indicator mC, setIntegral_const,
    integral_sub iw.integrableOn (integrable_const _).integrableOn, setIntegral_const, h1, h2, smul_eq_mul, smul_eq_mul] at this
  nlinarith [mul_le_mul_of_nonneg_right hA (show 0 ≤ 3 * (1 - u) ^ 2 by positivity)]

/-- Two perpendicular choices of `p` orthogonal to `z`. -/
lemma wt_pair {z b c : E} (h : Frame z b c) {q : E} (hq : q ≠ 0) :
    wt b q + wt c q = 3 * (1 - ⟪z, q⟫_ℝ ^ 2 / ‖q‖ ^ 2) := by
  have := h.norm_sq q
  have n := norm_pos_iff.2 hq
  unfold wt
  rw [real_inner_comm, real_inner_comm q c, real_inner_comm q z]
  field_simp; linarith

/-- **A set of area at most `u` has mass at most `(3u - u³)/2`** for the density `3 (1 - (z·q)²)/2`; the bound belongs to the
strip along the equator. -/
theorem strip_le {A : Set E} (mA : MeasurableSet A) {u : ℝ} (hA : dir.real A ≤ u) (u1 : u ≤ 1) {z b c : E} (h : Frame z b c) :
    (∫ q in A, wt b q ∂dir + ∫ q in A, wt c q ∂dir) / 2 ≤ (3 * u - u ^ 3) / 2 := by
  have u0 : 0 ≤ u := measureReal_nonneg.trans hA
  obtain ⟨h1, h2⟩ := top_wt h.na u0 u1
  have mC := (measurable_capT u z).compl
  have iw := (wt_int h.nb).add (wt_int h.nc)
  have iz := wt_int h.na
  have i1 : Integrable (fun q => A.indicator (fun _ => 3 * (1 - u ^ 2)) q) dir := (integrable_const _).indicator mA
  have i2 : Integrable (fun q => (capT u z)ᶜ.indicator (fun q => 3 * u ^ 2 - wt z q) q) dir :=
    ((integrable_const _).sub iz).indicator mC
  have key : ∀ᵐ q ∂dir, A.indicator (wt b + wt c) q ≤ A.indicator (fun _ => 3 * (1 - u ^ 2)) q +
      (capT u z)ᶜ.indicator (fun q => 3 * u ^ 2 - wt z q) q := by
    filter_upwards [OddCycleMean.dir_ne] with q hq
    have m := mem_capT (p := z) u0 hq
    have e := wt_pair h hq
    by_cases a : q ∈ A <;> by_cases c : q ∈ capT u z <;>
      simp only [a, c, mem_compl_iff, indicator_of_mem, indicator_of_notMem, not_false_iff, not_true, Pi.add_apply, e]
    · have := m.1 c; linarith
    · unfold wt; linarith
    · linarith
    · have := not_lt.1 (m.not.1 c); unfold wt; linarith
  have t1 : ∫ q in (capT u z)ᶜ, wt z q ∂dir = u ^ 3 := by
    have := integral_add_compl (measurable_capT u z) iz
    rw [h1, (sameCost z h.na).1] at this; linarith
  have t2 : dir.real (capT u z)ᶜ = u := by
    rw [measureReal_compl (measurable_capT u z), h2]; simp
  have := integral_mono_ae (iw.indicator mA) (i1.add i2) key
  rw [integral_indicator mA, integral_add' i1 i2, integral_indicator mA, integral_indicator mC, setIntegral_const,
    integral_sub (integrable_const _).integrableOn iz.integrableOn, setIntegral_const, t1, t2, smul_eq_mul, smul_eq_mul,
    integral_add' (wt_int h.nb).integrableOn (wt_int h.nc).integrableOn] at this
  nlinarith [mul_le_mul_of_nonneg_right hA (show 0 ≤ 3 * (1 - u ^ 2) by nlinarith)]

end EveryDirection
