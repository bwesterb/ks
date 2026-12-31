import ThirtySevenContacts.Third

/-! # From frames to three scalar parameters, for any event built from single wins -/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal
open Classical TriangleRules

namespace ThirtySevenContacts
open ThirtyFiveContacts
open Polygon (Frame)
open PatternRule (dir)

variable {x y z : E} {S : Set (E × E)} {K : ℝ → ℝ → ℝ → Prop}

/-- The frames at which `x` wins its base with a mate at the angle `a` (from `y` to `z`). -/
def won (x y z : E) (a : ℝ) : Set (E × E) :=
  {f | score f.1 f.2 (mx y z a) < score f.1 f.2 x ∧ score f.1 f.2 (mx y z (a - Real.pi / 2)) < score f.1 f.2 x}

/-- The frames at which `y` (a unit vector) has height at least `1/√3`. -/
def high (y : E) : Set (E × E) := {f | 1 / √3 ≤ |⟪f.1, y⟫_ℝ| / ‖f.1‖}

/-- `S` is described by the scalar condition `K`. -/
structure Sc (x y z : E) (S : Set (E × E)) (K : ℝ → ℝ → ℝ → Prop) : Prop where
  meas : MeasurableSet S
  pole : ∀ (r : ℝ) p q, r ≠ 0 → ((r • p, q) ∈ S ↔ (p, q) ∈ S)
  ref : ∀ (r : ℝ) p q, r ≠ 0 → ((p, r • q) ∈ S ↔ (p, q) ∈ S)
  iff : ∀ t ∈ Ioo (0:ℝ) 1, ∀ s ∈ Ioo (0:ℝ) (Real.pi / 2), ∀ q k θ, 0 < k → ⟪q, ax2 x y z t s⟫_ℝ = k * Real.cos θ →
    ⟪q, ax3 y z s⟫_ℝ = k * Real.sin θ → ((pnt x y z t s, q) ∈ S ↔ K t s (-(6 * θ)))
  per : ∀ t s ψ, K t s (ψ + 2 * Real.pi) ↔ K t s ψ

lemma measurable_won (x y z : E) (a : ℝ) : MeasurableSet (won x y z a) :=
  (measurableSet_lt (measurable_score _) (measurable_score _)).inter (measurableSet_lt (measurable_score _) (measurable_score _))

lemma sc_x (h : Frame x y z) (a : ℝ) : Sc x y z (won x y z a) (TestX a) where
  meas := measurable_won _ _ _ _
  pole r p q hr := by unfold won; simp only [mem_setOf_eq, score_smul_pole hr]
  ref r p q hr := by unfold won; simp only [mem_setOf_eq, score_smul_ref hr]
  iff t ht s hs q k θ hk qb qc := by
    unfold TestX; rw [test_iff ht.1]
    show (_ < _ ∧ _ < _) ↔ _
    simp only [score_x h ht hk qb qc, score_mx h ht hk qb qc, sub_right_comm _ (Real.pi / 2)]
  per t s ψ := test_per _ _ _

lemma sc_y (h : Frame x y z) (b : ℝ) : Sc x y z (won y x z b) (TestY b) where
  meas := measurable_won _ _ _ _
  pole r p q hr := by unfold won; simp only [mem_setOf_eq, score_smul_pole hr]
  ref r p q hr := by unfold won; simp only [mem_setOf_eq, score_smul_ref hr]
  iff t ht s hs q k θ hk qb qc := by
    unfold TestY hY; rw [test_iff (height_y ht hs).1.1]
    show (_ < _ ∧ _ < _) ↔ _
    simp only [score_y h ht hs hk qb qc, score_my h ht hs hk qb qc, sub_right_comm _ (Real.pi / 2)]
  per t s ψ := by
    unfold TestY
    rw [← test_per _ (6 * v t s - (ψ + 2 * Real.pi)), show 6 * v t s - (ψ + 2 * Real.pi) + 2 * Real.pi = 6 * v t s - ψ by ring]

lemma sc_high (h : Frame x y z) : Sc x y z (high y) fun t s _ => High t s where
  meas := measurableSet_le measurable_const (by fun_prop)
  pole r p q hr := by
    unfold high
    simp only [mem_setOf_eq, real_inner_smul_left, abs_mul, norm_smul, Real.norm_eq_abs, mul_div_mul_left _ _ (abs_ne_zero.2 hr)]
  ref r p q hr := Iff.rfl
  iff t ht s hs q k θ hk qb qc := by
    unfold high High hY
    rw [mem_setOf_eq, (pnt_inner h t s).2.1, (frame_at h ht s).na, div_one, abs_of_pos (height_y ht hs).1.1]
  per t s ψ := Iff.rfl

lemma Sc.inter {S' : Set (E × E)} {K' : ℝ → ℝ → ℝ → Prop} (h : Sc x y z S K) (h' : Sc x y z S' K') :
    Sc x y z (S ∩ S') fun t s ψ => K t s ψ ∧ K' t s ψ where
  meas := h.meas.inter h'.meas
  pole r p q hr := and_congr (h.pole r p q hr) (h'.pole r p q hr)
  ref r p q hr := and_congr (h.ref r p q hr) (h'.ref r p q hr)
  iff t ht s hs q k θ hk qb qc := and_congr (h.iff t ht s hs q k θ hk qb qc) (h'.iff t ht s hs q k θ hk qb qc)
  per t s ψ := and_congr (h.per t s ψ) (h'.per t s ψ)

lemma Sc.union {ι : Type*} (I : Finset ι) {S : ι → Set (E × E)} {K : ι → ℝ → ℝ → ℝ → Prop} (h : ∀ i, Sc x y z (S i) (K i)) :
    Sc x y z (⋃ i ∈ I, S i) fun t s ψ => ∃ i ∈ I, K i t s ψ where
  meas := I.measurableSet_biUnion fun i _ => (h i).meas
  pole r p q hr := by simp only [mem_iUnion₂, exists_prop, (h _).pole r p q hr]
  ref r p q hr := by simp only [mem_iUnion₂, exists_prop, (h _).ref r p q hr]
  iff t ht s hs q k θ hk qb qc := by simp only [mem_iUnion₂, exists_prop, (h _).iff t ht s hs q k θ hk qb qc]
  per t s ψ := by simp only [(h _).per t s ψ]

/-! ### At one pole, and the solid -/

/-- The part of the box on which `K` holds. -/
def solidK (K : ℝ → ℝ → ℝ → Prop) : Set (ℝ × ℝ × ℝ) :=
  {w | w.1 ∈ Ioo (0:ℝ) 1 ∧ w.2.1 ∈ Ioo (0:ℝ) (Real.pi / 2) ∧ w.2.2 ∈ Ioo 0 (2 * Real.pi) ∧ K w.1 w.2.1 w.2.2}

lemma Sc.fr3 (h : Frame x y z) (sc : Sc x y z S K) {t s : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) (Real.pi / 2)) (ψ : ℝ) :
    fr3 x y z (t, s, ψ) ∈ S ↔ K t s ψ := by
  obtain ⟨-, e2, e3⟩ := pnt_inner (frame_at h ht s) (1 / 2) (-(ψ / 6))
  have := sc.iff t ht s hs _ _ _ (root (t := 1 / 2) ⟨by norm_num, by norm_num⟩).1 e2 e3
  rw [show -(6 * -(ψ / 6)) = ψ by ring] at this
  exact this

lemma Sc.shr (h : Frame x y z) (sc : Sc x y z S K) {t s : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) (Real.pi / 2)) :
    shr S (pnt x y z t s) = ENNReal.ofReal (1 / (2 * Real.pi)) * volume {ψ | ψ ∈ Ioo 0 (2 * Real.pi) ∧ K t s ψ} := by
  have mS : MeasurableSet {q | (pnt x y z t s, q) ∈ S} := measurable_prodMk_left sc.meas
  have mK : MeasurableSet {ψ | K t s ψ} := by
    have : {ψ | K t s ψ} = (fun ψ : ℝ => ThirtyFiveContacts.fr3 x y z (t, s, ψ)) ⁻¹' S := by
      ext ψ; exact (sc.fr3 h ht hs ψ).symm
    rw [this]
    exact ((measurable_fr3 x y z).comp (by fun_prop)) sc.meas
  unfold ThirtyFiveContacts.shr
  rw [← six_turns mK (sc.per t s)]
  refine spin_dir (frame_at h ht s) mS (fun r q hr => sc.ref r _ q hr) fun k hk θ => ?_
  obtain ⟨-, e2, e3⟩ := pnt_inner (frame_at h ht s) k θ
  exact sc.iff t ht s hs _ _ _ (root hk).1 e2 e3

lemma Sc.measurable_solid (h : Frame x y z) (sc : Sc x y z S K) : MeasurableSet (solidK K) := by
  have : solidK K = (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) (Real.pi / 2) ×ˢ Ioo 0 (2 * Real.pi)) ∩ ThirtyFiveContacts.fr3 x y z ⁻¹' S := by
    ext ⟨t, s, ψ⟩
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, h3⟩, (sc.fr3 h h1 h2 ψ).2 h4⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, h3, (sc.fr3 h h1 h2 ψ).1 h4⟩
  rw [this]
  exact (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)).inter ((measurable_fr3 x y z) sc.meas)

lemma solidK_eq (m : MeasurableSet (solidK K)) :
    volume (solidK K) = ∫⁻ t in Ioo (0:ℝ) 1, ∫⁻ s in Ioo (0:ℝ) (Real.pi / 2), volume {ψ | ψ ∈ Ioo 0 (2 * Real.pi) ∧ K t s ψ} := by
  rw [Measure.volume_eq_prod, Measure.prod_apply m, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem ht, Measure.volume_eq_prod, Measure.prod_apply (measurable_prodMk_left m), ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Ioo (0:ℝ) (Real.pi / 2)
    · rw [indicator_of_mem hs]; congr 1; ext ψ
      exact ⟨fun q => q.2.2, fun q => ⟨ht, hs, q⟩⟩
    · rw [indicator_of_notMem hs]
      refine measure_mono_null (fun ψ q => hs q.2.1) (measure_empty (μ := volume))
  · rw [indicator_of_notMem ht]
    refine measure_mono_null (fun ψ q => ht q.1) (measure_empty (μ := volume))

lemma solidK_fin (K : ℝ → ℝ → ℝ → Prop) : volume (solidK K) ≠ ∞ := by
  have sub : solidK K ⊆ Icc 0 1 ×ˢ Icc 0 (Real.pi / 2) ×ˢ Icc 0 (2 * Real.pi) := fun w q =>
    ⟨Ioo_subset_Icc_self q.1, Ioo_subset_Icc_self q.2.1, Ioo_subset_Icc_self q.2.2.1⟩
  exact measure_ne_top_of_subset sub (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).measure_lt_top.ne

/-! ### Four octants -/

lemma shr_mir {S S' : Set (E × E)} (mS : MeasurableSet S) (L : E ≃ₗᵢ[ℝ] E) (hL : ∀ f : E × E, (L f.1, L f.2) ∈ S ↔ f ∈ S') (p : E) :
    shr S (L p) = shr S' p := by
  unfold shr
  have m : MeasurableSet {q | (L p, q) ∈ S} := measurable_prodMk_left mS
  rw [← (PatternRule.dir_preserving L).measure_preimage m.nullMeasurableSet]
  congr 1; ext q; exact hL (p, q)

/-- **Folding.**  `F i j`: the event with the sign `i` at `x` and `j` at `y`; the mirror `z ↦ -z` changes both signs, `y ↦ -y` the first. -/
theorem frames_fold (h : Frame x y z) (F : Bool → Bool → Set (E × E)) (K : Bool → Bool → ℝ → ℝ → ℝ → Prop)
    (sc : ∀ i j, Sc x y z (F i j) (K i j))
    (hz : ∀ L : E ≃ₗᵢ[ℝ] E, L x = x → L y = y → L z = -z → ∀ i j, ∀ f : E × E, (L f.1, L f.2) ∈ F i j ↔ f ∈ F (!i) (!j))
    (hy : ∀ L : E ≃ₗᵢ[ℝ] E, L x = x → L y = -y → L z = z → ∀ i j, ∀ f : E × E, (L f.1, L f.2) ∈ F i j ↔ f ∈ F (!i) j) :
    frames.real (F false false) =
      (share (K false false) + share (K true false) + share (K false true) + share (K true true)) / 4 := by
  have hπ := Real.pi_pos
  set k := ENNReal.ofReal (1 / (2 * Real.pi)) with hk
  have kt : k ≠ ∞ := ENNReal.ofReal_ne_top
  obtain ⟨Lz, z1, z2⟩ := mirror z
  obtain ⟨Ly, y1, y2⟩ := mirror y
  have zx := z2 x h.ac
  have zy := z2 y h.bc
  have yx := y2 x h.ab
  have yz := y2 z ((real_inner_comm y z).trans h.bc)
  have ez : ∀ i j t s, shr (F i j) (pnt x y z t (-s)) = shr (F (!i) (!j)) (pnt x y z t s) := fun i j t s => by
    rw [show pnt x y z t (-s) = Lz (pnt x y z t s) by
      unfold pnt; rw [map_add, map_add, map_smul, map_smul, map_smul, zx, zy, z1, Real.cos_neg, Real.sin_neg]; module]
    exact shr_mir (sc i j).meas Lz (hz Lz zx zy z1 i j) _
  have ey : ∀ i j t s, shr (F i j) (pnt x y z t (Real.pi - s)) = shr (F (!i) j) (pnt x y z t s) := fun i j t s => by
    rw [show pnt x y z t (Real.pi - s) = Ly (pnt x y z t s) by
      unfold pnt; rw [map_add, map_add, map_smul, map_smul, map_smul, yx, y1, yz, Real.cos_pi_sub, Real.sin_pi_sub]; module]
    exact shr_mir (sc i j).meas Ly (hy Ly yx y1 yz i j) _
  have eyz : ∀ i j t s, shr (F i j) (pnt x y z t (s - Real.pi)) = shr (F i (!j)) (pnt x y z t s) := fun i j t s => by
    rw [← neg_sub, ez, ey, Bool.not_not]
  have mm : ∀ i j, Measurable (shr (F i j)) := fun i j => measurable_measure_prodMk_left (sc i j).meas
  have one : ∀ i j, ∫⁻ t in Ioo (0:ℝ) 1, ∫⁻ s in Ioo (0:ℝ) (Real.pi / 2), shr (F i j) (pnt x y z t s) = k * volume (solidK (K i j)) := by
    intro i j
    rw [solidK_eq ((sc i j).measurable_solid h), ← lintegral_const_mul' _ _ kt]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    show _ = k * _
    rw [← lintegral_const_mul' _ _ kt]
    exact setLIntegral_congr_fun measurableSet_Ioo fun s hs => (sc i j).shr h ht hs
  have ms : ∀ i j t, Measurable fun s => shr (F i j) (pnt x y z t s) := fun i j t =>
    (mm i j).comp ((measurable_pnt x y z).comp (measurable_const.prodMk measurable_id))
  have mI : ∀ i j, Measurable fun t => ∫⁻ s in Ioo (0:ℝ) (Real.pi / 2), shr (F i j) (pnt x y z t s) := fun i j =>
    ((mm i j).comp (measurable_pnt x y z)).lintegral_prod_right'
  have e : frames (F false false) = k * (k * (volume (solidK (K false false)) + volume (solidK (K true true)) +
      (volume (solidK (K true false)) + volume (solidK (K false true))))) := by
    unfold frames
    rw [Measure.prod_apply (sc _ _).meas]
    change ∫⁻ p, shr (F false false) p ∂dir = _
    rw [mean_dir h (g := shr (F false false)) (mm _ _) (fun r p hr => by
      unfold shr; congr 1; ext q; exact (sc _ _).pole r p q hr), ← hk]
    congr 1
    have : ∀ t, ∫⁻ s in Ioo (-Real.pi) Real.pi, shr (F false false) (pnt x y z t s) =
        ((∫⁻ s in Ioo (0:ℝ) (Real.pi / 2), shr (F false false) (pnt x y z t s)) +
          ∫⁻ s in Ioo (0:ℝ) (Real.pi / 2), shr (F true true) (pnt x y z t s)) +
        ((∫⁻ s in Ioo (0:ℝ) (Real.pi / 2), shr (F true false) (pnt x y z t s)) +
          ∫⁻ s in Ioo (0:ℝ) (Real.pi / 2), shr (F false true) (pnt x y z t s)) := by
      intro t
      rw [fold_int (ms _ _ t)]
      simp only [ez, ey, eyz, Bool.not_false]
      exact add_four _ (ms _ _ t) (ms _ _ t) (ms _ _ t)
    simp only [this]
    rw [add_four _ (mI _ _) (mI _ _) (mI _ _), one, one, one, one]
    ring
  have fin := fun i j => solidK_fin (K i j)
  unfold Measure.real
  rw [e, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨fin _ _, fin _ _⟩) (ENNReal.add_ne_top.2 ⟨fin _ _, fin _ _⟩),
    ENNReal.toReal_add (fin _ _) (fin _ _), ENNReal.toReal_add (fin _ _) (fin _ _), hk, ENNReal.toReal_ofReal (by positivity)]
  unfold share Measure.real
  change _ = ((volume (solidK (K false false))).toReal / _ + (volume (solidK (K true false))).toReal / _ +
    (volume (solidK (K false true))).toReal / _ + (volume (solidK (K true true))).toReal / _) / 4
  field_simp; ring

/-! ### The mirrors and one win -/

lemma won_mir (L : E ≃ₗᵢ[ℝ] E) {u w z : E} (hu : L u = u ∨ L u = -u) {a b : ℝ}
    (h1 : L (mx w z b) = mx w z a ∨ L (mx w z b) = -mx w z a)
    (h2 : L (mx w z (b - Real.pi / 2)) = mx w z (a - Real.pi / 2) ∨ L (mx w z (b - Real.pi / 2)) = -mx w z (a - Real.pi / 2)) (f : E × E) :
    (L f.1, L f.2) ∈ won u w z a ↔ f ∈ won u w z b := by
  have k : ∀ {u u' : E}, (L u = u' ∨ L u = -u') → score (L f.1) (L f.2) u' = score f.1 f.2 u := by
    rintro u u' (q | q)
    · rw [← q, score_map]
    · rw [← score_neg, ← q, score_map]
  unfold won; simp only [mem_setOf_eq, k hu, k h1, k h2]

/-- One of the two axes changes its sign: the angle changes its sign. -/
lemma won_flip (L : E ≃ₗᵢ[ℝ] E) {u w z : E} (hu : L u = u ∨ L u = -u) (hw : (L w = w ∧ L z = -z) ∨ (L w = -w ∧ L z = z)) (a : ℝ) (f : E × E) :
    (L f.1, L f.2) ∈ won u w z a ↔ f ∈ won u w z (-a) := by
  have e : Real.cos (-a - Real.pi / 2) = -Real.sin a ∧ Real.sin (-a - Real.pi / 2) = -Real.cos a := by
    rw [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, Real.sin_neg, Real.cos_neg]; exact ⟨rfl, rfl⟩
  rcases hw with ⟨w1, w2⟩ | ⟨w1, w2⟩
  · refine won_mir L hu (.inl ?_) (.inr ?_) f
    · unfold mx; rw [map_add, map_smul, map_smul, w1, w2, Real.cos_neg, Real.sin_neg]; module
    · unfold mx; rw [map_add, map_smul, map_smul, w1, w2, e.1, e.2, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]; module
  · refine won_mir L hu (.inr ?_) (.inl ?_) f
    · unfold mx; rw [map_add, map_smul, map_smul, w1, w2, Real.cos_neg, Real.sin_neg]; module
    · unfold mx; rw [map_add, map_smul, map_smul, w1, w2, e.1, e.2, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]; module

lemma won_same (L : E ≃ₗᵢ[ℝ] E) {u w z : E} (hu : L u = u ∨ L u = -u) (hw : L w = w) (hz : L z = z) (a : ℝ) (f : E × E) :
    (L f.1, L f.2) ∈ won u w z a ↔ f ∈ won u w z a := by
  have : ∀ c, L (mx w z c) = mx w z c := fun c => by unfold mx; rw [map_add, map_smul, map_smul, hw, hz]
  exact won_mir L hu (.inl (this _)) (.inl (this _)) f

lemma high_mir (L : E ≃ₗᵢ[ℝ] E) (hy : L y = y ∨ L y = -y) (f : E × E) : (L f.1, L f.2) ∈ high y ↔ f ∈ high y := by
  unfold high; simp only [mem_setOf_eq, L.norm_map]
  rcases hy with q | q
  · nth_rw 1 [← q]; rw [L.inner_map_map]
  · rw [← abs_neg, ← inner_neg_right, ← q, L.inner_map_map]

/-- The sign. -/
def sgn (i : Bool) (a : ℝ) : ℝ := if i then -a else a
lemma sgn_not (i : Bool) (a : ℝ) : sgn (!i) a = -sgn i a := by cases i <;> simp [sgn]

/-- `x` wins and `y` wins one of the bases with the numbers in `I`. -/
def KU {ι : Type*} (I : Finset ι) (a : ℝ) (b : ι → ℝ) (t s ψ : ℝ) : Prop := TestX a t s ψ ∧ ∃ l ∈ I, TestY (b l) t s ψ

/-- **One base against the bases in `I`.** -/
noncomputable def probU {ι : Type*} (I : Finset ι) (a : ℝ) (b : ι → ℝ) : ℝ :=
  (share (KU I a b) + share (KU I (-a) b) + share (KU I a fun l => -b l) + share (KU I (-a) fun l => -b l)) / 4

/-- **The chance of a row in scalar form.** -/
theorem frames_row {ι : Type*} (h : Frame x y z) (I : Finset ι) (a : ℝ) (b : ι → ℝ) :
    frames.real (won x y z a ∩ ⋃ l ∈ I, won y x z (b l)) = probU I a b := by
  have := frames_fold h (fun i j => won x y z (sgn i a) ∩ ⋃ l ∈ I, won y x z (sgn j (b l))) (fun i j => KU I (sgn i a) fun l => sgn j (b l))
    (fun i j => (sc_x h _).inter (Sc.union I fun l => sc_y h _))
    (fun L h1 h2 h3 i j f => by
      simp only [mem_inter_iff, mem_iUnion₂, exists_prop, sgn_not, won_flip L (.inl h1) (.inl ⟨h2, h3⟩), won_flip L (.inl h2) (.inl ⟨h1, h3⟩)])
    (fun L h1 h2 h3 i j f => by
      simp only [mem_inter_iff, mem_iUnion₂, exists_prop, sgn_not, won_flip L (.inl h1) (.inr ⟨h2, h3⟩), won_same L (.inr h2) h1 h3])
  exact this

/-- **The chance that `x` wins and `y` is high.** -/
theorem frames_any (h : Frame x y z) (a : ℝ) : frames.real (won x y z a ∩ high y) = probAny a := by
  have := frames_fold h (fun i _ => won x y z (sgn i a) ∩ high y) (fun i _ t s ψ => TestX (sgn i a) t s ψ ∧ High t s)
    (fun i j => (sc_x h _).inter (sc_high h))
    (fun L h1 h2 h3 i j f => by
      simp only [mem_inter_iff, sgn_not, won_flip L (.inl h1) (.inl ⟨h2, h3⟩), high_mir L (.inl h2)])
    (fun L h1 h2 h3 i j f => by
      simp only [mem_inter_iff, sgn_not, won_flip L (.inl h1) (.inr ⟨h2, h3⟩), high_mir L (.inr h2)])
  refine this.trans ?_
  unfold probAny; simp only [sgn, Bool.false_eq_true, if_true, if_false]; ring

end ThirtySevenContacts
