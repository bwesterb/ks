import VirtualContact.Bounds

/-!
# The virtual contact with one more height: sharper bounds

`half_s`: the half trick of `VirtualContact.Turn` with a height `z` at which the bound changes (the cutoff `s₊` of 057d §2; the cutoff behind is `1/√3`).
`front`, `back`: the two parts of the cap for a given overlap; `caps_step`: their sum on an interval of overlaps.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace LowOverlap

open TriangleRules (E)
open StarBases Polygon Mates VirtualContact
open HighMultiplicity (mass_iso mass_union_eq)
open ReflectedRepairs (mass mass_mono mass_union mass_nonneg)
open SharedWinner (atan_bounds atanSum)
open NoFourfold (Win)

variable {a b e y : E} {W L : Set E} {T U z : ℝ}

/-- The closed double cap. -/
def Cc (a : E) (z : ℝ) : Set E := {p | z ^ 2 * ‖p‖ ^ 2 ≤ ⟪p, a⟫_ℝ ^ 2}

lemma measurable_Cc (a : E) (z : ℝ) : MeasurableSet (Cc a z) := measurableSet_le (by fun_prop) (by fun_prop)

lemma mass_split {A : Set E} (B : Set E) (hB : MeasurableSet B) : mass A = mass (A ∩ B) + mass (A \ B) := by
  unfold ReflectedRepairs.mass; rw [← mul_add, measureReal_inter_add_sdiff hB]

/-- **The half trick with the height `z`.** -/
theorem half_s (H : Ev a W L) (D : Two a b e y T U) :
    mass L + mass (Rest a y W L) ≤ mass L / 2 + mass (L ∩ Cc a z) / 2 + mass (W \ Cc a z) / 2 + (mass (Cut a b z T) + mass (Cut a (-b) h3 U)) := by
  have mC := measurable_Cc a z
  have na := D.fr.na
  set Q := ((W ∩ {p | T * ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ}) \ L) \ Cc a z with hQ
  have mQ : MeasurableSet Q := ((H.mW.inter (measurableSet_le (by fun_prop) (by fun_prop))).diff H.mL).diff mC
  have e1 := mass_iso (StarBases.refl a) mQ
  have m2 : MeasurableSet (StarBases.refl a ⁻¹' Q) := (StarBases.refl a).continuous.measurable mQ
  have cc : ∀ p, StarBases.refl a p ∈ Cc a z ↔ p ∈ Cc a z := fun p => by
    unfold Cc; rw [mem_ofPred_eq, mem_ofPred_eq, refl_a na, neg_sq, LinearIsometryEquiv.norm_map]
  have p0 : ∀ p ∈ Q, 0 < ⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ := fun p hp => by
    have h1 := H.third p hp.1.1.1
    have h2 : T * ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ := hp.1.1.2
    have : 0 < ⟪p, a⟫_ℝ ^ 2 := by nlinarith [sq_nonneg ‖p‖]
    nlinarith [mul_pos D.T0 this]
  have d1 : Disjoint Q (StarBases.refl a ⁻¹' Q) := disjoint_left.2 fun p h1 h2 => by
    have k1 := p0 p h1
    have k2 := p0 _ (mem_preimage.1 h2)
    rw [refl_a na, refl_b D.fr.ab] at k2; linarith
  have d2 : Disjoint (Q ∪ StarBases.refl a ⁻¹' Q) (L \ Cc a z) := disjoint_left.2 fun p h1 h2 => by
    rcases h1 with h1 | h1
    · exact h1.1.2 h2.1
    · exact (mem_preimage.1 h1).1.2 ((H.halfL p).2 h2.1)
  have s : (Q ∪ StarBases.refl a ⁻¹' Q) ∪ (L \ Cc a z) ⊆ W \ Cc a z := by
    rintro p ((h | h) | h)
    · exact ⟨h.1.1.1, h.2⟩
    · have h := mem_preimage.1 h
      exact ⟨(H.halfW p).1 h.1.1.1, fun k => h.2 ((cc p).2 k)⟩
    · exact ⟨H.sub h.1, h.2⟩
  have one := mass_mono s
  rw [mass_union_eq d2 (H.mL.diff mC), mass_union_eq d1 m2, e1] at one
  have sp := mass_split (A := L) (Cc a z) mC
  have s2 : Rest a y W L ⊆ (Q ∪ Cut a b z T) ∪ Cut a (-b) h3 U := by
    rintro p ⟨⟨pW, pF⟩, pL⟩
    rcases D.far p pF with h | h
    · left
      by_cases c : p ∈ Cc a z
      · exact Or.inr ⟨c, h⟩
      · exact Or.inl ⟨⟨⟨pW, h⟩, pL⟩, c⟩
    · exact Or.inr ⟨by rw [h3_sq]; have := H.third p pW; linarith, h⟩
  have := (mass_mono s2).trans ((mass_union _ _).trans (add_le_add_left (mass_union _ _) _))
  linarith

/-- The swap with the height `z`. -/
theorem swap_s (D : Two a b e y T U) (h1 : h2 ≤ T) (h3' : 3 * T ^ 2 ≤ 2) (z0 : 0 < z) (hz : z ≤ h2) :
    mass (Cut a b z T) + mass (Cut a (-b) h3 U) ≤ mass (Cut a b z h2) := by
  have k := swap D h1 h3'
  unfold caps at k
  have mC := measurable_Cc a h2
  have up : ∀ {T}, Cut a b z T ∩ Cc a h2 = Cut a b h2 T := fun {T} => by
    ext p; constructor
    · rintro ⟨h, h'⟩; exact ⟨h', h.2⟩
    · rintro ⟨h, h'⟩
      exact ⟨⟨le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ z0.le hz 2) (sq_nonneg _)) h, h'⟩, h⟩
  have a1 := mass_split (A := Cut a b z T) (Cc a h2) mC
  have a2 := mass_split (A := Cut a b z h2) (Cc a h2) mC
  rw [up] at a1 a2
  have a3 := mass_mono (sdiff_subset_sdiff_left (cut_mono (a := a) (b := b) (z := z) h1) : Cut a b z T \ Cc a h2 ⊆ _)
  linarith

/-! ### Numbers for the caps -/

/-- The front part, for `T² ≥ τ`. -/
lemma front (h : Frame a b e) {τ r l A B M : ℝ} (τ0 : 0 < τ) (τ1 : τ < 1) (T0 : 0 < T) (hT : τ ≤ T ^ 2) (r0 : 0 ≤ r) (l0 : 0 ≤ l)
    (hr : (1 - τ) / (2 * τ) ≤ r ^ 2) (hl : l ^ 2 ≤ (1 - τ) / τ) (_ : r ≤ 1) (hA : atanSum 17 r < A) (hB : B < atanSum 16 l) (B0 : 0 ≤ B)
    (l1 : l ≤ 1) (hM : 10 ^ 7 * (A - 0.70710678 * B) ≤ 3.14159265 * M) (M0 : 0 ≤ M) : mass (Cut a b h2 T) ≤ M := by
  set t := √τ with ht
  have t0 : 0 < t := Real.sqrt_pos.2 τ0
  have t2 : t ^ 2 = τ := Real.sq_sqrt τ0.le
  refine (mass_mono (cut_mono (le_of_sq_le_sq (by rw [t2]; exact hT) T0.le))).trans ?_
  set s := √((1 - τ) / 2) with hs
  have s2 : s ^ 2 = (1 - τ) / 2 := Real.sq_sqrt (by linarith)
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have B1 := (atan_bounds l0 le_rfl l1 hB (lt_add_one _)).1
  have A1 := atan_lt r0 le_rfl hA
  refine cut_num h t0 h2_pos s0 (by rw [s2, t2, h2_sq]; ring) (A := A) (B := B) (l := 0.70710678) ?_ ?_ B0 h2_lo (by norm_num) hM M0
  · refine (Real.arctan_strictMono.monotone (le_of_sq_le_sq ?_ r0)).trans A1
    rw [div_pow, s2, t2]; refine le_trans (le_of_eq ?_) hr; field_simp
  · refine B1.le.trans (Real.arctan_strictMono.monotone (le_of_sq_le_sq ?_ (div_nonneg (div_nonneg s0 h2_pos.le) t0.le)))
    rw [div_pow, div_pow, s2, t2, h2_sq]; refine hl.trans (le_of_eq ?_); field_simp

/-- The part behind, for `U² ≥ 1/τ`. -/
lemma back (h : Frame a b e) {τ r l A B M : ℝ} (τ0 : 1 / 2 < τ) (τ1 : τ < 1) (U0 : 0 < U) (hU : 1 ≤ τ * U ^ 2) (r0 : 0 ≤ r) (l0 : 0 ≤ l)
    (hr : (2 * τ - 1) / 3 ≤ r ^ 2) (hl : l ^ 2 ≤ 2 * τ - 1) (_ : r ≤ 1) (hA : atanSum 17 r < A) (hB : B < atanSum 16 l) (B0 : 0 ≤ B)
    (l1 : l ≤ 1) (hM : 10 ^ 7 * (A - 0.57735026 * B) ≤ 3.14159265 * M) (M0 : 0 ≤ M) : mass (Cut a b h3 U) ≤ M := by
  have τp : 0 < τ := by linarith
  set t := √(1 / τ) with ht
  have t0 : 0 < t := Real.sqrt_pos.2 (by positivity)
  have t2 : t ^ 2 = 1 / τ := Real.sq_sqrt (by positivity)
  refine (mass_mono (cut_mono (le_of_sq_le_sq (by rw [t2, div_le_iff₀ τp]; linarith) U0.le))).trans ?_
  have q0 : 0 ≤ 1 - (1 + 1 / τ) / 3 := by
    have : 1 / τ ≤ 2 := by rw [div_le_iff₀ τp]; linarith
    linarith
  set s := √(1 - (1 + 1 / τ) / 3) with hs
  have s2 : s ^ 2 = 1 - (1 + 1 / τ) / 3 := Real.sq_sqrt q0
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have B1 := (atan_bounds l0 le_rfl l1 hB (lt_add_one _)).1
  have A1 := atan_lt r0 le_rfl hA
  refine cut_num h t0 h3_pos s0 (by rw [s2, t2, h3_sq]; ring) (A := A) (B := B) (l := 0.57735026) ?_ ?_ B0 h3_lo (by norm_num) hM M0
  · refine (Real.arctan_strictMono.monotone (le_of_sq_le_sq ?_ r0)).trans A1
    rw [div_pow, s2, t2]; refine le_trans (le_of_eq ?_) hr; field_simp; ring
  · refine B1.le.trans (Real.arctan_strictMono.monotone (le_of_sq_le_sq ?_ (div_nonneg (div_nonneg s0 h3_pos.le) t0.le)))
    rw [div_pow, div_pow, s2, t2, h3_sq]; refine hl.trans (le_of_eq ?_); field_simp; ring

macro "nums" : tactic => `(tactic| (norm_num [atanSum, Finset.sum_range_succ]))

section numbers
variable (h : Frame a b e)
include h

lemma fr1 (T0 : 0 < T) (hT : 2 / 3 ≤ T ^ 2) : mass (Cut a b h2 T) ≤ 90530 :=
  front h (τ := 2 / 3) (r := 0.50000001) (l := 0.70710677) (A := 0.46364763) (B := 0.61547946) (by norm_num) (by norm_num) T0 hT (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by nums) (by nums) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma fr2 (T0 : 0 < T) (hT : 0.7035 ≤ T ^ 2) : mass (Cut a b h2 T) ≤ 73845 :=
  front h (τ := 0.7035) (r := 0.45905563) (l := 0.64920266) (A := 0.43035904) (B := 0.57581447) (by norm_num) (by norm_num) T0 hT (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by nums) (by nums) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma fr3 (T0 : 0 < T) (hT : 0.737 ≤ T ^ 2) : mass (Cut a b h2 T) ≤ 60185 :=
  front h (τ := 0.737) (r := 0.42240509) (l := 0.59737098) (A := 0.3996707) (B := 0.53848414) (by norm_num) (by norm_num) T0 hT (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by nums) (by nums) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma fr4 (T0 : 0 < T) (hT : 0.766 ≤ T ^ 2) : mass (Cut a b h2 T) ≤ 49470 :=
  front h (τ := 0.766) (r := 0.3908216) (l := 0.55270518) (A := 0.37256902) (B := 0.50491774) (by norm_num) (by norm_num) T0 hT (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by nums) (by nums) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma fr5 (T0 : 0 < T) (hT : 0.787 ≤ T ^ 2) : mass (Cut a b h2 T) ≤ 42330 :=
  front h (τ := 0.787) (r := 0.36786414) (l := 0.52023842) (A := 0.35249996) (B := 0.47970693) (by norm_num) (by norm_num) T0 hT (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by nums) (by nums) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma fr6 (T0 : 0 < T) (hT : 0.831 ≤ T ^ 2) : mass (Cut a b h2 T) ≤ 29030 :=
  front h (τ := 0.831) (r := 0.31888043) (l := 0.45096499) (A := 0.30868705) (B := 0.42365611) (by norm_num) (by norm_num) T0 hT (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by nums) (by nums) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma bk2 (U0 : 0 < U) (hU : 1 ≤ 0.7035 * U ^ 2) : mass (Cut a b h3 U) ≤ 79750 :=
  back h (τ := 0.7035) (r := 0.36832958) (l := 0.6379655) (A := 0.35290986) (B := 0.56786852) (by norm_num) (by norm_num) U0 hU (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by nums) (by nums) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma bk3 (U0 : 0 < U) (hU : 1 ≤ 0.737 * U ^ 2) : mass (Cut a b h3 U) ≤ 96230 :=
  back h (τ := 0.737) (r := 0.39749215) (l := 0.68847656) (A := 0.37834258) (B := 0.60295006) (by norm_num) (by norm_num) U0 hU (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by nums) (by nums) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma bk4 (U0 : 0 < U) (hU : 1 ≤ 0.766 * U ^ 2) : mass (Cut a b h3 U) ≤ 110585 :=
  back h (τ := 0.766) (r := 0.42110966) (l := 0.72938329) (A := 0.3985709) (B := 0.6301747) (by norm_num) (by norm_num) U0 hU (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by nums) (by nums) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma bk5 (U0 : 0 < U) (hU : 1 ≤ 0.787 * U ^ 2) : mass (Cut a b h3 U) ≤ 120990 :=
  back h (τ := 0.787) (r := 0.43741667) (l := 0.75762786) (A := 0.41234051) (B := 0.64836301) (by norm_num) (by norm_num) U0 hU (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by nums) (by nums) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma bk6 (U0 : 0 < U) (hU : 1 ≤ 0.831 * U ^ 2) : mass (Cut a b h3 U) ≤ 142760 :=
  back h (τ := 0.831) (r := 0.46975172) (l := 0.81363381) (A := 0.43915752) (B := 0.68297845) (by norm_num) (by norm_num) U0 hU (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by nums) (by nums) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

omit h in
/-- **The caps for overlaps with `2/3 ≤ T² ≤ 0.787`, and up to `0.831`.** -/
theorem caps_mid (D : Two a b e y T U) (h1 : 2 / 3 ≤ T ^ 2) (h2' : T ^ 2 ≤ 0.787) : mass (Cut a b h2 T) + mass (Cut a (-b) h3 U) ≤ 171000 := by
  have hf := D.fr
  have hb := frame_neg D.fr
  have TU : T ^ 2 * U ^ 2 = 1 := by rw [← mul_pow, D.TU]; norm_num
  have U2 : 0 < U ^ 2 := by have := D.U0; positivity
  have k : ∀ {τ : ℝ}, T ^ 2 ≤ τ → 1 ≤ τ * U ^ 2 := fun h => by rw [← TU]; exact mul_le_mul_of_nonneg_right h U2.le
  rcases le_total (T ^ 2) 0.7035 with c | c
  · have := fr1 hf D.T0 h1; have := bk2 hb D.U0 (k c); linarith
  rcases le_total (T ^ 2) 0.737 with c' | c'
  · have := fr2 hf D.T0 c; have := bk3 hb D.U0 (k c'); linarith
  rcases le_total (T ^ 2) 0.766 with c | c
  · have := fr3 hf D.T0 c'; have := bk4 hb D.U0 (k c); linarith
  · have := fr4 hf D.T0 c; have := bk5 hb D.U0 (k h2'); linarith

omit h in
theorem caps_far (D : Two a b e y T U) (h1 : 0.787 ≤ T ^ 2) (h2' : T ^ 2 ≤ 0.831) : mass (Cut a b h2 T) + mass (Cut a (-b) h3 U) ≤ 185100 := by
  have hf := D.fr
  have hb := frame_neg D.fr
  have TU : T ^ 2 * U ^ 2 = 1 := by rw [← mul_pow, D.TU]; norm_num
  have U2 : 0 < U ^ 2 := by have := D.U0; positivity
  have := fr5 hf D.T0 h1
  have := bk6 hb D.U0 (by rw [← TU]; exact mul_le_mul_of_nonneg_right h2' U2.le)
  linarith

/-! ### The two heights -/

/-- `208/297` for one base, `132/193` for two. -/
noncomputable def y1 : ℝ := 208 / 297
noncomputable def y2 : ℝ := 132 / 193

lemma k1 : mass (Cut a b y1 1) ≤ 2806 :=
  cut_num h one_pos (by norm_num [y1]) (s := 41 / 297) (by norm_num) (by norm_num [y1]) (A := 0.13718012) (B := 0.19462034) (l := 208 / 297)
    (by rw [div_one]; exact atan_lt (by norm_num) le_rfl (by nums)) (by rw [div_one]; exact atan_gt (by norm_num) (by norm_num [y1] : (41 / 208 : ℝ) ≤ _) (by nums))
    (by norm_num) (by norm_num [y1]) (by norm_num) (by norm_num) (by norm_num)

lemma k2 : mass (Cut a b y2 1) ≤ 17604 :=
  cut_num h one_pos (by norm_num [y2]) (s := 49 / 193) (by norm_num) (by norm_num [y2]) (A := 0.24863274) (B := 0.35544565) (l := 132 / 193)
    (by rw [div_one]; exact atan_lt (by norm_num) le_rfl (by nums)) (by rw [div_one]; exact atan_gt (by norm_num) (by norm_num [y2] : (49 / 132 : ℝ) ≤ _) (by nums))
    (by norm_num) (by norm_num [y2]) (by norm_num) (by norm_num) (by norm_num)

omit h in
lemma atan_one {x t B : ℝ} (t0 : 0 ≤ t) (t1 : t < 1) (hx : (1 + t) / (1 - t) ≤ x) (hB : B - 0.785398163 < atanSum 16 t) : B ≤ Real.arctan x := by
  have a := atan_gt t0 le_rfl hB
  have e := Real.arctan_add (x := 1) (y := t) (by linarith)
  rw [one_mul, Real.arctan_one] at e
  have m := Real.arctan_strictMono.monotone hx
  rw [← e] at m
  have := Real.pi_gt_d20
  linarith

lemma g1 : mass (Cut a b y1 h2) ≤ 208505 := by
  set s := √(1 - 3 / 2 * y1 ^ 2) with hs
  have s2 : s ^ 2 = 1 - 3 / 2 * y1 ^ 2 := Real.sq_sqrt (by norm_num [y1])
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have y0 : 0 < y1 := by norm_num [y1]
  have h0 := h2_pos
  refine cut_num h h2_pos y0 s0 (by rw [s2, h2_sq]; ring) (A := 0.62864370) (B := 0.80410314) (l := 208 / 297) ?_ ?_ (by norm_num) (by norm_num [y1]) (by norm_num)
    (by norm_num) (by norm_num)
  · refine atan_lt (r := 0.72703888) (div_nonneg s0 h0.le) (le_of_sq_le_sq ?_ (by norm_num)) (by nums)
    rw [div_pow, s2, h2_sq]; norm_num [y1]
  · refine atan_one (t := 0.01870716) (by norm_num) (by norm_num) (le_of_sq_le_sq ?_ (by positivity)) (by nums)
    rw [div_pow (s / y1), div_pow s, s2, h2_sq]; norm_num [y1]

lemma g2 : mass (Cut a b y2 h2) ≤ 251595 := by
  set s := √(1 - 3 / 2 * y2 ^ 2) with hs
  have s2 : s ^ 2 = 1 - 3 / 2 * y2 ^ 2 := Real.sq_sqrt (by norm_num [y2])
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have y0 : 0 < y2 := by norm_num [y2]
  have h0 := h2_pos
  refine cut_num h h2_pos y0 s0 (by rw [s2, h2_sq]; ring) (A := 0.65772050) (B := 0.84610201) (l := 132 / 193) ?_ ?_ (by norm_num) (by norm_num [y2]) (by norm_num)
    (by norm_num) (by norm_num)
  · refine atan_lt (r := 0.77245529) (div_nonneg s0 h0.le) (le_of_sq_le_sq ?_ (by norm_num)) (by nums)
    rw [div_pow, s2, h2_sq]; norm_num [y2]
  · refine atan_one (t := 0.06077853) (by norm_num) (by norm_num) (le_of_sq_le_sq ?_ (by positivity)) (by nums)
    rw [div_pow (s / y2), div_pow s, s2, h2_sq]; norm_num [y2]

end numbers

/-! ### The height `132/193` for larger overlaps -/

lemma front_y (h : Frame a b e) {τ r l A B M : ℝ} (τ0 : 0 < τ) (τ1 : τ < 0.9) (T0 : 0 < T) (hT : τ ≤ T ^ 2) (r0 : 0 ≤ r) (l0 : 0 ≤ l)
    (hr : 1 - (1 + τ) * (132 / 193) ^ 2 ≤ τ * r ^ 2) (hl : τ * (132 / 193) ^ 2 * l ^ 2 ≤ 1 - (1 + τ) * (132 / 193) ^ 2) (hA : atanSum 17 r < A)
    (hB : B < atanSum 16 l) (B0 : 0 ≤ B) (hM : 10 ^ 7 * (A - 132 / 193 * B) ≤ 3.14159265 * M) (M0 : 0 ≤ M) : mass (Cut a b y2 T) ≤ M := by
  set t := √τ with ht
  have t0 : 0 < t := Real.sqrt_pos.2 τ0
  have t2 : t ^ 2 = τ := Real.sq_sqrt τ0.le
  refine (mass_mono (cut_mono (le_of_sq_le_sq (by rw [t2]; exact hT) T0.le))).trans ?_
  have y0 : 0 < y2 := by norm_num [y2]
  set s := √(1 - (1 + τ) * y2 ^ 2) with hs
  have s2 : s ^ 2 = 1 - (1 + τ) * y2 ^ 2 := Real.sq_sqrt (by unfold y2; nlinarith)
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  refine cut_num h t0 y0 s0 (by rw [s2, t2]; ring) (A := A) (B := B) (l := 132 / 193) ?_ ?_ B0 (by norm_num [y2]) (by norm_num) hM M0
  · refine atan_lt (div_nonneg s0 t0.le) (le_of_sq_le_sq ?_ r0) hA
    rw [div_pow, s2, t2, div_le_iff₀ τ0]; unfold y2; linarith
  · refine atan_gt l0 (le_of_sq_le_sq ?_ (div_nonneg (div_nonneg s0 y0.le) t0.le)) hB
    rw [div_pow, div_pow, s2, t2, div_div, le_div_iff₀ (by positivity)]; unfold y2; linarith

lemma gr1 (h : Frame a b e) (T0 : 0 < T) (hT : 2 / 3 ≤ T ^ 2) : mass (Cut a b y2 T) ≤ 139240 :=
  front_y h (τ := 2 / 3) (r := 0.57495448) (l := 0.8406531) (A := 0.52180008) (B := 0.6989834) (by norm_num) (by norm_num) T0 hT (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by nums) (by nums) (by norm_num) (by norm_num) (by norm_num)

lemma gr2 (h : Frame a b e) (T0 : 0 < T) (hT : 0.737 ≤ T ^ 2) : mass (Cut a b y2 T) ≤ 103620 :=
  front_y h (τ := 0.737) (r := 0.50436612) (l := 0.73744436) (A := 0.46713442) (B := 0.63541607) (by norm_num) (by norm_num) T0 hT (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by nums) (by nums) (by norm_num) (by norm_num) (by norm_num)

lemma gr3 (h : Frame a b e) (T0 : 0 < T) (hT : 0.787 ≤ T ^ 2) : mass (Cut a b y2 T) ≤ 81920 :=
  front_y h (τ := 0.787) (r := 0.45662333) (l := 0.66763862) (A := 0.42834823) (B := 0.58867514) (by norm_num) (by norm_num) T0 hT (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by nums) (by nums) (by norm_num) (by norm_num) (by norm_num)

/-- The two cuts at the height `132/193`, for `2/3 ≤ T² ≤ 0.831`. -/
theorem caps_y (D : Two a b e y T U) (h1 : 2 / 3 ≤ T ^ 2) (h2' : T ^ 2 ≤ 0.831) : mass (Cut a b y2 T) + mass (Cut a (-b) h3 U) ≤ 240000 := by
  have hf := D.fr
  have hb := frame_neg D.fr
  have TU : T ^ 2 * U ^ 2 = 1 := by rw [← mul_pow, D.TU]; norm_num
  have U2 : 0 < U ^ 2 := by have := D.U0; positivity
  have k : ∀ {τ : ℝ}, T ^ 2 ≤ τ → 1 ≤ τ * U ^ 2 := fun h => by rw [← TU]; exact mul_le_mul_of_nonneg_right h U2.le
  rcases le_total (T ^ 2) 0.737 with c | c
  · have := gr1 hf D.T0 h1; have := bk3 hb D.U0 (k c); linarith
  rcases le_total (T ^ 2) 0.787 with c' | c'
  · have := gr2 hf D.T0 c; have := bk5 hb D.U0 (k c'); linarith
  · have := gr3 hf D.T0 c'; have := bk6 hb D.U0 (k h2'); linarith

/-! ### The parts of `L` and `W` above and below the height -/

variable {c w : E}

lemma lune_cut {p : E} (h : ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, w⟫_ℝ ^ 2) (hz : p ∈ Cc a z) : p ∈ Cut a w z 1 ∪ Cut a (-w) z 1 := by
  have k : (⟪p, a⟫_ℝ ^ 2) ^ 2 ≤ (⟪p, a⟫_ℝ * ⟪p, w⟫_ℝ) ^ 2 := by rw [mul_pow, sq (⟪p, a⟫_ℝ ^ 2)]; exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have k2 := sq_le_sq.1 k
  rw [abs_of_nonneg (sq_nonneg _)] at k2
  rcases le_abs.1 k2 with k3 | k3
  · exact Or.inl ⟨hz, by rw [one_mul]; exact k3⟩
  · exact Or.inr ⟨hz, by rw [one_mul, inner_neg_right, mul_neg]; exact k3⟩

lemma cap_Cc {p : E} (h : p ∈ Cap a z) : p ∈ Cc a z := by
  have h : z ^ 2 * ‖p‖ ^ 2 < ⟪p, a⟫_ℝ ^ 2 := h
  exact h.le

/-- A bound for the cut at the quotient 1, for all frames with the axis `a`. -/
def Cut1 (a : E) (z K : ℝ) : Prop := ∀ b c, Frame a b c → mass (Cut a b z 1) ≤ K

lemma two_cuts {K : ℝ} (hK : Cut1 a z K) (h : Frame a b c) : mass (Cut a b z 1 ∪ Cut a (-b) z 1) ≤ 2 * K := by
  have := hK _ _ h; have := hK _ _ (frame_neg h); have := mass_union (Cut a b z 1) (Cut a (-b) z 1); linarith

/-- A winner below the height `z`. -/
lemma win_below {K : ℝ} (hK : Cut1 a z K) (z0 : 0 < z) (z1 : z < 1) (h : Frame a b c) : mass (Win a b c \ Cc a z) ≤ 10 ^ 7 * (1 / 3) - 10 ^ 7 * (1 - z) + 4 * K := by
  have h' : Frame a c b := ⟨h.na, h.nc, h.nb, h.ac, h.ab, by rw [real_inner_comm]; exact h.bc⟩
  have s : (Win a b c \ Cc a z) ∪ Cap a z ⊆ ((Cut a b z 1 ∪ Cut a (-b) z 1) ∪ (Cut a c z 1 ∪ Cut a (-c) z 1)) ∪ Win a b c := by
    rintro p (hp | hp)
    · exact Or.inr hp.1
    have hp' : p ∈ Cc a z := cap_Cc hp
    by_cases w1 : ⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2
    · by_cases w2 : ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2
      · exact Or.inr ⟨w1, w2⟩
      · exact Or.inl (Or.inr (lune_cut (not_lt.1 w2) hp'))
    · exact Or.inl (Or.inl (lune_cut (not_lt.1 w1) hp'))
  have m := (mass_mono s).trans ((mass_union _ _).trans (add_le_add_left ((mass_union _ _).trans (add_le_add (two_cuts hK h) (two_cuts hK h'))) _))
  rw [mass_union_eq (disjoint_left.2 fun p h1 h2 => h1.2 (cap_Cc h2)) (measurable_Cap _ _), mass_Cap h.na z0 z1] at m
  have e1 : mass (Win a b c) = 10 ^ 7 * (1 / 3) := by unfold ReflectedRepairs.mass; rw [PatternRule.dir_real, NoFourfold.sh_Win h]
  rw [e1] at m; linarith

/-- A loss above the height `z`, to one of `m` blockers. -/
lemma lose_above {K : ℝ} (hK : Cut1 a z K) (h : Frame a b c) {m : ℕ} (θ : Fin m → ℝ) (hL : ∀ p ∈ L, ∃ k, ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c (θ k)⟫_ℝ ^ 2) :
    mass (L ∩ Cc a z) ≤ m * (2 * K) := by
  have s : L ∩ Cc a z ⊆ ⋃ k ∈ (Finset.univ : Finset (Fin m)), (Cut a (at' b c (θ k)) z 1 ∪ Cut a (-at' b c (θ k)) z 1) := by
    rintro p ⟨h1, h2⟩
    obtain ⟨k, hk⟩ := hL p h1
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion]
    exact ⟨k, lune_cut hk.le h2⟩
  have u : mass (⋃ k ∈ (Finset.univ : Finset (Fin m)), (Cut a (at' b c (θ k)) z 1 ∪ Cut a (-at' b c (θ k)) z 1)) ≤
      ∑ k : Fin m, mass (Cut a (at' b c (θ k)) z 1 ∪ Cut a (-at' b c (θ k)) z 1) := by
    unfold ReflectedRepairs.mass; rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le _ _) (by norm_num)
  refine (mass_mono s).trans (u.trans ((Finset.sum_le_sum fun k _ => two_cuts hK (h.turn (θ k))).trans ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma K1 : Cut1 a y1 2806 := fun _ _ h => k1 h
lemma K2 : Cut1 a y2 17604 := fun _ _ h => k2 h

/-- **The three ranges of the overlap.** -/
theorem ranges {y : E} (H : Ev a W L) (hy : ‖y‖ = 1) (ha : ‖a‖ = 1) (hc : |⟪a, y⟫_ℝ| ≤ 1 / 3) :
    (mass L + mass (Rest a y W L) ≤ mass L / 2 + mass (Low a W) / 2 + 191400 ∧
      mass L + mass (Rest a y W L) ≤ mass L / 2 + mass (L ∩ Cc a y1) / 2 + mass (W \ Cc a y1) / 2 + 208505 ∧
      mass L + mass (Rest a y W L) ≤ mass L / 2 + mass (L ∩ Cc a y2) / 2 + mass (W \ Cc a y2) / 2 + 251595) ∨
    (mass L + mass (Rest a y W L) ≤ mass L / 2 + mass (Low a W) / 2 + 185100 ∧
      mass L + mass (Rest a y W L) ≤ mass L / 2 + mass (L ∩ Cc a y2) / 2 + mass (W \ Cc a y2) / 2 + 240000) ∨
    (mass L + mass (Rest a y W L) ≤ mass L + mass (Low a W) / 2 + 29030 ∧ mass L + mass (Rest a y W L) ≤ mass (Low a W) + 29030) := by
  obtain ⟨b, e, T, U, D, hT⟩ := exists_two ha hy hc
  have fr := D.fr
  by_cases h : 3 * T ^ 2 ≤ 2
  · left
    refine ⟨?_, ?_, ?_⟩
    · have := half H D; have := swap D hT h; have := cut_half fr; linarith
    · have := half_s (z := y1) H D
      have := swap_s D hT h (z := y1) (by norm_num [y1]) (by have := h2_lo; unfold y1; linarith)
      have := g1 fr; linarith
    · have := half_s (z := y2) H D
      have := swap_s D hT h (z := y2) (by norm_num [y2]) (by have := h2_lo; unfold y2; linarith)
      have := g2 fr; linarith
  have h : 2 / 3 ≤ T ^ 2 := by linarith [not_le.1 h]
  right
  rcases le_total (T ^ 2) 0.831 with h' | h'
  · left
    refine ⟨?_, ?_⟩
    · have k := half H D
      unfold caps at k
      rcases le_total (T ^ 2) 0.787 with g | g
      · have := caps_mid D h g; linarith
      · have := caps_far D g h'; linarith
    · have := half_s (z := y2) H D; have := caps_y D h h'; linarith
  · right
    have := fr6 fr D.T0 h'
    exact ⟨by have := turned H D; linarith, by have := whole H D; linarith⟩

end LowOverlap
