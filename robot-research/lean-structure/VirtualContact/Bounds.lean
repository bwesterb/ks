import VirtualContact.Turn

/-!
# Numbers: the cut caps, one base, two bases

`cut_half`: `T = 1/√2`;  `cut_big`: `T² ≥ 2/3`;  `cut_seven`: `T² ≥ 49/67`;  `cut_third`: the part of the third behind, `1/T² ≥ 67/49`.
`low_one`, `low_two`: the measure of "`a` wins one of its one or two bases at a height below `1/√2`".
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace VirtualContact

open TriangleRules (E)
open StarBases Polygon Mates
open HighMultiplicity (mass_iso mass_union_eq turn)
open ReflectedRepairs (mass mass_mono mass_union mass_nonneg)
open NoFourfold (Win measurable_Win sh_Win)
open SharedWinner (atan_bounds atanSum)
open PatternRule (dir_real)

variable {a b e : E}

lemma h2_lo : (0.70710678 : ℝ) ≤ h2 := by unfold h2; exact Real.le_sqrt_of_sq_le (by norm_num)
lemma h2_hi : h2 ≤ (0.70710679 : ℝ) := by unfold h2; rw [Real.sqrt_le_left (by norm_num)]; norm_num
lemma h3_lo : (0.57735026 : ℝ) ≤ h3 := by unfold h3; exact Real.le_sqrt_of_sq_le (by norm_num)

/-- From bounds for the arctangents to a bound for the cut cap. -/
lemma cut_num (h : Frame a b e) {T z s : ℝ} (hT : 0 < T) (z0 : 0 < z) (s0 : 0 ≤ s) (e' : s ^ 2 + (1 + T ^ 2) * z ^ 2 = 1) {A B l M : ℝ}
    (hA : Real.arctan (s / T) ≤ A) (hB : B ≤ Real.arctan (s / z / T)) (B0 : 0 ≤ B) (hl : l ≤ z) (_ : 0 ≤ l)
    (hM : 10 ^ 7 * (A - l * B) ≤ 3.14159265 * M) (M0 : 0 ≤ M) : mass (Cut a b z T) ≤ M := by
  refine (cut_le h hT z0 s0 e').trans ?_
  have hπ := Real.pi_pos
  have p1 := Real.pi_gt_d20
  have : l * B ≤ z * Real.arctan (s / z / T) := mul_le_mul hl hB B0 z0.le
  rw [div_mul_eq_mul_div, div_le_iff₀ hπ]
  nlinarith

lemma atan_gt {x l A : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ x) (hA : A < atanSum 16 l) : A ≤ Real.arctan x :=
  (atan_bounds h0 h1 le_rfl hA (lt_add_one _)).1.le

lemma atan_lt {x r B : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ r) (hB : atanSum 17 r < B) : Real.arctan x ≤ B :=
  (atan_bounds h0 le_rfl h1 (sub_one_lt _) hB).2.le

theorem cut_half (h : Frame a b e) : mass (Cut a b h2 h2) ≤ 191400 := by
  have h0 := h2_pos
  have e1 : (1 / 2 : ℝ) / h2 = h2 := by rw [div_eq_iff h0.ne', ← sq, h2_sq]
  refine cut_num h h0 h0 (s := 1 / 2) (by norm_num) (by rw [h2_sq]; norm_num) (A := 0.61548) (B := 0.785398) (l := 0.70710678) ?_ ?_
    (by norm_num) h2_lo (by norm_num) (by norm_num) (by norm_num)
  · rw [e1]; exact atan_lt h0.le h2_hi (by norm_num [atanSum, Finset.sum_range_succ])
  · rw [e1, div_self h0.ne', Real.arctan_one]; linarith [Real.pi_gt_d6]

theorem cut_big (h : Frame a b e) {T : ℝ} (T0 : 0 < T) (hT : 2 / 3 ≤ T ^ 2) : mass (Cut a b h2 T) ≤ 90600 := by
  set t := √(2 / 3 : ℝ) with ht
  have t0 : 0 < t := by positivity
  have t2 : t ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  refine (mass_mono (cut_mono (le_of_sq_le_sq (by rw [t2]; exact hT) T0.le))).trans ?_
  have h0 := h2_pos
  have e1 : t / 2 / t = 1 / 2 := by field_simp
  have e2 : t / 2 / h2 / t = h2 := by
    have := h2_sq; field_simp; linarith
  refine cut_num h t0 h0 (s := t / 2) (by positivity) (by rw [h2_sq, div_pow, t2]; norm_num) (A := 0.463648) (B := 0.615479) (l := 0.70710678) ?_ ?_
    (by norm_num) h2_lo (by norm_num) (by norm_num) (by norm_num)
  · rw [e1]; exact atan_lt (by norm_num) le_rfl (by norm_num [atanSum, Finset.sum_range_succ])
  · rw [e2]; exact atan_gt (by norm_num) h2_lo (by norm_num [atanSum, Finset.sum_range_succ])

theorem cut_seven (h : Frame a b e) {T : ℝ} (T0 : 0 < T) (hT : 49 / 67 ≤ T ^ 2) : mass (Cut a b h2 T) ≤ 62450 := by
  set t := √(49 / 67 : ℝ) with ht
  have t0 : 0 < t := by positivity
  have t2 : t ^ 2 = 49 / 67 := Real.sq_sqrt (by norm_num)
  refine (mass_mono (cut_mono (le_of_sq_le_sq (by rw [t2]; exact hT) T0.le))).trans ?_
  have h0 := h2_pos
  have e1 : 3 / 7 * t / t = 3 / 7 := by field_simp
  have e2 : (0.6060915 : ℝ) ≤ 3 / 7 * t / h2 / t := by
    rw [show 3 / 7 * t / h2 / t = 3 / 7 / h2 by field_simp, le_div_iff₀ h0]; linarith [h2_hi]
  refine cut_num h t0 h0 (s := 3 / 7 * t) (by positivity) (by rw [h2_sq, mul_pow, t2]; norm_num) (A := 0.404892) (B := 0.544886) (l := 0.70710678) ?_ ?_
    (by norm_num) h2_lo (by norm_num) (by norm_num) (by norm_num)
  · rw [e1]; exact atan_lt (by norm_num) le_rfl (by norm_num [atanSum, Finset.sum_range_succ])
  · exact atan_gt (by norm_num) e2 (by norm_num [atanSum, Finset.sum_range_succ])

theorem cut_third (h : Frame a b e) {U : ℝ} (U0 : 0 < U) (hU : 67 / 49 ≤ U ^ 2) : mass (Cut a b h3 U) ≤ 93600 := by
  set t := √(67 / 49 : ℝ) with ht
  have t0 : 0 < t := by positivity
  have t2 : t ^ 2 = 67 / 49 := Real.sq_sqrt (by norm_num)
  refine (mass_mono (cut_mono (le_of_sq_le_sq (by rw [t2]; exact hU) U0.le))).trans ?_
  have h0 := h3_pos
  set s := √(31 / 147 : ℝ) with hs
  have s0 : 0 < s := by positivity
  have s2 : s ^ 2 = 31 / 147 := Real.sq_sqrt (by norm_num)
  refine cut_num h t0 h0 s0.le (by rw [h3_sq, s2, t2]; norm_num) (A := 0.374216) (B := 0.597319) (l := 0.57735026) ?_ ?_
    (by norm_num) h3_lo (by norm_num) (by norm_num) (by norm_num)
  · refine atan_lt (by positivity) (r := 0.392721) (le_of_sq_le_sq ?_ (by norm_num)) (by norm_num [atanSum, Finset.sum_range_succ])
    rw [div_pow, s2, t2]; norm_num
  · refine atan_gt (l := 0.680209) (by norm_num) (le_of_sq_le_sq ?_ (by positivity)) (by norm_num [atanSum, Finset.sum_range_succ])
    rw [div_pow, div_pow, s2, t2, h3_sq]; norm_num

/-! ### One base and two bases -/

/-- The open double cap. -/
def Cap (a : E) (z : ℝ) : Set E := {p | z ^ 2 * ‖p‖ ^ 2 < ⟪p, a⟫_ℝ ^ 2}

lemma measurable_Cap (a : E) (z : ℝ) : MeasurableSet (Cap a z) := measurableSet_lt (by fun_prop) (by fun_prop)

lemma mass_Cap (ha : ‖a‖ = 1) {z : ℝ} (z0 : 0 < z) (z1 : z < 1) : mass (Cap a z) = 10 ^ 7 * (1 - z) := by
  unfold mass; rw [dir_real]
  have := sh_cone (z ^ 2) (by positivity) (by nlinarith) a ha
  rw [Real.sqrt_sq z0.le] at this; unfold Cap; rw [this]

lemma win_third {c : E} (h : Frame a b c) {p : E} (hp : p ∈ Win a b c) : ‖p‖ ^ 2 < 3 * ⟪p, a⟫_ℝ ^ 2 := by
  have := h.norm_sq p; have h1 := hp.1; have h2 := hp.2; linarith

theorem low_one {c : E} (h : Frame a b c) : mass (Low a (Win a b c)) ≤ 404402 := by
  have m := mass_mono (show Low a (Win a b c) ∪ Cap a h2 ⊆ Win a b c by
    rintro p (hp | hp)
    · exact hp.1
    · have := h.norm_sq p
      unfold Cap at hp; rw [mem_ofPred_eq, h2_sq] at hp
      constructor <;> nlinarith [sq_nonneg ⟪p, b⟫_ℝ, sq_nonneg ⟪p, c⟫_ℝ])
  have dis : Disjoint (Low a (Win a b c)) (Cap a h2) := disjoint_left.2 fun p h1 h2 => by
    have k1 := h1.2
    unfold Cap at h2; rw [mem_ofPred_eq] at k1 h2; rw [h2_sq] at h2; linarith
  rw [mass_union_eq dis (measurable_Cap _ _), mass_Cap h.na h2_pos (by linarith [h2_hi])] at m
  have e1 : mass (Win a b c) = 10 ^ 7 * (1 / 3) := by unfold mass; rw [dir_real, sh_Win h]
  rw [e1] at m; linarith [h2_hi]

/-- A base won at a height below `306/451`. -/
lemma below {c : E} (h : Frame a b c) : mass (Win a b c \ Cap a (306 / 451)) ≤ 10 ^ 7 * (1 / 3) - 10 ^ 7 * (1 - 306 / 451) + 4 * 24101 := by
  have z0 : (0:ℝ) < 306 / 451 := by norm_num
  have cut : ∀ {b c : E}, Frame a b c → mass (Cut a b (306 / 451) 1) ≤ 24101 := fun {b c} h =>
    cut_num h one_pos z0 (s := 127 / 451) (by norm_num) (by norm_num) (A := 0.2744885) (B := 0.393398) (l := 306 / 451)
      (by rw [div_one]; exact atan_lt (by norm_num) le_rfl (by norm_num [atanSum, Finset.sum_range_succ]))
      (by rw [div_one]; exact atan_gt (by norm_num) le_rfl (by norm_num [atanSum, Finset.sum_range_succ])) (by norm_num) le_rfl (by norm_num)
      (by norm_num) (by norm_num)
  have h' : Frame a c b := ⟨h.na, h.nc, h.nb, h.ac, h.ab, by rw [real_inner_comm]; exact h.bc⟩
  have c1 := cut h
  have c2 := cut (frame_neg h)
  have c3 := cut h'
  have c4 := cut (frame_neg h')
  have s : (Win a b c \ Cap a (306 / 451)) ∪ Cap a (306 / 451) ⊆
      ((Cut a b (306 / 451) 1 ∪ Cut a (-b) (306 / 451) 1) ∪ (Cut a c (306 / 451) 1 ∪ Cut a (-c) (306 / 451) 1)) ∪ Win a b c := by
    rintro p (hp | hp)
    · exact Or.inr hp.1
    have hp' : (306 / 451) ^ 2 * ‖p‖ ^ 2 ≤ ⟪p, a⟫_ℝ ^ 2 := le_of_lt hp
    have key : ∀ u : E, ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, u⟫_ℝ ^ 2 → p ∈ Cut a u (306 / 451) 1 ∪ Cut a (-u) (306 / 451) 1 := fun u hu => by
      have k : (⟪p, a⟫_ℝ ^ 2) ^ 2 ≤ (⟪p, a⟫_ℝ * ⟪p, u⟫_ℝ) ^ 2 := by rw [mul_pow, sq (⟪p, a⟫_ℝ ^ 2)]; exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)
      have k2 := sq_le_sq.1 k
      rw [abs_of_nonneg (sq_nonneg _)] at k2
      rcases le_abs.1 k2 with k3 | k3
      · exact Or.inl ⟨hp', by rw [one_mul]; exact k3⟩
      · exact Or.inr ⟨hp', by rw [one_mul, inner_neg_right, mul_neg]; exact k3⟩
    by_cases w1 : ⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2
    · by_cases w2 : ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2
      · exact Or.inr ⟨w1, w2⟩
      · exact Or.inl (Or.inr (key c (not_lt.1 w2)))
    · exact Or.inl (Or.inl (key b (not_lt.1 w1)))
  have m := (mass_mono s).trans ((mass_union _ _).trans (add_le_add_left ((mass_union _ _).trans (add_le_add (mass_union _ _) (mass_union _ _))) _))
  rw [mass_union_eq disjoint_sdiff_left (measurable_Cap _ _), mass_Cap h.na z0 (by norm_num)] at m
  have e1 : mass (Win a b c) = 10 ^ 7 * (1 / 3) := by unfold mass; rw [dir_real, sh_Win h]
  rw [e1] at m; linarith

theorem low_two {c b' c' : E} (h : Frame a b c) (h' : Frame a b' c') : mass (Low a (Win a b c ∪ Win a b' c')) ≤ 715500 := by
  have z0 : (0:ℝ) < 306 / 451 := by norm_num
  have m0 := mass_mono (show (Low a (Win a b c ∪ Win a b' c') ∩ Cap a (306 / 451)) ∪ Cap a h2 ⊆ Cap a (306 / 451) by
    rintro p (hp | hp)
    · exact hp.2
    · unfold Cap at hp ⊢; rw [mem_ofPred_eq] at hp ⊢; rw [h2_sq] at hp; nlinarith [sq_nonneg ‖p‖])
  have dis : Disjoint (Low a (Win a b c ∪ Win a b' c') ∩ Cap a (306 / 451)) (Cap a h2) := disjoint_left.2 fun p h1 h2 => by
    have k1 := h1.1.2
    unfold Cap at h2; rw [mem_ofPred_eq] at k1 h2; rw [h2_sq] at h2; linarith
  rw [mass_union_eq dis (measurable_Cap _ _), mass_Cap h.na h2_pos (by linarith [h2_hi]), mass_Cap h.na z0 (by norm_num)] at m0
  have s : Low a (Win a b c ∪ Win a b' c') ⊆ (Low a (Win a b c ∪ Win a b' c') ∩ Cap a (306 / 451)) ∪
      (Win a b c \ Cap a (306 / 451) ∪ Win a b' c' \ Cap a (306 / 451)) := by
    intro p hp
    by_cases c : p ∈ Cap a (306 / 451)
    · exact Or.inl ⟨hp, c⟩
    · exact Or.inr (hp.1.imp (fun h => ⟨h, c⟩) fun h => ⟨h, c⟩)
  have m := (mass_mono s).trans ((mass_union _ _).trans (add_le_add_right (mass_union _ _) _))
  have b1 := below h
  have b2 := below h'
  linarith [h2_hi]

/-! ### The two terminals -/

/-- Two unit vectors with `|cos| ≤ 1/3`. -/
theorem exists_two {a y : E} (ha : ‖a‖ = 1) (hy : ‖y‖ = 1) (hc : |⟪a, y⟫_ℝ| ≤ 1 / 3) : ∃ b e T U, Two a b e y T U ∧ h2 ≤ T := by
  obtain ⟨g, hg, g0⟩ : ∃ g : ℝ, g * g = 1 ∧ 0 ≤ g * ⟪a, y⟫_ℝ := by
    rcases le_total 0 ⟪a, y⟫_ℝ with h | h
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  set c := g * ⟪a, y⟫_ℝ with hcd
  have c1 : c ≤ 1 / 3 := by
    have : |c| = |⟪a, y⟫_ℝ| := by
      have : |g| = 1 := by have := abs_mul_abs_self g; rw [hg] at this; nlinarith [abs_nonneg g]
      rw [hcd, abs_mul, this, one_mul]
    rw [← this] at hc; exact (le_abs_self c).trans hc
  set s := √(1 - c ^ 2) with hs
  have s2 : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  have s0 : 0 < s := Real.sqrt_pos.2 (by nlinarith)
  have aa : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have yy : ⟪y, y⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
  have ya : ⟪y, a⟫_ℝ = ⟪a, y⟫_ℝ := real_inner_comm _ _
  set b : E := s⁻¹ • (g • y - c • a) with hb
  have ab : ⟪a, b⟫_ℝ = 0 := by
    rw [hb, inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right, aa]; simp [hcd]
  have bb : ⟪b, b⟫_ℝ = 1 := by
    rw [hb]
    simp only [inner_smul_right, real_inner_smul_left, inner_sub_right, inner_sub_left, aa, yy, ya]
    have k : s⁻¹ * s⁻¹ * (1 - c ^ 2) = 1 := by rw [← s2]; field_simp
    have k2 : g * ⟪a, y⟫_ℝ = c := rfl
    generalize ⟪a, y⟫_ℝ = w at *
    generalize s⁻¹ = i at *
    linear_combination k + i ^ 2 * hg - 2 * i ^ 2 * c * k2
  have nb : ‖b‖ = 1 := by
    have := real_inner_self_eq_norm_sq b; rw [bb] at this
    nlinarith [norm_nonneg b]
  have a0 : a ≠ 0 := by rintro rfl; simp at ha
  have b0 : b ≠ 0 := by intro h; rw [h] at nb; simp at nb
  obtain ⟨R, Ra, Rw⟩ := turn a0 b0 ab
  obtain ⟨w1, w2⟩ := Rw b ab
  have gy : ∀ p, g * ⟪p, y⟫_ℝ = c * ⟪p, a⟫_ℝ + s * ⟪p, b⟫_ℝ := fun p => by
    rw [hb, inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right]; field_simp; ring
  have Ts : (1 - c) / s * ((1 + c) / s) = 1 := by field_simp; rw [s2]; ring
  refine ⟨b, R b, (1 - c) / s, (1 + c) / s, ⟨⟨ha, nb, by rw [LinearIsometryEquiv.norm_map]; exact nb, ab, w1, w2⟩,
    div_pos (by linarith) s0, div_pos (by linarith) s0, Ts, ?_, fun p hp => ?_⟩, ?_⟩
  · rw [div_le_one s0]; refine le_of_sq_le_sq ?_ s0.le; rw [s2]; nlinarith
  · have k : (g * ⟪p, y⟫_ℝ) ^ 2 = ⟪p, y⟫_ℝ ^ 2 := by rw [mul_pow, sq g, hg, one_mul]
    rw [← k, gy] at hp
    rw [inner_neg_right, div_mul_eq_mul_div, div_le_iff₀ s0, div_mul_eq_mul_div, div_le_iff₀ s0]
    set X := ⟪p, a⟫_ℝ
    set Y := ⟪p, b⟫_ℝ
    by_contra hn
    push Not at hn
    obtain ⟨n1, n2⟩ := hn
    have q1 : X * (s * Y - (1 - c) * X) < 0 := by linarith
    have q2 : 0 < X * (s * Y + (1 + c) * X) := by linarith
    have q3 := mul_neg_of_neg_of_pos q1 q2
    have q4 : X * (s * Y - (1 - c) * X) * (X * (s * Y + (1 + c) * X)) = X ^ 2 * ((c * X + s * Y) ^ 2 - X ^ 2) := by ring
    rw [q4] at q3
    nlinarith [mul_nonneg (sq_nonneg X) (sub_nonneg.2 hp)]
  · refine le_of_sq_le_sq ?_ (div_nonneg (by linarith) s0.le)
    rw [h2_sq, div_pow, s2, le_div_iff₀ (by nlinarith)]; nlinarith

/-- **A terminal in one base**: `m`-dependent price `P` of the losses. -/
theorem charge_one {y : E} {W L : Set E} (H : Ev a W L) (hy : ‖y‖ = 1) (ha : ‖a‖ = 1) (hc : |⟪a, y⟫_ℝ| ≤ 1 / 3)
    (hW : mass (Low a W) ≤ 404402) {P : ℝ} (hP : mass L ≤ P) : mass L + mass (Rest a y W L) ≤ max (P / 2 + 393601) 495002 := by
  obtain ⟨b, e, T, U, D, hT⟩ := exists_two ha hy hc
  by_cases h : 3 * T ^ 2 ≤ 2
  · refine le_max_of_le_left ?_
    have := half H D; have := swap D hT h; have := cut_half D.fr; linarith
  · refine le_max_of_le_right ?_
    have := whole H D; have := cut_big D.fr D.T0 (by linarith); linarith

/-- **A terminal in two bases.** -/
theorem charge_two {y : E} {W L : Set E} (H : Ev a W L) (hy : ‖y‖ = 1) (ha : ‖a‖ = 1) (hc : |⟪a, y⟫_ℝ| ≤ 1 / 3)
    (hW : mass (Low a W) ≤ 715500) {P : ℝ} (hP : mass L ≤ P) :
    mass L + mass (Rest a y W L) ≤ max (P / 2 + 549150) (min 777950 (P + 448350)) := by
  obtain ⟨b, e, T, U, D, hT⟩ := exists_two ha hy hc
  by_cases h : 3 * T ^ 2 ≤ 2
  · refine le_max_of_le_left ?_
    have := half H D; have := swap D hT h; have := cut_half D.fr; linarith
  by_cases h' : 49 / 67 ≤ T ^ 2
  · refine le_max_of_le_right (le_min ?_ ?_)
    · have := whole H D; have := cut_seven D.fr D.T0 h'; linarith
    · have := turned H D; have := cut_big D.fr D.T0 (by linarith); linarith
  · refine le_max_of_le_left ?_
    have k := cut_third (frame_neg D.fr) D.U0 (by
      have h1 : T ^ 2 * U ^ 2 = 1 := by rw [← mul_pow, D.TU]; norm_num
      have := D.U0; have : 0 < U ^ 2 := by positivity
      nlinarith)
    have := half H D; have := cut_big D.fr D.T0 (by linarith)
    unfold caps at *; linarith

end VirtualContact
