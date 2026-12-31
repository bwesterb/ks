import FrameRings.Frames
import OneCut.Main
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-! # Axes of frames, angles between lines, the turning -/

open scoped InnerProductSpace
open SimpleGraph TriangleRules BowTies

namespace FrameRings

/-! ### Lines and angles -/

/-- The square of the cosine. -/
noncomputable def cosSq (a b : E) : ℝ := ⟪a, b⟫_ℝ ^ 2 / (⟪a, a⟫_ℝ * ⟪b, b⟫_ℝ)

theorem cosSq_comm (a b : E) : cosSq a b = cosSq b a := by
  unfold cosSq; rw [real_inner_comm, mul_comm]

theorem cosSq_nonneg (a b : E) : 0 ≤ cosSq a b :=
  div_nonneg (sq_nonneg _) (mul_nonneg real_inner_self_nonneg real_inner_self_nonneg)

theorem cosSq_eq_zero {a b : E} (h : ⟪a, b⟫_ℝ = 0) : cosSq a b = 0 := by simp [cosSq, h]

theorem lineAngle_eq (a b : E) : lineAngle a b = Real.arccos (√(cosSq a b)) := by
  have e : √(cosSq a b) = |⟪a, b⟫_ℝ / (‖a‖ * ‖b‖)| := by
    rw [← Real.sqrt_sq_eq_abs, cosSq, div_pow, mul_pow, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  rw [e, lineAngle, InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle, ← Real.arccos_neg]
  rcases le_total 0 (⟪a, b⟫_ℝ / (‖a‖ * ‖b‖)) with h | h
  · rw [abs_of_nonneg h, min_eq_left (Real.antitone_arccos (by linarith))]
  · rw [abs_of_nonpos h, min_eq_right (Real.antitone_arccos (by linarith))]

theorem lineAngle_comm (a b : E) : lineAngle a b = lineAngle b a := by rw [lineAngle_eq, cosSq_comm, ← lineAngle_eq]

theorem lineAngle_nonneg (a b : E) : 0 ≤ lineAngle a b := by rw [lineAngle_eq]; exact Real.arccos_nonneg _

theorem lineAngle_le (a b : E) : lineAngle a b ≤ Real.pi / 2 := by
  rw [lineAngle_eq, Real.arccos_le_pi_div_two]; exact Real.sqrt_nonneg _

theorem lineAngle_orth {a b : E} (h : ⟪a, b⟫_ℝ = 0) : lineAngle a b = Real.pi / 2 := by
  rw [lineAngle_eq, cosSq_eq_zero h]; simp

theorem orth_of_lineAngle {a b : E} (h : lineAngle a b = Real.pi / 2) : ⟪a, b⟫_ℝ = 0 := by
  unfold lineAngle at h
  have h1 := min_le_left (InnerProductGeometry.angle a b) (InnerProductGeometry.angle a (-b))
  have h2 := min_le_right (InnerProductGeometry.angle a b) (InnerProductGeometry.angle a (-b))
  rw [h, InnerProductGeometry.angle_neg_right] at h2
  rw [h] at h1
  exact (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two a b).2 (by linarith)

/-- The triangle inequality for angles between lines. -/
theorem lineAngle_triangle (a b c : E) : lineAngle a c ≤ lineAngle a b + lineAngle b c := by
  have t := fun x y z : E => InnerProductGeometry.angle_le_angle_add_angle x y z
  have h1 := t a b c
  have h2 := t a b (-c)
  have h3 := t a (-b) c
  have h4 := t a (-b) (-c)
  have e1 : InnerProductGeometry.angle (-b) c = InnerProductGeometry.angle b (-c) := by
    rw [InnerProductGeometry.angle_neg_left, InnerProductGeometry.angle_neg_right]
  rw [InnerProductGeometry.angle_neg_neg] at h4
  rw [e1] at h3
  unfold lineAngle
  rcases min_choice (InnerProductGeometry.angle a b) (InnerProductGeometry.angle a (-b)) with e | e <;>
    rcases min_choice (InnerProductGeometry.angle b c) (InnerProductGeometry.angle b (-c)) with e' | e' <;>
    rw [e, e']
  exacts [(min_le_left _ _).trans h1, (min_le_right _ _).trans h2, (min_le_right _ _).trans h4,
    (min_le_left _ _).trans h3]

theorem SameLine.refl (a : E) : SameLine a a := ⟨1, one_ne_zero, (one_smul _ _).symm⟩

theorem SameLine.symm {a b : E} (h : SameLine a b) : SameLine b a := by
  obtain ⟨r, r0, rfl⟩ := h
  exact ⟨r⁻¹, inv_ne_zero r0, by rw [smul_smul, inv_mul_cancel₀ r0, one_smul]⟩

theorem SameLine.orth {a b c : E} (h : SameLine a b) (o : ⟪a, c⟫_ℝ = 0) : ⟪b, c⟫_ℝ = 0 := by
  obtain ⟨r, -, rfl⟩ := h
  rw [real_inner_smul_left, o, mul_zero]

theorem SameLine.lineAngle {a b : E} (h : SameLine a b) (ha : a ≠ 0) : lineAngle a b = 0 := by
  obtain ⟨r, r0, rfl⟩ := h
  have := inner_self_pos ha
  have e : cosSq a (r • a) = 1 := by
    unfold cosSq
    rw [real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
    field_simp
  rw [lineAngle_eq, e]; simp

/-! ### Three axes -/

variable {f g : Fin 3 → E}

theorem IsAxes.comp (h : IsAxes f) (π : Equiv.Perm (Fin 3)) : IsAxes fun i => f (π i) :=
  ⟨fun _ => h.ne_zero _, fun _ _ hij => h.orth _ _ fun e => hij (π.injective e)⟩

theorem cover3 : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ l, l = i ∨ l = j ∨ l = k := by decide

theorem other_two : ∀ i : Fin 3, ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide

theorem third_index : ∀ i j : Fin 3, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k := by decide

theorem three : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ F : Fin 3 → Prop, F i → F j → F k → ∀ l, F l := by
  intro i j k h1 h2 h3 F hi hj hk l
  rcases cover3 i j k h1 h2 h3 l with rfl | rfl | rfl <;> assumption

theorem IsAxes.eq_zero (h : IsAxes f) {v : E} (hv : ∀ i, ⟪v, f i⟫_ℝ = 0) : v = 0 := by
  by_contra h0
  exact no_four (h.ne_zero 0) (h.ne_zero 1) (h.ne_zero 2) h0 (h.orth 0 1 (by decide)) (h.orth 0 2 (by decide))
    (h.orth 1 2 (by decide)) (hv 0) (hv 1) (hv 2)

/-- The squares of the cosines of a line with three axes have sum 1. -/
theorem IsAxes.sum_cosSq (h : IsAxes f) {v : E} (hv : v ≠ 0) : ∑ i, cosSq v (f i) = 1 := by
  have p := fun i => inner_self_pos (h.ne_zero i)
  have pv := inner_self_pos hv
  have e : v = ∑ i, (⟪v, f i⟫_ℝ / ⟪f i, f i⟫_ℝ) • f i := by
    rw [← sub_eq_zero]
    refine h.eq_zero fun j => ?_
    rw [inner_sub_left, sum_inner, Finset.sum_eq_single j]
    · rw [real_inner_smul_left, div_mul_cancel₀ _ (p j).ne', sub_self]
    · intro i _ hij; rw [real_inner_smul_left, h.orth i j hij, mul_zero]
    · simp
  have e2 : ⟪v, v⟫_ℝ = ∑ i, ⟪v, f i⟫_ℝ ^ 2 / ⟪f i, f i⟫_ℝ := by
    conv_lhs => rw [e, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, ← e, real_inner_comm v]; ring
  have : ∀ i, cosSq v (f i) = ⟪v, f i⟫_ℝ ^ 2 / ⟪f i, f i⟫_ℝ / ⟪v, v⟫_ℝ := fun i => by
    unfold cosSq; rw [div_div, mul_comm]
  simp only [this]
  rw [← Finset.sum_div, ← e2, div_self pv.ne']

theorem sum_three (i j k : Fin 3) (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) (F : Fin 3 → ℝ) : ∑ l, F l = F i + F j + F k := by
  have : (Finset.univ : Finset (Fin 3)) = {i, j, k} := by revert i j k; decide
  rw [this, Finset.sum_insert (by simp [h1, h2]), Finset.sum_insert (by simp [h3]), Finset.sum_singleton, add_assoc]

/-- About a pivot `i` the two other axes: cos² of `f j` with `g j` and with `g k` have sum 1, and the two axes move by
the same angle. -/
theorem about (hf : IsAxes f) (hg : IsAxes g) {i j k : Fin 3} (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k)
    (h : SameLine (f i) (g i)) :
    cosSq (f j) (g j) + cosSq (f j) (g k) = 1 ∧ cosSq (f k) (g k) = cosSq (f j) (g j) := by
  have a := hg.sum_cosSq (hf.ne_zero j)
  have b := hf.sum_cosSq (hg.ne_zero k)
  rw [sum_three i j k h1 h2 h3] at a b
  rw [cosSq_eq_zero (sym0 (h.orth (hf.orth i j h1)))] at a
  rw [cosSq_eq_zero (sym0 (h.symm.orth (hg.orth i k h2))), cosSq_comm _ (f j), cosSq_comm _ (f k)] at b
  constructor <;> linarith

/-- **The turning is the angle of the two axes that move.** -/
theorem turning_eq (hf : IsAxes f) (hg : IsAxes g) {i j : Fin 3} (hij : i ≠ j) (h : SameLine (f i) (g i)) :
    lineAngle (f j) (g j) = turning f g := by
  obtain ⟨k, h2, h3⟩ : ∃ k, i ≠ k ∧ j ≠ k := third_index i j hij
  have e := (about hf hg hij h2 h3 h).2
  have e' : lineAngle (f k) (g k) = lineAngle (f j) (g j) := by rw [lineAngle_eq, e, ← lineAngle_eq]
  unfold turning
  rw [sum_three i j k hij h2 h3, h.lineAngle (hf.ne_zero i), e']; ring

theorem exists_other (i : Fin 3) : ∃ j, i ≠ j := by revert i; decide

theorem turning_le (hf : IsAxes f) (hg : IsAxes g) {i : Fin 3} (h : SameLine (f i) (g i)) : turning f g ≤ Real.pi / 2 := by
  obtain ⟨j, hj⟩ := exists_other i
  rw [← turning_eq hf hg hj h]; exact lineAngle_le _ _

/-- A quarter-turn gives the same three lines. -/
theorem sameFrame_of_quarter (hf : IsAxes f) (hg : IsAxes g) {i : Fin 3} (h : SameLine (f i) (g i))
    (ht : turning f g = Real.pi / 2) : SameFrame f g := by
  obtain ⟨j, k, h1, h2, h3⟩ : ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k := other_two i
  have key : ∀ j k, i ≠ j → i ≠ k → j ≠ k → SameLine (f j) (g k) := by
    intro j k h1 h2 h3
    have o : ⟪f j, g j⟫_ℝ = 0 := orth_of_lineAngle ((turning_eq hf hg h1 h).trans ht)
    obtain ⟨r, hr⟩ := third (hg.ne_zero i) (hg.ne_zero j) (hg.ne_zero k) (hg.orth i j h1) (hg.orth i k h2)
      (hg.orth j k h3) (sym0 (h.orth (hf.orth i j h1))) o
    exact SameLine.symm ⟨r, by rintro rfl; exact hf.ne_zero j (by rw [hr, zero_smul]), hr⟩
  refine ⟨Equiv.swap j k, three i j k h1 h2 h3 _ ?_ ?_ ?_⟩
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact h
  · rw [Equiv.swap_apply_left]; exact key j k h1 h2 h3
  · rw [Equiv.swap_apply_right]; exact key k j h2 h1 h3.symm

/-- **One of the two matchings about a common axis turns by at most 45 degrees.** -/
theorem exists_short (hf : IsAxes f) (hg : IsAxes g) {i i' : Fin 3} (h : SameLine (f i) (g i')) :
    ∃ β : Equiv.Perm (Fin 3), β i = i' ∧ turning f (fun l => g (β l)) ≤ Real.pi / 4 := by
  obtain ⟨j, k, h1, h2, h3⟩ : ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k := other_two i
  set β := Equiv.swap i i' with hβ
  have b : β i = i' := Equiv.swap_apply_left _ _
  have q : ∀ γ : Equiv.Perm (Fin 3), γ i = i' → 1 / 2 ≤ cosSq (f j) (g (γ j)) → turning f (fun l => g (γ l)) ≤ Real.pi / 4 := by
    intro γ hγ hc
    rw [← turning_eq hf (hg.comp γ) h1 (by rw [hγ]; exact h), lineAngle_eq, Real.arccos_le_pi_div_four]
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
  have s := (about hf (hg.comp β) h1 h2 h3 (by rw [b]; exact h)).1
  by_cases c : 1 / 2 ≤ cosSq (f j) (g (β j))
  · exact ⟨β, b, q β b c⟩
  · have b' : (β * Equiv.swap j k) i = i' := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, b]
    refine ⟨β * Equiv.swap j k, b', q _ b' ?_⟩
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    linarith

theorem turning_comm (f g : Fin 3 → E) (β : Equiv.Perm (Fin 3)) :
    turning g (fun i => f (β⁻¹ i)) = turning f (fun i => g (β i)) := by
  unfold turning
  rw [← Equiv.sum_comp β]
  simp only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  simp only [lineAngle_comm]

/-- **The easy bound: 135 degrees.**  Each of the three axes goes to an axis at a right angle, and a turn moves two. -/
theorem easy_bound (n : ℕ) (f : ℕ → Fin 3 → E) (hf : ∀ k ≤ n, IsAxes (f k))
    (hπ : ∃ π : Equiv.Perm (Fin 3), MovesAll π ∧ ∀ i, SameLine (f n i) (f 0 (π i))) :
    3 * Real.pi / 4 ≤ ∑ k ∈ Finset.range n, turning (f k) (f (k + 1)) := by
  obtain ⟨π, h1, h2⟩ := hπ
  have path : ∀ i n, lineAngle (f 0 i) (f n i) ≤ lineAngle (f 0 i) (f 0 i) +
      ∑ k ∈ Finset.range n, lineAngle (f k i) (f (k + 1) i) := by
    intro i n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ]; linarith [lineAngle_triangle (f 0 i) (f n i) (f (n + 1) i)]
  have each : ∀ i, Real.pi / 2 ≤ ∑ k ∈ Finset.range n, lineAngle (f k i) (f (k + 1) i) := by
    intro i
    have := path i n
    rw [(SameLine.refl _).lineAngle ((hf 0 (Nat.zero_le _)).ne_zero i), zero_add,
      lineAngle_orth (sym0 ((h2 i).symm.orth ((hf 0 (Nat.zero_le _)).orth _ _ (h1 i))))] at this
    exact this
  have e : ∑ k ∈ Finset.range n, turning (f k) (f (k + 1)) =
      (∑ i, ∑ k ∈ Finset.range n, lineAngle (f k i) (f (k + 1) i)) / 2 := by
    rw [Finset.sum_comm, Finset.sum_div]; rfl
  rw [e, Fin.sum_univ_three]
  linarith [each 0, each 1, each 2]

/-! ### The frames of a system of rays -/

variable {V : Type} {x : V → E}

/-- Every system of rays has numbered axes. -/
theorem exists_axes (hx : IsRays x) : Nonempty (Axes x) := by
  classical
  have h : ∀ F : Frame (orthGraph x), ∃ (f : Fin 3 → E) (p : V → Fin 3), IsAxes f ∧
      (∀ v ∈ F, ∀ w ∈ F, p v = p w → v = w) ∧ ∀ v ∈ F, f (p v) = x v := by
    intro F
    have mk : ∀ {a b c : E}, a ≠ 0 → b ≠ 0 → c ≠ 0 → ⟪a, b⟫_ℝ = 0 → ⟪a, c⟫_ℝ = 0 → ⟪b, c⟫_ℝ = 0 → IsAxes ![a, b, c] := by
      intro a b c a0 b0 c0 ab ac bc
      refine ⟨fun i => by fin_cases i <;> assumption, fun i j hij => ?_⟩
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption | (apply sym0; assumption)
    rcases F.2 with h | ⟨h, -⟩
    · obtain ⟨a, b, c, ab, ac, bc, e⟩ := is3Clique_iff.1 h
      have hF : ∀ v, v ∈ F ↔ v = a ∨ v = b ∨ v = c := fun v => by rw [mem_frame, e]; simp
      refine ⟨![x a, x b, x c], fun v => if v = a then 0 else if v = b then 1 else 2,
        mk (hx.ne_zero _) (hx.ne_zero _) (hx.ne_zero _) ab.2 ac.2 bc.2, ?_, ?_⟩
      · intro v hv w hw
        rcases (hF v).1 hv with rfl | rfl | rfl <;> rcases (hF w).1 hw with rfl | rfl | rfl <;>
          simp [ab.1, ac.1, bc.1, ab.1.symm, ac.1.symm, bc.1.symm]
      · intro v hv
        rcases (hF v).1 hv with rfl | rfl | rfl <;> simp [ab.1.symm, ac.1.symm, bc.1.symm]
    · obtain ⟨a, b, hab, e⟩ := Finset.card_eq_two.1 h.card_eq
      have hF : ∀ v, v ∈ F ↔ v = a ∨ v = b := fun v => by rw [mem_frame, e]; simp
      have ab := F.adj ((hF a).2 (Or.inl rfl)) ((hF b).2 (Or.inr rfl)) hab
      obtain ⟨p, p0, pa, pb⟩ := OneCut.exists_perp2 (hx.ne_zero a) (hx.not_parallel a b hab)
      refine ⟨![x a, x b, p], fun v => if v = a then 0 else 1,
        mk (hx.ne_zero _) (hx.ne_zero _) p0 ab.2 (sym0 pa) (sym0 pb), ?_, ?_⟩
      · intro v hv w hw
        rcases (hF v).1 hv with rfl | rfl <;> rcases (hF w).1 hw with rfl | rfl <;> simp [ab.1, ab.1.symm]
      · intro v hv
        rcases (hF v).1 hv with rfl | rfl <;> simp [ab.1.symm]
  choose f p h1 h2 h3 using h
  exact ⟨⟨⟨p, h2⟩, f, h1, h3⟩⟩

variable {F F' : Frame (orthGraph x)}

/-- **Different completed frames are different frames of lines** (section 1). -/
theorem frame_eq_of_sameFrame (hx : IsRays x) (L : Axes x) (h : SameFrame (L.axis F) (L.axis F')) : F = F' := by
  have key : ∀ {F F'}, SameFrame (L.axis F) (L.axis F') → ∀ a ∈ F, a ∈ F' := by
    rintro F F' ⟨π, h⟩ a ha
    have hl := h (L.place F a)
    rw [L.on_ray F a ha] at hl
    set j := π (L.place F a)
    by_cases k : ∃ c ∈ F', L.place F' c = j
    · obtain ⟨c, hc, e⟩ := k
      rw [← e, L.on_ray F' c hc] at hl
      obtain ⟨r, -, hr⟩ := hl
      by_cases ac : a = c
      · exact ac ▸ hc
      · exact absurd hr (hx.not_parallel a c ac r)
    · exfalso
      push Not at k
      have adj : ∀ c ∈ F', (orthGraph x).Adj a c := by
        intro c hc
        have o : ⟪x a, x c⟫_ℝ = 0 := by
          refine hl.symm.orth ?_
          rw [← L.on_ray F' c hc]
          exact (L.isAxes F').orth _ _ (k c hc).symm
        exact ⟨hx.ne_of_orth o, o⟩
      rcases F'.2 with h' | ⟨-, h'⟩
      · have : F'.1.image (L.place F') = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_image_of_injOn fun v hv w hw e => L.inj F' v hv w hw e, h'.card_eq]; rfl
        obtain ⟨c, hc, e⟩ := Finset.mem_image.1 (this ▸ Finset.mem_univ j)
        exact k c hc e
      · obtain ⟨w, hw, hn⟩ := h' a
        exact hn (adj w hw)
  have h' : SameFrame (L.axis F') (L.axis F) := by
    obtain ⟨π, h⟩ := h
    exact ⟨π⁻¹, fun i => by have := (h (π⁻¹ i)).symm; simpa using this⟩
  exact Subtype.ext (Finset.Subset.antisymm (fun a ha => key h a ha) fun a ha => key h' a ha)

/-- **Different frames have at most one ray in common** (section 1). -/
theorem common_unique (hx : IsRays x) (h : F ≠ F') {v w : V} (h1 : v ∈ F) (h2 : v ∈ F') (h3 : w ∈ F) (h4 : w ∈ F') :
    v = w := by
  by_contra hvw
  -- a triangle with `v` and `w` is any frame with `v` and `w`
  have tri : ∀ {F F' : Frame (orthGraph x)}, (orthGraph x).IsNClique 3 F.1 → v ∈ F → w ∈ F → v ∈ F' → w ∈ F' → F = F' := by
    intro F F' hF h1 h3 h2 h4
    rcases F'.2 with h' | ⟨h', h''⟩
    · exact Subtype.ext ((OneCut.noSquare_orthGraph hx).eq hF h' hvw h1 h3 h2 h4)
    · exfalso
      classical
      obtain ⟨u, hu, uv, uw⟩ := OneCut.Tri.third hF h1 h3
      have e : ({v, w} : Finset V) = F'.1 := Finset.eq_of_subset_of_card_le (by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption) (by rw [Finset.card_pair hvw, h'.card_eq])
      obtain ⟨z, hz, hn⟩ := h'' u
      rw [← e] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      exacts [hn (F.adj hu h1 uv), hn (F.adj hu h3 uw)]
  rcases F.2 with hF | ⟨hF, -⟩
  · exact h (tri hF h1 h3 h2 h4)
  · rcases F'.2 with hF' | ⟨hF', -⟩
    · exact h (tri hF' h2 h4 h1 h3).symm
    · classical
      have e : ∀ {F : Frame (orthGraph x)}, F.1.card = 2 → v ∈ F → w ∈ F → ({v, w} : Finset V) = F.1 := fun hc a b =>
        Finset.eq_of_subset_of_card_le (by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption) (by rw [Finset.card_pair hvw, hc])
      exact h (Subtype.ext ((e hF.card_eq h1 h3).symm.trans (e hF'.card_eq h2 h4)))

theorem Axes.sameLine (L : Axes x) {v : V} (h1 : v ∈ F) (h2 : v ∈ F') :
    SameLine (L.axis F (L.place F v)) (L.axis F' (L.place F' v)) := by
  rw [L.on_ray F v h1, L.on_ray F' v h2]; exact SameLine.refl _

theorem Axes.turn_symm (L : Axes x) (β : Equiv.Perm (Fin 3)) : L.turn F' F β⁻¹ = L.turn F F' β := turning_comm _ _ _

/-- **Shortest turns exist** (so the theorem about them speaks about something). -/
theorem exists_shortest (hx : IsRays x) (L : Axes x) : ∃ σ, IsShortest L σ := by
  classical
  let _ : LinearOrder (Frame (orthGraph x)) := linearOrderOfSTO WellOrderingRel
  have h : ∀ F F' : Frame (orthGraph x), ∃ β : Equiv.Perm (Fin 3), F ≠ F' → (∃ v, v ∈ F ∧ v ∈ F') →
      (∀ v, v ∈ F → v ∈ F' → β (L.place F v) = L.place F' v) ∧ L.turn F F' β ≤ Real.pi / 4 := by
    intro F F'
    by_cases k : F ≠ F' ∧ ∃ v, v ∈ F ∧ v ∈ F'
    · obtain ⟨hF, v, h1, h2⟩ := k
      obtain ⟨β, b1, b2⟩ := exists_short (L.isAxes F) (L.isAxes F') (L.sameLine h1 h2)
      exact ⟨β, fun _ _ => ⟨fun w h3 h4 => by rw [← common_unique hx hF h1 h2 h3 h4]; exact b1, b2⟩⟩
    · exact ⟨1, fun h h' => absurd ⟨h, h'⟩ k⟩
  choose β hβ using h
  refine ⟨⟨fun F F' => if F < F' then β F F' else (β F' F)⁻¹, fun F F' h => ?_⟩, fun F F' hF v h1 h2 => ?_, fun F F' h => ?_⟩
  · rcases lt_or_gt_of_ne h.1 with k | k
    · simp [k, k.not_gt]
    · simp [k, k.not_gt]
  · rcases lt_or_gt_of_ne hF with k | k
    · simp only [k, ite_true]; exact (hβ F F' hF ⟨v, h1, h2⟩).1 v h1 h2
    · simp only [k.not_gt, ite_false]
      rw [Equiv.Perm.inv_eq_iff_eq]; exact ((hβ F' F hF.symm ⟨v, h2, h1⟩).1 v h2 h1).symm
  · obtain ⟨hF, v, h1, h2⟩ := h
    rcases lt_or_gt_of_ne hF with k | k
    · simp only [k, ite_true]; exact (hβ F F' hF ⟨v, h1, h2⟩).2
    · simp only [k.not_gt, ite_false]
      rw [L.turn_symm]; exact (hβ F' F hF.symm ⟨v, h2, h1⟩).2

/-! ### Systems of rays -/

/-- A system of rays is a Kochen-Specker system exactly if its graph is not colourable. -/
theorem isKS_iff_not_colourable (hx : IsRays x) : IsKS x ↔ ¬Colourable (orthGraph x) := by
  classical
  rw [isKS_iff]
  refine ⟨fun h => ?_, fun h => ⟨hx, fun ⟨c, hc⟩ => h ?_⟩⟩
  · rintro ⟨c, h1, h2⟩
    exact h.2 ⟨c, OneCut.isColouring_of_graph hx h1 h2⟩
  · refine ⟨c, fun v hv w hw o => hc.not_orth v hv w hw o.1 o.2, fun t ht => ?_⟩
    obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := is3Clique_iff.1 ht
    obtain ⟨i, hi⟩ := hc.meets ![a, b, d] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij | exact ab.2 | exact ad.2 | exact bd.2 | exact sym0 ab.2 | exact sym0 ad.2
        | exact sym0 bd.2) fun _ => trivial
    exact ⟨_, by fin_cases i <;> simp, hi⟩

/-- No ray cuts the graph, and the system is a Kochen-Specker system: the graph is connected. -/
theorem preconnected_of_noCut (hx : IsKS x) (h : NoCut (orthGraph x)) : (orthGraph x).Preconnected := by
  obtain ⟨u, v, w, uv, uw, vw, -⟩ := hx.uncolourable ∅ (by simp)
  intro a b
  obtain ⟨z, za, zb⟩ : ∃ z, a ≠ z ∧ b ≠ z := by
    by_contra hn
    push Not at hn
    by_cases k : a = u
    · exact vw ((hn v fun e => uv (k.symm.trans e)).symm.trans (hn w fun e => uw (k.symm.trans e)))
    · by_cases k' : a = v
      · exact uw ((hn u k).symm.trans (hn w fun e => vw (k'.symm.trans e)))
      · exact uv ((hn u k).symm.trans (hn v k'))
  obtain ⟨p, -⟩ := h.avoid za zb
  exact ⟨p⟩

/-- In a ray-critical system every ray has a neighbour outside each of its frames. -/
theorem leavesFrames_of_critical [Fintype V] (hx : OneCut.RayCritical x) : LeavesFrames (orthGraph x) := by
  classical
  refine leavesFrames_of_degree fun v => ?_
  have hc : Critical (orthGraph x) := by
    refine ⟨fun c hc => ?_, hx.needed⟩
    by_contra hn
    push Not at hn
    exact (isKS_iff_not_colourable hx.ks.isRays).1 hx.ks ⟨c, hc, fun t ht => hn t (mem_cliqueFinset_iff.2 ht)⟩
  convert hc.three_le_degree v

end FrameRings
