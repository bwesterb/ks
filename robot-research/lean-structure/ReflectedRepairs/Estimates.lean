import ReflectedRepairs.Bad

/-!
# The reflection estimates (6) of math-model 046, for all positions

`z` is reduced to an angle `θ ∈ [0, π/4]`; `θ` lies in one of the `89` intervals of the table (`find_row`).  On an interval the
bad directions have a height above the table `A` of the row (`table_le`), which gives a bound for the two means (`mean_le`), and the
raw event `L` lies between two values on the grid (`raw_le`).
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace ReflectedRepairs

open WeightedWinners
open TriangleRules (E)
open StarBases (norm_sq_frame)
open PatternRule Polygon Mates SharedWinner TakeOver

/-! ### The angle of `z` -/

lemma share_neg' (p a : E) : share p (-a) = share p a := by unfold share; rw [inner_neg_right, norm_neg, neg_sq]

lemma reduce_aux {v a b z : E} (h : Frame v a b) (nz : ‖z‖ = 1) (vz : ⟪v, z⟫_ℝ = 0) (le : |⟪z, b⟫_ℝ| ≤ |⟪z, a⟫_ℝ|) :
    ∃ (a' b' : E) (θ : ℝ), (a' = a ∨ a' = -a) ∧ (b' = b ∨ b' = -b) ∧ Frame v a' b' ∧ 0 ≤ θ ∧ θ ≤ Real.pi / 4 ∧
      Real.cos θ = |⟪z, a⟫_ℝ| ∧ Real.sin θ = |⟪z, b⟫_ℝ| ∧ ∀ p, ⟪p, z⟫_ℝ = ⟪p, at' a' b' θ⟫_ℝ := by
  have one : ⟪z, a⟫_ℝ ^ 2 + ⟪z, b⟫_ℝ ^ 2 = 1 := by
    have := norm_sq' h z
    rw [nz, real_inner_comm v z, vz] at this; linarith
  set α := ⟪z, a⟫_ℝ with hα
  set β := ⟪z, b⟫_ℝ with hβ
  have b2 : β ^ 2 ≤ 1 / 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) le 2
    rw [sq_abs, sq_abs] at this; linarith
  have b1 : |β| ≤ √2 / 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num)]; linarith
  have b1' : |β| ≤ 1 := le_of_sq_le_sq (by rw [sq_abs]; linarith) zero_le_one
  have ex : ∀ p : E, ⟪p, z⟫_ℝ = ⟪p, a⟫_ℝ * α + ⟪p, b⟫_ℝ * β := fun p => by
    rw [norm_sq_frame h.na h.nb h.nc h.ab h.ac h.bc p z, real_inner_comm v z, vz]; ring
  have s : Real.sin (Real.arcsin |β|) = |β| := Real.sin_arcsin (by linarith [abs_nonneg β]) b1'
  have c : Real.cos (Real.arcsin |β|) = |α| := by
    rw [Real.cos_arcsin, sq_abs, ← one, add_sub_cancel_right, Real.sqrt_sq_eq_abs]
  have sg : ∀ (t : ℝ) (y : E), ∃ y', (y' = y ∨ y' = -y) ∧ ∀ p : E, ⟪p, y⟫_ℝ * t = |t| * ⟪p, y'⟫_ℝ := fun t y => by
    rcases le_total 0 t with ht | ht
    · exact ⟨y, Or.inl rfl, fun p => by rw [abs_of_nonneg ht]; ring⟩
    · exact ⟨-y, Or.inr rfl, fun p => by rw [abs_of_nonpos ht, inner_neg_right]; ring⟩
  obtain ⟨a', ha', ea⟩ := sg α a
  obtain ⟨b', hb', eb⟩ := sg β b
  refine ⟨a', b', Real.arcsin |β|, ha', hb', ?_, Real.arcsin_nonneg.2 (abs_nonneg _), ?_, c, s, fun p => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> constructor <;>
      simp only [norm_neg, inner_neg_left, inner_neg_right, neg_neg, neg_eq_zero, *]
  · refine (Real.arcsin_le_iff_le_sin ⟨by linarith [abs_nonneg β], b1'⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).2 ?_
    rw [Real.sin_pi_div_four]; exact b1
  · rw [ex, ea, eb, inner_at, c, s]

/-- **The reduction.** -/
lemma reduce {x v w z : E} (h : Frame x v w) (nz : ‖z‖ = 1) (vz : ⟪v, z⟫_ℝ = 0) :
    ∃ (a b : E) (θ : ℝ), Frame v a b ∧ 0 ≤ θ ∧ θ ≤ Real.pi / 4 ∧ (∀ p, ⟪p, z⟫_ℝ = ⟪p, at' a b θ⟫_ℝ) ∧
      Lost v x w z = Lost v a b z ∧ |⟪z, x⟫_ℝ| ≤ Real.cos θ ∧ |⟪z, w⟫_ℝ| ≤ Real.cos θ ∧
      Real.sin θ ≤ |⟪z, x⟫_ℝ| ∧ Real.sin θ ≤ |⟪z, w⟫_ℝ| := by
  have vx : ⟪v, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.ab
  have wx : ⟪w, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.ac
  have sh : ∀ {y y' : E}, (y' = y ∨ y' = -y) → ∀ p, share p y' = share p y := by
    rintro y y' (rfl | rfl) p
    exacts [rfl, share_neg' _ _]
  rcases le_total |⟪z, w⟫_ℝ| |⟪z, x⟫_ℝ| with le | le
  · obtain ⟨a, b, θ, ha, hb, F, t0, t1, c, s, e⟩ := reduce_aux (a := x) (b := w) ⟨h.nb, h.na, h.nc, vx, h.bc, h.ac⟩ nz vz le
    refine ⟨a, b, θ, F, t0, t1, e, ?_, c ▸ le_rfl, c ▸ le, s ▸ le, s ▸ le_rfl⟩
    unfold Lost; simp only [sh ha, sh hb]
  · obtain ⟨a, b, θ, ha, hb, F, t0, t1, c, s, e⟩ := reduce_aux (a := w) (b := x) ⟨h.nb, h.nc, h.na, h.bc, vx, wx⟩ nz vz le
    refine ⟨a, b, θ, F, t0, t1, e, ?_, c ▸ le, c ▸ le_rfl, s ▸ le_rfl, s ▸ le⟩
    unfold Lost; simp only [sh ha, sh hb]; ext p; simp only [mem_ofPred_eq]; tauto

/-! ### Finding the row -/

lemma chain_find {η θ : ℝ} (η0 : 0 ≤ η) : ∀ (l : List (ℕ × ℕ × ℕ × List ℕ)) (a b : ℕ), chain a b l = true → a * η ≤ θ → θ ≤ b * η →
    (∃ r ∈ l, r.1 * η ≤ θ ∧ θ ≤ r.2.1 * η) ∨ θ = a * η
  | [], a, b, h, h1, h2 => by
      simp only [chain, Nat.ble_eq] at h
      have : (b:ℝ) * η ≤ a * η := mul_le_mul_of_nonneg_right (by exact_mod_cast h) η0
      exact Or.inr (by linarith)
  | r :: l, a, b, h, h1, h2 => by
      simp only [chain, Bool.and_eq_true, Nat.ble_eq] at h
      have h3 : (r.1:ℝ) * η ≤ a * η := mul_le_mul_of_nonneg_right (by exact_mod_cast h.1) η0
      rcases le_total θ (r.2.1 * η) with g | g
      · exact Or.inl ⟨r, List.mem_cons_self, by linarith, g⟩
      · rcases chain_find η0 l _ b h.2 g h2 with ⟨r', m, h'⟩ | h'
        · exact Or.inl ⟨r', List.mem_cons_of_mem _ m, h'⟩
        · exact Or.inl ⟨r, List.mem_cons_self, by linarith, h'.le⟩

theorem starts_checked : (rowsB.all fun r => decide (r.1 < fullB.length)) = true := by decide +kernel
theorem first_row : ∃ r ∈ rowsB, r.1 = 0 := by
  have : (rowsB.any fun r => decide (r.1 = 0)) = true := by decide +kernel
  simpa using this

lemma find_row {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 4) :
    ∃ r ∈ rowsB, r.1 * hh 1920 ≤ θ ∧ θ ≤ r.2.1 * hh 1920 := by
  have η0 := hh_pos (n := 1920) (by norm_num)
  have e : (480 : ℕ) * hh 1920 = Real.pi / 4 := by unfold hh; push_cast; ring
  rcases chain_find η0.le rowsB 0 480 chain_checked (by simpa using h0) (by rw [e]; exact h1) with h | h
  · exact h
  · obtain ⟨r, m, hr⟩ := first_row
    have : θ = 0 := by simpa using h
    exact ⟨r, m, by rw [hr, this]; simp, by rw [this]; positivity⟩

/-! ### The table is a lower bound -/

lemma low_congr {s t : ℝ} (h1 : |Real.cos s| = |Real.cos t|) (h2 : |Real.sin s| = |Real.sin t|) : low s = low t := by
  unfold low
  rw [wave_congr 1 h1, wave_congr 1 (s := s + Real.pi / 2) (t := t + Real.pi / 2)
    (by rw [Real.cos_add_pi_div_two, Real.cos_add_pi_div_two, abs_neg, abs_neg, h2])]

/-- What `rowB` says about the table of a row, with `q`, `s` its two numbers. -/
structure RowT (q s : ℕ) (A : List ℕ) : Prop where
  cell : cells q s fullA (LL.take 121) A = true
  len : A.length = 121
  ins : ∀ a ∈ A, 5000000 ≤ a ∧ a ≤ 9999999

lemma LL_get {i : ℕ} (hi : i < 121) : (LL.take 121).getD i 0 = tab 120 lowT i := by
  have := vals_drop (n := 121) (d := 0) (N := 480) (tab 120 lowT) (by norm_num)
  rw [LL_eq]
  rw [List.drop_zero] at this
  rw [this, List.getD_eq_getElem _ _ (by rw [vals_len]; exact hi)]
  simp [vals]

theorem table_le {q s : ℕ} {A : List ℕ} (R : RowT q s A) (hq : 0.7 ≤ (q:ℝ) / 10 ^ 15) {u z : ℝ} (z0 : 1 / 2 ≤ z) (z1 : z < 1)
    (hl : low u < z)
    (hb : (s:ℝ) / 10 ^ 15 * |Real.sin u| ≤ phi (q / 10 ^ 15) (E0 / 10 ^ 8) z ∨
      |Real.cos u| + (s:ℝ) / 10 ^ 15 * |Real.sin u| ≤ phi (q / 10 ^ 15) 0 z) :
    pl (tab 240 A) (u / hh 240) 0 ≤ 10 ^ 7 * z := by
  obtain ⟨i, w, hi, w0, w1, ec, es, ep⟩ := cell_fold A u
  have η0 := hh_pos (n := 240) (by norm_num)
  have hnh : (240:ℝ) * hh 240 = Real.pi := by unfold hh; push_cast; field_simp
  have hπ := Real.pi_pos
  have i1 : (i:ℝ) + 1 ≤ 120 := by exact_mod_cast hi
  have s0 : (0:ℝ) ≤ s / 10 ^ 15 := by positivity
  have w2 := sub_nonneg.2 w1
  have big : ∀ k, k < 121 → 5000000 ≤ A.getD k 0 ∧ A.getD k 0 ≤ 9999999 := fun k hk => by
    rw [List.getD_eq_getElem _ _ (by rw [R.len]; exact hk)]; exact R.ins _ (List.getElem_mem _)
  have p1 : (i:ℝ) * hh 240 ∈ Icc 0 (Real.pi / 2) := ⟨by positivity, by nlinarith⟩
  have p2 : ((i:ℝ) + 1) * hh 240 ∈ Icc 0 (Real.pi / 2) := ⟨by positivity, by nlinarith⟩
  rw [ep]
  rcases cells_sound _ _ _ R.cell i (by rw [R.len]; omega) with ⟨g1, g2⟩ | ⟨g, g1, g2⟩
  · rw [LL_get (by omega)] at g1 g2
    have l := low240.low i w w0 w1
    have g1 : (A.getD i 0 : ℝ) ≤ tab 120 lowT i := by exact_mod_cast g1
    have g2 : (A.getD (i + 1) 0 : ℝ) ≤ tab 120 lowT (i + 1) := by exact_mod_cast g2
    have e : low u = low ((((i:ℤ):ℝ) + w) * hh 240) := by
      apply low_congr
      · rw [ec]; push_cast; rw [abs_of_nonneg]; rw [← ec]; exact abs_nonneg _
      · rw [es]; push_cast; rw [abs_of_nonneg]; rw [← es]; exact abs_nonneg _
    rw [← e] at l
    have m1 := mul_le_mul_of_nonneg_left g1 w2
    have m2 := mul_le_mul_of_nonneg_left g2 w0
    linarith
  · have o1 := okA i (by omega)
    have o2 := okA (i + 1) g
    have p15 : ((10 ^ 15 : ℕ) : ℝ) = 10 ^ 15 := by norm_num
    have i11 : ((i + 1 : ℕ) : ℝ) = i + 1 := by push_cast; ring
    have c1 := o1.cl
    have c2 := o2.cl
    have s1 := o1.sl
    have s2 := o2.sl
    rw [p15] at c1 c2 s1 s2
    rw [i11] at c2 s2
    obtain ⟨a1, a2⟩ := big i (by omega)
    obtain ⟨b1, b2⟩ := big (i + 1) (by omega)
    obtain ⟨k1, k1'⟩ := kOK_sound a2 a1 g1 c1 s1
    obtain ⟨k2, k2'⟩ := kOK_sound b2 b1 g2 c2 s2
    have mem : ∀ {a : ℕ}, 5000000 ≤ a → a ≤ 9999999 → (a:ℝ) / 10 ^ 7 ∈ Ico (1 / 2 : ℝ) 1 := fun {a} h1 h2 => by
      have h1 : (5000000:ℝ) ≤ a := by exact_mod_cast h1
      have h2 : (a:ℝ) ≤ 9999999 := by exact_mod_cast h2
      exact ⟨by rw [le_div_iff₀ (by norm_num)]; linarith, by rw [div_lt_one (by norm_num)]; linarith⟩
    have mid : ((i:ℝ) + w) * hh 240 = (1 - w) * (i * hh 240) + w * ((i + 1) * hh 240) := by ring
    have cc := strictConcaveOn_cos_Icc.concaveOn.2 (x := (i:ℝ) * hh 240) ⟨by linarith [p1.1], p1.2⟩
      (y := ((i:ℝ) + 1) * hh 240) ⟨by linarith [p2.1], p2.2⟩ w2 w0 (by ring)
    have sc := strictConcaveOn_sin_Icc.concaveOn.2 (x := (i:ℝ) * hh 240) ⟨p1.1, by linarith [p1.2]⟩
      (y := ((i:ℝ) + 1) * hh 240) ⟨p2.1, by linarith [p2.2]⟩ w2 w0 (by ring)
    simp only [smul_eq_mul] at cc sc
    rw [← mid, ← ec] at cc
    rw [← mid, ← es] at sc
    have sc' := mul_le_mul_of_nonneg_left sc s0
    have fin : (1 - w) * ((A.getD i 0 : ℝ) / 10 ^ 7) + w * ((A.getD (i + 1) 0 : ℝ) / 10 ^ 7) ≤ z := by
      rcases hb with hb | hb
      · refine chord_phi hq (by norm_num [E0]) (mem a1 a2) (mem b1 b2) ⟨z0, z1⟩ w0 w1 k1' k2' (le_trans ?_ hb)
        linarith
      · refine chord_phi hq (by norm_num) (mem a1 a2) (mem b1 b2) ⟨z0, z1⟩ w0 w1 k1 k2 (le_trans ?_ hb)
        linarith
    have : (1 - w) * (A.getD i 0 : ℝ) + w * (A.getD (i + 1) 0 : ℝ) =
      10 ^ 7 * ((1 - w) * ((A.getD i 0 : ℝ) / 10 ^ 7) + w * ((A.getD (i + 1) 0 : ℝ) / 10 ^ 7)) := by ring
    rw [this]; linarith

/-! ### The two means -/

lemma pl_shift (T : ℤ → ℕ) (y : ℝ) (j : ℕ) : pl T (y + j) 0 = pl T y j := by
  unfold pl
  rw [Int.fract_add_natCast, Int.floor_add_natCast, Nat.cast_zero, zero_add, add_comm (⌊y⌋) (j:ℤ)]

lemma pl_meas (T : ℤ → ℕ) : Measurable fun y => pl T y 0 := by
  unfold pl
  have h : ∀ k : ℤ, Measurable fun y : ℝ => ((T ((0:ℕ) + ⌊y⌋ + k) : ℕ) : ℝ) := fun k =>
    (measurable_from_top (f := fun n : ℤ => ((T ((0:ℕ) + n + k) : ℕ) : ℝ))).comp Int.measurable_floor
  have h0 := h 0
  simp only [add_zero] at h0
  exact ((measurable_const.sub measurable_fract).mul h0).add (measurable_fract.mul (h 1))

theorem mean_le {x v w z : E} (h : Frame x v w) (nz : ‖z‖ = 1) (vz : ⟪v, z⟫_ℝ = 0) {q s : ℕ} {A : List ℕ} (R : RowT q s A)
    (hq : 0.7 ≤ (q:ℝ) / 10 ^ 15) (q1 : |⟪z, x⟫_ℝ| ≤ q / 10 ^ 15) (q2 : |⟪z, w⟫_ℝ| ≤ q / 10 ^ 15)
    (s1 : (s:ℝ) / 10 ^ 15 ≤ |⟪z, x⟫_ℝ|) (s2 : (s:ℝ) / 10 ^ 15 ≤ |⟪z, w⟫_ℝ|)
    {T : ℤ → ℕ} {g : ℝ → ℝ} (U : Upper 240 g T) (cg : Continuous g) (pg : ∀ s, g (s + Real.pi) = g s) (φ : ℝ)
    {J : ℕ} (hJ : ∀ e : ℤ, ∑ j ∈ Finset.range 240, (T (j + e) - tab 240 A j) ≤ J) {S : Set E} (mS : MeasurableSet S)
    (hS : ∀ p ∈ S, (share p v < share p x ∧ share p w < share p x) ∧ p ∈ BadDir x v z ∧
      (p ≠ 0 → ∀ r u : ℝ, ⟪p, v⟫_ℝ = r * Real.cos u → ⟪p, w⟫_ℝ = r * Real.sin u → ht x p ≤ g (u - φ))) :
    240 * (10 ^ 7 * dir.real S) ≤ J := by
  have η0 := hh_pos (n := 240) (by norm_num)
  have hnh : (240:ℝ) * hh 240 = Real.pi := by unfold hh; push_cast; field_simp
  have sh : ∀ (y : E), ‖y‖ = 1 → ∀ p, share p y = ⟪p, y⟫_ℝ ^ 2 := fun y hy p => by unfold share; rw [hy]; simp
  have key := azimuth_le h mS (B := fun u => g (u - φ)) (M := fun u => pl (tab 240 A) (u / hh 240) 0 / 10 ^ 7)
    (Continuous.measurable (by fun_prop)) (((pl_meas _).comp (measurable_id.div_const _)).div_const _)
    (fun u => by simp only [show u + Real.pi - φ = u - φ + Real.pi by ring, pg])
    (fun u => by
      have : (u + Real.pi) / hh 240 = u / hh 240 + (240:ℕ) := by rw [← hnh]; push_cast; field_simp
      simp only [this, pl_shift]
      congr 1; unfold pl
      rw [show ((240:ℕ):ℤ) + ⌊u / hh 240⌋ = ((0:ℕ):ℤ) + ⌊u / hh 240⌋ + (240:ℕ) by push_cast; ring, tab_per,
        show ((0:ℕ):ℤ) + ⌊u / hh 240⌋ + (240:ℕ) + 1 = ((0:ℕ):ℤ) + ⌊u / hh 240⌋ + 1 + (240:ℕ) by push_cast; ring, tab_per])
    (fun p hp p0 r u h1 h2 => by
      obtain ⟨⟨w1, w2⟩, bad, up⟩ := hS p hp
      refine ⟨?_, up p0 r u h1 h2⟩
      rw [div_le_iff₀ (by norm_num), mul_comm]
      rw [sh _ h.nb, sh _ h.na] at w1
      rw [sh _ h.nc, sh _ h.na] at w2
      have n := norm_pos_iff.2 p0
      have sq := norm_sq' h p
      have e0 : at' v w 0 = v := by simp [at']
      have e1 : at' v w (0 + Real.pi / 2) = w := by simp [at']
      have hl := win_low h p0 h1 h2 (t := 0) (by rwa [e0]) (by rwa [e1])
      rw [sub_zero] at hl
      have bh := bad_height h nz vz (s := s / 10 ^ 15) (by positivity) q1 q2 s1 s2
        (sq_le_sq.1 w2.le) bad
      obtain ⟨z0, z1⟩ := ht_mem h.na p
      have ez : |⟪p, x⟫_ℝ| = ht x p * ‖p‖ := by unfold ht; field_simp
      set t := ht x p with htd
      have t3 : 1 / 2 ≤ t := by
        have : ⟪p, x⟫_ℝ ^ 2 = t ^ 2 * ‖p‖ ^ 2 := by rw [← sq_abs, ez]; ring
        have : ‖p‖ ^ 2 * 1 ≤ ‖p‖ ^ 2 * (3 * t ^ 2) := by nlinarith
        have := le_of_mul_le_mul_left this (by positivity)
        nlinarith
      rcases z1.lt_or_eq with z1 | z1
      · refine table_le R hq t3 z1 hl ?_
        have pos := rt_pos t3 z1
        have r2 : |r| = √(1 - t ^ 2) * ‖p‖ := by
          have : r ^ 2 = (1 - t ^ 2) * ‖p‖ ^ 2 := by
            have o := Real.sin_sq_add_cos_sq u
            have : ⟪p, x⟫_ℝ ^ 2 = t ^ 2 * ‖p‖ ^ 2 := by rw [← sq_abs, ez]; ring
            rw [h1, h2] at sq; linear_combination -sq - this - r ^ 2 * o
          rw [← Real.sqrt_sq_eq_abs, this, Real.sqrt_mul (by nlinarith), Real.sqrt_sq n.le]
        have ev : |⟪p, v⟫_ℝ| = √(1 - t ^ 2) * |Real.cos u| * ‖p‖ := by rw [h1, abs_mul, r2]; ring
        have ew : |⟪p, w⟫_ℝ| = √(1 - t ^ 2) * |Real.sin u| * ‖p‖ := by rw [h2, abs_mul, r2]; ring
        rw [ez, ev, ew] at bh
        unfold phi
        rcases bh with b | b
        · left; rw [le_div_iff₀ pos]
          refine le_of_mul_le_mul_right ?_ n; linarith
        · right; rw [le_div_iff₀ pos]
          refine le_of_mul_le_mul_right ?_ n; linarith
      · rw [z1]
        obtain ⟨i, c, hi, c0, c1, -, -, ep⟩ := cell_fold A u
        have big : ∀ k, k < 121 → (A.getD k 0 : ℝ) ≤ 10 ^ 7 := fun k hk => by
          rw [List.getD_eq_getElem _ _ (by rw [R.len]; exact hk)]
          have := (R.ins _ (List.getElem_mem (h := by rw [R.len]; exact hk))).2
          have : ((A[k]'(by rw [R.len]; exact hk) : ℕ) : ℝ) ≤ 9999999 := by exact_mod_cast this
          linarith
        rw [ep]
        have m1 := mul_le_mul_of_nonneg_left (big i (by omega)) (sub_nonneg.2 c1)
        have m2 := mul_le_mul_of_nonneg_left (big (i + 1) (by omega)) c0
        linarith)
    (n := 240) (by norm_num) (K := J / (240 * 10 ^ 7)) (by positivity) (fun u => by
      have gp := grid_pair (n := 240) (T := T) (L := tab 240 A) U.per (tab_per 240 A) (u / hh 240) ((u - φ) / hh 240) ⌊-φ / hh 240⌋
        (f := Int.fract (-φ / hh 240)) (Int.fract_nonneg _) (Int.fract_lt_one _).le
        (by rw [Int.floor_add_fract]; ring)
        (B := fun j => 10 ^ 7 * g (u + j * (Real.pi / (240:ℕ)) - φ)) (M := fun j => pl (tab 240 A) (u / hh 240) j)
        (fun j => U.le (by norm_num) u φ j) (fun j => le_rfl)
      have f0 := Int.fract_nonneg (-φ / hh 240)
      have f1 := sub_nonneg.2 (Int.fract_lt_one (-φ / hh 240)).le
      have j1 := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.2 (hJ ⌊-φ / hh 240⌋)) f1
      have j2 := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.2 (hJ (⌊-φ / hh 240⌋ + 1))) f0
      have tot := gp.trans (add_le_add j1 j2)
      have e : ∀ j : ℕ, max (g (u + j * (Real.pi / (240:ℕ)) - φ) - pl (tab 240 A) ((u + j * (Real.pi / (240:ℕ))) / hh 240) 0 / 10 ^ 7) 0 =
          max (10 ^ 7 * g (u + j * (Real.pi / (240:ℕ)) - φ) - pl (tab 240 A) (u / hh 240) j) 0 / 10 ^ 7 := fun j => by
        have : (u + j * (Real.pi / (240:ℕ))) / hh 240 = u / hh 240 + j := by
          have : Real.pi / (240:ℕ) = hh 240 := rfl
          rw [this]; field_simp
        rw [this, pl_shift, ← max_div_div_right (by norm_num), zero_div]; congr 1; ring
      rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.sum_div, div_le_iff₀ (by norm_num)]
      refine tot.trans (le_of_eq ?_)
      push_cast; ring)
  rw [le_div_iff₀ (by norm_num)] at key
  linarith

/-! ### The raw event -/

lemma ss_sound : ∀ {m : ℕ}, ssOK m = true → ∀ i < m,
    ps MP ((TP >>> (40 * (240 - i))) % 2 ^ 9600) (pk (LL.take 240)) ≤ SS.getD i 0
  | 0, _, i, hi => by omega
  | m + 1, h, i, hi => by
      simp only [ssOK, Bool.and_eq_true, Nat.ble_eq] at h
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
      exacts [ss_sound h.2 i h', h.1.1]

lemma ss_mono : ∀ {m : ℕ}, ssOK m = true → ∀ i, i + 1 < m → SS.getD i 0 ≤ SS.getD (i + 1) 0
  | 0, _, i, hi => by omega
  | m + 1, h, i, hi => by
      simp only [ssOK, Bool.and_eq_true, Nat.ble_eq] at h
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
      exacts [ss_mono h.2 i h', h.1.2]

lemma LL_vals : LL.take 240 = vals 240 (tab 120 lowT) := by
  have := vals_drop (n := 240) (d := 0) (N := 480) (tab 120 lowT) (by norm_num)
  rw [LL_eq]; simpa using this

lemma ss_real {i : ℕ} (hi : i < 61) :
    ∑ j ∈ Finset.range 240, (tab 240 upT (j + -(i:ℤ)) - tab 120 lowT j) ≤ SS.getD i 0 := by
  have := ss_sound ss_checked i hi
  rw [TP_rot (by omega), LL_vals, ps_vals (fun _ => T_small _) L_small] at this
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) this
  rw [← tab_per 240 upT (j + -(i:ℤ))]; congr 2; push_cast [Nat.cast_sub (show i ≤ 240 by omega)]; ring

theorem raw_le {v a b z : E} (h : Frame v a b) {θ : ℝ} (hz : ∀ p, ⟪p, z⟫_ℝ = ⟪p, at' a b θ⟫_ℝ) (nz : ‖z‖ = 1) {i y : ℕ} (hi : i < 60)
    (hy : y ≤ 8 * i + 8) (iy : 8 * i ≤ y) (h1 : (8 * i : ℕ) * hh 1920 ≤ θ) (h2 : θ ≤ y * hh 1920) :
    1920 * (10 ^ 7 * dir.real (Lost v a b z)) ≤ lossAt y i := by
  have η0 := hh_pos (n := 1920) (by norm_num)
  have e8 : hh 240 = 8 * hh 1920 := by unfold hh; push_cast; ring
  have mS : MeasurableSet (Lost v a b z) := by
    unfold Lost
    exact ((measurableSet_setOfPred.2 (m_lt' _ _)).inter (measurableSet_setOfPred.2 (m_lt' _ _))).inter
      (measurableSet_setOfPred.2 (m_lt' _ _))
  have sh : ∀ (y : E), ‖y‖ = 1 → ∀ p, share p y = ⟪p, y⟫_ℝ ^ 2 := fun y hy p => by unfold share; rw [hy]; simp
  have cw := cont_wave
  have cl := cont_low
  set f := θ / hh 240 - i with hf
  have t1 : (i:ℝ) ≤ θ / hh 240 := by rw [le_div_iff₀ (by rw [e8]; positivity), e8]; push_cast at h1; linarith
  have t2 : 8 * (θ / hh 240) ≤ y := by
    have : 8 * (θ / hh 240) = θ / hh 1920 := by rw [e8]; field_simp
    rw [this, div_le_iff₀ η0]; exact h2
  have hy' : (y:ℝ) ≤ 8 * i + 8 := by exact_mod_cast hy
  have f0 : 0 ≤ f := by rw [hf]; linarith
  have f1 : f ≤ 1 := by rw [hf]; linarith
  have f8 : 8 * f ≤ y - 8 * i := by rw [hf]; linarith
  have s0 := Nat.cast_le (α := ℝ) |>.2 (ss_real (i := i) (by omega))
  have s1 := Nat.cast_le (α := ℝ) |>.2 (ss_real (i := i + 1) (by omega))
  have sm : (SS.getD i 0 : ℝ) ≤ SS.getD (i + 1) 0 := by exact_mod_cast ss_mono ss_checked i (by omega)
  have key := azimuth_le h mS (B := fun u => |wave 1 (u - θ)|) (M := low) (Continuous.measurable (by fun_prop)) cl.measurable
    (fun u => by simp only [show u + Real.pi - θ = u - θ + Real.pi by ring, wave_per]) low_pi
    (fun p hp p0 r u e1 e2 => by
      obtain ⟨⟨w1, w2⟩, l⟩ := hp
      rw [sh _ h.nb, sh _ h.na] at w1
      rw [sh _ h.nc, sh _ h.na] at w2
      rw [sh _ nz, sh _ h.na, hz] at l
      have a0 : at' a b 0 = a := by simp [at']
      have a1 : at' a b (0 + Real.pi / 2) = b := by simp [at']
      have hl := win_low h p0 e1 e2 (t := 0) (by rwa [a0]) (by rwa [a1])
      rw [sub_zero] at hl
      exact ⟨hl.le, (((at_eq h p0 e1 e2 θ).2).1 l).le⟩)
    (n := 240) (by norm_num) (K := lossAt y i / (1920 * 10 ^ 7)) (by positivity) (fun u => by
      have gp := grid_pair (n := 240) (T := tab 240 upT) (L := tab 120 lowT) (tab_per 240 upT) low240.per (u / hh 240)
        ((u - θ) / hh 240) (-(i:ℤ) - 1) (f := 1 - f) (by linarith) (by linarith) (by rw [hf]; push_cast; ring)
        (B := fun j => 10 ^ 7 * |wave 1 (u + j * (Real.pi / (240:ℕ)) - θ)|) (M := fun j => 10 ^ 7 * low (u + j * (Real.pi / (240:ℕ))))
        (fun j => up240.le (by norm_num) u θ j) (fun j => by simpa using low240.le (by norm_num) u 0 j)
      rw [show (-(i:ℤ) - 1) = -((i + 1 : ℕ) : ℤ) by push_cast; ring, show -((i + 1 : ℕ) : ℤ) + 1 = -(i:ℤ) by push_cast; ring,
        sub_sub_cancel] at gp
      have g1 := mul_le_mul_of_nonneg_left s1 f0
      have g2 := mul_le_mul_of_nonneg_left s0 (sub_nonneg.2 f1)
      have tot := gp.trans (add_le_add g1 g2)
      have g3 := mul_le_mul_of_nonneg_right f8 (sub_nonneg.2 sm)
      have la : (lossAt y i : ℝ) = (8 * i + 8 - y) * SS.getD i 0 + (y - 8 * i) * SS.getD (i + 1) 0 := by
        unfold lossAt; push_cast [Nat.cast_sub hy, Nat.cast_sub iy]; ring
      have e : ∀ j : ℕ, max (|wave 1 (u + j * (Real.pi / (240:ℕ)) - θ)| - low (u + j * (Real.pi / (240:ℕ)))) 0 =
          max (10 ^ 7 * |wave 1 (u + j * (Real.pi / (240:ℕ)) - θ)| - 10 ^ 7 * low (u + j * (Real.pi / (240:ℕ)))) 0 / 10 ^ 7 := fun j => by
        rw [← max_div_div_right (by norm_num), zero_div]; congr 1; ring
      rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.sum_div, div_le_iff₀ (by norm_num), la]
      refine tot.trans ?_
      have : ((240:ℕ):ℝ) * (((8 * i + 8 - y) * SS.getD i 0 + (y - 8 * i) * SS.getD (i + 1) 0) / (1920 * 10 ^ 7)) * 10 ^ 7 =
        ((8 * i + 8 - y) * SS.getD i 0 + (y - 8 * i) * SS.getD (i + 1) 0) / 8 := by push_cast; ring
      rw [this, le_div_iff₀ (by norm_num)]
      linarith)
  rw [le_div_iff₀ (by norm_num)] at key
  linarith

/-! ### The estimates -/

lemma rot_all {A : List ℕ} (hA : A.length = 121) (sA : ∀ a ∈ A, a < 2 ^ 30) {J : ℕ} (h : rot (pk (unfoldA A)) 0 J 240 = true) (e : ℤ) :
    ∑ j ∈ Finset.range 240, (tab 240 upT (j + e) - tab 240 A j) ≤ J := by
  obtain ⟨d, hd, q, hq⟩ : ∃ d : ℕ, d < 240 ∧ ∃ q : ℤ, e = d + q * (240 : ℕ) := ⟨(e % 240).toNat, by omega, e / 240, by omega⟩
  have := rot_sound h d hd
  rw [TP_rot hd.le, unfoldA_eq hA, ps_vals (fun _ => T_small _) (tab_small sA 240), zero_add] at this
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) this
  rw [hq, ← add_assoc, per_mul (tab_per 240 upT)]

lemma m_badDir (x v z : E) : MeasurableSet (BadDir x v z) := by
  have m : MeasurableSet {p : E | Clear v z p} := by
    unfold Clear
    have a : Measurable fun p : E => 3 * share p z := by unfold share; fun_prop
    have b : Measurable fun p : E => ‖p‖ ^ 2 := by fun_prop
    exact (measurableSet_lt a b).inter (measurableSet_setOfPred.2 (m_lt' _ _))
  exact m.compl.inter ((StarBases.refl x).continuous.measurable m).compl

/-- **The estimates (6)**, for all positions. -/
theorem reflection_bounds : ReflectionBounds := by
  intro x v w z h nz vz
  obtain ⟨a, b, θ, F, t0, t1, hz, eL, q1, q2, s1, s2⟩ := reduce h nz vz
  obtain ⟨r, hr, l1, l2⟩ := find_row t0 t1
  have η0 := hh_pos (n := 1920) (by norm_num)
  have e480 : (480:ℝ) * hh 1920 = Real.pi / 4 := by unfold hh; push_cast; ring
  have rl : r.1 < fullB.length := by simpa using List.all_eq_true.1 starts_checked r hr
  have ok := rows_checked r hr
  simp only [rowB, frc_eq, Bool.and_eq_true, Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := ok
  replace k2 := Nat.eq_of_beq_eq_true k2
  rw [List.getD_eq_getElem _ _ rl] at k1
  have enc := okB r.1 rl
  set o := fullB[r.1]
  set A := r.2.2.2
  have R : RowT o.2.1 o.2.2.1 A := ⟨k1, k2, inside_sound k3⟩
  have sA : ∀ a ∈ A, a < 2 ^ 30 := fun a ha => lt_of_le_of_lt (R.ins a ha).2 (by norm_num)
  have hπ := Real.pi_pos
  have x0 : (0:ℝ) ≤ r.1 * hh 1920 := by positivity
  have cm : Real.cos θ ≤ (o.2.1:ℝ) / 10 ^ 15 := by
    rw [le_div_iff₀ (by norm_num)]
    have := enc.ch
    have m := Real.cos_le_cos_of_nonneg_of_le_pi x0 (by linarith) l1
    push_cast at this; linarith
  have sm : (o.2.2.1:ℝ) / 10 ^ 15 ≤ Real.sin θ := by
    rw [div_le_iff₀ (by norm_num)]
    have := enc.sl
    have m := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) l1
    push_cast at this; linarith
  have c7 : 0.7 ≤ Real.cos θ := by
    have m := Real.cos_le_cos_of_nonneg_of_le_pi t0 (by linarith) t1
    rw [Real.cos_pi_div_four] at m
    have : (1.4:ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  -- the raw event
  have r480 : θ < 480 * hh 1920 ∨ θ = 480 * hh 1920 := by rw [e480]; exact t1.lt_or_eq
  have L : 1920 * (10 ^ 7 * dir.real (Lost v x w z)) ≤ lossAt r.2.1 (r.1 / 8) := by
    rw [eL]
    have r1 : r.1 < 480 := by
      have : r ∈ rowsB → r.1 < 480 := by
        have : (rowsB.all fun r => decide (r.1 < 480)) = true := by decide +kernel
        intro hr; simpa using List.all_eq_true.1 this r hr
      exact this hr
    have dm : 8 * (r.1 / 8) ≤ r.1 := Nat.mul_div_le _ _
    have le : r.1 ≤ r.2.1 := by
      have := le_of_mul_le_mul_right (l1.trans l2) η0
      exact_mod_cast this
    exact raw_le F hz nz (by omega) k6 (dm.trans le)
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast dm) η0.le).trans l1) l2
  -- the two means
  have cw := cont_wave
  have mWin : MeasurableSet {p : E | share p v < share p x ∧ share p w < share p x} :=
    (measurableSet_setOfPred.2 (m_lt' _ _)).inter (measurableSet_setOfPred.2 (m_lt' _ _))
  have sh : ∀ (y : E), ‖y‖ = 1 → ∀ p, share p y = ⟪p, y⟫_ℝ ^ 2 := fun y hy p => by unfold share; rw [hy]; simp
  have mHalf : MeasurableSet {p : E | 2 * share p x ≤ ‖p‖ ^ 2} := by
    have a : Measurable fun p : E => 2 * share p x := by unfold share; fun_prop
    have b : Measurable fun p : E => ‖p‖ ^ 2 := by fun_prop
    exact measurableSet_le a b
  have J1 : ∀ y, ‖y‖ = 1 → ⟪x, y⟫_ℝ = 0 → 240 * (10 ^ 7 * dir.real (Lost x v w y ∩ BadDir x v z)) ≤ r.2.2.1 := by
    intro y ny xy
    obtain ⟨φ, hφ⟩ := FlatBudget.exists_angle h ny xy
    refine mean_le h nz vz R (c7.trans cm) (q1.trans cm) (q2.trans cm) (sm.trans s1) (sm.trans s2) up240 (by fun_prop) wave_per φ
      (rot_all k2 sA k4) ((mWin.inter (measurableSet_setOfPred.2 (m_lt' _ _))).inter (m_badDir x v z)) ?_
    rintro p ⟨⟨win, l⟩, bad⟩
    refine ⟨win, bad, fun p0 r u e1 e2 => ?_⟩
    rw [sh _ ny, sh _ h.na, hφ] at l
    exact (((at_eq h p0 e1 e2 φ).2).1 l).le
  have J0 : 240 * (10 ^ 7 * dir.real ({p | (share p v < share p x ∧ share p w < share p x) ∧ 2 * share p x ≤ ‖p‖ ^ 2} ∩ BadDir x v z)) ≤
      (((unfoldA A).map fun A => 7071068 - A).sum : ℕ) := by
    refine mean_le h nz vz R (c7.trans cm) (q1.trans cm) (q2.trans cm) (sm.trans s1) (sm.trans s2)
      (T := fun _ => 7071068) (g := fun _ => 0.7071068) ⟨fun _ => rfl, fun k w _ _ => by push_cast; linarith⟩ continuous_const
      (fun _ => rfl) 0 (fun e => ?_) ((mWin.inter mHalf).inter (m_badDir x v z)) ?_
    · rw [unfoldA_eq k2, ← vals_sum 240 (fun j => 7071068 - tab 240 A j)]
      unfold vals; rw [List.map_map]; exact le_rfl
    · rintro p ⟨⟨win, l⟩, bad⟩
      refine ⟨win, bad, fun p0 r u e1 e2 => ?_⟩
      have n := norm_pos_iff.2 p0
      rw [sh _ h.na] at l
      unfold ht
      rw [div_le_iff₀ n]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [sq_abs, mul_pow]
      have := mul_le_mul_of_nonneg_right (show (0.5:ℝ) ≤ 0.7071068 ^ 2 by norm_num) (sq_nonneg ‖p‖)
      linarith
  simp only [fin3, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at k5
  obtain ⟨f1, f2⟩ := k5
  have f1 : (8:ℝ) * r.2.2.1 + lossAt r.2.1 (r.1 / 8) ≤ 1920 * 180524 := by exact_mod_cast f1
  have small : dd x v w z < 71000 → (8:ℝ) * r.2.2.1 + lossAt r.2.1 (r.1 / 8) ≤ 1920 * 155924 ∧
      (8:ℝ) * (((unfoldA A).map fun A => 7071068 - A).sum : ℕ) + 2 * lossAt r.2.1 (r.1 / 8) ≤ 1920 * 471048 := fun hd => by
    rcases f2 with g | ⟨g1, g2⟩
    · have g : (lossAt r.2.1 (r.1 / 8) : ℝ) ≤ 1920 * 84524 := by exact_mod_cast g
      unfold dd at hd; linarith
    · exact ⟨by exact_mod_cast g1, by exact_mod_cast g2⟩
  refine ⟨fun y ny xy => ⟨?_, fun hd => ?_⟩, fun hd => ?_⟩
  · have := J1 y ny xy; unfold dd; linarith
  · have := J1 y ny xy; have := (small hd).1; unfold dd; linarith
  · have := (small hd).2; unfold dd; linarith

end ReflectedRepairs
