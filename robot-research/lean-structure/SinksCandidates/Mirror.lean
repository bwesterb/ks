import ReflectedRepairs.Estimates
import SinksCandidates.Statement
import SinksCandidates.Data

/-!
# The reflection with the lower condition only: estimate (5) of 046b

As `ReflectedRepairs.Bad` and `Estimates`, for the directions where `v` is above `z` at neither of the two mirror images; the
condition with `1/√3` is dropped.  `37` rows for `θ` between `π/10` and `π/4`.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace SinksCandidates

open ReflectedRepairs WeightedWinners
open TriangleRules (E)
open StarBases (norm_sq_frame refl inner_refl refl_orth refl_self)
open PatternRule Polygon Mates SharedWinner TakeOver

/-! ### The check -/

/-- At the grid point with the enclosures `e` the height `A · 10⁻⁷` is allowed: `A q / √(10¹⁴ - A²) ≤ cos + s sin`. -/
def kJ (q s : ℕ) (e : ℕ × ℕ × ℕ × ℕ) (A : ℕ) : Bool :=
  Nat.ble ((q * 10 ^ 15 * A) ^ 2) ((e.1 * 10 ^ 15 + s * e.2.2.1) ^ 2 * (10 ^ 14 - A ^ 2))

/-- Cell by cell: two values for a winning height, or two for a blocked one. -/
def cellsJ (q s : ℕ) (A : List ℕ) : Bool := (List.range 120).all fun i =>
  (Nat.ble (A.getD i 0) ((LL.take 121).getD i 0) && Nat.ble (A.getD (i + 1) 0) ((LL.take 121).getD (i + 1) 0)) ||
    (kJ q s (fullA.getD i (0, 0, 0, 0)) (A.getD i 0) && kJ q s (fullA.getD (i + 1) (0, 0, 0, 0)) (A.getD (i + 1) 0))

def sumJ (A : List ℕ) : ℕ := ((unfoldA A).map fun A => 7071068 - A).sum

def rowJ (r : ℕ × ℕ × List ℕ) : Bool :=
  cellsJ (fullB.getD r.1 (0, 0, 0, 0)).2.1 (fullB.getD r.1 (0, 0, 0, 0)).2.2.1 r.2.2 && Nat.beq r.2.2.length 121 && inside r.2.2 &&
  Nat.ble (8 * sumJ r.2.2 + 2 * lossAt r.2.1 (r.1 / 8)) (1920 * 328048) && Nat.ble r.2.1 (8 * (r.1 / 8) + 8) && Nat.ble (r.1 + 1) 480

def chainJ : ℕ → ℕ → List (ℕ × ℕ × List ℕ) → Bool
  | a, b, [] => Nat.ble b a
  | a, b, r :: l => Nat.ble r.1 a && chainJ r.2.1 b l

theorem chainJ_checked : chainJ 192 480 rowsJ = true := by decide +kernel
theorem rowsJ_checked : rowsJ.all rowJ = true := by decide +kernel
theorem firstJ : ∃ r ∈ rowsJ, r.1 = 192 := by
  have : (rowsJ.any fun r => decide (r.1 = 192)) = true := by decide +kernel
  simpa using this

/-- `kJ` in the real numbers. -/
lemma kJ_sound {q s A : ℕ} {e : ℕ × ℕ × ℕ × ℕ} (hA : A ≤ 9999999) (h5 : 5000000 ≤ A) (h : kJ q s e A = true) {C S : ℝ}
    (hC : (e.1 : ℝ) ≤ 10 ^ 15 * C) (hS : (e.2.2.1 : ℝ) ≤ 10 ^ 15 * S) :
    phi (q / 10 ^ 15) 0 (A / 10 ^ 7) ≤ C + s / 10 ^ 15 * S := by
  have h1 := Nat.le_of_ble_eq_true h
  have hA' : (A:ℝ) ≤ 9999999 := by exact_mod_cast hA
  have h5' : (5000000:ℝ) ≤ A := by exact_mod_cast h5
  have p : 0 < √(1 - ((A:ℝ) / 10 ^ 7) ^ 2) := rt_pos (by rw [le_div_iff₀ (by norm_num)]; linarith)
    (by rw [div_lt_one (by norm_num)]; linarith)
  have h1' : ((q:ℝ) * 10 ^ 15 * A) ^ 2 ≤ (e.1 * 10 ^ 15 + s * e.2.2.1) ^ 2 * (10 ^ 14 - (A:ℝ) ^ 2) := by
    rw [← cast_r hA]; exact_mod_cast h1
  have k1 := le_sqrt_form hA (by positivity) h1'
  have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg _
  have hsS := mul_le_mul_of_nonneg_left hS s0
  set R := √(1 - ((A:ℝ) / 10 ^ 7) ^ 2)
  unfold phi; rw [div_le_iff₀ p, sub_zero]
  have m := mul_le_mul_of_nonneg_right (show (e.1 * 10 ^ 15 + s * e.2.2.1 : ℝ) ≤ 10 ^ 30 * (C + s / 10 ^ 15 * S) by
    linarith) (show 0 ≤ 10 ^ 7 * R by positivity)
  have := k1.trans m
  refine le_of_mul_le_mul_left ?_ (show (0:ℝ) < 10 ^ 37 by norm_num)
  linarith

/-! ### Blocked directions -/

/-- **The condition `M ≥ b`**, with any `Q`, `s` around the two components of `z`. -/
lemma blocked_height {x v w z : E} (h : Frame x v w) (nz : ‖z‖ = 1) (vz : ⟪v, z⟫_ℝ = 0) {Q s : ℝ} (s0 : 0 ≤ s)
    (q1 : |⟪z, x⟫_ℝ| ≤ Q) (q2 : |⟪z, w⟫_ℝ| ≤ Q) (s1 : s ≤ |⟪z, x⟫_ℝ|) (s2 : s ≤ |⟪z, w⟫_ℝ|) {p : E}
    (win : |⟪p, w⟫_ℝ| ≤ |⟪p, x⟫_ℝ|) (bad : p ∈ Blocked x v z) :
    |⟪p, v⟫_ℝ| ≤ Q * |⟪p, x⟫_ℝ| - s * |⟪p, w⟫_ℝ| := by
  obtain ⟨b1, b2⟩ := bad
  have sz : ∀ p, share p z = ⟪p, z⟫_ℝ ^ 2 := fun p => by unfold share; rw [nz]; simp
  have sv : ∀ p, share p v = ⟪p, v⟫_ℝ ^ 2 := fun p => by unfold share; rw [h.nb]; simp
  have r1 : ⟪refl x p, z⟫_ℝ = -(⟪z, x⟫_ℝ * ⟪p, x⟫_ℝ) + ⟪z, w⟫_ℝ * ⟪p, w⟫_ℝ := by
    rw [inner_two h vz, inner_refl, inner_refl, refl_self, refl_orth h.ac, inner_neg_right]; ring
  have r2 : ⟪refl x p, v⟫_ℝ = ⟪p, v⟫_ℝ := by rw [inner_refl, refl_orth h.ab]
  rw [sz, sv, inner_two h vz] at b1
  rw [sz, sv, r1, r2] at b2
  -- the smaller one
  set A := ⟪z, x⟫_ℝ * ⟪p, x⟫_ℝ with hA
  set C := ⟪z, w⟫_ℝ * ⟪p, w⟫_ℝ with hC
  have aA : |A| = |⟪z, x⟫_ℝ| * |⟪p, x⟫_ℝ| := abs_mul _ _
  have aC : |C| = |⟪z, w⟫_ℝ| * |⟪p, w⟫_ℝ| := abs_mul _ _
  have key : ∃ m : ℝ, (m = |A| - |C| ∨ m = |C| - |A|) ∧ ¬m ^ 2 < ⟪p, v⟫_ℝ ^ 2 := by
    rcases le_total 0 A with ha | ha <;> rcases le_total 0 C with hc | hc
    · refine ⟨_, Or.inr rfl, ?_⟩
      rw [abs_of_nonneg ha, abs_of_nonneg hc]; rwa [neg_add_eq_sub] at b2
    · refine ⟨_, Or.inl rfl, ?_⟩
      rw [abs_of_nonneg ha, abs_of_nonpos hc]; rwa [sub_neg_eq_add]
    · refine ⟨_, Or.inr rfl, ?_⟩
      rw [abs_of_nonpos ha, abs_of_nonneg hc]; rwa [sub_neg_eq_add, add_comm]
    · refine ⟨_, Or.inl rfl, ?_⟩
      rw [abs_of_nonpos ha, abs_of_nonpos hc]; rwa [sub_neg_eq_add]
  obtain ⟨m, hm, nm⟩ := key
  have a0 := abs_nonneg ⟪p, x⟫_ℝ
  have c0 := abs_nonneg ⟪p, w⟫_ℝ
  have i1 := mul_le_mul_of_nonneg_right q1 a0
  have i2 := mul_le_mul_of_nonneg_right q2 c0
  have i3 := mul_le_mul_of_nonneg_right s1 a0
  have i4 := mul_le_mul_of_nonneg_right s2 c0
  have Q0 : 0 ≤ Q := (abs_nonneg _).trans q1
  have i5 := mul_le_mul_of_nonneg_left win (add_nonneg Q0 s0)
  set N := Q * |⟪p, x⟫_ℝ| - s * |⟪p, w⟫_ℝ| with hN
  have hm' : |m| ≤ N := by
    rw [abs_le]
    rcases hm with rfl | rfl <;> rw [aA, aC] <;> constructor <;> linarith
  have N0 : 0 ≤ N := (abs_nonneg _).trans hm'
  have mN : m ^ 2 ≤ N ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hm' 2
  exact abs_le_of_sq_le_sq ((not_lt.1 nm).trans mN) N0

/-- What `rowJ` says about the table of a row, with `q`, `s` its two numbers. -/
structure RowJ (q s : ℕ) (A : List ℕ) : Prop where
  cell : ∀ i < 120, (A.getD i 0 ≤ (LL.take 121).getD i 0 ∧ A.getD (i + 1) 0 ≤ (LL.take 121).getD (i + 1) 0) ∨
    (kJ q s (fullA.getD i (0, 0, 0, 0)) (A.getD i 0) = true ∧ kJ q s (fullA.getD (i + 1) (0, 0, 0, 0)) (A.getD (i + 1) 0) = true)
  len : A.length = 121
  ins : ∀ a ∈ A, 5000000 ≤ a ∧ a ≤ 9999999

theorem table_leJ {q s : ℕ} {A : List ℕ} (R : RowJ q s A) (hq : 0.7 ≤ (q:ℝ) / 10 ^ 15) {u z : ℝ} (z0 : 1 / 2 ≤ z) (z1 : z < 1)
    (hl : low u < z)
    (hb : |Real.cos u| + (s:ℝ) / 10 ^ 15 * |Real.sin u| ≤ phi (q / 10 ^ 15) 0 z) :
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
  rcases R.cell i hi with ⟨g1, g2⟩ | ⟨g1, g2⟩
  · have g : i + 1 < ReflectedRepairs.fullA.length := by unfold ReflectedRepairs.fullA; rw [List.length_cons, lenA]; omega
    rw [LL_get (by omega)] at g1 g2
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
  · have g : i + 1 < ReflectedRepairs.fullA.length := by unfold ReflectedRepairs.fullA; rw [List.length_cons, lenA]; omega
    have o1 := okA i (by omega)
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
    rw [List.getD_eq_getElem _ _ (by omega)] at g1 g2
    have k1 := kJ_sound a2 a1 g1 c1 s1
    have k2 := kJ_sound b2 b1 g2 c2 s2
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
      refine chord_phi hq (by norm_num) (mem a1 a2) (mem b1 b2) ⟨z0, z1⟩ w0 w1 k1 k2 (le_trans ?_ hb)
      linarith
    have : (1 - w) * (A.getD i 0 : ℝ) + w * (A.getD (i + 1) 0 : ℝ) =
      10 ^ 7 * ((1 - w) * ((A.getD i 0 : ℝ) / 10 ^ 7) + w * ((A.getD (i + 1) 0 : ℝ) / 10 ^ 7)) := by ring
    rw [this]; linarith

theorem mean_leJ {x v w z : E} (h : Frame x v w) (nz : ‖z‖ = 1) (vz : ⟪v, z⟫_ℝ = 0) {q s : ℕ} {A : List ℕ} (R : RowJ q s A)
    (hq : 0.7 ≤ (q:ℝ) / 10 ^ 15) (q1 : |⟪z, x⟫_ℝ| ≤ q / 10 ^ 15) (q2 : |⟪z, w⟫_ℝ| ≤ q / 10 ^ 15)
    (s1 : (s:ℝ) / 10 ^ 15 ≤ |⟪z, x⟫_ℝ|) (s2 : (s:ℝ) / 10 ^ 15 ≤ |⟪z, w⟫_ℝ|)
    {T : ℤ → ℕ} {g : ℝ → ℝ} (U : Upper 240 g T) (cg : Continuous g) (pg : ∀ s, g (s + Real.pi) = g s) (φ : ℝ)
    {J : ℕ} (hJ : ∀ e : ℤ, ∑ j ∈ Finset.range 240, (T (j + e) - tab 240 A j) ≤ J) {S : Set E} (mS : MeasurableSet S)
    (hS : ∀ p ∈ S, (share p v < share p x ∧ share p w < share p x) ∧ p ∈ Blocked x v z ∧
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
      have bh := blocked_height h nz vz (s := s / 10 ^ 15) (by positivity) q1 q2 s1 s2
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
      · refine table_leJ R hq t3 z1 hl ?_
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
        rw [le_div_iff₀ pos]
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

end SinksCandidates
