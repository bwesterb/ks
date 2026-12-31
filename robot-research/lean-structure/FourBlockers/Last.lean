import FourBlockers.Arc

/-!
# 057m, section 3: the last sector

`last_sector`: the third axis `a` wins, `x₁` and `x₂` may win with the same sign as `a`, and `y₁` or `y₂` wins: the table of the text for the last sector, from
the sums in `Fine.lean`.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace FourBlockers

open TriangleRules (E)
open StarBases Polygon Mates PatternRule
open Independent (ht an)
open OddCycleMean (pt_eq)
open ThreeForced (sh_box inner_frame frame_flip Up Third)

/-- The strip number `i`. -/
def Str (a : E) (i : ℕ) : Set E := {p | ((577 + i : ℕ) : ℝ) / 1000 ≤ ht a p ∧ ht a p ≤ ((577 + i : ℕ) : ℝ) / 1000 + 1 / 1000}

theorem small {i : ℕ} (hi : i < 240) : (577 + i) ^ 2 < 1000000 ∧ (577 + i + 1) ^ 2 < 1000000 := by
  constructor
  · calc (577 + i) ^ 2 ≤ 816 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ < 1000000 := by norm_num
  · calc (577 + i + 1) ^ 2 ≤ 817 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ < 1000000 := by norm_num

/-- A box of `n` units in a strip. -/
theorem box {a b c : E} (h : Frame a b c) {A : Set E} {i n : ℕ} {l u : ℝ} (hu : u - l ≤ n * fs)
    (hA : ∀ p ∈ A, 0 < ⟪p, a⟫_ℝ ∧ p ∈ Str a i ∧ an b c p ∈ Icc l u) : dir.real A ≤ n / 3072000 := by
  rw [dir_real]
  refine (sh_box h (s := ((577 + i : ℕ) : ℝ) / 1000) (L := 1 / 1000) (by norm_num) (mul_nonneg (Nat.cast_nonneg _) fs_pos.le) hu
    fun p hp => ⟨(hA p hp).1, (hA p hp).2.1, (hA p hp).2.2⟩).trans (le_of_eq ?_)
  have := Real.pi_pos
  unfold fs; field_simp; ring

/-- The coordinates. -/
theorem coords {a b c p : E} (h : Frame a b c) (ha : 0 < ⟪p, a⟫_ℝ) (hb : ⟪p, b⟫_ℝ ≠ 0) :
    ∃ ρ, Cy (ht a p) ρ ∧ 0 < ‖p‖ ∧ ⟪p, a⟫_ℝ = ‖p‖ * ht a p ∧ ⟪p, b⟫_ℝ = ‖p‖ * (ρ * Real.cos (an b c p)) ∧ ⟪p, c⟫_ℝ = ‖p‖ * (ρ * Real.sin (an b c p)) := by
  have p0 : p ≠ 0 := by rintro rfl; simp at ha
  have np := norm_pos_iff.2 p0
  obtain ⟨e1, e2, e3⟩ := pt_eq h p0
  have r0 : 0 < √(1 - ht a p ^ 2) := by
    refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun h0 => hb ?_
    rw [e2, ← h0]; ring
  exact ⟨_, ⟨div_pos ha np, r0, Real.sq_sqrt (Real.sqrt_pos.1 r0).le⟩, np, e1, e2, e3⟩

/-! ### The winners `y` -/

/-- One side, `W₂`. -/
theorem side_V {a y w : E} (F : Frame a y w) {A : Set E} {i : ℕ} (hi : i < 240)
    (hA : ∀ p ∈ A, 0 < ⟪p, a⟫_ℝ ∧ p ∈ Str a i ∧ Up y p) : dir.real A ≤ (2 * cV i : ℕ) / 3072000 := by
  refine box F (i := i) (l := -(cV i * fs)) (u := cV i * fs) (by push_cast; linarith) fun p hp => ?_
  obtain ⟨a0, hs, hy⟩ := hA p hp
  obtain ⟨ρ, C, np, e1, e2, e3⟩ := coords F a0 hy.pos.ne'
  refine ⟨a0, hs, abs_le.1 ?_⟩
  have c0 : 0 < Real.cos (an y w p) := by
    have := hy.pos; rw [e2] at this
    exact (mul_pos_iff_of_pos_left C.ρ0).1 ((mul_pos_iff_of_pos_left np).1 this)
  refine arcV C hs.1 hs.2 (Complex.abs_arg_le_pi _) c0.le ?_ (okV i hi).1 (small hi).1 (okV i hi).2
  have := hy.third
  rw [e2, mul_pow] at this
  have n2 : 0 < ‖p‖ ^ 2 := by positivity
  have h5 : ‖p‖ ^ 2 * 1 ≤ ‖p‖ ^ 2 * (3 * (ρ * Real.cos (an y w p)) ^ 2) := by linarith
  exact le_of_mul_le_mul_left h5 n2

/-- One side, one base with the mates in standard position. -/
theorem side_core {a y w : E} (F : Frame a y w) {A : Set E} {i : ℕ} (hi : i < 240) {A1 B1 : ℝ} (hle : |B1| ≤ |A1|) (hsq : A1 ^ 2 + B1 ^ 2 = 1)
    (hA : ∀ p ∈ A, (0 < ⟪p, a⟫_ℝ ∧ p ∈ Str a i ∧ Up y p) ∧ (A1 * ⟪p, a⟫_ℝ + B1 * ⟪p, w⟫_ℝ) ^ 2 ≤ ⟪p, y⟫_ℝ ^ 2 ∧
      (-B1 * ⟪p, a⟫_ℝ + A1 * ⟪p, w⟫_ℝ) ^ 2 ≤ ⟪p, y⟫_ℝ ^ 2) : dir.real A ≤ (cM i : ℕ) / 3072000 := by
  have hst := fs_pos
  have hπ := Real.pi_pos
  rcases A.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
  · rw [measureReal_empty]; positivity
  obtain ⟨s, hs, hsab⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ |A1| * |B1| * s = A1 * B1 := by
    rcases le_total 0 (A1 * B1) with h0 | h0
    · exact ⟨1, Or.inl rfl, by rw [← abs_mul, abs_of_nonneg h0, mul_one]⟩
    · exact ⟨-1, Or.inr rfl, by rw [← abs_mul, abs_of_nonpos h0]; ring⟩
  have s2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have a2 := sq_abs A1
  have b2 := sq_abs B1
  have e0 := abs_nonneg A1
  have d0 := abs_nonneg B1
  set e := |A1|
  set d := |B1|
  have ed : e ^ 2 + d ^ 2 = 1 := by rw [a2, b2]; exact hsq
  -- the interval for `d²`
  obtain ⟨k, hk, k1, k2⟩ : ∃ k : ℕ, k < 128 ∧ (k : ℝ) ≤ 256 * d ^ 2 ∧ 256 * d ^ 2 ≤ k + 1 := by
    have h2 : 256 * d ^ 2 ≤ 128 := by nlinarith
    rcases h2.eq_or_lt with h2 | h2
    · exact ⟨127, by norm_num, by norm_num; linarith, by norm_num; linarith⟩
    · have q0 : 0 ≤ 256 * d ^ 2 := by positivity
      exact ⟨⌊256 * d ^ 2⌋₊, (Nat.floor_lt q0).2 (by exact_mod_cast h2), Nat.floor_le q0, (Nat.lt_floor_add_one _).le⟩
  -- the two one-sided conditions
  have co : ∀ p ∈ A, ∃ ρ, Cy (ht a p) ρ ∧ p ∈ Str a i ∧ 0 < ⟪p, a⟫_ℝ ∧ |s * an y w p| ≤ Real.pi / 2 ∧
      e * ht a p + d * (ρ * Real.sin (s * an y w p)) ≤ ρ * Real.cos (s * an y w p) ∧ d * ht a p - e * (ρ * Real.sin (s * an y w p)) ≤ ρ * Real.cos (s * an y w p) := by
    intro p hp
    obtain ⟨⟨h1, h2, h3⟩, w1, w2⟩ := hA p hp
    obtain ⟨ρ, C, np, e1, e2, e3⟩ := coords F h1 h3.pos.ne'
    have hbd : an y w p ∈ Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc _
    set η := an y w p
    set t := ht a p
    have c0 : 0 < Real.cos η := by
      have := h3.pos; rw [e2] at this
      exact (mul_pos_iff_of_pos_left C.ρ0).1 ((mul_pos_iff_of_pos_left np).1 this)
    have ss : Real.sin (s * η) = s * Real.sin η := by
      rcases hs with rfl | rfl
      · simp
      · rw [neg_one_mul, Real.sin_neg]; ring
    have cc : Real.cos (s * η) = Real.cos η := by
      rcases hs with rfl | rfl
      · simp
      · rw [neg_one_mul, Real.cos_neg]
    have as : |s * η| = |η| := by rcases hs with rfl | rfl <;> simp
    have K0 : 0 ≤ ρ * Real.cos η := mul_nonneg C.ρ0.le c0.le
    have n2 : 0 < ‖p‖ ^ 2 := by positivity
    rw [e1, e2, e3] at w1 w2
    have v1 : (A1 * t + B1 * (ρ * Real.sin η)) ^ 2 ≤ (ρ * Real.cos η) ^ 2 :=
      le_of_mul_le_mul_left (((by ring : ‖p‖ ^ 2 * (A1 * t + B1 * (ρ * Real.sin η)) ^ 2 = (A1 * (‖p‖ * t) + B1 * (‖p‖ * (ρ * Real.sin η))) ^ 2).trans_le w1).trans_eq (by ring)) n2
    have v2 : (-B1 * t + A1 * (ρ * Real.sin η)) ^ 2 ≤ (ρ * Real.cos η) ^ 2 :=
      le_of_mul_le_mul_left (((by ring : ‖p‖ ^ 2 * (-B1 * t + A1 * (ρ * Real.sin η)) ^ 2 = (-B1 * (‖p‖ * t) + A1 * (‖p‖ * (ρ * Real.sin η))) ^ 2).trans_le w2).trans_eq (by ring)) n2
    refine ⟨ρ, C, h2, h1, ?_, ?_, ?_⟩
    · rw [as]
      by_contra hn
      push Not at hn
      have := Real.cos_nonpos_of_pi_div_two_le_of_le hn.le (by linarith [abs_le.2 ⟨hbd.1.le, hbd.2⟩])
      rw [Real.cos_abs] at this; linarith
    · rw [ss, cc]
      refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ K0)
      calc (e * t + d * (ρ * (s * Real.sin η))) ^ 2 = e ^ 2 * t ^ 2 + d ^ 2 * s ^ 2 * (ρ * Real.sin η) ^ 2 + 2 * (e * d * s) * t * (ρ * Real.sin η) := by ring
        _ = (A1 * t + B1 * (ρ * Real.sin η)) ^ 2 := by rw [a2, b2, s2, hsab]; ring
        _ ≤ _ := v1
    · rw [ss, cc]
      refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ K0)
      calc (d * t - e * (ρ * (s * Real.sin η))) ^ 2 = d ^ 2 * t ^ 2 + e ^ 2 * s ^ 2 * (ρ * Real.sin η) ^ 2 - 2 * (e * d * s) * t * (ρ * Real.sin η) := by ring
        _ = (-B1 * t + A1 * (ρ * Real.sin η)) ^ 2 := by rw [a2, b2, s2, hsab]; ring
        _ ≤ _ := v2
  obtain ⟨s1, -⟩ := small hi
  rcases okPQ k hk i hi with ⟨-, hlt | hV⟩ | ⟨p1, q1, p2, q2, hs'⟩
  · obtain ⟨ρ, C, h2, -, -, w1, -⟩ := co p0 hp0
    exact (arcPQ_empty C h2.1 h2.2 e0 ed w1 k2 hk s1 hlt).elim
  · refine (side_V F hi fun p hp => (hA p hp).1).trans ?_
    have : ((2 * cV i : ℕ) : ℝ) ≤ cM i := by exact_mod_cast hV
    gcongr
  set P := cP k i
  set Q := cQ k i
  obtain ⟨a1, a3, b1, b3⟩ := okAB k hk
  have key : ∀ p ∈ A, Real.arctan e - Q * fs ≤ s * an y w p ∧ s * an y w p ≤ P * fs - Real.arctan d ∧
      (cA k : ℕ) * fs ≤ Real.arctan d ∧ (cB k : ℕ) * fs ≤ Real.arctan e := by
    intro p hp
    obtain ⟨ρ, C, h2, -, h3, w1, w2⟩ := co p hp
    exact arcPQ C h2.1 h2.2 e0 d0 ed h3 w1 w2 k1 k2 hk s1 p1 q1 a1 b1 p2 q2 a3 b3
  obtain ⟨-, -, hA1, hB1⟩ := key p0 hp0
  have len : (P * fs - Real.arctan d) - (Real.arctan e - Q * fs) ≤ (cM i : ℕ) * fs := by
    have : ((P : ℝ) + Q) ≤ (cM i : ℕ) + (cA k : ℕ) + (cB k : ℕ) := by exact_mod_cast hs'
    nlinarith
  rcases hs with rfl | rfl
  · refine box F (i := i) len fun p hp => ?_
    obtain ⟨h1, h2, -, -⟩ := key p hp
    obtain ⟨-, -, h3, h4, -⟩ := co p hp
    rw [one_mul] at h1 h2
    exact ⟨h4, h3, h1, h2⟩
  · refine box F (i := i) (l := -(P * fs - Real.arctan d)) (u := -(Real.arctan e - Q * fs)) (by linarith) fun p hp => ?_
    obtain ⟨h1, h2, -, -⟩ := key p hp
    obtain ⟨-, -, h3, h4, -⟩ := co p hp
    exact ⟨h4, h3, by linarith, by linarith⟩

/-- One side, one base: `W₃` (or `W₂`), for any mates `m`, `n`. -/
theorem side_M {a y w m n : E} (F : Frame a y w) (hm : Frame y m n) {A : Set E} {i : ℕ} (hi : i < 240)
    (hA : ∀ p ∈ A, (0 < ⟪p, a⟫_ℝ ∧ p ∈ Str a i ∧ Up y p) ∧ ⟪p, m⟫_ℝ ^ 2 ≤ ⟪p, y⟫_ℝ ^ 2 ∧ ⟪p, n⟫_ℝ ^ 2 ≤ ⟪p, y⟫_ℝ ^ 2) :
    dir.real A ≤ (cM i : ℕ) / 3072000 := by
  have my : ⟪m, y⟫_ℝ = 0 := by rw [real_inner_comm]; exact hm.ab
  have ny : ⟪n, y⟫_ℝ = 0 := by rw [real_inner_comm]; exact hm.ac
  have m1 := F.norm_sq m
  have n1 := F.norm_sq n
  have mn := inner_frame F m n
  rw [hm.nb, my] at m1
  rw [hm.nc, ny] at n1
  rw [hm.bc, my, ny] at mn
  have pm := fun p => inner_frame F p m
  have pn := fun p => inner_frame F p n
  simp only [my] at pm
  simp only [ny] at pn
  set A1 := ⟪m, a⟫_ℝ
  set B1 := ⟪m, w⟫_ℝ
  set A2 := ⟪n, a⟫_ℝ
  set B2 := ⟪n, w⟫_ℝ
  obtain ⟨g, hg⟩ : ∃ g, g = A1 * B2 - B1 * A2 := ⟨_, rfl⟩
  have g2 : g ^ 2 = 1 := by
    have : g ^ 2 = (A1 ^ 2 + B1 ^ 2) * (A2 ^ 2 + B2 ^ 2) - (A1 * A2 + B1 * B2) ^ 2 := by rw [hg]; ring
    rw [this]; nlinarith
  have ea : A2 = -B1 * g := by
    have : A2 * (A1 ^ 2 + B1 ^ 2) = A1 * (A1 * A2 + B1 * B2) - B1 * g := by rw [hg]; ring
    rw [show A1 ^ 2 + B1 ^ 2 = 1 by linarith, show A1 * A2 + B1 * B2 = 0 by linarith] at this; linarith
  have eb : B2 = A1 * g := by
    have : B2 * (A1 ^ 2 + B1 ^ 2) = B1 * (A1 * A2 + B1 * B2) + A1 * g := by rw [hg]; ring
    rw [show A1 ^ 2 + B1 ^ 2 = 1 by linarith, show A1 * A2 + B1 * B2 = 0 by linarith] at this; linarith
  have H : ∀ p ∈ A, (0 < ⟪p, a⟫_ℝ ∧ p ∈ Str a i ∧ Up y p) ∧ (A1 * ⟪p, a⟫_ℝ + B1 * ⟪p, w⟫_ℝ) ^ 2 ≤ ⟪p, y⟫_ℝ ^ 2 ∧
      (-B1 * ⟪p, a⟫_ℝ + A1 * ⟪p, w⟫_ℝ) ^ 2 ≤ ⟪p, y⟫_ℝ ^ 2 := by
    intro p hp
    obtain ⟨h1, h3, h4⟩ := hA p hp
    refine ⟨h1, ?_, ?_⟩
    · rw [pm] at h3
      refine le_trans (le_of_eq ?_) h3; ring
    · rw [pn, ea, eb] at h4
      refine le_trans (le_of_eq ?_) h4
      calc _ = (-B1 * ⟪p, a⟫_ℝ + A1 * ⟪p, w⟫_ℝ) ^ 2 * g ^ 2 := by rw [g2, mul_one]
        _ = _ := by ring
  rcases le_total |B1| |A1| with hle | hle
  · exact side_core F hi hle (by linarith) H
  · refine side_core F hi (A1 := -B1) (B1 := A1) (by rwa [abs_neg]) (by rw [neg_sq]; linarith) fun p hp => ?_
    obtain ⟨h1, h3, h4⟩ := H p hp
    exact ⟨h1, h4, le_trans (le_of_eq (by ring)) h3⟩

theorem rayWins_third {y p : E} {r : ℕ} {D : Fin r → E × E} (hD : Bases12 y D) (h : p ∈ RayWins y D) :
    ⟪p, y⟫_ℝ ≠ 0 ∧ ‖p‖ ^ 2 ≤ 3 * ⟪p, y⟫_ℝ ^ 2 := by
  obtain ⟨k, h1, h2⟩ := h
  refine ⟨fun h0 => ?_, ?_⟩
  · rw [h0] at h1; nlinarith [sq_nonneg ⟪p, (D k).1⟫_ℝ]
  · rw [(hD.frame k).norm_sq p]; linarith

/-- **The wins of `y` in one strip**, on both sides. -/
theorem y_strip {a y : E} {r : ℕ} {D : Fin r → E × E} (ha : ‖a‖ = 1) (hD : Bases12 y D) (ya : ⟪y, a⟫_ℝ = 0) {A : Set E} {i : ℕ} (hi : i < 240)
    (hA : ∀ p ∈ A, 0 < ⟪p, a⟫_ℝ ∧ p ∈ Str a i ∧ p ∈ RayWins y D) : dir.real A ≤ (wY r i : ℕ) / 3072000 := by
  have hr : 0 < r := by rcases hD.one_two with h | h <;> omega
  have ny := (hD.frame ⟨0, hr⟩).na
  obtain ⟨w, F⟩ : ∃ w, Frame a y w := by
    obtain ⟨w, hw⟩ := exists_third ha ny (by rw [real_inner_comm]; exact ya)
    exact ⟨w, ThreeForced.frame_rot hw⟩
  -- the two sides
  have F' : ∀ σ : ℝ, σ ^ 2 = 1 → Frame a (σ • y) (σ • w) := fun σ hσ => by have := frame_flip F (one_pow 2) hσ hσ; rwa [one_smul] at this
  have up : ∀ p ∈ A, ∃ σ : Fin 2, Up ((![1, -1] σ : ℝ) • y) p := fun p hp => by
    obtain ⟨h1, h2⟩ := rayWins_third hD (hA p hp).2.2
    rcases h1.lt_or_gt with h | h
    · exact ⟨1, by show 0 < ⟪p, (-1 : ℝ) • y⟫_ℝ; rw [inner_smul_right]; linarith, by show _ ≤ 3 * ⟪p, (-1 : ℝ) • y⟫_ℝ ^ 2; rw [inner_smul_right]; linarith⟩
    · exact ⟨0, by show 0 < ⟪p, (1 : ℝ) • y⟫_ℝ; rw [inner_smul_right]; linarith, by show _ ≤ 3 * ⟪p, (1 : ℝ) • y⟫_ℝ ^ 2; rw [inner_smul_right]; linarith⟩
  have σ2 : ∀ σ : Fin 2, (![1, -1] σ : ℝ) ^ 2 = 1 := fun σ => by fin_cases σ <;> norm_num
  unfold wY
  rcases le_total (r * cM i) (2 * cV i) with hm | hm
  · rw [min_eq_left hm]
    have cov : A ⊆ ⋃ q ∈ (Finset.univ : Finset (Fin 2 × Fin r)), {p | p ∈ A ∧ Up ((![1, -1] q.1 : ℝ) • y) p ∧ ⟪p, (D q.2).1⟫_ℝ ^ 2 ≤ ⟪p, y⟫_ℝ ^ 2 ∧ ⟪p, (D q.2).2⟫_ℝ ^ 2 ≤ ⟪p, y⟫_ℝ ^ 2} := by
      intro p hp
      obtain ⟨σ, hσ⟩ := up p hp
      obtain ⟨k, h1, h2⟩ := (hA p hp).2.2
      simp only [mem_iUnion]
      exact ⟨(σ, k), Finset.mem_univ _, hp, hσ, h1.le, h2.le⟩
    refine (measureReal_mono (μ := dir) cov (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum (g := fun _ => ((cM i : ℕ) : ℝ) / 3072000) fun q _ => ?_).trans (le_of_eq ?_)
    · have G := frame_flip (hD.frame q.2) (σ2 q.1) (one_pow 2) (one_pow 2)
      rw [one_smul, one_smul] at G
      refine side_M (F' _ (σ2 q.1)) G hi fun p hp => ?_
      rw [inner_smul_right, mul_pow, σ2, one_mul]
      exact ⟨⟨(hA p hp.1).1, (hA p hp.1).2.1, hp.2.1⟩, hp.2.2⟩
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  · rw [min_eq_right hm]
    have cov : A ⊆ ⋃ σ ∈ (Finset.univ : Finset (Fin 2)), {p | p ∈ A ∧ Up ((![1, -1] σ : ℝ) • y) p} := by
      intro p hp
      obtain ⟨σ, hσ⟩ := up p hp
      simp only [mem_iUnion]
      exact ⟨σ, Finset.mem_univ _, hp, hσ⟩
    refine (measureReal_mono (μ := dir) cov (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum (g := fun _ => ((2 * cV i : ℕ) : ℝ) / 3072000) fun σ _ => ?_).trans (le_of_eq ?_)
    · exact side_V (F' _ (σ2 σ)) hi fun p hp => ⟨(hA p hp.1).1, (hA p hp.1).2.1, hp.2⟩
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-! ### The winners `x₁`, `x₂` -/

/-- One quadrant. -/
theorem quad {a b c : E} (h : Frame a b c) {A : Set E} {i l m : ℕ}
    (hA : ∀ p ∈ A, p ∈ Str a i ∧ Third a b c p ∧ l * fs ≤ an b c p ∧ an b c p ≤ Real.pi / 2 - m * fs) : dir.real A ≤ (384 - (l + m) : ℕ) / 3072000 := by
  rcases le_total (l + m) 384 with hl | hl
  · refine box h (i := i) (l := l * fs) (u := Real.pi / 2 - m * fs) ?_ fun p hp => ⟨(hA p hp).2.1.a0, (hA p hp).1, (hA p hp).2.2⟩
    rw [Nat.cast_sub hl, fs_half]; push_cast; linarith
  · refine box h (i := i) (l := l * fs) (u := Real.pi / 2 - m * fs) ?_ fun p hp => ⟨(hA p hp).2.1.a0, (hA p hp).1, (hA p hp).2.2⟩
    rw [Nat.sub_eq_zero_of_le hl, fs_half]
    have : (384 : ℝ) ≤ l + m := by exact_mod_cast hl
    have := mul_le_mul_of_nonneg_right this fs_pos.le
    push_cast; linarith

/-- **The conditions for `x₁`, `x₂` in one strip.** -/
theorem x_strip {a b c x₁ x₂ : E} (h : Frame a b c) (z₁ : ⟪x₁, b⟫_ℝ = 0) (z₂ : ⟪x₂, c⟫_ℝ = 0) {β₁ γ₁ δ₁ β₂ γ₂ δ₂ : ℕ} {g₁ g₂ : ℕ → ℕ}
    (T₁ : Thr ⟪x₁, a⟫_ℝ ⟪x₁, c⟫_ℝ β₁ γ₁ δ₁) (T₂ : Thr ⟪x₂, a⟫_ℝ ⟪x₂, b⟫_ℝ β₂ γ₂ δ₂) (d₁ : 0 < δ₁) (d₂ : 0 < δ₂) {i : ℕ} (hi : i < 240)
    (G₁ : OkG β₁ γ₁ δ₁ g₁ i) (G₂ : OkG β₂ γ₂ δ₂ g₂ i) {A : Set E}
    (hA : ∀ p ∈ A, (0 < ⟪p, a⟫_ℝ ∧ p ∈ Str a i) ∧ (⟪p, b⟫_ℝ ≠ 0 ∧ ⟪p, c⟫_ℝ ≠ 0 ∧ ⟪p, b⟫_ℝ ^ 2 ≤ ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 ≤ ⟪p, a⟫_ℝ ^ 2) ∧ Up x₁ p ∧ Up x₂ p) :
    dir.real A ≤ (wX g₁ g₂ i : ℕ) / 3072000 := by
  have hπ := Real.pi_pos
  let S : ℝ → ℝ → Set E := fun σ τ => {p | p ∈ A ∧ 0 < ⟪p, σ • b⟫_ℝ ∧ 0 < ⟪p, τ • c⟫_ℝ}
  have cov : A ⊆ (S 1 1 ∪ S (-1) 1) ∪ (S 1 (-1) ∪ S (-1) (-1)) := by
    intro p hp
    obtain ⟨-, ⟨n1, n2, -⟩, -⟩ := hA p hp
    have pos : ∀ {v : E}, 0 < ⟪p, v⟫_ℝ → 0 < ⟪p, (1 : ℝ) • v⟫_ℝ := fun h => by rwa [one_smul]
    have neg : ∀ {v : E}, ⟪p, v⟫_ℝ < 0 → 0 < ⟪p, (-1 : ℝ) • v⟫_ℝ := fun h => by rw [inner_smul_right]; linarith
    rcases n1.lt_or_gt with h1 | h1 <;> rcases n2.lt_or_gt with h2 | h2
    · exact Or.inr (Or.inr ⟨hp, neg h1, neg h2⟩)
    · exact Or.inl (Or.inr ⟨hp, neg h1, pos h2⟩)
    · exact Or.inr (Or.inl ⟨hp, pos h1, neg h2⟩)
    · exact Or.inl (Or.inl ⟨hp, pos h1, pos h2⟩)
  have key : ∀ σ τ : ℝ, σ ^ 2 = 1 → τ ^ 2 = 1 → ∀ l m : ℕ, (l = cU i ∨ (σ = -1 ∧ l = max (cU i) (g₂ i))) → (m = cU i ∨ (τ = -1 ∧ m = max (cU i) (g₁ i))) →
      dir.real (S σ τ) ≤ (384 - (l + m) : ℕ) / 3072000 := by
    intro σ τ hσ hτ l m hl hm
    have F := frame_flip h (one_pow 2) hσ hτ
    rw [one_smul] at F
    obtain ⟨u1, u2⟩ := okU i hi
    obtain ⟨-, s2⟩ := small hi
    refine quad F (i := i) fun p hp => ?_
    obtain ⟨hpA, pb, pc⟩ := hp
    obtain ⟨⟨a0, hs⟩, ⟨-, -, q1, q2⟩, ux1, ux2⟩ := hA p hpA
    have le1 : ⟪p, σ • b⟫_ℝ ≤ ⟪p, a⟫_ℝ := by
      refine le_of_sq_le_sq ?_ a0.le; rw [inner_smul_right, mul_pow, hσ, one_mul]; exact q1
    have le2 : ⟪p, τ • c⟫_ℝ ≤ ⟪p, a⟫_ℝ := by
      refine le_of_sq_le_sq ?_ a0.le; rw [inner_smul_right, mul_pow, hτ, one_mul]; exact q2
    have TH : Third a (σ • b) (τ • c) p := ⟨a0, pb, pc, le1, le2⟩
    obtain ⟨ρ, C, np, e1, e2, e3⟩ := coords F a0 pb.ne'
    have bd := TH.coord F
    have η0 := bd.η0
    have η1 := bd.η1
    set η := an (σ • b) (τ • c) p
    set t := ht a p
    have c0 : 0 ≤ Real.cos η := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) η1
    have s0 : 0 ≤ Real.sin η := Real.sin_nonneg_of_nonneg_of_le_pi η0 (by linarith)
    have k1 : ρ * Real.cos η ≤ t := by rw [e1, e2] at le1; exact le_of_mul_le_mul_left le1 np
    have k2 : ρ * Real.sin η ≤ t := by rw [e1, e3] at le2; exact le_of_mul_le_mul_left le2 np
    -- the winners
    have third : ∀ {x : E}, Up x p → 57735 / 100000 * ‖p‖ ≤ ⟪p, x⟫_ℝ := fun hx =>
      le_of_sq_le_sq (by have := hx.third; have := sq_nonneg ‖p‖; rw [mul_pow]; norm_num; linarith) hx.pos.le
    have bσ : σ * ⟪p, σ • b⟫_ℝ = ⟪p, b⟫_ℝ := by rw [inner_smul_right, ← mul_assoc, ← sq, hσ, one_mul]
    have cτ : τ * ⟪p, τ • c⟫_ℝ = ⟪p, c⟫_ℝ := by rw [inner_smul_right, ← mul_assoc, ← sq, hτ, one_mul]
    have L : l * fs ≤ η := by
      have base := arcU C hs.1 hs.2 η0 c0 k1 u1 s2 u2
      rcases hl with rfl | ⟨rfl, rfl⟩
      · exact base
      rcases le_total (cU i) (g₂ i) with hm | hm
      · rw [max_eq_right hm]
        refine arcG C hs.2 hs.1 η0 c0 T₂ ?_ G₂.1 s2 d₂ G₂.2
        have := third ux2
        rw [inner_frame h p x₂, z₂, ← bσ, e1, e2] at this
        refine le_of_mul_le_mul_left ?_ np
        linarith
      · rw [max_eq_left hm]; exact base
    have R : m * fs ≤ Real.pi / 2 - η := by
      have c0' : 0 ≤ Real.cos (Real.pi / 2 - η) := by rw [Real.cos_pi_div_two_sub]; exact s0
      have base := arcU C hs.1 hs.2 (η := Real.pi / 2 - η) (by linarith) c0' (by rw [Real.cos_pi_div_two_sub]; exact k2) u1 s2 u2
      rcases hm with rfl | ⟨rfl, rfl⟩
      · exact base
      rcases le_total (cU i) (g₁ i) with hm | hm
      · rw [max_eq_right hm]
        refine arcG C hs.2 hs.1 (by linarith) c0' T₁ ?_ G₁.1 s2 d₁ G₁.2
        rw [Real.cos_pi_div_two_sub]
        have := third ux1
        rw [inner_frame h p x₁, z₁, ← cτ, e1, e3] at this
        refine le_of_mul_le_mul_left ?_ np
        linarith
      · rw [max_eq_left hm]; exact base
    exact ⟨hs, TH, L, by linarith⟩
  have m1 := (measureReal_mono (μ := dir) cov (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have m2 := measureReal_union_le (μ := dir) (S 1 1) (S (-1) 1)
  have m3 := measureReal_union_le (μ := dir) (S 1 (-1)) (S (-1) (-1))
  have o : ((1 : ℝ)) ^ 2 = 1 := by norm_num
  have o' : ((-1 : ℝ)) ^ 2 = 1 := by norm_num
  have k1 := key 1 1 o o _ _ (Or.inl rfl) (Or.inl rfl)
  have k2 := key (-1) 1 o' o _ _ (Or.inr ⟨rfl, rfl⟩) (Or.inl rfl)
  have k3 := key 1 (-1) o o' _ _ (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩)
  have k4 := key (-1) (-1) o' o' _ _ (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
  unfold wX
  rw [show 2 * cU i = cU i + cU i by ring, add_comm (cU i) (max (cU i) (g₂ i))]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add]
  linarith

/-- **The last sector.** -/
theorem last_sector {a b c x₁ x₂ y₁ y₂ : E} (h : Frame a b c) (z₁ : ⟪x₁, b⟫_ℝ = 0) (z₂ : ⟪x₂, c⟫_ℝ = 0) {β₁ γ₁ δ₁ β₂ γ₂ δ₂ : ℕ} {g₁ g₂ : ℕ → ℕ}
    (T₁ : Thr ⟪x₁, a⟫_ℝ ⟪x₁, c⟫_ℝ β₁ γ₁ δ₁) (T₂ : Thr ⟪x₂, a⟫_ℝ ⟪x₂, b⟫_ℝ β₂ γ₂ δ₂) (d₁ : 0 < δ₁) (d₂ : 0 < δ₂)
    (G₁ : ∀ i < 240, OkG β₁ γ₁ δ₁ g₁ i) (G₂ : ∀ i < 240, OkG β₂ γ₂ δ₂ g₂ i) {r₁ r₂ : ℕ} {D₁ : Fin r₁ → E × E} {D₂ : Fin r₂ → E × E}
    (hD₁ : Bases12 y₁ D₁) (hD₂ : Bases12 y₂ D₂) (w₁ : ⟪y₁, a⟫_ℝ = 0) (w₂ : ⟪y₂, a⟫_ℝ = 0) {A : Set E}
    (hA : ∀ p ∈ A, 0 < ⟪p, a⟫_ℝ ∧ (⟪p, b⟫_ℝ ≠ 0 ∧ ⟪p, c⟫_ℝ ≠ 0 ∧ ⟪p, b⟫_ℝ ^ 2 ≤ ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 ≤ ⟪p, a⟫_ℝ ^ 2) ∧ (Up x₁ p ∧ Up x₂ p) ∧
      (p ∈ RayWins y₁ D₁ ∨ p ∈ RayWins y₂ D₂)) :
    dir.real A ≤ (∑ i ∈ Finset.range 240, wT g₁ g₂ r₁ r₂ i : ℕ) / 3072000 := by
  -- the strips
  have cov : A ⊆ ⋃ i ∈ Finset.range 240, A ∩ Str a i := by
    intro p hp
    obtain ⟨a0, ⟨b0, -, q1, q2⟩, -, hy⟩ := hA p hp
    obtain ⟨ρ, C, np, e1, e2, e3⟩ := coords h a0 b0
    set t := ht a p with htt
    have t0 := C.t0
    have n2 : 0 < ‖p‖ ^ 2 := by positivity
    have nn := h.norm_sq p
    have t2 : 1 / 3 ≤ t ^ 2 := by
      have : ‖p‖ ^ 2 * (1 / 3) ≤ ‖p‖ ^ 2 * t ^ 2 := by rw [← mul_pow, ← e1]; linarith
      exact le_of_mul_le_mul_left this n2
    have t1 : t ^ 2 ≤ 2 / 3 := by
      have key : ∀ {y : E} {r : ℕ} {D : Fin r → E × E}, Bases12 y D → ⟪y, a⟫_ℝ = 0 → p ∈ RayWins y D → t ^ 2 ≤ 2 / 3 := by
        intro y r D hD ya hw
        obtain ⟨-, h3⟩ := rayWins_third hD hw
        have hr : 0 < r := by rcases hD.one_two with h | h <;> omega
        have ny := (hD.frame ⟨0, hr⟩).na
        obtain ⟨w, F⟩ := exists_third h.na ny (by rw [real_inner_comm]; exact ya)
        have := F.norm_sq p
        have h5 : ‖p‖ ^ 2 * t ^ 2 ≤ ‖p‖ ^ 2 * (2 / 3) := by rw [← mul_pow, ← e1]; linarith [sq_nonneg ⟪p, w⟫_ℝ]
        exact le_of_mul_le_mul_left h5 n2
      rcases hy with hy | hy
      exacts [key hD₁ w₁ hy, key hD₂ w₂ hy]
    have l1 : 577 ≤ 1000 * t := by nlinarith
    have l2 : 1000 * t < 817 := by nlinarith
    have f0 : 0 ≤ 1000 * t := by linarith
    have f1 := Nat.floor_le f0
    have f2 := Nat.lt_floor_add_one (1000 * t)
    have f3 : 577 ≤ ⌊1000 * t⌋₊ := Nat.le_floor (by exact_mod_cast l1)
    have f4 : ⌊1000 * t⌋₊ < 817 := (Nat.floor_lt f0).2 (by exact_mod_cast l2)
    simp only [mem_iUnion, Finset.mem_range]
    refine ⟨⌊1000 * t⌋₊ - 577, by omega, hp, ?_⟩
    unfold Str
    rw [mem_ofPred_eq, Nat.add_sub_cancel' f3, ← htt]
    constructor <;> linarith
  have e2 := (measureReal_mono (μ := dir) cov (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
  have e3 : ∀ i ∈ Finset.range 240, dir.real (A ∩ Str a i) ≤ ((wT g₁ g₂ r₁ r₂ i : ℕ) : ℝ) / 3072000 := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    unfold wT
    rcases le_total (wX g₁ g₂ i) (wY r₁ i + wY r₂ i) with hm | hm
    · rw [min_eq_left hm]
      exact x_strip h z₁ z₂ T₁ T₂ d₁ d₂ hi (G₁ i hi) (G₂ i hi) fun p hp => by
        obtain ⟨a0, q, u, -⟩ := hA p hp.1; exact ⟨⟨a0, hp.2⟩, q, u⟩
    · rw [min_eq_right hm]
      have cov : A ∩ Str a i ⊆ {p | p ∈ A ∩ Str a i ∧ p ∈ RayWins y₁ D₁} ∪ {p | p ∈ A ∩ Str a i ∧ p ∈ RayWins y₂ D₂} := fun p hp => by
        rcases (hA p hp.1).2.2.2 with h | h
        exacts [Or.inl ⟨hp, h⟩, Or.inr ⟨hp, h⟩]
      have m1 := (measureReal_mono (μ := dir) cov (measure_ne_top _ _)).trans (measureReal_union_le _ _)
      have m2 := y_strip h.na hD₁ w₁ hi (A := {p | p ∈ A ∩ Str a i ∧ p ∈ RayWins y₁ D₁}) fun p hp => ⟨(hA p hp.1.1).1, hp.1.2, hp.2⟩
      have m3 := y_strip h.na hD₂ w₂ hi (A := {p | p ∈ A ∩ Str a i ∧ p ∈ RayWins y₂ D₂}) fun p hp => ⟨(hA p hp.1.1).1, hp.1.2, hp.2⟩
      push_cast
      linarith
  refine e2.trans ((Finset.sum_le_sum e3).trans (le_of_eq ?_))
  rw [← Finset.sum_div, Nat.cast_sum]

end FourBlockers
