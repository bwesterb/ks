import JoinedStars.Statement
import TwoStars.Numbers

/-!
# A leaf with two blockers (math-model 023b, "Five rows and the angular loss")

`a` a ray in one base, `b`, `c` its mates, `u₁`, `u₂` two further different lines orthogonal to `a`.  The four
lines cut the half circle around `a` into four arcs, and the directions nearer to `a` than to all four have
exactly the share `∑ f (arc)` (`Mates.polygon_eq`).
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace JoinedStars

open Classical TriangleRules
open TakeOver PatternRule StarBases Polygon NoFourfold
open Mates (f at' f_convex polygon_eq inner_at)
open Real (pi_pos pi)

/-- The share of a quadrant that contains one line, at the angle `φ` to a mate. -/
noncomputable def quad (φ : ℝ) : ℝ := f φ + f (Real.pi / 2 - φ)

lemma f_jensen {p q t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ Real.pi) (hq : 0 ≤ q) (hq' : q ≤ Real.pi) (t0 : 0 ≤ t)
    (t1 : t ≤ 1) : f (t * p + (1 - t) * q) ≤ t * f p + (1 - t) * f q := by
  have := f_convex.2 (⟨hp, hp'⟩ : p ∈ Icc 0 Real.pi) (⟨hq, hq'⟩ : q ∈ Icc 0 Real.pi) t0
    (by linarith : 0 ≤ 1 - t) (by ring)
  simpa only [smul_eq_mul] using this

/-- `quad` grows with the distance from 45 degrees. -/
lemma quad_mono {φ₀ φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ Real.pi / 2) (h2 : Real.pi / 2 - φ ≤ φ₀) (h3 : φ₀ ≤ φ) :
    quad φ₀ ≤ quad φ := by
  have hπ := pi_pos
  unfold quad
  rcases eq_or_lt_of_le (show Real.pi / 2 - φ ≤ φ by linarith) with e | e
  · rw [show φ₀ = φ by linarith]
  · set t := (φ₀ - (Real.pi / 2 - φ)) / (φ - (Real.pi / 2 - φ)) with ht
    have d : 0 < φ - (Real.pi / 2 - φ) := by linarith
    have t0 : 0 ≤ t := div_nonneg (by linarith) d.le
    have t1 : t ≤ 1 := (div_le_one d).2 (by linarith)
    have e1 : t * (φ - (Real.pi / 2 - φ)) = φ₀ - (Real.pi / 2 - φ) := div_mul_cancel₀ _ d.ne'
    have a := f_jensen (p := φ) (q := Real.pi / 2 - φ) h0 (by linarith) (by linarith) (by linarith) t0 t1
    have b := f_jensen (p := Real.pi / 2 - φ) (q := φ) (by linarith) (by linarith) h0 (by linarith) t0 t1
    rw [show t * φ + (1 - t) * (Real.pi / 2 - φ) = φ₀ by linarith] at a
    rw [show t * (Real.pi / 2 - φ) + (1 - t) * φ = Real.pi / 2 - φ₀ by linarith] at b
    linarith

lemma quad_symm (φ : ℝ) : quad (Real.pi / 2 - φ) = quad φ := by
  unfold quad; rw [sub_sub_cancel, add_comm]

/-- Without any knowledge of the angle. -/
lemma quad_ge {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ Real.pi / 2) : 1 / 6 - 0.0155524 ≤ quad φ := by
  have hπ := pi_pos
  have h := TwoStars.s_one_ge
  have e : Mates.s 1 = quad (Real.pi / 4) := by
    unfold Mates.s quad
    rw [show Real.pi / (2 * (((1:ℕ):ℝ) + 1)) = Real.pi / 4 by push_cast; ring,
      show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring]
    push_cast; ring
  rw [e] at h
  refine h.trans ?_
  rcases le_total (Real.pi / 4) φ with h2 | h2
  · exact quad_mono h0 h1 (by linarith) h2
  · rw [← quad_symm φ]; exact quad_mono (by linarith) (by linarith) (by linarith) (by linarith)

/-- A line whose squared cosine with a mate is at most `κ` saves `l`. -/
def Save (κ l : ℝ) : Prop :=
  ∀ φ, 0 ≤ φ → φ ≤ Real.pi / 2 → Real.cos φ ^ 2 ≤ κ → 1 / 6 - 0.0155524 + l ≤ quad φ

lemma quad_eq {k r : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r) (h : k ^ 2 + r ^ 2 = 1) :
    quad (Real.arccos k) = 1 / 2 - 2 / Real.pi * (Real.arctan √((1 - k) / (3 + k)) +
      Real.arctan √((1 - r) / (3 + r))) := by
  have hπ := pi_pos
  have k1 : k ≤ 1 := by nlinarith
  have r1 : r ≤ 1 := by nlinarith
  have a0 := Real.arccos_nonneg k
  have a1 : Real.arccos k ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 hk
  have key : ∀ {ψ q : ℝ}, 0 ≤ ψ → ψ ≤ Real.pi / 2 → 0 ≤ q → q ≤ 1 → Real.cos ψ = q →
      f ψ = ψ / Real.pi - 2 / Real.pi * Real.arctan √((1 - q) / (3 + q)) := by
    intro ψ q h0 h1 q0 q1 hq
    have s2 : Real.sin (ψ / 2) ^ 2 = (1 - q) / 2 := by
      have := Real.cos_two_mul (ψ / 2)
      rw [show 2 * (ψ / 2) = ψ by ring, hq] at this
      rw [Real.sin_sq]; linarith
    have := TwoStars.f_eq (w := ψ / 2) (y := √((1 - q) / (3 + q)))
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) (Real.sqrt_nonneg _) (by
        rw [Real.sq_sqrt (div_nonneg (by linarith) (by linarith)), s2]
        have : (3:ℝ) + q ≠ 0 := by positivity
        field_simp; ring)
    rwa [show 2 * (ψ / 2) = ψ by ring] at this
  unfold quad
  rw [key a0 a1 hk k1 (Real.cos_arccos (by linarith) k1),
    key (ψ := Real.pi / 2 - Real.arccos k) (by linarith) (by linarith) hr r1 (by
      rw [Real.cos_pi_div_two_sub, Real.sin_arccos, show 1 - k ^ 2 = r ^ 2 by linarith, Real.sqrt_sq hr])]
  field_simp; ring

lemma save_of {κ l k r : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r) (h : k ^ 2 + r ^ 2 = 1) (e : κ = k ^ 2)
    (h2 : κ ≤ 1 / 2)
    (num : 2 * (Real.arctan √((1 - k) / (3 + k)) + Real.arctan √((1 - r) / (3 + r))) ≤
      (1 / 3 + 0.0155524 - l) * Real.pi) : Save κ l := by
  have hπ := pi_pos
  intro φ h0 h1 hc
  have c0 := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith : -(Real.pi / 2) ≤ φ) h1
  have ck : Real.cos φ ≤ k := le_of_sq_le_sq (by rw [← e]; exact hc) hk
  have k1 : k ≤ 1 := by nlinarith
  have a : Real.arccos k ≤ φ := by
    rw [← Real.arccos_cos h0 (by linarith)]; exact Real.arccos_le_arccos ck
  have b : Real.pi / 4 ≤ Real.arccos k := by
    rw [← Real.arccos_cos (x := Real.pi / 4) (by positivity) (by linarith)]
    refine Real.arccos_le_arccos ?_
    rw [Real.cos_pi_div_four]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
  refine le_trans ?_ (quad_mono h0 h1 (by linarith) a)
  rw [quad_eq hk hr h]
  have : 2 / Real.pi * (Real.arctan √((1 - k) / (3 + k)) + Real.arctan √((1 - r) / (3 + r))) ≤
      1 / 3 + 0.0155524 - l := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hπ]; exact num
  linarith

open SharedWinner in
lemma atan_root {q lo y A : ℝ} (h1 : lo ≤ q) (h0 : 0 ≤ lo) (hy : 0 ≤ y)
    (h : 1 - lo ≤ y ^ 2 * (3 + lo)) (hA : atanSum 17 y < A) : Real.arctan √((1 - q) / (3 + q)) ≤ A := by
  refine ((atan_bounds (A := -100) (l := 0) le_rfl (Real.sqrt_nonneg _) ?_ (by simp [atanSum]) hA).2).le
  apply Real.sqrt_le_iff.2 ⟨hy, ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg y)]

lemma root_bounds {a lo hi : ℝ} (h1 : lo ^ 2 ≤ a) (h2 : a ≤ hi ^ 2) (h3 : 0 ≤ hi) :
    lo ≤ √a ∧ √a ≤ hi := ⟨Real.le_sqrt_of_sq_le h1, Real.sqrt_le_iff.2 ⟨h3, h2⟩⟩

open SharedWinner in
/-- `L(1/6) > 0.0032`. -/
theorem save_sixth : Save (1 / 6) 0.0032 := by
  have p1 := Real.pi_gt_d6
  obtain ⟨a1, a2⟩ := root_bounds (a := 1 / 6) (lo := 0.408248) (hi := 0.408249)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨b1, b2⟩ := root_bounds (a := 5 / 6) (lo := 0.912870) (hi := 0.912871)
    (by norm_num) (by norm_num) (by norm_num)
  have t1 := atan_root (A := 0.3948040) (y := 0.4166816) a1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [atanSum, Finset.sum_range_succ])
  have t2 := atan_root (A := 0.1481303) (y := 0.1492232) b1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [atanSum, Finset.sum_range_succ])
  refine save_of (k := √(1 / 6)) (r := √(5 / 6)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (by rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num)
    (by rw [Real.sq_sqrt (by norm_num)]) (by norm_num) ?_
  · linarith

open SharedWinner in
/-- `L(1/3) > 0.0006`. -/
theorem save_third : Save (1 / 3) 0.0006 := by
  have p1 := Real.pi_gt_d6
  obtain ⟨a1, a2⟩ := root_bounds (a := 1 / 3) (lo := 0.577350) (hi := 0.577351)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨b1, b2⟩ := root_bounds (a := 2 / 3) (lo := 0.816496) (hi := 0.816497)
    (by norm_num) (by norm_num) (by norm_num)
  have t1 := atan_root (A := 0.3310729) (y := 0.3437239) a1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [atanSum, Finset.sum_range_succ])
  have t2 := atan_root (A := 0.2158595) (y := 0.2192757) b1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [atanSum, Finset.sum_range_succ])
  refine save_of (k := √(1 / 3)) (r := √(2 / 3)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (by rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num)
    (by rw [Real.sq_sqrt (by norm_num)]) (by norm_num) ?_
  · linarith

/-! ### Four lines -/

/-- The polygon of four lines at the angles `0 < t₁ < t₂ < t₃ < π`. -/
lemma four_lines {a b c : E} (h : Frame a b c) {t₁ t₂ t₃ : ℝ} (h1 : 0 < t₁) (h2 : t₁ < t₂) (h3 : t₂ < t₃)
    (h4 : t₃ < Real.pi) :
    f t₁ + f (t₂ - t₁) + f (t₃ - t₂) + f (Real.pi - t₃) ≤
      sh {p | ⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, at' b c t₁⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧
        ⟪p, at' b c t₂⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, at' b c t₃⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2} := by
  let θ : ℕ → ℝ := fun n => match n with
    | 0 => 0
    | 1 => t₁
    | 2 => t₂
    | 3 => t₃
    | n + 4 => Real.pi + n
  have mono : StrictMono θ := strictMono_nat_of_lt_succ fun n => by
    match n with
    | 0 => exact h1
    | 1 => exact h2
    | 2 => exact h3
    | 3 => show t₃ < Real.pi + ((0:ℕ):ℝ); simpa using h4
    | n + 4 => show Real.pi + (n:ℝ) < Real.pi + ((n + 1 : ℕ):ℝ); push_cast; linarith
  have key := polygon_eq h (n := 4) (by norm_num) mono (by simp [θ])
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at key
  have e : f (θ (0 + 1) - θ 0) + f (θ (1 + 1) - θ 1) + f (θ (2 + 1) - θ 2) + f (θ (3 + 1) - θ 3) =
      f t₁ + f (t₂ - t₁) + f (t₃ - t₂) + f (Real.pi - t₃) := by simp [θ]
  simp only [zero_add] at e
  rw [← e, ← key]
  refine sh_mono fun p hp => ?_
  have p0 : ⟪p, at' b c 0⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 := by
    have := hp 0; simpa [θ] using this
  rw [inner_at, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero] at p0
  exact ⟨p0, hp 1, hp 2, hp 3⟩

/-- A unit vector orthogonal to `a`, on no line of the frame, up to sign. -/
lemma angle_of {a b c u : E} (h : Frame a b c) (nu : ‖u‖ = 1) (au : ⟪a, u⟫_ℝ = 0) (hb : ⟪b, u⟫_ℝ ≠ 0)
    (hc : ⟪c, u⟫_ℝ ≠ 0) : ∃ φ, 0 < φ ∧ φ < Real.pi ∧ φ ≠ Real.pi / 2 ∧ Real.cos φ ^ 2 = ⟪b, u⟫_ℝ ^ 2 ∧
      (∀ p, ⟪p, u⟫_ℝ ^ 2 = ⟪p, at' b c φ⟫_ℝ ^ 2) ∧ ∃ r : ℝ, u = r • at' b c φ := by
  have iu : ∀ p, ⟪p, u⟫_ℝ = ⟪p, b⟫_ℝ * ⟪b, u⟫_ℝ + ⟪p, c⟫_ℝ * ⟪c, u⟫_ℝ := fun p => by
    rw [norm_sq_frame h.na h.nb h.nc h.ab h.ac h.bc p u, real_inner_comm a u, au, real_inner_comm b u,
      real_inner_comm c u]; ring
  have one : ⟪b, u⟫_ℝ ^ 2 + ⟪c, u⟫_ℝ ^ 2 = 1 := by
    have := iu u
    rw [real_inner_self_eq_norm_sq, nu, real_inner_comm b u, real_inner_comm c u] at this; linarith
  obtain ⟨e, he, hs⟩ : ∃ e : ℝ, e ^ 2 = 1 ∧ 0 < e * ⟪c, u⟫_ℝ := by
    rcases lt_or_gt_of_ne hc with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  set β := e * ⟪b, u⟫_ℝ with hβ
  set γ := e * ⟪c, u⟫_ℝ with hγ
  have o2 : β ^ 2 + γ ^ 2 = 1 := by rw [hβ, hγ, mul_pow, mul_pow, he]; linarith
  have b1 : β ^ 2 < 1 := by nlinarith
  obtain ⟨b2, b3⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one β).1 b1)
  have cs : Real.cos (Real.arccos β) = β := Real.cos_arccos b2.le b3.le
  have sn : Real.sin (Real.arccos β) = γ := by
    rw [Real.sin_arccos, show 1 - β ^ 2 = γ ^ 2 by linarith, Real.sqrt_sq hs.le]
  have β0 : β ≠ 0 := by
    have : e ≠ 0 := by rintro rfl; norm_num at he
    exact mul_ne_zero this hb
  have ia : ∀ p, ⟪p, at' b c (Real.arccos β)⟫_ℝ = e * ⟪p, u⟫_ℝ := fun p => by
    rw [inner_at, cs, sn, iu p]; ring
  refine ⟨Real.arccos β, Real.arccos_pos.2 b3, ?_, ?_, ?_, ?_, e, ?_⟩
  · refine lt_of_le_of_ne (Real.arccos_le_pi _) fun h => ?_
    have := Real.arccos_eq_pi.1 h; linarith
  · intro h; exact β0 (Real.arccos_eq_pi_div_two.1 h)
  · rw [cs, hβ, mul_pow, he, one_mul]
  · intro p; rw [ia, mul_pow, he, one_mul]
  · refine ext_inner_left ℝ fun p => ?_
    rw [inner_smul_right, ia, ← mul_assoc, ← pow_two, he, one_mul]

/-- **A leaf with two blockers.**  Each blocker `u` with `⟪b, u⟫² ≤ κ` saves `l`. -/
theorem leaf_two {a b c u₁ u₂ : E} (h : Frame a b c) (n₁ : ‖u₁‖ = 1) (n₂ : ‖u₂‖ = 1) (a₁ : ⟪a, u₁⟫_ℝ = 0)
    (a₂ : ⟪a, u₂⟫_ℝ = 0) (b₁ : ⟪b, u₁⟫_ℝ ≠ 0) (b₂ : ⟪b, u₂⟫_ℝ ≠ 0) (c₁ : ⟪c, u₁⟫_ℝ ≠ 0)
    (c₂ : ⟪c, u₂⟫_ℝ ≠ 0) (hne : ∀ r : ℝ, u₁ ≠ r • u₂) {κ l : ℝ} (hs : Save κ l) (l0 : 0 ≤ l)
    (l1 : l ≤ 0.0064) :
    1 / 3 - 2 * 0.0155524 + ((if ⟪b, u₁⟫_ℝ ^ 2 ≤ κ then l else 0) + if ⟪b, u₂⟫_ℝ ^ 2 ≤ κ then l else 0) ≤
      sh {p | (⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) ∧
        ⟪p, u₁⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, u₂⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2} := by
  have hπ := pi_pos
  have main : ∀ {v₁ v₂ : E} {φ₁ φ₂ : ℝ}, 0 < φ₁ → φ₁ < φ₂ → φ₂ < Real.pi → φ₁ ≠ Real.pi / 2 →
      φ₂ ≠ Real.pi / 2 → Real.cos φ₁ ^ 2 = ⟪b, v₁⟫_ℝ ^ 2 → Real.cos φ₂ ^ 2 = ⟪b, v₂⟫_ℝ ^ 2 →
      (∀ p, ⟪p, v₁⟫_ℝ ^ 2 = ⟪p, at' b c φ₁⟫_ℝ ^ 2) → (∀ p, ⟪p, v₂⟫_ℝ ^ 2 = ⟪p, at' b c φ₂⟫_ℝ ^ 2) →
      1 / 3 - 2 * 0.0155524 + ((if ⟪b, v₁⟫_ℝ ^ 2 ≤ κ then l else 0) + if ⟪b, v₂⟫_ℝ ^ 2 ≤ κ then l else 0) ≤
      sh {p | (⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) ∧
        ⟪p, v₁⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, v₂⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2} := by
    intro v₁ v₂ φ₁ φ₂ p0 p12 p2 h1 h2 k1 k2 i1 i2
    have cc : at' b c (Real.pi / 2) = c := by simp [at']
    have s2 : 1 / 6 - 0.0181764 ≤ Mates.s 2 := by
      have := (TwoStars.s_steps 2).2; push_cast at this; linarith
    have f0 : f (Real.pi / 2) = 1 / 6 := by
      have := Mates.s_zero; rw [Mates.s_eq] at this; norm_num at this; exact this
    have three : ∀ p q r : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r → p + q + r = Real.pi / 2 →
        1 / 6 - 0.0181764 ≤ f p + f q + f r := by
      intro p q r hp hq hr e
      have j1 := Mates.joint (k := 1) (l := 1) (K := p) (L := q) one_pos one_pos hp hq (by linarith) (by linarith)
      have j2 := Mates.joint (k := 2) (l := 1) (K := p + q) (L := r) two_pos one_pos (by linarith) hr
        (by linarith) (by linarith)
      rw [Mates.s_eq] at s2
      rw [show p + q + r = Real.pi / 2 from e] at j2
      norm_num at j1 j2 s2 ⊢
      linarith
    have ifs : ∀ q : ℝ, (if q ≤ κ then l else 0) ≤ l := fun q => by split_ifs <;> linarith
    have i3 := ifs (⟪b, v₁⟫_ℝ ^ 2)
    have i4 := ifs (⟪b, v₂⟫_ℝ ^ 2)
    rcases lt_or_gt_of_ne h1 with q1 | q1 <;> rcases lt_or_gt_of_ne h2 with q2 | q2
    · have k := four_lines h p0 p12 q2 (by linarith)
      have t := three φ₁ (φ₂ - φ₁) (Real.pi / 2 - φ₂) p0.le (by linarith) (by linarith) (by ring)
      rw [cc] at k
      have m := k.trans (sh_mono (B := {p | (⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) ∧
        ⟪p, v₁⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, v₂⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2}) fun p hp => by
          simp only [mem_ofPred_eq, i1, i2] at hp ⊢; tauto)
      rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, f0] at m
      linarith
    · have k := four_lines h p0 q1 q2 p2
      rw [cc] at k
      have m := k.trans (sh_mono (B := {p | (⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) ∧
        ⟪p, v₁⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, v₂⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2}) fun p hp => by
          simp only [mem_ofPred_eq, i1, i2] at hp ⊢; tauto)
      have e2 : quad (Real.pi - φ₂) = f (φ₂ - Real.pi / 2) + f (Real.pi - φ₂) := by
        unfold quad; rw [show Real.pi / 2 - (Real.pi - φ₂) = φ₂ - Real.pi / 2 by ring, add_comm]
      have g1 : 1 / 6 - 0.0155524 + (if ⟪b, v₁⟫_ℝ ^ 2 ≤ κ then l else 0) ≤ quad φ₁ := by
        split_ifs with hh
        · exact hs φ₁ p0.le q1.le (by rw [k1]; exact hh)
        · rw [add_zero]; exact quad_ge p0.le q1.le
      have g2 : 1 / 6 - 0.0155524 + (if ⟪b, v₂⟫_ℝ ^ 2 ≤ κ then l else 0) ≤ quad (Real.pi - φ₂) := by
        split_ifs with hh
        · exact hs _ (by linarith) (by linarith) (by rw [Real.cos_pi_sub, neg_sq, k2]; exact hh)
        · rw [add_zero]; exact quad_ge (by linarith) (by linarith)
      rw [e2] at g2
      unfold quad at g1
      linarith
    · linarith
    · have k := four_lines h (by positivity : 0 < Real.pi / 2) q1 p12 p2
      have t := three (φ₁ - Real.pi / 2) (φ₂ - φ₁) (Real.pi - φ₂) (by linarith) (by linarith) (by linarith)
        (by ring)
      rw [cc] at k
      have m := k.trans (sh_mono (B := {p | (⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) ∧
        ⟪p, v₁⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, v₂⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2}) fun p hp => by
          simp only [mem_ofPred_eq, i1, i2] at hp ⊢; tauto)
      rw [f0] at m
      linarith
  obtain ⟨φ₁, p1, q1, r1, k1, i1, s1, e1⟩ := angle_of h n₁ a₁ b₁ c₁
  obtain ⟨φ₂, p2, q2, r2, k2, i2, s2, e2⟩ := angle_of h n₂ a₂ b₂ c₂
  rcases lt_trichotomy φ₁ φ₂ with hh | hh | hh
  · exact main p1 hh q2 r1 r2 k1 k2 i1 i2
  · exfalso
    subst hh
    have : s2 ≠ 0 := by rintro rfl; rw [e2, zero_smul, norm_zero] at n₂; norm_num at n₂
    refine hne (s1 * s2⁻¹) ?_
    rw [mul_smul, e2, smul_smul s2⁻¹, inv_mul_cancel₀ this, one_smul]; exact e1
  · have := main p2 hh q1 r2 r1 k2 k1 i2 i1
    rw [add_comm (ite _ _ _)]
    refine this.trans (le_of_eq ?_)
    congr 1; ext p; simp only [mem_ofPred_eq]; tauto

end JoinedStars
