import TouchingIslands.Vec
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-! # The three-ray test -/

open scoped InnerProductSpace
open Classical TriangleRules

namespace TouchingIslands

/-- Strict copositivity: the convex combinations of three unit vectors with scalar products `u, v, w > 0` have norm above `1/√2`. -/
lemma quad_pos {u v w a b c : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h : 1 < u + v + w + 2 * √(u * v * w)) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 < a + b + c) :
    (a + b + c) ^ 2 < 2 * (a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * b * u + b * c * v + c * a * w)) := by
  by_cases h1 : 1 ≤ u + v + w
  · -- order the coefficients
    have key : ∀ a b c u v w : ℝ, 0 < u → 0 < v → 0 < w → 1 ≤ u + v + w → 0 ≤ a → a ≤ b → b ≤ c → 0 < c →
        (a + b + c) ^ 2 < 2 * (a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * b * u + b * c * v + c * a * w)) := by
      intro a b c u v w hu hv hw h1 ha hab hbc hc
      have e : 2 * (a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * b * u + b * c * v + c * a * w)) - (a + b + c) ^ 2 =
        (c - a - b) ^ 2 + 4 * (a * b * (u + v + w - 1)) + 4 * (b * (c - a) * v) + 4 * (a * (c - b) * w) := by ring
      have t1 : 0 ≤ a * b * (u + v + w - 1) := by have := ha.trans hab; have := sub_nonneg.2 h1; positivity
      have t2 : 0 ≤ b * (c - a) * v := by have := ha.trans hab; have : 0 ≤ c - a := by linarith
                                          positivity
      have t3 : 0 ≤ a * (c - b) * w := by have : 0 ≤ c - b := by linarith
                                          positivity
      by_contra hn
      have z1 : (c - a - b) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      have z2 : b * (c - a) * v = 0 := le_antisymm (by linarith [sq_nonneg (c - a - b)]) t2
      have z3 : c = a + b := by have := pow_eq_zero_iff (two_ne_zero) |>.1 z1; linarith
      rw [z3] at z2
      have : b * b * v = 0 := by linear_combination z2
      have hb : b = 0 := by simpa [hv.ne'] using this
      linarith
    rcases le_total a b with h2 | h2 <;> rcases le_total b c with h3 | h3 <;> rcases le_total a c with h4 | h4
    · have := key a b c u v w hu hv hw h1 ha h2 h3 (by linarith); linarith
    · have := key a b c u v w hu hv hw h1 ha h2 h3 (by linarith); linarith
    · have := key a c b w v u hw hv hu (by linarith) ha h4 h3 (by linarith); linarith
    · have := key c a b w u v hw hu hv (by linarith) hc h4 h2 (by linarith); linarith
    · have := key b a c u w v hu hw hv (by linarith) hb h2 h4 (by linarith); linarith
    · have := key b c a v w u hv hw hu (by linarith) hb h3 h4 (by linarith); linarith
    · have := key c b a v u w hv hu hw (by linarith) hc h3 h2 (by linarith); linarith
    · have := key c b a v u w hv hu hw (by linarith) hc h3 h2 (by linarith); linarith
  · push Not at h1
    have hq : (1 - u - v - w) ^ 2 < 4 * (u * v * w) := by
      have p : 0 ≤ u * v * w := by positivity
      have := pow_lt_pow_left₀ (show 1 - u - v - w < 2 * √(u * v * w) by linarith) (by linarith) two_ne_zero
      rwa [mul_pow, Real.sq_sqrt p, show (2:ℝ) ^ 2 = 4 by norm_num] at this
    have u1 : u < 1 := by linarith
    have hd : 0 < u * (1 - u) := mul_pos hu (by linarith)
    -- complete the square twice
    have e : 4 * u * (1 - u) * (2 * (a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * b * u + b * c * v + c * a * w)) - (a + b + c) ^ 2) =
        4 * u * (1 - u) * (a + (2 * u - 1) * b + (2 * w - 1) * c) ^ 2 +
          (4 * u * (1 - u) * b + ((2 * v - 1) - (2 * u - 1) * (2 * w - 1)) * c) ^ 2 +
          (16 * (u * v * w) - 4 * (1 - u - v - w) ^ 2) * c ^ 2 := by ring
    by_contra hn
    have n1 : 4 * u * (1 - u) * (2 * (a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * b * u + b * c * v + c * a * w)) - (a + b + c) ^ 2) ≤ 0 := by nlinarith
    rw [e] at n1
    have t1 : 0 ≤ 4 * u * (1 - u) * (a + (2 * u - 1) * b + (2 * w - 1) * c) ^ 2 := by
      have := sq_nonneg (a + (2 * u - 1) * b + (2 * w - 1) * c); nlinarith
    have t2 := sq_nonneg (4 * u * (1 - u) * b + ((2 * v - 1) - (2 * u - 1) * (2 * w - 1)) * c)
    have d3 : 0 < 16 * (u * v * w) - 4 * (1 - u - v - w) ^ 2 := by linarith
    have t3 : 0 ≤ (16 * (u * v * w) - 4 * (1 - u - v - w) ^ 2) * c ^ 2 := mul_nonneg d3.le (sq_nonneg c)
    have c0 : c = 0 := by
      have : (16 * (u * v * w) - 4 * (1 - u - v - w) ^ 2) * c ^ 2 = 0 := le_antisymm (by linarith) t3
      simpa [d3.ne'] using this
    subst c0
    have b0 : b = 0 := by
      have : (4 * u * (1 - u) * b + ((2 * v - 1) - (2 * u - 1) * (2 * w - 1)) * 0) ^ 2 = 0 := le_antisymm (by linarith) t2
      have := pow_eq_zero_iff (two_ne_zero) |>.1 this
      have : 4 * (u * (1 - u)) * b = 0 := by linarith
      simpa [hd.ne'] using this
    subst b0
    have : 4 * (u * (1 - u)) * a ^ 2 ≤ 0 := by nlinarith
    have : 0 < a := by linarith
    have : 0 < 4 * (u * (1 - u)) * a ^ 2 := by positivity
    linarith

/-- The converse: if the inequality holds for all coefficients at least 0, then so does (2). -/
lemma quad_nec {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
      (a + b + c) ^ 2 < 2 * (a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * b * u + b * c * v + c * a * w))) :
    1 < u + v + w + 2 * √(u * v * w) := by
  have p : 0 < u * v * w := by positivity
  have r := Real.sqrt_pos.2 p
  by_contra hn
  push Not at hn
  have hs : u + v + w < 1 := by linarith
  have hq : 4 * (u * v * w) ≤ (1 - u - v - w) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) (show 2 * √(u * v * w) ≤ 1 - u - v - w by linarith) 2
    rwa [mul_pow, Real.sq_sqrt p.le, show (2:ℝ) ^ 2 = 4 by norm_num] at this
  -- the weights of the circumcentre
  have a0 : 0 < (1 - v) * (1 + v - u - w) := mul_pos (by linarith) (by linarith)
  have b0 : 0 < (1 - w) * (1 + w - u - v) := mul_pos (by linarith) (by linarith)
  have c0 : 0 < (1 - u) * (1 + u - v - w) := mul_pos (by linarith) (by linarith)
  have := h _ _ _ a0 b0 c0
  set L := (1 - v) * (1 + v - u - w) + (1 - w) * (1 + w - u - v) + (1 - u) * (1 + u - v - w) with hL
  have L0 : 0 < L := by linarith
  have e : 2 * (((1 - v) * (1 + v - u - w)) ^ 2 + ((1 - w) * (1 + w - u - v)) ^ 2 + ((1 - u) * (1 + u - v - w)) ^ 2 +
      2 * ((1 - v) * (1 + v - u - w) * ((1 - w) * (1 + w - u - v)) * u + (1 - w) * (1 + w - u - v) * ((1 - u) * (1 + u - v - w)) * v +
        (1 - u) * (1 + u - v - w) * ((1 - v) * (1 + v - u - w)) * w)) - L ^ 2 = L * (4 * (u * v * w) - (1 - u - v - w) ^ 2) := by
    rw [hL]; ring
  nlinarith

section Space

/-- **The three-ray test for unit vectors**: at least three unit vectors in space lie less than 45 degrees from a common direction (as lines) iff
every three of them do, iff every three pass `TripleTest`. -/
theorem triple_test {ι : Type} (S : Finset ι) (y : ι → E) (hy : ∀ i ∈ S, ‖y i‖ = 1) (h3 : 3 ≤ S.card) :
    (∃ p : E, ‖p‖ = 1 ∧ ∀ i ∈ S, 1 / 2 < ⟪p, y i⟫_ℝ ^ 2) ↔
      ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → j ≠ k → k ≠ i → TripleTest (y i) (y j) (y k) := by
  constructor
  · rintro ⟨p, hp, h⟩ i hi j hj k hk - - -
    have ne : ∀ i ∈ S, ∀ j ∈ S, ⟪y i, y j⟫_ℝ ≠ 0 := by
      intro i hi j hj e
      have := orth_ties hp (hy i hi) (hy j hj) (h i hi).le (h j hj).le e
      linarith [h i hi, this.1]
    have t : ∀ i ∈ S, ∀ j ∈ S, 0 < ⟪p, y i⟫_ℝ * ⟪p, y j⟫_ℝ * ⟪y i, y j⟫_ℝ := fun i hi j hj =>
      tri_pos hp (hy i hi) (hy j hj) (h i hi).le (h j hj).le (ne i hi j hj)
    have t1 := t i hi j hj
    have t2 := t j hj k hk
    have t3 := t k hk i hi
    refine ⟨?_, ?_⟩
    · have := mul_pos (mul_pos t1 t2) t3
      have q : 0 < (⟪p, y i⟫_ℝ * ⟪p, y j⟫_ℝ * ⟪p, y k⟫_ℝ) ^ 2 := by
        have n0 : ∀ i ∈ S, ⟪p, y i⟫_ℝ ≠ 0 := fun i hi e => by have := h i hi; rw [e] at this; norm_num at this
        have := n0 i hi; have := n0 j hj; have := n0 k hk; positivity
      exact (mul_pos_iff_of_pos_left q).1 (this.trans_eq (by ring))
    · refine quad_nec (abs_pos.2 (ne i hi j hj)) (abs_pos.2 (ne j hj k hk)) (abs_pos.2 (ne k hk i hi)) fun a b c ha hb hc => ?_
      -- the combination of the vectors oriented towards `p`
      have or : ∀ i ∈ S, ∃ s : ℝ, s ^ 2 = 1 ∧ s * ⟪p, y i⟫_ℝ = |⟪p, y i⟫_ℝ| := fun i _ => by
        rcases le_total 0 ⟪p, y i⟫_ℝ with c | c
        · exact ⟨1, by norm_num, by rw [abs_of_nonneg c, one_mul]⟩
        · exact ⟨-1, by norm_num, by rw [abs_of_nonpos c]; ring⟩
      have ab : ∀ i ∈ S, ∀ j ∈ S, ∀ s r : ℝ, s ^ 2 = 1 → r ^ 2 = 1 → s * ⟪p, y i⟫_ℝ = |⟪p, y i⟫_ℝ| → r * ⟪p, y j⟫_ℝ = |⟪p, y j⟫_ℝ| →
          s * r * ⟪y i, y j⟫_ℝ = |⟪y i, y j⟫_ℝ| := by
        intro i hi j hj s r hs ht e1 e2
        have h1 := t i hi j hj
        have pos : 0 ≤ s * r * ⟪y i, y j⟫_ℝ := by
          have h2 : 0 ≤ |⟪p, y i⟫_ℝ| * |⟪p, y j⟫_ℝ| := by positivity
          rw [← e1, ← e2] at h2
          have h3 : (s * ⟪p, y i⟫_ℝ * (r * ⟪p, y j⟫_ℝ)) ≠ 0 := by
            rw [e1, e2]
            exact mul_ne_zero (abs_ne_zero.2 (left_ne_zero_of_mul (left_ne_zero_of_mul h1.ne')))
              (abs_ne_zero.2 (right_ne_zero_of_mul (left_ne_zero_of_mul h1.ne')))
          have h4 := lt_of_le_of_ne h2 h3.symm
          have h5 : 0 < (s * ⟪p, y i⟫_ℝ * (r * ⟪p, y j⟫_ℝ)) * (s * r * ⟪y i, y j⟫_ℝ) := by
            have : (s * ⟪p, y i⟫_ℝ * (r * ⟪p, y j⟫_ℝ)) * (s * r * ⟪y i, y j⟫_ℝ) = s ^ 2 * r ^ 2 * (⟪p, y i⟫_ℝ * ⟪p, y j⟫_ℝ * ⟪y i, y j⟫_ℝ) := by ring
            rw [this, hs, ht]; linarith
          exact ((mul_pos_iff_of_pos_left h4).1 h5).le
        rw [← abs_of_nonneg pos, abs_mul, abs_mul]
        have : |s| = 1 := by rcases sq_eq_one_iff_of_side hs with rfl | rfl <;> simp
        have : |r| = 1 := by rcases sq_eq_one_iff_of_side ht with rfl | rfl <;> simp
        simp [*]
      obtain ⟨s1, q1, r1⟩ := or i hi
      obtain ⟨s2, q2, r2⟩ := or j hj
      obtain ⟨s3, q3, r3⟩ := or k hk
      set z := (a * s1) • y i + (b * s2) • y j + (c * s3) • y k with hz
      have u1 : ∀ i ∈ S, ⟪y i, y i⟫_ℝ = 1 := fun i hi => by rw [real_inner_self_eq_norm_sq, hy i hi]; norm_num
      have nz : ‖z‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * b * |⟪y i, y j⟫_ℝ| + b * c * |⟪y j, y k⟫_ℝ| + c * a * |⟪y k, y i⟫_ℝ|) := by
        rw [← ab i hi j hj s1 s2 q1 q2 r1 r2, ← ab j hj k hk s2 s3 q2 q3 r2 r3, ← ab k hk i hi s3 s1 q3 q1 r3 r1,
          ← real_inner_self_eq_norm_sq, hz]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, u1 i hi, u1 j hj, u1 k hk,
          real_inner_comm (y i) (y j), real_inner_comm (y j) (y k), real_inner_comm (y k) (y i)]
        linear_combination a ^ 2 * q1 + b ^ 2 * q2 + c ^ 2 * q3
      have pz : ⟪p, z⟫_ℝ = a * |⟪p, y i⟫_ℝ| + b * |⟪p, y j⟫_ℝ| + c * |⟪p, y k⟫_ℝ| := by
        rw [hz, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, ← r1, ← r2, ← r3]; ring
      have big : ∀ i ∈ S, StarBases.c45 < |⟪p, y i⟫_ℝ| := fun i hi => by
        have := h i hi
        rw [← StarBases.c45_sq] at this
        exact (sq_lt_sq.1 this).trans_le' (le_abs_self _)
      have cs : ⟪p, z⟫_ℝ ≤ ‖z‖ := by have := real_inner_le_norm p z; rwa [hp, one_mul] at this
      have low : StarBases.c45 * (a + b + c) < ‖z‖ := by
        nlinarith [mul_lt_mul_of_pos_left (big i hi) ha, mul_lt_mul_of_pos_left (big j hj) hb, mul_lt_mul_of_pos_left (big k hk) hc]
      have c0 : 0 < StarBases.c45 := by linarith [StarBases.c45_gt]
      have := pow_lt_pow_left₀ low (by positivity) two_ne_zero
      rw [mul_pow, StarBases.c45_sq, nz] at this
      linarith
  · intro h
    -- orient all vectors towards the first one
    obtain ⟨i0, hi0⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
    have third : ∀ i ∈ S, ∀ j ∈ S, ∃ k ∈ S, k ≠ i ∧ k ≠ j := by
      intro i _ j _
      obtain ⟨k, hk, hk'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {i, j}) (t := S) (Finset.card_le_two.trans_lt (by omega))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk'
      exact ⟨k, hk, hk'.1, hk'.2⟩
    have u1 : ∀ i ∈ S, ⟪y i, y i⟫_ℝ = 1 := fun i hi => by rw [real_inner_self_eq_norm_sq, hy i hi]; norm_num
    have ne : ∀ i ∈ S, ∀ j ∈ S, ⟪y i, y j⟫_ℝ ≠ 0 := by
      intro i hi j hj e
      by_cases c : i = j
      · subst c; rw [u1 i hi] at e; norm_num at e
      obtain ⟨k, hk, k1, k2⟩ := third i hi j hj
      have := (h i hi j hj k hk c (Ne.symm k2) k1).1
      rw [e] at this; simp at this
    let s : ι → ℝ := fun i => SignType.sign ⟪y i0, y i⟫_ℝ
    have s2 : ∀ i ∈ S, s i ^ 2 = 1 := by
      intro i hi
      rcases lt_or_gt_of_ne (ne i0 hi0 i hi) with c | c
      · simp [s, sign_neg c]
      · simp [s, sign_pos c]
    have s3 : ∀ i ∈ S, 0 < s i * ⟪y i0, y i⟫_ℝ := by
      intro i hi
      rcases lt_or_gt_of_ne (ne i0 hi0 i hi) with c | c
      · simp [s, sign_neg c, c]
      · simp [s, sign_pos c, c]
    let z : ι → E := fun i => s i • y i
    have z1 : ∀ i ∈ S, ‖z i‖ = 1 := by
      intro i hi
      rw [show ‖z i‖ = |s i| * ‖y i‖ from norm_smul _ _, hy i hi]
      rcases sq_eq_one_iff_of_side (s2 i hi) with e | e <;> rw [e] <;> simp
    have zz : ∀ i ∈ S, ∀ j ∈ S, 0 < ⟪z i, z j⟫_ℝ := by
      intro i hi j hj
      have e : ⟪z i, z j⟫_ℝ = s i * s j * ⟪y i, y j⟫_ℝ := by
        change ⟪s i • y i, s j • y j⟫_ℝ = _
        rw [real_inner_smul_left, real_inner_smul_right]; ring
      rw [e]
      by_cases c : i = j
      · subst c; rw [u1 i hi, ← sq, s2 i hi]; norm_num
      by_cases c1 : i = i0
      · subst c1
        have : s i = 1 := by change ((SignType.sign ⟪y i, y i⟫_ℝ : SignType) : ℝ) = 1; rw [u1 i hi]; simp
        rw [this, one_mul]; exact s3 j hj
      by_cases c2 : j = i0
      · subst c2
        have : s j = 1 := by change ((SignType.sign ⟪y j, y j⟫_ℝ : SignType) : ℝ) = 1; rw [u1 j hj]; simp
        rw [this, mul_one, real_inner_comm]; exact s3 i hi
      have h1 := (h i0 hi0 i hi j hj (Ne.symm c1) c c2).1
      have h2 := s3 i hi
      have h3 := s3 j hj
      have h4 : 0 < (s i * ⟪y i0, y i⟫_ℝ) * (s j * ⟪y i0, y j⟫_ℝ) := mul_pos h2 h3
      rw [real_inner_comm (y i0) (y j)] at h1
      have h5 : 0 < (⟪y i0, y i⟫_ℝ * ⟪y i0, y j⟫_ℝ) ^ 2 := by
        have := ne i0 hi0 i hi; have := ne i0 hi0 j hj; positivity
      have h6 := mul_pos h4 h1
      exact (mul_pos_iff_of_pos_left h5).1 (h6.trans_eq (by ring))
    -- the point of the convex hull nearest to 0
    let K : Set E := convexHull ℝ ((S.image z : Finset E) : Set E)
    have Kc : IsCompact K := (Finset.finite_toSet _).isCompact_convexHull (𝕜 := ℝ)
    have Kn : K.Nonempty := ⟨z i0, subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem z hi0))⟩
    obtain ⟨a, haK, hmin⟩ := exists_norm_eq_iInf_of_complete_convex Kn Kc.isComplete (convex_convexHull ℝ _) 0
    have hvar := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ _) haK).1 hmin
    have ain : ∀ i ∈ S, ‖a‖ ^ 2 ≤ ⟪a, z i⟫_ℝ := by
      intro i hi
      have := hvar (z i) (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem z hi)))
      rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at this
      linarith
    -- it is a combination of at most three of the vectors
    have big : 1 / 2 < ‖a‖ ^ 2 := by
      obtain ⟨ι', hf, w, q, hw, ai, w0, w1, we⟩ := eq_pos_convex_span_of_mem_convexHull haK
      have qS : ∀ i, ∃ j ∈ S, z j = w i := fun i => by
        have := hw ⟨i, rfl⟩
        obtain ⟨j, hj, e⟩ := Finset.mem_image.1 (Finset.mem_coe.1 this)
        exact ⟨j, hj, e⟩
      choose g hg1 hg2 using qS
      have ginj : Function.Injective g := fun i j e => ai.injective (by rw [← hg2 i, ← hg2 j, e])
      -- all lie in the plane `⟪a, ·⟫ = ‖a‖²`
      have pl : ∀ i, ⟪a, w i⟫_ℝ = ‖a‖ ^ 2 := by
        have sum0 : ∑ i, q i * (⟪a, w i⟫_ℝ - ‖a‖ ^ 2) = 0 := by
          have := congrArg (fun u => ⟪a, u⟫_ℝ) we
          simp only [inner_sum, real_inner_smul_right, real_inner_self_eq_norm_sq] at this
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w1, this, one_mul, sub_self]
        intro i
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (w0 i).le (sub_nonneg.2 (by
          rw [← hg2 i]; exact ain _ (hg1 i))))).1 sum0 i (Finset.mem_univ i)
        rcases mul_eq_zero.1 this with e | e
        · exact absurd e (w0 i).ne'
        · linarith
      have anz : a ≠ 0 := by
        rintro rfl
        have : 0 < ⟪∑ i, q i • w i, z i0⟫_ℝ := by
          rw [sum_inner]
          have hne : (Finset.univ : Finset ι').Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]; intro e; rw [e] at w1; simp at w1
          refine Finset.sum_pos (fun i _ => ?_) hne
          rw [real_inner_smul_left, ← hg2 i]
          exact mul_pos (w0 i) (zz _ (hg1 i) _ hi0)
        rw [we, inner_zero_left] at this
        exact lt_irrefl _ this
      have c3 : Fintype.card ι' ≤ 3 := by
        by_contra hn
        have c4 : Fintype.card ι' = Module.finrank ℝ E + 1 := by
          have h1 := ai.card_le_finrank_succ
          have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range w)) ≤ Module.finrank ℝ E := Submodule.finrank_le _
          have h3 : Module.finrank ℝ E = 3 := by simp
          omega
        have top := (ai.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 c4
        have : (0 : E) ∈ affineSpan ℝ (Set.range w) := by rw [top]; trivial
        obtain ⟨r, hr, e⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype this
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hr] at e
        have := congrArg (fun u => ⟪a, u⟫_ℝ) e
        simp only [inner_zero_right, inner_sum, real_inner_smul_right, pl, ← Finset.sum_mul, hr, one_mul] at this
        exact anz (by simpa using this.symm)
      -- complete to three members
      obtain ⟨J, hJ1, hJ2, hJ3⟩ := Finset.exists_subsuperset_card_eq (s := Finset.univ.image g) (t := S) (n := 3)
        (fun j hj => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj; exact hg1 i)
        (by rw [Finset.card_image_of_injective _ ginj]; simpa using c3) h3
      obtain ⟨i, j, k, ij, ik, jk, rfl⟩ := Finset.card_eq_three.1 hJ3
      let c : ι → ℝ := fun l => ∑ i, if g i = l then q i else 0
      have c0 : ∀ l, 0 ≤ c l := fun l => Finset.sum_nonneg fun i _ => by split_ifs; exacts [(w0 i).le, le_rfl]
      have cs : ∀ f : ι → E, ∑ l ∈ ({i, j, k} : Finset ι), c l • f l = ∑ i, q i • f (g i) := by
        intro f
        simp only [c, Finset.sum_smul, ite_smul, zero_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_ite_eq]
        exact ite_eq_left (hJ1 (Finset.mem_image_of_mem g (Finset.mem_univ m)))
      have cs1 : ∑ l ∈ ({i, j, k} : Finset ι), c l = 1 := by
        rw [← w1]
        simp only [c]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_ite_eq]
        exact ite_eq_left (hJ1 (Finset.mem_image_of_mem g (Finset.mem_univ m)))
      have ea := cs z
      simp only [hg2, we] at ea
      rw [Finset.sum_insert (by simp [ij, ik]), Finset.sum_insert (by simp [jk]), Finset.sum_singleton] at ea cs1
      have hi := hJ2 (show i ∈ ({i, j, k} : Finset ι) by simp)
      have hj := hJ2 (show j ∈ ({i, j, k} : Finset ι) by simp)
      have hk := hJ2 (show k ∈ ({i, j, k} : Finset ι) by simp)
      have ab : ∀ i ∈ S, ∀ j ∈ S, |⟪y i, y j⟫_ℝ| = ⟪z i, z j⟫_ℝ := by
        intro i hi j hj
        rw [← abs_of_pos (zz i hi j hj)]
        change _ = |⟪s i • y i, s j • y j⟫_ℝ|
        rw [real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul]
        have : |s i| = 1 := by rcases sq_eq_one_iff_of_side (s2 i hi) with e | e <;> rw [e] <;> simp
        have : |s j| = 1 := by rcases sq_eq_one_iff_of_side (s2 j hj) with e | e <;> rw [e] <;> simp
        simp [*]
      have T := (h i hi j hj k hk ij jk (Ne.symm ik)).2
      rw [ab i hi j hj, ab j hj k hk, ab k hk i hi] at T
      have Q := quad_pos (zz i hi j hj) (zz j hj k hk) (zz k hk i hi) T (c0 i) (c0 j) (c0 k)
        (by linarith)
      have zu : ∀ i ∈ S, ⟪z i, z i⟫_ℝ = 1 := fun i hi => by rw [real_inner_self_eq_norm_sq, z1 i hi]; norm_num
      have na : ‖a‖ ^ 2 = c i ^ 2 + c j ^ 2 + c k ^ 2 + 2 * (c i * c j * ⟪z i, z j⟫_ℝ + c j * c k * ⟪z j, z k⟫_ℝ + c k * c i * ⟪z k, z i⟫_ℝ) := by
        rw [← real_inner_self_eq_norm_sq, ← ea]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, zu i hi, zu j hj, zu k hk,
          real_inner_comm (z i) (z j), real_inner_comm (z j) (z k), real_inner_comm (z k) (z i)]
        ring
      rw [show c i + c j + c k = 1 by linarith] at Q
      linarith
    have a0 : a ≠ 0 := by rintro rfl; norm_num at big
    refine ⟨StarBases.un a, StarBases.norm_un a0, fun i hi => ?_⟩
    have h1 := ain i hi
    have na := norm_pos_iff.2 a0
    have h2 : ‖a‖ ≤ ⟪StarBases.un a, z i⟫_ℝ := by
      unfold StarBases.un
      rw [real_inner_smul_left, inv_mul_eq_div, le_div_iff₀ na, ← sq]; exact h1
    have h3 : ⟪StarBases.un a, z i⟫_ℝ ^ 2 = ⟪StarBases.un a, y i⟫_ℝ ^ 2 := by
      change ⟪StarBases.un a, s i • y i⟫_ℝ ^ 2 = _
      rw [real_inner_smul_right, mul_pow, s2 i hi, one_mul]
    rw [← h3]
    exact big.trans_le (pow_le_pow_left₀ na.le h2 2)

end Space
end TouchingIslands
