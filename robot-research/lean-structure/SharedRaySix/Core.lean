import Mathlib

/-! The seventh base in integer coordinates: `H = (-m₁ v, m₀, 0)`, `(1, v, t₁)`, `(1, v, t₂)`.  Written by
`search/gen_core.py`; `seven k` treats arrangement `k`. -/

namespace SharedRaySix

/-- A base is hit at `v = c` by `H`, or by one of the other two rays. -/
def Hit (v t₁ t₂ c l₁ l₂ l₃ : ℝ) : Prop :=
  v = c ∨ (t₁ = l₁ ∨ t₁ = l₂ ∨ t₁ = l₃) ∨ (t₂ = l₁ ∨ t₂ = l₂ ∨ t₂ = l₃)

theorem two_hits {v t₁ t₂ c c' a b d a' b' d' M : ℝ} (hM : t₁ * t₂ = M) (h : Hit v t₁ t₂ c a b d)
    (h' : Hit v t₁ t₂ c' a' b' d') :
    v = c ∨ v = c' ∨ ((a = a' ∨ a = b' ∨ a = d') ∨ (b = a' ∨ b = b' ∨ b = d') ∨ (d = a' ∨ d = b' ∨ d = d')) ∨
      ((a * a' = M ∨ a * b' = M ∨ a * d' = M) ∨ (b * a' = M ∨ b * b' = M ∨ b * d' = M) ∨
        (d * a' = M ∨ d * b' = M ∨ d * d' = M)) := by
  rcases h with h | (h | h | h) | (h | h | h)
  · exact Or.inl h
  all_goals
    rcases h' with h' | (h' | h' | h') | (h' | h' | h')
    · exact Or.inr (Or.inl h')
    all_goals
      first
        | (have e := h.symm.trans h'; simp only [e, true_or, or_true]; done)
        | (rw [h, h'] at hM; simp only [hM, true_or, or_true]; done)
        | (rw [h, h', mul_comm] at hM; simp only [hM, true_or, or_true]; done)

theorem pair02_0 {v t₁ t₂ : ℝ} (hv : v ≠ 0) (hb0 : v ≠ 3) (hb1 : v ≠ (-1/3)) (hM : t₁ * t₂ = ((-2) + (-2) * v ^ 2))
    (h : Hit v t₁ t₂ 1 (0 + (-2) * v) ((-3) + 1 * v) (1 + 1 * v))
    (h' : Hit v t₁ t₂ 1 (0 + 2 * v) (3 + (-1) * v) ((-1) + (-1) * v)) :
    v = 1 ∨ v = (-3) ∨ v = (-1) ∨ v = (1/2) ∨ v = (-7) := by
  rcases two_hits hM h h' with e | e | ((e | e | e) | (e | e | e) | (e | e | e)) |
    ((e | e | e) | (e | e | e) | (e | e | e))
  · left; linarith
  · left; linarith
  · exact absurd (by linarith) hv
  · right; left; linarith
  · left; linarith
  · right; left; linarith
  · exact absurd (by linarith) hb0
  · left; linarith
  · left; linarith
  · left; linarith
  · right; right; left; linarith
  · have e' : (v - (-1)) * (v - 1) = 0 := by linear_combination (-1/2) * e
    rcases mul_eq_zero.1 e' with e' | e'
    · right; right; left; linarith
    · left; linarith
  · have e' : (v - 1) * (v - (1/2)) = 0 := by linear_combination (1/4) * e
    rcases mul_eq_zero.1 e' with e' | e'
    · left; linarith
    · right; right; right; left; linarith
  · exfalso; nlinarith [sq_nonneg (8 * v + 2)]
  · have e' : (v - 1) * (v - (1/2)) = 0 := by linear_combination (1/4) * e
    rcases mul_eq_zero.1 e' with e' | e'
    · left; linarith
    · right; right; right; left; linarith
  · have e' : (v - 1) * (v - (-7)) = 0 := by linear_combination 1 * e
    rcases mul_eq_zero.1 e' with e' | e'
    · left; linarith
    · right; right; right; right; linarith
  · exfalso; nlinarith [sq_nonneg (2 * v + 2)]
  · exfalso; nlinarith [sq_nonneg (8 * v + 2)]
  · exfalso; nlinarith [sq_nonneg (2 * v + 2)]
  · have e' : (v - 1) * (v - 1) = 0 := by linear_combination 1 * e
    rcases mul_eq_zero.1 e' with e' | e'
    · left; linarith
    · left; linarith

theorem pair13_0 {v t₁ t₂ : ℝ} (hv : v ≠ 0) (hb0 : v ≠ 3) (hb1 : v ≠ (-1/3)) (hM : t₁ * t₂ = ((-2) + (-2) * v ^ 2))
    (h : Hit v t₁ t₂ (-1) (2 + 0 * v) ((-1) + (-3) * v) ((-1) + 1 * v))
    (h' : Hit v t₁ t₂ (-1) ((-2) + 0 * v) (1 + 3 * v) (1 + (-1) * v)) :
    v = (-1) ∨ v = (1/3) ∨ v = 1 ∨ v = (-2) ∨ v = (1/7) := by
  rcases two_hits hM h h' with e | e | ((e | e | e) | (e | e | e) | (e | e | e)) |
    ((e | e | e) | (e | e | e) | (e | e | e))
  · left; linarith
  · left; linarith
  · exfalso; linarith
  · right; left; linarith
  · left; linarith
  · right; left; linarith
  · exact absurd (by linarith) hb1
  · left; linarith
  · left; linarith
  · left; linarith
  · right; right; left; linarith
  · have e' : (v - 1) * (v - (-1)) = 0 := by linear_combination (1/2) * e
    rcases mul_eq_zero.1 e' with e' | e'
    · right; right; left; linarith
    · left; linarith
  · have e' : (v - (-1)) * (v - (-2)) = 0 := by linear_combination (1/2) * e
    rcases mul_eq_zero.1 e' with e' | e'
    · left; linarith
    · right; right; right; left; linarith
  · exfalso; nlinarith [sq_nonneg (4 * v + (-2))]
  · have e' : (v - (-1)) * (v - (-2)) = 0 := by linear_combination (1/2) * e
    rcases mul_eq_zero.1 e' with e' | e'
    · left; linarith
    · right; right; right; left; linarith
  · have e' : (v - (-1)) * (v - (1/7)) = 0 := by linear_combination (-1/7) * e
    rcases mul_eq_zero.1 e' with e' | e'
    · left; linarith
    · right; right; right; right; linarith
  · exfalso; nlinarith [sq_nonneg (10 * v + (-2))]
  · exfalso; nlinarith [sq_nonneg (4 * v + (-2))]
  · exfalso; nlinarith [sq_nonneg (10 * v + (-2))]
  · have e' : (v - (-1)) * (v - (-1)) = 0 := by linear_combination 1 * e
    rcases mul_eq_zero.1 e' with e' | e'
    · left; linarith
    · left; linarith

/-- No seventh base at arrangement 0. -/
theorem seven_0 {v t₁ t₂ : ℝ} (hv : v ≠ 0) (hb0 : v ≠ 3) (hb1 : v ≠ (-1/3)) (hM : t₁ * t₂ = ((-2) + (-2) * v ^ 2))
    (h0 : Hit v t₁ t₂ 1 (0 + (-2) * v) ((-3) + 1 * v) (1 + 1 * v))
    (h1 : Hit v t₁ t₂ (-1) (2 + 0 * v) ((-1) + (-3) * v) ((-1) + 1 * v))
    (h2 : Hit v t₁ t₂ 1 (0 + 2 * v) (3 + (-1) * v) ((-1) + (-1) * v))
    (h3 : Hit v t₁ t₂ (-1) ((-2) + 0 * v) (1 + 3 * v) (1 + (-1) * v))
    (ho : ∀ s : ℝ, v = 1 ∨ v = -1 → s = 2 ∨ s = -2 → t₁ ≠ s) : False := by
  rcases pair02_0 hv hb0 hb1 hM h0 h2 with e | e | e | e | e <;>
    rcases pair13_0 hv hb0 hb1 hM h1 h3 with e' | e' | e' | e' | e'
  · linarith
  · linarith
  · clear e'
    subst e
    unfold Hit at h1 h3
    rcases h1 with h1 | (h1 | h1 | h1) | (h1 | h1 | h1) <;> rcases h3 with h3 | (h3 | h3 | h3) | (h3 | h3 | h3) <;>
      first | (exfalso; linarith) | (norm_num at h1 h3; done) | (exact ho 2 (by norm_num) (by norm_num) (by linarith)) | (exact ho (-2) (by norm_num) (by norm_num) (by linarith)) | (rw [h1, h3] at hM; norm_num at hM; done) | (rw [h3, h1] at hM; norm_num at hM; done) | (rw [h1] at hM; norm_num at hM; done) | (rw [h3] at hM; norm_num at hM; done)
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · clear e'
    subst e
    unfold Hit at h0 h2
    rcases h0 with h0 | (h0 | h0 | h0) | (h0 | h0 | h0) <;> rcases h2 with h2 | (h2 | h2 | h2) | (h2 | h2 | h2) <;>
      first | (exfalso; linarith) | (norm_num at h0 h2; done) | (exact ho 2 (by norm_num) (by norm_num) (by linarith)) | (exact ho (-2) (by norm_num) (by norm_num) (by linarith)) | (rw [h0, h2] at hM; norm_num at hM; done) | (rw [h2, h0] at hM; norm_num at hM; done) | (rw [h0] at hM; norm_num at hM; done) | (rw [h2] at hM; norm_num at hM; done)
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

theorem pair02_1 {v t₁ t₂ : ℝ} (hv : v ≠ 0) (hb0 : v ≠ 2) (hb1 : v ≠ (-1/2)) (hM : t₁ * t₂ = ((-1) + (-1) * v ^ 2))
    (h : Hit v t₁ t₂ 1 (0 + (-1) * v) ((-2) + 1 * v) (1 + 1 * v))
    (h' : Hit v t₁ t₂ 1 (0 + 1 * v) (2 + (-1) * v) ((-1) + (-1) * v)) :
    v = 1 ∨ v = (1/2) ∨ v = (-1) ∨ v = (3/4) ∨ v = (-3) := by
  rcases two_hits hM h h' with e | e | ((e | e | e) | (e | e | e) | (e | e | e)) |
    ((e | e | e) | (e | e | e) | (e | e | e))
  · left; linarith
  · left; linarith
  · exact absurd (by linarith) hv
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exact absurd (by linarith) hb0
  · right; left; linarith
  · exfalso; linarith
  · right; left; linarith
  · right; right; left; linarith
  · exfalso; linarith
  · exfalso; nlinarith [sq_nonneg (4 * v + (-2))]
  · exfalso; nlinarith [sq_nonneg (4 * v + 1)]
  · exfalso; nlinarith [sq_nonneg (4 * v + (-2))]
  · right; right; right; left; linarith
  · right; right; right; right; linarith
  · exfalso; nlinarith [sq_nonneg (4 * v + 1)]
  · right; right; right; right; linarith
  · exact absurd (by linarith) hv

theorem pair13_1 {v t₁ t₂ : ℝ} (hv : v ≠ 0) (hb0 : v ≠ 2) (hb1 : v ≠ (-1/2)) (hM : t₁ * t₂ = ((-1) + (-1) * v ^ 2))
    (h : Hit v t₁ t₂ (-1) (1 + 0 * v) ((-1) + (-2) * v) ((-1) + 1 * v))
    (h' : Hit v t₁ t₂ (-1) ((-1) + 0 * v) (1 + 2 * v) (1 + (-1) * v)) :
    v = (-1) ∨ v = (-2) ∨ v = 1 ∨ v = (-4/3) ∨ v = (1/3) := by
  rcases two_hits hM h h' with e | e | ((e | e | e) | (e | e | e) | (e | e | e)) |
    ((e | e | e) | (e | e | e) | (e | e | e))
  · left; linarith
  · left; linarith
  · exfalso; linarith
  · exact absurd (by linarith) hv
  · exact absurd (by linarith) hv
  · exact absurd (by linarith) hv
  · exact absurd (by linarith) hb1
  · right; left; linarith
  · exact absurd (by linarith) hv
  · right; left; linarith
  · right; right; left; linarith
  · have e' : (v - 0) * (v - 0) = 0 := by linear_combination 1 * e
    rcases mul_eq_zero.1 e' with e' | e'
    · exact absurd (by linarith) hv
    · exact absurd (by linarith) hv
  · exfalso; nlinarith [sq_nonneg (2 * v + 2)]
  · exfalso; nlinarith [sq_nonneg (2 * v + (-1))]
  · exfalso; nlinarith [sq_nonneg (2 * v + 2)]
  · have e' : (v - (-4/3)) * (v - 0) = 0 := by linear_combination (-1/3) * e
    rcases mul_eq_zero.1 e' with e' | e'
    · right; right; right; left; linarith
    · exact absurd (by linarith) hv
  · have e' : (v - (1/3)) * (v - 0) = 0 := by linear_combination (1/3) * e
    rcases mul_eq_zero.1 e' with e' | e'
    · right; right; right; right; linarith
    · exact absurd (by linarith) hv
  · exfalso; nlinarith [sq_nonneg (2 * v + (-1))]
  · have e' : (v - (1/3)) * (v - 0) = 0 := by linear_combination (1/3) * e
    rcases mul_eq_zero.1 e' with e' | e'
    · right; right; right; right; linarith
    · exact absurd (by linarith) hv
  · exact absurd (by linarith) hv

/-- No seventh base at arrangement 1. -/
theorem seven_1 {v t₁ t₂ : ℝ} (hv : v ≠ 0) (hb0 : v ≠ 2) (hb1 : v ≠ (-1/2)) (hM : t₁ * t₂ = ((-1) + (-1) * v ^ 2))
    (h0 : Hit v t₁ t₂ 1 (0 + (-1) * v) ((-2) + 1 * v) (1 + 1 * v))
    (h1 : Hit v t₁ t₂ (-1) (1 + 0 * v) ((-1) + (-2) * v) ((-1) + 1 * v))
    (h2 : Hit v t₁ t₂ 1 (0 + 1 * v) (2 + (-1) * v) ((-1) + (-1) * v))
    (h3 : Hit v t₁ t₂ (-1) ((-1) + 0 * v) (1 + 2 * v) (1 + (-1) * v))
     : False := by
  rcases pair02_1 hv hb0 hb1 hM h0 h2 with e | e | e | e | e <;>
    rcases pair13_1 hv hb0 hb1 hM h1 h3 with e' | e' | e' | e' | e'
  · linarith
  · linarith
  · clear e'
    subst e
    unfold Hit at h1 h3
    rcases h1 with h1 | (h1 | h1 | h1) | (h1 | h1 | h1) <;> rcases h3 with h3 | (h3 | h3 | h3) | (h3 | h3 | h3) <;>
      first | (exfalso; linarith) | (norm_num at h1 h3; done) | (rw [h1, h3] at hM; norm_num at hM; done) | (rw [h3, h1] at hM; norm_num at hM; done) | (rw [h1] at hM; norm_num at hM; done) | (rw [h3] at hM; norm_num at hM; done)
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · clear e'
    subst e
    unfold Hit at h0 h2
    rcases h0 with h0 | (h0 | h0 | h0) | (h0 | h0 | h0) <;> rcases h2 with h2 | (h2 | h2 | h2) | (h2 | h2 | h2) <;>
      first | (exfalso; linarith) | (norm_num at h0 h2; done) | (rw [h0, h2] at hM; norm_num at hM; done) | (rw [h2, h0] at hM; norm_num at hM; done) | (rw [h0] at hM; norm_num at hM; done) | (rw [h2] at hM; norm_num at hM; done)
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

theorem pair02_2 {v t₁ t₂ : ℝ} (hv : v ≠ 0) (hb0 : v ≠ 1) (hb1 : v ≠ (-1)) (hM : t₁ * t₂ = ((-1) + (-1) * v ^ 2))
    (h : Hit v t₁ t₂ (1/2) (0 + (-1) * v) ((-1) + 1 * v) (2 + 1 * v))
    (h' : Hit v t₁ t₂ (1/2) (0 + 1 * v) (1 + (-1) * v) ((-2) + (-1) * v)) :
    v = (1/2) ∨ v = (-1/2) ∨ v = (-2) ∨ v = 3 ∨ v = (-3/4) := by
  rcases two_hits hM h h' with e | e | ((e | e | e) | (e | e | e) | (e | e | e)) |
    ((e | e | e) | (e | e | e) | (e | e | e))
  · left; linarith
  · left; linarith
  · exact absurd (by linarith) hv
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exact absurd (by linarith) hb0
  · right; left; linarith
  · exfalso; linarith
  · right; left; linarith
  · right; right; left; linarith
  · exfalso; linarith
  · exfalso; nlinarith [sq_nonneg (4 * v + (-1))]
  · exfalso; nlinarith [sq_nonneg (4 * v + 2)]
  · exfalso; nlinarith [sq_nonneg (4 * v + (-1))]
  · exact absurd (by linarith) hv
  · right; right; right; left; linarith
  · exfalso; nlinarith [sq_nonneg (4 * v + 2)]
  · right; right; right; left; linarith
  · right; right; right; right; linarith

theorem pair13_2 {v t₁ t₂ : ℝ} (hv : v ≠ 0) (hb0 : v ≠ 1) (hb1 : v ≠ (-1)) (hM : t₁ * t₂ = ((-1) + (-1) * v ^ 2))
    (h : Hit v t₁ t₂ (-2) (1 + 0 * v) ((-1) + (-1) * v) ((-1) + 2 * v))
    (h' : Hit v t₁ t₂ (-2) ((-1) + 0 * v) (1 + 1 * v) (1 + (-2) * v)) :
    v = (-2) ∨ v = 2 ∨ v = (1/2) ∨ v = (-1/3) ∨ v = (4/3) := by
  rcases two_hits hM h h' with e | e | ((e | e | e) | (e | e | e) | (e | e | e)) |
    ((e | e | e) | (e | e | e) | (e | e | e))
  · left; linarith
  · left; linarith
  · exfalso; linarith
  · exact absurd (by linarith) hv
  · exact absurd (by linarith) hv
  · exact absurd (by linarith) hv
  · exact absurd (by linarith) hb1
  · right; left; linarith
  · exact absurd (by linarith) hv
  · right; left; linarith
  · right; right; left; linarith
  · have e' : (v - 0) * (v - 0) = 0 := by linear_combination 1 * e
    rcases mul_eq_zero.1 e' with e' | e'
    · exact absurd (by linarith) hv
    · exact absurd (by linarith) hv
  · exfalso; nlinarith [sq_nonneg (2 * v + 1)]
  · exfalso; nlinarith [sq_nonneg (2 * v + (-2))]
  · exfalso; nlinarith [sq_nonneg (2 * v + 1)]
  · exact absurd (by linarith) hv
  · have e' : (v - 0) * (v - (-1/3)) = 0 := by linear_combination (1/3) * e
    rcases mul_eq_zero.1 e' with e' | e'
    · exact absurd (by linarith) hv
    · right; right; right; left; linarith
  · exfalso; nlinarith [sq_nonneg (2 * v + (-2))]
  · have e' : (v - 0) * (v - (-1/3)) = 0 := by linear_combination (1/3) * e
    rcases mul_eq_zero.1 e' with e' | e'
    · exact absurd (by linarith) hv
    · right; right; right; left; linarith
  · have e' : (v - 0) * (v - (4/3)) = 0 := by linear_combination (-1/3) * e
    rcases mul_eq_zero.1 e' with e' | e'
    · exact absurd (by linarith) hv
    · right; right; right; right; linarith

/-- No seventh base at arrangement 2. -/
theorem seven_2 {v t₁ t₂ : ℝ} (hv : v ≠ 0) (hb0 : v ≠ 1) (hb1 : v ≠ (-1)) (hM : t₁ * t₂ = ((-1) + (-1) * v ^ 2))
    (h0 : Hit v t₁ t₂ (1/2) (0 + (-1) * v) ((-1) + 1 * v) (2 + 1 * v))
    (h1 : Hit v t₁ t₂ (-2) (1 + 0 * v) ((-1) + (-1) * v) ((-1) + 2 * v))
    (h2 : Hit v t₁ t₂ (1/2) (0 + 1 * v) (1 + (-1) * v) ((-2) + (-1) * v))
    (h3 : Hit v t₁ t₂ (-2) ((-1) + 0 * v) (1 + 1 * v) (1 + (-2) * v))
     : False := by
  rcases pair02_2 hv hb0 hb1 hM h0 h2 with e | e | e | e | e <;>
    rcases pair13_2 hv hb0 hb1 hM h1 h3 with e' | e' | e' | e' | e'
  · linarith
  · linarith
  · clear e'
    subst e
    unfold Hit at h1 h3
    rcases h1 with h1 | (h1 | h1 | h1) | (h1 | h1 | h1) <;> rcases h3 with h3 | (h3 | h3 | h3) | (h3 | h3 | h3) <;>
      first | (exfalso; linarith) | (norm_num at h1 h3; done) | (rw [h1, h3] at hM; norm_num at hM; done) | (rw [h3, h1] at hM; norm_num at hM; done) | (rw [h1] at hM; norm_num at hM; done) | (rw [h3] at hM; norm_num at hM; done)
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · clear e'
    subst e
    unfold Hit at h0 h2
    rcases h0 with h0 | (h0 | h0 | h0) | (h0 | h0 | h0) <;> rcases h2 with h2 | (h2 | h2 | h2) | (h2 | h2 | h2) <;>
      first | (exfalso; linarith) | (norm_num at h0 h2; done) | (rw [h0, h2] at hM; norm_num at hM; done) | (rw [h2, h0] at hM; norm_num at hM; done) | (rw [h0] at hM; norm_num at hM; done) | (rw [h2] at hM; norm_num at hM; done)
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

theorem pair02_3 {v t₁ t₂ : ℝ} (hv : v ≠ 0) (hb0 : v ≠ 1) (hb1 : v ≠ (-2)) (hM : t₁ * t₂ = ((-1) + (-1/2) * v ^ 2))
    (h : Hit v t₁ t₂ (2/3) (0 + (-1/2) * v) ((-1) + 1 * v) (3 + 1 * v))
    (h' : Hit v t₁ t₂ (1/3) (0 + 1 * v) ((1/2) + (-1/2) * v) ((-3) + (-1/2) * v)) :
    v = (2/3) ∨ v = (1/3) ∨ v = (-4/3) ∨ v = (-5/3) ∨ v = (-4) ∨ v = (-1/2) ∨ v = (8/5) ∨ 1 + 3 * v + (3/2) * v ^ 2 = 0 ∨ v = (5/2) ∨ v = (-16/9) := by
  rcases two_hits hM h h' with e | e | ((e | e | e) | (e | e | e) | (e | e | e)) |
    ((e | e | e) | (e | e | e) | (e | e | e))
  · left; linarith
  · right; left; linarith
  · exact absurd (by linarith) hv
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exact absurd (by linarith) hb0
  · right; right; left; linarith
  · exfalso; linarith
  · right; right; right; left; linarith
  · right; right; right; right; left; linarith
  · exfalso; linarith
  · exfalso; nlinarith [sq_nonneg ((3/2) * v + (-1/4))]
  · exfalso; nlinarith [sq_nonneg ((3/2) * v + (3/2))]
  · exfalso; nlinarith [sq_nonneg (3 * v + (-1))]
  · right; right; right; right; right; left; linarith
  · right; right; right; right; right; right; left; linarith
  · right; right; right; right; right; right; right; left; linear_combination e
  · right; right; right; right; right; right; right; right; left; linarith
  · right; right; right; right; right; right; right; right; right; linarith

theorem pair13_3 {v t₁ t₂ : ℝ} (hv : v ≠ 0) (hb0 : v ≠ 1) (hb1 : v ≠ (-2)) (hM : t₁ * t₂ = ((-1) + (-1/2) * v ^ 2))
    (h : Hit v t₁ t₂ (-4) (1 + 0 * v) ((-1) + (-1/2) * v) ((-1) + 2 * v))
    (h' : Hit v t₁ t₂ (-4) ((-1) + 0 * v) (1 + (1/2) * v) (1 + (-2) * v)) :
    v = (-4) ∨ v = (4/3) ∨ v = (1/2) ∨ v = 2 ∨ v = 4 ∨ v = (-1) ∨ v = (8/7) := by
  rcases two_hits hM h h' with e | e | ((e | e | e) | (e | e | e) | (e | e | e)) |
    ((e | e | e) | (e | e | e) | (e | e | e))
  · left; linarith
  · left; linarith
  · exfalso; linarith
  · exact absurd (by linarith) hv
  · exact absurd (by linarith) hv
  · exact absurd (by linarith) hv
  · exact absurd (by linarith) hb1
  · right; left; linarith
  · exact absurd (by linarith) hv
  · right; left; linarith
  · right; right; left; linarith
  · have e' : (v - 0) * (v - 0) = 0 := by linear_combination 2 * e
    rcases mul_eq_zero.1 e' with e' | e'
    · exact absurd (by linarith) hv
    · exact absurd (by linarith) hv
  · exfalso; nlinarith [sq_nonneg (1 * v + (1/2))]
  · have e' : (v - 2) * (v - 2) = 0 := by linear_combination 2 * e
    rcases mul_eq_zero.1 e' with e' | e'
    · right; right; right; left; linarith
    · right; right; right; left; linarith
  · exfalso; nlinarith [sq_nonneg (1 * v + (1/2))]
  · have e' : (v - 4) * (v - 0) = 0 := by linear_combination 4 * e
    rcases mul_eq_zero.1 e' with e' | e'
    · right; right; right; right; left; linarith
    · exact absurd (by linarith) hv
  · have e' : (v - 0) * (v - (-1)) = 0 := by linear_combination (2/3) * e
    rcases mul_eq_zero.1 e' with e' | e'
    · exact absurd (by linarith) hv
    · right; right; right; right; right; left; linarith
  · have e' : (v - 2) * (v - 2) = 0 := by linear_combination 2 * e
    rcases mul_eq_zero.1 e' with e' | e'
    · right; right; right; left; linarith
    · right; right; right; left; linarith
  · have e' : (v - 0) * (v - (-1)) = 0 := by linear_combination (2/3) * e
    rcases mul_eq_zero.1 e' with e' | e'
    · exact absurd (by linarith) hv
    · right; right; right; right; right; left; linarith
  · have e' : (v - 0) * (v - (8/7)) = 0 := by linear_combination (-2/7) * e
    rcases mul_eq_zero.1 e' with e' | e'
    · exact absurd (by linarith) hv
    · right; right; right; right; right; right; linarith

/-- No seventh base at arrangement 3. -/
theorem seven_3 {v t₁ t₂ : ℝ} (hv : v ≠ 0) (hb0 : v ≠ 1) (hb1 : v ≠ (-2)) (hM : t₁ * t₂ = ((-1) + (-1/2) * v ^ 2))
    (h0 : Hit v t₁ t₂ (2/3) (0 + (-1/2) * v) ((-1) + 1 * v) (3 + 1 * v))
    (h1 : Hit v t₁ t₂ (-4) (1 + 0 * v) ((-1) + (-1/2) * v) ((-1) + 2 * v))
    (h2 : Hit v t₁ t₂ (1/3) (0 + 1 * v) ((1/2) + (-1/2) * v) ((-3) + (-1/2) * v))
    (h3 : Hit v t₁ t₂ (-4) ((-1) + 0 * v) (1 + (1/2) * v) (1 + (-2) * v))
    (ho : v = -4 → t₁ ≠ -1 ∧ t₂ ≠ -1) : False := by
  rcases pair02_3 hv hb0 hb1 hM h0 h2 with e | e | e | e | e | e | e | e | e | e <;>
    rcases pair13_3 hv hb0 hb1 hM h1 h3 with e' | e' | e' | e' | e' | e' | e'
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · clear e'
    subst e
    unfold Hit at h0 h2
    rcases h0 with h0 | (h0 | h0 | h0) | (h0 | h0 | h0) <;> rcases h2 with h2 | (h2 | h2 | h2) | (h2 | h2 | h2) <;>
      first | (exfalso; linarith) | (norm_num at h0 h2; done) | (exact (ho rfl).1 (by linarith)) | (exact (ho rfl).2 (by linarith)) | (rw [h0, h2] at hM; norm_num at hM; done) | (rw [h2, h0] at hM; norm_num at hM; done) | (rw [h0] at hM; norm_num at hM; done) | (rw [h2] at hM; norm_num at hM; done)
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · rw [e'] at e; norm_num at e
  · rw [e'] at e; norm_num at e
  · rw [e'] at e; norm_num at e
  · rw [e'] at e; norm_num at e
  · rw [e'] at e; norm_num at e
  · rw [e'] at e; norm_num at e
  · rw [e'] at e; norm_num at e
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

end SharedRaySix
