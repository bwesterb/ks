import FourBlockers.First
import FourBlockers.Low
import FourBlockers.Final

/-!
# 057m, sections 1 to 3: the table for the joint event

`high_overlap`: section 3 (both coefficients at least 0.17).  `joint_bound`: the table, for any prices as in `LowOverlap`; `LowPair.lean` proves it for those of the text.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace FourBlockers

open TriangleRules (E)
open StarBases Polygon Mates PatternRule
open ThreeForced (inner_frame frame_flip frame_rot Up cross_ge coord_pos exists_sign)

/-- **The sign in the first two sectors**: here 0.17 is used (the claim needs 0.1694). -/
theorem sector_sign {a b c x q : E} (h : Frame a b c) (hx : ‖x‖ = 1) (xb : ⟪x, b⟫_ℝ = 0) (xa : 17 / 100 ≤ ⟪x, a⟫_ℝ) (xc : 1 / 3 < ⟪x, c⟫_ℝ)
    (hq : Up x q) (qc : 0 < ⟪q, c⟫_ℝ) (hle : ⟪q, c⟫_ℝ ^ 2 ≤ ⟪q, a⟫_ℝ ^ 2) : 0 < ⟪q, a⟫_ℝ := by
  by_contra hn
  push Not at hn
  have h1 := hq.pos
  have h2 := hq.third
  have h3 := h.norm_sq q
  have h4 := h.norm_sq x
  rw [hx, xb] at h4
  rw [inner_frame h q x, xb] at h1 h2
  set A := ⟪q, a⟫_ℝ
  set C := ⟪q, c⟫_ℝ
  set β := ⟪x, a⟫_ℝ
  set γ := ⟪x, c⟫_ℝ
  have h5 : A ≤ -C := by nlinarith
  have h6 : A * β + ⟪q, b⟫_ℝ * 0 + C * γ ≤ (γ - β) * C := by nlinarith
  have h7 := pow_le_pow_left₀ h1.le h6 2
  have C2 : 0 < C ^ 2 := by positivity
  have h8 : 2 * C ^ 2 ≤ 3 * (γ - β) ^ 2 * C ^ 2 := by rw [mul_pow] at h7; linarith [sq_nonneg ⟪q, b⟫_ℝ]
  have h9 : 2 ≤ 3 * (γ - β) ^ 2 := le_of_mul_le_mul_right h8 C2
  have h10 : β * γ ≤ 1 / 6 := by nlinarith
  have g0 : 0 < γ - β := by
    by_contra hh
    push Not at hh
    have := mul_nonneg (neg_nonneg.2 hh) qc.le
    linarith
  have h11 : β ^ 2 ≤ 1 / 2 := by nlinarith
  have h12 : (17 / 100 : ℝ) ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ (by norm_num) xa 2
  have h13 : (β * γ) ^ 2 ≤ (1 / 6) ^ 2 := pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) h10 2
  have h14 : (β * γ) ^ 2 = β ^ 2 * (1 - β ^ 2) := by rw [mul_pow, show γ ^ 2 = 1 - β ^ 2 by linarith]
  rw [h14] at h13
  nlinarith

/-- `r = 1` or `2`; the number of centres among two rays with `r`, `s` bases. -/
def ce (r s : ℕ) : ℕ := (r - 1) + (s - 1)

section
variable {a b c x₁ x₂ y₁ y₂ : E} (h : Frame a b c) {r₁ r₂ s₁ s₂ : ℕ} {B₁ : Fin r₁ → E × E} {B₂ : Fin r₂ → E × E} {D₁ : Fin s₁ → E × E} {D₂ : Fin s₂ → E × E}
  (hB₁ : Bases12 x₁ B₁) (hB₂ : Bases12 x₂ B₂) (hD₁ : Bases12 y₁ D₁) (hD₂ : Bases12 y₂ D₂)
  (z₁ : ⟪x₁, a⟫_ℝ = 0) (z₂ : ⟪x₂, b⟫_ℝ = 0) (w₁ : ⟪y₁, c⟫_ℝ = 0) (w₂ : ⟪y₂, c⟫_ℝ = 0)
include h hB₁ hB₂ hD₁ hD₂ z₁ z₂ w₁ w₂

/-- The event of the theorem. -/
def Joint (_ : Bases12 x₁ B₁) (_ : Bases12 x₂ B₂) (_ : Bases12 y₁ D₁) (_ : Bases12 y₂ D₂) : Set E := RayWins x₁ B₁ ∩ RayWins x₂ B₂ ∩ (RayWins y₁ D₁ ∪ RayWins y₂ D₂)

omit h z₁ z₂ w₁ w₂ in
theorem unit_of : ‖x₁‖ = 1 ∧ ‖x₂‖ = 1 ∧ ‖y₁‖ = 1 ∧ ‖y₂‖ = 1 := by
  have key : ∀ {y : E} {r : ℕ} {D : Fin r → E × E}, Bases12 y D → ‖y‖ = 1 := fun hD => by
    have hr := hD.one_two
    exact (hD.frame ⟨0, by omega⟩).na
  exact ⟨key hB₁, key hB₂, key hD₁, key hD₂⟩

/-- **Section 3**, for given thresholds: `L₁`, `L₂` the costs at the axes `a`, `b`; `M` the sum for the last sector. -/
theorem sectors (c₁ : 17 / 100 ≤ ⟪x₁, b⟫_ℝ) (c₂ : 17 / 100 ≤ ⟪x₂, a⟫_ℝ) (b₁ : 0 < ⟪x₁, c⟫_ℝ) (b₂ : 0 < ⟪x₂, c⟫_ℝ) (g : 1 / 3 < ⟪x₁, x₂⟫_ℝ) {L₁ L₂ : ℝ}
    (hL₁ : 10 ^ 7 * dir.real (Lost a b c x₁) ≤ L₁) (hL₂ : 10 ^ 7 * dir.real (Lost b a c x₂) ≤ L₂) {β₁ γ₁ δ₁ β₂ γ₂ δ₂ : ℕ} {g₁ g₂ : ℕ → ℕ}
    (T₁ : Thr ⟪x₁, c⟫_ℝ ⟪x₁, b⟫_ℝ β₁ γ₁ δ₁) (T₂ : Thr ⟪x₂, c⟫_ℝ ⟪x₂, a⟫_ℝ β₂ γ₂ δ₂) (d₁ : 0 < δ₁) (d₂ : 0 < δ₂)
    (G₁ : ∀ i < 240, OkG β₁ γ₁ δ₁ g₁ i) (G₂ : ∀ i < 240, OkG β₂ γ₂ δ₂ g₂ i) {M : ℕ} (hM : ∑ i ∈ Finset.range 240, wT g₁ g₂ s₁ s₂ i ≤ M) :
    10 ^ 7 * dir.real (Joint hB₁ hB₂ hD₁ hD₂) ≤ (cost r₁ + L₁) / 2 + (cost r₂ + L₂) / 2 + 2 * 10 ^ 7 * (M / 3072000) := by
  obtain ⟨n₁, n₂, -, -⟩ := unit_of hB₁ hB₂ hD₁ hD₂
  have hb : Frame b a c := ⟨h.nb, h.na, h.nc, by rw [real_inner_comm]; exact h.ab, h.bc, h.ac⟩
  have hc : Frame c a b := frame_rot (frame_rot h)
  have g' : 1 / 3 < ⟪x₁, c⟫_ℝ * ⟪x₂, c⟫_ℝ := by have := inner_frame h x₁ x₂; rw [z₁, z₂] at this; linarith
  have le1 : ∀ {x : E}, ‖x‖ = 1 → ⟪x, c⟫_ℝ ≤ 1 := fun hx => by have := real_inner_le_norm (F := E) _ c |>.trans_eq (by rw [hx, h.nc, one_mul]); exact this
  have b₁' : 1 / 3 < ⟪x₁, c⟫_ℝ := by have := mul_le_mul_of_nonneg_left (le1 n₂) b₁.le; linarith
  have b₂' : 1 / 3 < ⟪x₂, c⟫_ℝ := by have := mul_le_mul_of_nonneg_right (le1 n₁) b₂.le; linarith
  -- one of `p`, `-p` is on the positive side of both, and has positive third coordinate
  have side : ∀ p ∈ Joint hB₁ hB₂ hD₁ hD₂, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ Up x₁ (σ • p) ∧ Up x₂ (σ • p) ∧ 0 < ⟪σ • p, c⟫_ℝ := by
    rintro p ⟨⟨h1, h2⟩, -⟩
    have up : ∀ {x : E} {r : ℕ} {D : Fin r → E × E}, Bases12 x D → p ∈ RayWins x D → Up x p ∨ Up x (-p) := by
      intro x r D hD hw
      obtain ⟨k1, k2⟩ := rayWins_third hD hw
      rcases k1.lt_or_gt with h | h
      · exact Or.inr ⟨by rw [inner_neg_left]; linarith, by rwa [norm_neg, inner_neg_left, neg_sq]⟩
      · exact Or.inl ⟨h, k2⟩
    have mix : ∀ {u v q : E}, ‖u‖ = 1 → ‖v‖ = 1 → 1 / 3 < ⟪u, v⟫_ℝ → Up u q → Up v (-q) → False := by
      intro u v q hu hv huv uq vq
      have h1 : Up (-v) q := by have := ThreeForced.Up.neg_iff (y := v) (p := -q) |>.2 vq; rwa [neg_neg] at this
      have := cross_ge hu (by rwa [norm_neg]) uq h1
      rw [inner_neg_right] at this; linarith
    have third : ∀ q, Up x₁ q → Up x₂ q → 0 < ⟪q, c⟫_ℝ := fun q u1 u2 =>
      coord_pos hc n₁ n₂ z₁ z₂ b₁ (by linarith) b₂ (by linarith) g u1 u2
    rcases up hB₁ h1 with u1 | u1
    · have u2 := (up hB₂ h2).resolve_right fun k => mix n₁ n₂ g u1 k
      refine ⟨1, Or.inl rfl, ?_⟩
      rw [one_smul]; exact ⟨u1, u2, third _ u1 u2⟩
    · have u2 := (up hB₂ h2).resolve_left fun k => mix n₂ n₁ (by rwa [real_inner_comm]) k u1
      refine ⟨-1, Or.inr rfl, ?_⟩
      rw [neg_one_smul]; exact ⟨u1, u2, third _ u1 u2⟩
  have sq1 : ∀ {σ : ℝ}, (σ = 1 ∨ σ = -1) → σ ^ 2 = 1 := by rintro σ (rfl | rfl) <;> norm_num
  have sqs : ∀ {σ : ℝ} (_ : σ = 1 ∨ σ = -1) (p v : E), ⟪σ • p, v⟫_ℝ ^ 2 = ⟪p, v⟫_ℝ ^ 2 := fun hσ p v => by
    rw [real_inner_smul_left, mul_pow, sq1 hσ, one_mul]
  have prod : ∀ {σ : ℝ} (_ : σ = 1 ∨ σ = -1) (p u v : E), ⟪σ • p, u⟫_ℝ * ⟪σ • p, v⟫_ℝ = ⟪p, u⟫_ℝ * ⟪p, v⟫_ℝ := fun {σ} hσ p u v => by
    rw [real_inner_smul_left, real_inner_smul_left]
    calc _ = σ ^ 2 * (⟪p, u⟫_ℝ * ⟪p, v⟫_ℝ) := by ring
      _ = _ := by rw [sq1 hσ, one_mul]
  set J := Joint hB₁ hB₂ hD₁ hD₂ with hJ
  -- the first two sectors
  have S₁ := first_sector h n₁ z₁ hB₁ hL₁ (J := {p | p ∈ J ∧ ⟪p, b⟫_ℝ ^ 2 ≤ ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 ≤ ⟪p, a⟫_ℝ ^ 2}) fun p hp => by
    obtain ⟨hpJ, q1, q2⟩ := hp
    obtain ⟨σ, hσ, u1, u2, k⟩ := side p hpJ
    refine ⟨hpJ.1.1, q1, q2, ?_⟩
    rw [← prod hσ]
    exact mul_pos (sector_sign h n₂ z₂ c₂ b₂' u2 k (by rw [sqs hσ, sqs hσ]; exact q2)) u1.pos
  have S₂ := first_sector hb n₂ z₂ hB₂ hL₂ (J := {p | p ∈ J ∧ ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, b⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 ≤ ⟪p, b⟫_ℝ ^ 2}) fun p hp => by
    obtain ⟨hpJ, q1, q2⟩ := hp
    obtain ⟨σ, hσ, u1, u2, k⟩ := side p hpJ
    refine ⟨hpJ.1.2, q1, q2, ?_⟩
    rw [← prod hσ]
    exact mul_pos (sector_sign hb n₁ z₁ c₁ b₁' u1 k (by rw [sqs hσ, sqs hσ]; exact q2)) u2.pos
  -- the last sector, `p` with positive third coordinate
  set T : Set E := {p | 0 < ⟪p, c⟫_ℝ ∧ (⟪p, a⟫_ℝ ≠ 0 ∧ ⟪p, b⟫_ℝ ≠ 0 ∧ ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, c⟫_ℝ ^ 2 ∧ ⟪p, b⟫_ℝ ^ 2 ≤ ⟪p, c⟫_ℝ ^ 2) ∧ (Up x₁ p ∧ Up x₂ p) ∧
      (p ∈ RayWins y₁ D₁ ∨ p ∈ RayWins y₂ D₂)} with hT
  have S₃ := last_sector hc z₁ z₂ T₁ T₂ d₁ d₂ G₁ G₂ hD₁ hD₂ w₁ w₂ (A := T) fun p hp => hp
  have hM' : ((∑ i ∈ Finset.range 240, wT g₁ g₂ s₁ s₂ i : ℕ) : ℝ) ≤ M := by exact_mod_cast hM
  have S₃' : dir.real T ≤ (M : ℝ) / 3072000 := S₃.trans (by gcongr)
  have cov : J ⊆ (({p | p ∈ J ∧ ⟪p, b⟫_ℝ ^ 2 ≤ ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 ≤ ⟪p, a⟫_ℝ ^ 2} ∪ {p | p ∈ J ∧ ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, b⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 ≤ ⟪p, b⟫_ℝ ^ 2}) ∪
      (T ∪ {p | -p ∈ T})) ∪ ({p | ⟪p, a⟫_ℝ = 0} ∪ {p | ⟪p, b⟫_ℝ = 0}) := by
    intro p hp
    by_cases a0 : ⟪p, a⟫_ℝ = 0
    · exact Or.inr (Or.inl a0)
    by_cases b0 : ⟪p, b⟫_ℝ = 0
    · exact Or.inr (Or.inr b0)
    refine Or.inl ?_
    have last : ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, c⟫_ℝ ^ 2 → ⟪p, b⟫_ℝ ^ 2 ≤ ⟪p, c⟫_ℝ ^ 2 → p ∈ T ∪ {p | -p ∈ T} := by
      intro q1 q2
      obtain ⟨σ, hσ, u1, u2, k⟩ := side p hp
      rcases hσ with rfl | rfl
      · rw [one_smul] at u1 u2 k
        exact Or.inl ⟨k, ⟨a0, b0, q1, q2⟩, ⟨u1, u2⟩, hp.2⟩
      · rw [neg_one_smul] at u1 u2 k
        refine Or.inr ⟨k, ⟨by rwa [inner_neg_left, neg_ne_zero], by rwa [inner_neg_left, neg_ne_zero], by simpa only [inner_neg_left, neg_sq] using q1,
          by simpa only [inner_neg_left, neg_sq] using q2⟩, ⟨u1, u2⟩, ?_⟩
        simpa only [RayWins, mem_union, mem_ofPred_eq, inner_neg_left, neg_sq] using hp.2
    rcases le_total (⟪p, b⟫_ℝ ^ 2) (⟪p, a⟫_ℝ ^ 2) with q1 | q1
    · rcases le_total (⟪p, c⟫_ℝ ^ 2) (⟪p, a⟫_ℝ ^ 2) with q2 | q2
      · exact Or.inl (Or.inl ⟨hp, q1, q2⟩)
      · exact Or.inr (last q2 (q1.trans q2))
    · rcases le_total (⟪p, c⟫_ℝ ^ 2) (⟪p, b⟫_ℝ ^ 2) with q2 | q2
      · exact Or.inl (Or.inr ⟨hp, q1, q2⟩)
      · exact Or.inr (last (q1.trans q2) q2)
  have m1 := (measureReal_mono (μ := dir) cov (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have m2 := measureReal_union_le (μ := dir) ({p | p ∈ J ∧ ⟪p, b⟫_ℝ ^ 2 ≤ ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 ≤ ⟪p, a⟫_ℝ ^ 2} ∪ {p | p ∈ J ∧ ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, b⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 ≤ ⟪p, b⟫_ℝ ^ 2}) (T ∪ {p | -p ∈ T})
  have m3 := measureReal_union_le (μ := dir) {p | p ∈ J ∧ ⟪p, b⟫_ℝ ^ 2 ≤ ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 ≤ ⟪p, a⟫_ℝ ^ 2} {p | p ∈ J ∧ ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, b⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 ≤ ⟪p, b⟫_ℝ ^ 2}
  have m4 := measureReal_union_le (μ := dir) T {p | -p ∈ T}
  have m5 := measureReal_union_le (μ := dir) {p : E | ⟪p, a⟫_ℝ = 0} {p | ⟪p, b⟫_ℝ = 0}
  rw [plane_null h.na, plane_null h.nb] at m5
  have m6 : dir.real {p | -p ∈ T} = dir.real T := by rw [dir_real, dir_real, sh_neg]
  rw [m6] at m4
  linarith

/-- **Section 3 of 057m, without a hypothesis**: both coefficients at least 0.17. -/
theorem high_overlap (c₁ : 17 / 100 ≤ ⟪x₁, b⟫_ℝ) (c₂ : 17 / 100 ≤ ⟪x₂, a⟫_ℝ) (b₁ : 0 < ⟪x₁, c⟫_ℝ) (b₂ : 0 < ⟪x₂, c⟫_ℝ) (g : 1 / 3 < ⟪x₁, x₂⟫_ℝ) :
    10 ^ 7 * dir.real (Joint hB₁ hB₂ hD₁ hD₂) ≤ jointCap (ce r₁ r₂) (ce s₁ s₂) := by
  obtain ⟨n₁, n₂, -, -⟩ := unit_of hB₁ hB₂ hD₁ hD₂
  have hb : Frame b a c := ⟨h.nb, h.na, h.nc, by rw [real_inner_comm]; exact h.ab, h.bc, h.ac⟩
  have N₁ := h.norm_sq x₁
  have N₂ := h.norm_sq x₂
  rw [n₁, z₁] at N₁
  rw [n₂, z₂] at N₂
  have N₁' : ⟪x₁, c⟫_ℝ ^ 2 + ⟪x₁, b⟫_ℝ ^ 2 = 1 := by linarith
  have N₂' : ⟪x₂, c⟫_ℝ ^ 2 + ⟪x₂, a⟫_ℝ ^ 2 = 1 := by linarith
  have pick : ∀ {g₁ g₂ : ℕ → ℕ} {u v w : ℕ}, OkSum g₁ g₂ u v w → ∃ M : ℕ, ∑ i ∈ Finset.range 240, wT g₁ g₂ s₁ s₂ i ≤ M ∧
      ((ce s₁ s₂ = 0 ∧ M = u) ∨ (ce s₁ s₂ = 1 ∧ M = v) ∨ (ce s₁ s₂ = 2 ∧ M = w)) := by
    rintro g₁ g₂ u v w ⟨h1, h2, h3, h4⟩
    rcases hD₁.one_two with hs | hs <;> rcases hD₂.one_two with ht | ht <;> rw [hs, ht]
    exacts [⟨u, h1, by simp [ce]⟩, ⟨v, h2, by simp [ce]⟩, ⟨v, h3, by simp [ce]⟩, ⟨w, h4, by simp [ce]⟩]
  have co : cost r₁ + cost r₂ = 311048 + 79420 * (ce r₁ r₂ : ℕ) ∧ ce r₁ r₂ ≤ 2 := by
    rcases hB₁.one_two with hs | hs <;> rcases hB₂.one_two with ht | ht <;> rw [hs, ht] <;> norm_num [cost, ce]
  obtain ⟨co, e2⟩ := co
  have fin : ∀ {L₁ L₂ : ℝ} {M : ℕ}, 10 ^ 7 * dir.real (Joint hB₁ hB₂ hD₁ hD₂) ≤ (cost r₁ + L₁) / 2 + (cost r₂ + L₂) / 2 + 2 * 10 ^ 7 * (M / 3072000) →
      (311048 + 79420 * (ce r₁ r₂ : ℕ) + L₁ + L₂) / 2 + 2 * 10 ^ 7 * (M / 3072000) ≤ (jointCap (ce r₁ r₂) (ce s₁ s₂) : ℝ) →
      10 ^ 7 * dir.real (Joint hB₁ hB₂ hD₁ hD₂) ≤ jointCap (ce r₁ r₂) (ce s₁ s₂) := by
    intro L₁ L₂ M h1 h2; linarith
  generalize ce r₁ r₂ = e at *
  generalize ce s₁ s₂ = z at *
  rcases le_total ⟪x₁, b⟫_ℝ (1 / 5) with q1 | q1 <;> rcases le_total ⟪x₂, a⟫_ℝ (1 / 5) with q2 | q2
  · obtain ⟨M, hM, hz⟩ := pick sum1717
    refine fin (sectors h hB₁ hB₂ hD₁ hD₂ z₁ z₂ w₁ w₂ c₁ c₂ b₁ b₂ g (small_loss h n₁ z₁ (by linarith) q1 b₁) (small_loss hb n₂ z₂ (by linarith) q2 b₂)
      (thr17 N₁' b₁.le c₁) (thr17 N₂' b₂.le c₂) (by norm_num) (by norm_num) okG17 okG17 hM) ?_
    interval_cases e <;> rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [jointCap]
  · obtain ⟨M, hM, hz⟩ := pick sum1720
    refine fin (sectors h hB₁ hB₂ hD₁ hD₂ z₁ z₂ w₁ w₂ c₁ c₂ b₁ b₂ g (small_loss h n₁ z₁ (by linarith) q1 b₁) (lost_flat hb n₂ z₂)
      (thr17 N₁' b₁.le c₁) (thr20 N₂' b₂.le q2) (by norm_num) (by norm_num) okG17 okG20 hM) ?_
    interval_cases e <;> rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [jointCap]
  · obtain ⟨M, hM, hz⟩ := pick sum2017
    refine fin (sectors h hB₁ hB₂ hD₁ hD₂ z₁ z₂ w₁ w₂ c₁ c₂ b₁ b₂ g (lost_flat h n₁ z₁) (small_loss hb n₂ z₂ (by linarith) q2 b₂)
      (thr20 N₁' b₁.le q1) (thr17 N₂' b₂.le c₂) (by norm_num) (by norm_num) okG20 okG17 hM) ?_
    interval_cases e <;> rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [jointCap]
  · obtain ⟨M, hM, hz⟩ := pick sum2020
    refine fin (sectors h hB₁ hB₂ hD₁ hD₂ z₁ z₂ w₁ w₂ c₁ c₂ b₁ b₂ g (lost_flat h n₁ z₁) (lost_flat hb n₂ z₂)
      (thr20 N₁' b₁.le q1) (thr20 N₂' b₂.le q2) (by norm_num) (by norm_num) okG20 okG20 hM) ?_
    interval_cases e <;> rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [jointCap]

omit h hB₂ z₁ z₂ w₁ w₂ in
/-- **Section 2 of 057m**, formula (2): the overlap of `x` with both `y₁` and `y₂` is at most 0.17. -/
theorem low_overlap {P C : ℝ} (H : LowOverlap P C) (l₁ : |⟪x₁, y₁⟫_ℝ| ≤ 17 / 100) (l₂ : |⟪x₁, y₂⟫_ℝ| ≤ 17 / 100) :
    10 ^ 7 * dir.real (RayWins x₁ B₁ ∩ (RayWins y₁ D₁ ∪ RayWins y₂ D₂)) ≤
      (if r₁ = 1 then P else C) + ((if s₁ = 1 then P else C) + (if s₂ = 1 then P else C)) / 2 := by
  have h1 := H x₁ y₁ r₁ s₁ B₁ D₁ hB₁ hD₁ l₁
  have h2 := H x₁ y₂ r₁ s₂ B₁ D₂ hB₁ hD₂ l₂
  rw [inter_union_distrib_left]
  have := measureReal_union_le (μ := dir) (RayWins x₁ B₁ ∩ RayWins y₁ D₁) (RayWins x₁ B₁ ∩ RayWins y₂ D₂)
  linarith

end

/-- What is needed from the two prices. -/
structure Prices (P C : ℝ) : Prop where
  pp : 2 * P ≤ 900000
  p1 : 3 * P + C ≤ 1846000
  p2 : P + C ≤ 990000
  c1 : 3 * C + P ≤ 1980000
  cc : 2 * C ≤ 1066000
  le : P ≤ C

theorem prices : Prices 387434 528899 := by constructor <;> norm_num

theorem price_le {P C : ℝ} (hP : Prices P C) {r r' s₁ s₂ : ℕ} (hr : r = 1 ∨ r = 2) (hr' : r' = 1 ∨ r' = 2) (h1 : s₁ = 1 ∨ s₁ = 2) (h2 : s₂ = 1 ∨ s₂ = 2) :
    (if r = 1 then P else C) + ((if s₁ = 1 then P else C) + (if s₂ = 1 then P else C)) / 2 ≤ jointCap (ce r r') (ce s₁ s₂) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hP
  rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> norm_num [ce, jointCap] <;> linarith

theorem Bases12.flip {u : E} {r : ℕ} {B : Fin r → E × E} (hB : Bases12 u B) {k : ℝ} (hk : k ^ 2 = 1) : Bases12 (k • u) B ∧ RayWins (k • u) B = RayWins u B := by
  refine ⟨⟨hB.one_two, fun i => ?_⟩, ?_⟩
  · have := frame_flip (hB.frame i) hk (one_pow 2) (one_pow 2); rwa [one_smul, one_smul] at this
  · ext p
    simp only [RayWins, mem_ofPred_eq, inner_smul_right, mul_pow, hk, one_mul]

/-- **The table of section 1** (with the larger numbers `jointCap`): `x₁ ⟂ a`, `x₂ ⟂ b`, `y₁, y₂ ⟂ c`, no `x` on an axis, `|cos (x₁, x₂)| > 1/3`. -/
theorem joint_bound {P C : ℝ} (H : LowOverlap P C) (hP : Prices P C) {a b c x₁ x₂ y₁ y₂ : E} (h : Frame a b c) {r₁ r₂ s₁ s₂ : ℕ} {B₁ : Fin r₁ → E × E}
    {B₂ : Fin r₂ → E × E} {D₁ : Fin s₁ → E × E} {D₂ : Fin s₂ → E × E}
    (hB₁ : Bases12 x₁ B₁) (hB₂ : Bases12 x₂ B₂) (hD₁ : Bases12 y₁ D₁) (hD₂ : Bases12 y₂ D₂)
    (z₁ : ⟪x₁, a⟫_ℝ = 0) (z₂ : ⟪x₂, b⟫_ℝ = 0) (w₁ : ⟪y₁, c⟫_ℝ = 0) (w₂ : ⟪y₂, c⟫_ℝ = 0) (o₁ : ⟪x₁, b⟫_ℝ ≠ 0) (o₂ : ⟪x₂, a⟫_ℝ ≠ 0)
    (g : 1 / 3 < |⟪x₁, x₂⟫_ℝ|) :
    10 ^ 7 * dir.real (RayWins x₁ B₁ ∩ RayWins x₂ B₂ ∩ (RayWins y₁ D₁ ∪ RayWins y₂ D₂)) ≤ jointCap (ce r₁ r₂) (ce s₁ s₂) := by
  -- the signs
  have g0 : ⟪x₁, x₂⟫_ℝ = ⟪x₁, c⟫_ℝ * ⟪x₂, c⟫_ℝ := by have := inner_frame h x₁ x₂; rw [z₁, z₂] at this; linarith
  have c₁ : ⟪x₁, c⟫_ℝ ≠ 0 := fun h0 => by rw [g0, h0, zero_mul, abs_zero] at g; norm_num at g
  have c₂ : ⟪x₂, c⟫_ℝ ≠ 0 := fun h0 => by rw [g0, h0, mul_zero, abs_zero] at g; norm_num at g
  obtain ⟨k₁, hk₁, q₁⟩ := exists_sign c₁
  obtain ⟨k₂, hk₂, q₂⟩ := exists_sign c₂
  obtain ⟨F₁, E₁⟩ := hB₁.flip hk₁
  obtain ⟨F₂, E₂⟩ := hB₂.flip hk₂
  rw [← E₁, ← E₂]
  have Z₁ : ⟪k₁ • x₁, a⟫_ℝ = 0 := by rw [real_inner_smul_left, z₁, mul_zero]
  have Z₂ : ⟪k₂ • x₂, b⟫_ℝ = 0 := by rw [real_inner_smul_left, z₂, mul_zero]
  have k0 : ∀ {k : ℝ}, k ^ 2 = 1 → k ≠ 0 := by rintro k hk rfl; norm_num at hk
  have O₁ : ⟪k₁ • x₁, b⟫_ℝ ≠ 0 := by rw [real_inner_smul_left]; exact mul_ne_zero (k0 hk₁) o₁
  have O₂ : ⟪k₂ • x₂, a⟫_ℝ ≠ 0 := by rw [real_inner_smul_left]; exact mul_ne_zero (k0 hk₂) o₂
  have Q₁ : 0 < ⟪k₁ • x₁, c⟫_ℝ := by rwa [real_inner_smul_left]
  have Q₂ : 0 < ⟪k₂ • x₂, c⟫_ℝ := by rwa [real_inner_smul_left]
  have G : 1 / 3 < ⟪k₁ • x₁, k₂ • x₂⟫_ℝ := by
    have e1 : ⟪k₁ • x₁, k₂ • x₂⟫_ℝ = ⟪k₁ • x₁, c⟫_ℝ * ⟪k₂ • x₂, c⟫_ℝ := by have := inner_frame h (k₁ • x₁) (k₂ • x₂); rw [Z₁, Z₂] at this; linarith
    have e2 : |⟪k₁ • x₁, k₂ • x₂⟫_ℝ| = |⟪x₁, x₂⟫_ℝ| := by
      have ab : ∀ {k : ℝ}, k ^ 2 = 1 → |k| = 1 := fun {k} hk => by rw [← Real.sqrt_sq_eq_abs, hk, Real.sqrt_one]
      rw [real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul, ab hk₁, ab hk₂, one_mul, one_mul]
    rw [← e2, e1, abs_of_pos (mul_pos Q₁ Q₂), ← e1] at g
    exact g
  obtain ⟨l₁, hl₁, R₁⟩ := exists_sign O₁
  obtain ⟨l₂, hl₂, R₂⟩ := exists_sign O₂
  clear E₁ E₂
  generalize k₁ • x₁ = X₁ at *
  generalize k₂ • x₂ = X₂ at *
  have F := frame_flip h hl₂ hl₁ (one_pow 2)
  rw [one_smul] at F
  obtain ⟨-, -, m₁, m₂⟩ := unit_of F₁ F₂ hD₁ hD₂
  have r12 := hB₁.one_two
  -- the overlap of `X` with `y`
  have low : ∀ {X y : E} {v w : E} {l l' : ℝ}, Frame (l' • v) (l • w) c → ⟪X, v⟫_ℝ = 0 → ⟪y, c⟫_ℝ = 0 → ‖y‖ = 1 → 0 < l * ⟪X, w⟫_ℝ → l * ⟪X, w⟫_ℝ ≤ 17 / 100 →
      |⟪X, y⟫_ℝ| ≤ 17 / 100 := by
    intro X y v w l l' hF hX hy ny h0 h1
    have e1 := inner_frame hF X y
    rw [hy, inner_smul_right X v, hX, inner_smul_right X w] at e1
    have e2 : |⟪y, l • w⟫_ℝ| ≤ 1 := by have := abs_real_inner_le_norm y (l • w); rwa [ny, hF.nb, one_mul] at this
    rw [e1, show l' * 0 * ⟪y, l' • v⟫_ℝ + l * ⟪X, w⟫_ℝ * ⟪y, l • w⟫_ℝ + ⟪X, c⟫_ℝ * 0 = (l * ⟪X, w⟫_ℝ) * ⟪y, l • w⟫_ℝ by ring, abs_mul, abs_of_pos h0]
    exact (mul_le_mul_of_nonneg_left e2 h0.le).trans (by linarith)
  have F' : Frame (l₁ • b) (l₂ • a) c := ⟨F.nb, F.na, F.nc, by rw [real_inner_comm]; exact F.ab, F.bc, F.ac⟩
  rcases le_total (l₁ * ⟪X₁, b⟫_ℝ) (17 / 100) with t₁ | t₁
  · refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono (μ := dir) (inter_subset_inter_left _ inter_subset_left) (measure_ne_top _ _)) (by norm_num))
      ((low_overlap F₁ hD₁ hD₂ H (low F Z₁ w₁ m₁ R₁ t₁) (low F Z₁ w₂ m₂ R₁ t₁)).trans (price_le hP hB₁.one_two hB₂.one_two hD₁.one_two hD₂.one_two))
  rcases le_total (l₂ * ⟪X₂, a⟫_ℝ) (17 / 100) with t₂ | t₂
  · refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono (μ := dir) (inter_subset_inter_left _ inter_subset_right) (measure_ne_top _ _)) (by norm_num))
      ((low_overlap F₂ hD₁ hD₂ H (low F' Z₂ w₁ m₁ R₂ t₂) (low F' Z₂ w₂ m₂ R₂ t₂)).trans ?_)
    have : ce r₁ r₂ = ce r₂ r₁ := by unfold ce; omega
    rw [this]
    exact price_le hP hB₂.one_two hB₁.one_two hD₁.one_two hD₂.one_two
  exact high_overlap F F₁ F₂ hD₁ hD₂ (by rw [inner_smul_right, Z₁, mul_zero]) (by rw [inner_smul_right, Z₂, mul_zero]) w₁ w₂
    (by rwa [inner_smul_right]) (by rwa [inner_smul_right]) Q₁ Q₂ G

end FourBlockers
