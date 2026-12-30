import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Projections in a plane (math-model 006)

`P` is any real inner product space (for the theorem: the plane orthogonal to `v`; its dimension is not
used).  `L i` are the *low* points, one for every touched base, sorted by length, longest first, all of
length at least 1.  Two points *conflict* if their inner product is -1.  From a root `r` one *reaches*
`L j` directly if `⟪r, L j⟫ = |L j|²` (then `L j` is the projection of `r`), and from `L i` likewise.
-/

open scoped InnerProductSpace

namespace StrictOrder

/-! ### Products of cosines -/

/-- `X ≤ cos (S / N) ^ N`: the most that `N` cosines with sum of angles `S` can multiply to. -/
def Bd (N : ℕ) (S X : ℝ) : Prop := 0 ≤ S ∧ S ≤ N * (Real.pi / 2) ∧ X ≤ Real.cos (S / N) ^ N

theorem two_means {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (N : ℕ) :
    a * b ^ N ≤ ((a + N * b) / (N + 1)) ^ (N + 1) := by
  rcases hb.eq_or_lt with rfl | hb
  · rcases N with _ | N
    · simp
    · rw [zero_pow (by omega), mul_zero]; positivity
  have h := one_add_mul_le_pow (a := (a / b - 1) / (N + 1)) (n := N + 1) (by
    have : -1 ≤ a / b - 1 := by have := div_nonneg ha hb.le; linarith
    have h1 : (0:ℝ) < N + 1 := by positivity
    rw [le_div_iff₀ h1]; nlinarith)
  have e1 : 1 + ((N + 1 : ℕ) : ℝ) * ((a / b - 1) / (N + 1)) = a / b := by push_cast; field_simp; ring
  have e2 : 1 + (a / b - 1) / (N + 1) = (a + N * b) / (N + 1) / b := by field_simp; ring
  rw [e1, e2, div_pow, div_le_div_iff₀ hb (by positivity)] at h
  have : a * b ^ N * b ≤ ((a + N * b) / (N + 1)) ^ (N + 1) * b := by
    rw [mul_assoc, ← pow_succ]; exact h
  exact le_of_mul_le_mul_right this hb

theorem Bd.add {N : ℕ} {S X α : ℝ} (h : Bd N S X) (h0 : 0 ≤ α) (h1 : α ≤ Real.pi / 2) :
    Bd (N + 1) (S + α) (X * Real.cos α) := by
  obtain ⟨a, b, c⟩ := h
  have hp := Real.pi_pos
  refine ⟨by linarith, by push_cast; linarith, ?_⟩
  have ca : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  set t := S / N with ht
  have t0 : 0 ≤ t := by positivity
  have t1 : t ≤ Real.pi / 2 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [ht]; positivity
    · rw [ht, div_le_iff₀ (by exact_mod_cast hN)]; linarith
  have tS : S = N * t := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp at b ⊢; linarith
    · rw [ht]; field_simp
  have ct : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith, t1⟩
  have n1 : (0:ℝ) < N + 1 := by positivity
  have w0 : (0:ℝ) ≤ 1 / (N + 1) := by positivity
  have w1 : (0:ℝ) ≤ N / (N + 1) := by positivity
  have w2 : (1:ℝ) / (N + 1) + N / (N + 1) = 1 := by field_simp; ring
  have m1 : α ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, h1⟩
  have m2 : t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, t1⟩
  have conc := strictConcaveOn_cos_Icc.concaveOn.2 m1 m2 w0 w1 w2
  simp only [smul_eq_mul] at conc
  calc X * Real.cos α ≤ Real.cos t ^ N * Real.cos α := mul_le_mul_of_nonneg_right c ca
    _ = Real.cos α * Real.cos t ^ N := mul_comm _ _
    _ ≤ ((Real.cos α + N * Real.cos t) / (N + 1)) ^ (N + 1) := two_means ca ct N
    _ ≤ _ := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have e1 : 1 / ((N:ℝ) + 1) * α + N / (N + 1) * t = (S + α) / ((N + 1 : ℕ) : ℝ) := by
        rw [tS]; push_cast; field_simp; ring
      rw [e1] at conc
      refine le_trans (le_of_eq ?_) conc
      field_simp

theorem Bd.pad {N M : ℕ} {S X : ℝ} (h : Bd N S X) (hM : N ≤ M) : Bd M S X := by
  induction hM with
  | refl => exact h
  | step _ ih => simpa using ih.add le_rfl (by positivity)

/-! ### Reaching -/

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- The low points reached from `r`. -/
inductive Reach {n : ℕ} (L : Fin n → P) (r : P) : Fin n → Prop
  | direct {j : Fin n} : ⟪r, L j⟫_ℝ = ‖L j‖ ^ 2 → Reach L r j
  | step {i j : Fin n} : Reach L r i → ⟪L i, L j⟫_ℝ = ‖L j‖ ^ 2 → Reach L r j

/-- The root and the low points reached from it. -/
def Closed {n : ℕ} (L : Fin n → P) (r p : P) : Prop := p = r ∨ ∃ j, Reach L r j ∧ p = L j

/-- Two members of the closure conflict. -/
def Fails {n : ℕ} (L : Fin n → P) (r : P) : Prop := ∃ p q, Closed L r p ∧ Closed L r q ∧ ⟪p, q⟫_ℝ = -1

/-- The low points are different, of length at least 1, longest first. -/
structure Lows {n : ℕ} (L : Fin n → P) : Prop where
  one : ∀ i, 1 ≤ ‖L i‖
  anti : Antitone fun i => ‖L i‖
  inj : Function.Injective L

section
variable {n : ℕ} {L : Fin n → P} (hL : Lows L) {r : P}
include hL

omit [InnerProductSpace ℝ P] in
theorem Lows.pos (i : Fin n) : 0 < ‖L i‖ := lt_of_lt_of_le one_pos (hL.one i)

/-- A projection step goes forward or is trivial. -/
theorem step_forward {i j : Fin n} (h : ⟪L i, L j⟫_ℝ = ‖L j‖ ^ 2) : i ≤ j := by
  by_contra hij
  push Not at hij
  have h1 : ‖L i‖ ≤ ‖L j‖ := hL.anti hij.le
  have e : ‖L i - L j‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, h]
    nlinarith [norm_nonneg (L i)]
  have : L i - L j = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm e (by positivity)))
  exact hij.ne (hL.inj (sub_eq_zero.1 this)).symm

/-- The last nontrivial step. -/
theorem Reach.last {j : Fin n} (h : Reach L r j) :
    ⟪r, L j⟫_ℝ = ‖L j‖ ^ 2 ∨ ∃ i < j, Reach L r i ∧ ⟪L i, L j⟫_ℝ = ‖L j‖ ^ 2 := by
  induction h with
  | direct h => exact Or.inl h
  | @step i j hi h ih =>
    rcases (step_forward hL h).lt_or_eq with e | rfl
    · exact Or.inr ⟨i, e, hi, h⟩
    · exact ih

/-- A projection does not make longer. -/
theorem proj_le {p : P} {j : Fin n} (h : ⟪p, L j⟫_ℝ = ‖L j‖ ^ 2) : ‖L j‖ ≤ ‖p‖ := by
  have := real_inner_le_norm p (L j)
  rw [h, sq] at this
  exact le_of_mul_le_mul_right this (hL.pos j)

theorem Reach.le {j : Fin n} (h : Reach L r j) : ‖L j‖ ≤ ‖r‖ := by
  induction h with
  | direct h => exact proj_le hL h
  | step _ h ih => exact (proj_le hL h).trans ih

/-- `p` is `r` (place 0) or the reached low point `j` (place `j + 1`). -/
def At (L : Fin n → P) (r p : P) (m : ℕ) : Prop := (p = r ∧ m = 0) ∨ ∃ j, Reach L r j ∧ p = L j ∧ m = j.val + 1

omit hL in
theorem Closed.at {p : P} (h : Closed L r p) : ∃ m ≤ n, At L r p m := by
  rcases h with h | ⟨j, hj, h⟩
  · exact ⟨0, Nat.zero_le _, Or.inl ⟨h, rfl⟩⟩
  · exact ⟨j.val + 1, j.isLt, Or.inr ⟨j, hj, h, rfl⟩⟩

theorem At.pred {p : P} {M : ℕ} (h : At L r p (M + 1)) : ∃ j : Fin n, j.val = M ∧ Reach L r j ∧ p = L j ∧
    ∃ q m, m ≤ M ∧ At L r q m ∧ ⟪q, p⟫_ℝ = ‖p‖ ^ 2 := by
  rcases h with ⟨-, h⟩ | ⟨j, hj, rfl, h⟩
  · omega
  · refine ⟨j, by omega, hj, rfl, ?_⟩
    rcases hj.last hL with h1 | ⟨i, hi, hr, h1⟩
    · exact ⟨r, 0, by omega, Or.inl ⟨rfl, rfl⟩, h1⟩
    · exact ⟨L i, i.val + 1, by have : i.val < j.val := hi; omega, Or.inr ⟨i, hr, rfl, rfl⟩, h1⟩

open Classical in
/-- The number of reached low points among the first `M`. -/
noncomputable def cnt (L : Fin n → P) (r : P) (M : ℕ) : ℕ := (Finset.univ.filter fun j : Fin n => Reach L r j ∧ j.val < M).card

omit hL in
theorem cnt_mono {M M' : ℕ} (h : M ≤ M') : cnt L r M ≤ cnt L r M' :=
  Finset.card_le_card fun j hj => by
    simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.1, by omega⟩

omit hL in
theorem cnt_succ {j : Fin n} (hj : Reach L r j) : cnt L r j.val + 1 ≤ cnt L r (j.val + 1) := by
  classical
  unfold cnt
  rw [← Finset.card_insert_of_notMem (a := j) (by simp)]
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  rcases hi with rfl | hi
  · exact ⟨hj, by omega⟩
  · exact ⟨hi.1, by omega⟩

theorem angle_step {p q : P} {j : Fin n} (hp : ⟪p, L j⟫_ℝ = ‖L j‖ ^ 2) {N : ℕ} {S : ℝ} (hr : r ≠ 0)
    (hb : Bd N S (‖p‖ * ‖q‖ / ‖r‖ ^ 2)) (hS : InnerProductGeometry.angle p q ≤ S) :
    ∃ S', InnerProductGeometry.angle (L j) q ≤ S' ∧ Bd (N + 1) S' (‖L j‖ * ‖q‖ / ‖r‖ ^ 2) := by
  have hj := hL.pos j
  have hp0 : 0 < ‖p‖ := hj.trans_le (proj_le hL hp)
  have hr0 := norm_pos_iff.2 hr
  have c : Real.cos (InnerProductGeometry.angle p (L j)) = ‖L j‖ / ‖p‖ := by
    rw [InnerProductGeometry.cos_angle, hp]; field_simp
  have a1 : InnerProductGeometry.angle p (L j) ≤ Real.pi / 2 := by
    by_contra h
    push Not at h
    have := Real.cos_neg_of_pi_div_two_lt_of_lt h (by linarith [InnerProductGeometry.angle_le_pi p (L j), Real.pi_pos])
    rw [c] at this
    exact absurd this (not_lt.2 (by positivity))
  refine ⟨S + InnerProductGeometry.angle p (L j), ?_, ?_⟩
  · have := InnerProductGeometry.angle_le_angle_add_angle (L j) p q
    rw [InnerProductGeometry.angle_comm (L j) p] at this
    linarith
  · have := hb.add (InnerProductGeometry.angle_nonneg p (L j)) a1
    rw [c] at this
    convert this using 1
    field_simp

/-- Two members of the closure: their angle and lengths. -/
theorem pair_bound (hr : r ≠ 0) (M : ℕ) : ∀ p q m m', m ≤ M → m' ≤ M → At L r p m → At L r q m' →
    ∃ S, InnerProductGeometry.angle p q ≤ S ∧ Bd (cnt L r M) S (‖p‖ * ‖q‖ / ‖r‖ ^ 2) := by
  have hr0 := norm_pos_iff.2 hr
  have same : ∀ p : P, p ≠ 0 → ‖p‖ ≤ ‖r‖ → ∀ N, ∃ S, InnerProductGeometry.angle p p ≤ S ∧
      Bd N S (‖p‖ * ‖p‖ / ‖r‖ ^ 2) := by
    intro p hp hle N
    refine ⟨0, (InnerProductGeometry.angle_self hp).le, Bd.pad (N := 0) ⟨le_rfl, by simp, ?_⟩ (Nat.zero_le _)⟩
    rw [pow_zero, div_le_one (by positivity)]
    nlinarith [norm_nonneg p]
  induction M with
  | zero =>
    intro p q m m' hm hm' hp hq
    rcases hp with ⟨rfl, -⟩ | ⟨j, -, -, h⟩
    · rcases hq with ⟨rfl, -⟩ | ⟨j, -, -, h⟩
      · exact same _ hr le_rfl _
      · omega
    · omega
  | succ M ih =>
    intro p q m m' hm hm' hp hq
    rcases Nat.lt_or_ge M m with h | h
    · obtain rfl : m = M + 1 := by omega
      obtain ⟨j, hj, hR, rfl, p', k, hk, hp', hs⟩ := hp.pred hL
      rcases Nat.lt_or_ge M m' with h' | h'
      · obtain rfl : m' = M + 1 := by omega
        obtain ⟨j', hj', hR', rfl, -⟩ := hq.pred hL
        obtain rfl : j = j' := Fin.ext (by omega)
        exact same _ (norm_pos_iff.1 (hL.pos j)) (hR.le hL) _
      · obtain ⟨S, h1, h2⟩ := ih p' q k m' hk h' hp' hq
        obtain ⟨S', h3, h4⟩ := angle_step hL hs hr h2 h1
        exact ⟨S', h3, h4.pad (by have := cnt_succ hR; rw [hj] at this; exact this)⟩
    · rcases Nat.lt_or_ge M m' with h' | h'
      · obtain rfl : m' = M + 1 := by omega
        obtain ⟨j, hj, hR, rfl, q', k, hk, hq', hs⟩ := hq.pred hL
        obtain ⟨S, h1, h2⟩ := ih q' p k m hk h hq' hp
        obtain ⟨S', h3, h4⟩ := angle_step hL hs hr h2 h1
        refine ⟨S', by rw [InnerProductGeometry.angle_comm]; exact h3, ?_⟩
        rw [mul_comm ‖p‖]
        exact h4.pad (by have := cnt_succ hR; rw [hj] at this; exact this)
      · obtain ⟨S, h1, h2⟩ := ih p q m m' h h' hp hq
        exact ⟨S, h1, h2.pad (cnt_mono (by omega))⟩

/-- **The chain bound.**  If the closure of `r` has a conflict and at most `k` low points are reached, then
`1 ≤ |r|² cos(π / (k+1)) ^ (k+1)`. -/
theorem chain_bound (hr : r ≠ 0) (hf : Fails L r) {k : ℕ} (hk : cnt L r n ≤ k) :
    1 ≤ ‖r‖ ^ 2 * Real.cos (Real.pi / (k + 1)) ^ (k + 1) := by
  obtain ⟨p, q, hp, hq, h⟩ := hf
  obtain ⟨m, hm, hp⟩ := hp.at
  obtain ⟨m', hm', hq⟩ := hq.at
  obtain ⟨S, h1, h2⟩ := pair_bound hL hr n p q m m' hm hm' hp hq
  have hr0 := norm_pos_iff.2 hr
  set θ := InnerProductGeometry.angle p q with hθ
  have hc := InnerProductGeometry.cos_angle_mul_norm_mul_norm p q
  rw [h, ← hθ] at hc
  have pq : 0 < ‖p‖ * ‖q‖ := by
    rcases (by positivity : 0 ≤ ‖p‖ * ‖q‖).eq_or_lt with e | e
    · rw [← e] at hc; norm_num at hc
    · exact e
  have cn : Real.cos θ < 0 := by
    by_contra h; push Not at h; nlinarith
  have hθ2 : Real.pi / 2 ≤ θ := by
    by_contra h
    push Not at h
    have := Real.cos_nonneg_of_mem_Icc (x := θ) ⟨by
      have := InnerProductGeometry.angle_nonneg p q; have := Real.pi_pos; linarith, h.le⟩
    linarith
  have hθπ : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi p q
  have h3 := ((h2.pad hk).add (α := Real.pi - θ) (by linarith) (by linarith))
  obtain ⟨-, h4, h5⟩ := h3
  rw [Real.cos_pi_sub, show ‖p‖ * ‖q‖ / ‖r‖ ^ 2 * -Real.cos θ = 1 / ‖r‖ ^ 2 by
    rw [div_mul_eq_mul_div]; congr 1; linarith, div_le_iff₀ (by positivity)] at h5
  rw [mul_comm]
  refine h5.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hpi := Real.pi_pos
  have kp : (0:ℝ) < k + 1 := by positivity
  push_cast at h4 ⊢
  have b1 : (S + (Real.pi - θ)) / (k + 1) ≤ Real.pi / 2 := by rw [div_le_iff₀ kp]; linarith
  have b2 : Real.pi / (k + 1) ≤ (S + (Real.pi - θ)) / (k + 1) := by gcongr; linarith
  have b0 : 0 ≤ Real.pi / ((k:ℝ) + 1) := by positivity
  exact pow_le_pow_left₀ (Real.cos_nonneg_of_mem_Icc ⟨by linarith, b1⟩)
    (Real.cos_le_cos_of_nonneg_of_le_pi b0 (by linarith) b2) _

end

end StrictOrder
