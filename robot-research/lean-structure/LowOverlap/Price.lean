import LowOverlap.Tables
import LowOverlap.Half

/-!
# The prices, in angles

`one1`, `one2`: a ray in one base with `m` blockers, for all positions; `term_one`: a terminal in one base; `term_two`: a terminal in two bases.
-/

open MeasureTheory Set Real
open scoped InnerProductSpace

namespace LowOverlap

open TriangleRules (E)
open Polygon Mates
open NoFourfold (Win)
open ReflectedRepairs (mass mass_mono mass_union mass_nonneg)
open WeightedWinners (WLoss)
open TurnsHarmonic (F2 jc Pairing)
open MarkedComparisons (pen rew gg)
open VirtualContact (Ev Rest Low low_one low_two)

variable {a b c : E}

/-- `w` wins with the mates at `φ i`, `φ i + 90°` and loses to one of the lines at `θ k`, all factors 1. -/
abbrev WL1 {ι κ : Type} (a b c : E) (φ : ι → ℝ) (θ : κ → ℝ) : Set E := WLoss a b c φ θ fun _ => 1

lemma at_turn (t s : ℝ) : at' (at' b c t) (at' b c (t + π / 2)) s = at' b c (t + s) := by
  unfold at'
  rw [cos_add_pi_div_two, sin_add_pi_div_two, cos_add, sin_add]
  module

lemma at_int (p : E) (t : ℝ) (n : ℤ) : ⟪p, at' b c (t + n * π)⟫_ℝ ^ 2 = ⟪p, at' b c t⟫_ℝ ^ 2 := by
  have : at' b c (t + n * π) = ((-1 : ℝ) ^ n) • at' b c t := by
    unfold at'; rw [cos_add_int_mul_pi, sin_add_int_mul_pi]; module
  rw [this, inner_smul_right, mul_pow]
  rcases Int.even_or_odd n with h | h
  · rw [h.neg_one_zpow]; ring
  · rw [h.neg_one_zpow]; ring

lemma abs_cos_int (t : ℝ) (n : ℤ) : |cos (t + n * π)| = |cos t| := by
  rw [cos_add_int_mul_pi, abs_mul, abs_zpow]; simp

lemma cc_abs (θ : ℝ) : cc θ = 18000 * MarkedComparisons.pn |cos (2 * θ)| + 3000 * jc (|cos (2 * θ)| ^ 2) := by
  unfold cc pen F2; rw [sq_abs]

/-- **Two quarters.** -/
theorem split {κ : Type} [Fintype κ] [DecidableEq κ] (θ : κ → ℝ) : ∃ (K : Finset κ) (τ : κ → ℝ),
    mass (WL1 a b c (fun _ : Fin 1 => 0) θ) ≤ mass (QL a b c K τ) + mass (QL a c (-b) Kᶜ τ) ∧ (∀ k, 0 ≤ τ k ∧ τ k ≤ π / 2) ∧ (∀ k, |cos (2 * τ k)| = |cos (2 * θ k)|) ∧
      ∀ i ∈ K, ∀ j ∈ Kᶜ, |cos (θ i - θ j)| = |sin (τ i - τ j)| := by
  have hp : (0:ℝ) < π / 2 := by positivity
  let n : κ → ℤ := fun k => ⌊θ k / (π / 2)⌋
  let τ : κ → ℝ := fun k => θ k - n k * (π / 2)
  have e : ∀ k, θ k = τ k + n k * (π / 2) := fun k => by simp only [τ]; ring
  have b0 : ∀ k, 0 ≤ τ k ∧ τ k ≤ π / 2 := fun k => by
    have h1 := Int.floor_le (θ k / (π / 2))
    have h2 := Int.lt_floor_add_one (θ k / (π / 2))
    rw [le_div_iff₀ hp] at h1
    rw [div_lt_iff₀ hp] at h2
    constructor
    · simp only [τ, n]; linarith
    · simp only [τ, n]; linarith
  refine ⟨Finset.univ.filter fun k => Even (n k), τ, ?_, b0, fun k => ?_, fun i hi j hj => ?_⟩
  · refine (mass_mono ?_).trans (mass_union _ _)
    rintro p ⟨⟨_, w1, w2⟩, k, hk⟩
    rw [zero_add, at_half] at w2
    rw [at_zero] at w1
    rw [one_pow, one_mul] at hk
    by_cases h : Even (n k)
    · obtain ⟨m, hm⟩ := h
      refine Or.inl ⟨⟨w1, w2⟩, k, by simpa using ⟨m, hm⟩, ?_⟩
      rw [e k, hm, show τ k + ((m + m : ℤ) : ℝ) * (π / 2) = τ k + m * π by push_cast; ring, at_int] at hk
      exact hk
    · have h' := h
      rw [Int.not_even_iff_odd] at h
      obtain ⟨m, hm⟩ := h
      refine Or.inr ⟨⟨w2, by rw [inner_neg_right, neg_sq]; exact w1⟩, k, by simpa using h', ?_⟩
      rw [e k, hm, show τ k + ((2 * m + 1 : ℤ) : ℝ) * (π / 2) = (π / 2 + τ k) + m * π by push_cast; ring, at_int, ← at_turn, at_half,
        show at' b c (π / 2 + π / 2) = -b by rw [show π / 2 + π / 2 = π by ring]; simp [at']] at hk
      exact hk
  · rw [e k, show 2 * (τ k + n k * (π / 2)) = 2 * τ k + n k * π by ring, abs_cos_int]
  · have h1 : Even (n i) := by simpa using hi
    have h2 : Odd (n j) := by simpa using hj
    obtain ⟨m, hm⟩ := h1.sub_odd h2
    have : θ i - θ j = (τ i - τ j + π / 2) + m * π := by
      have h : (n i : ℝ) - n j = 2 * m + 1 := by exact_mod_cast hm
      rw [e i, e j]; linear_combination (π / 2) * h
    rw [this, abs_cos_int, cos_add_pi_div_two, abs_neg]

lemma frame_q (h : Frame a b c) : Frame a c (-b) :=
  ⟨h.na, h.nc, by rw [norm_neg]; exact h.nb, h.ac, by rw [inner_neg_right, h.ab, neg_zero], by rw [inner_neg_right, real_inner_comm, h.bc, neg_zero]⟩

variable {m : ℕ}

/-- One base: the bound with the weight `s` of the additions, by the numbers in the two quarters. -/
theorem quarters {s B1 B2 I : ℝ} (P : Pr s B1 B2 I) (h : Frame a b c) (θ : Fin m → ℝ) :
    ∃ k l, k + l = m ∧ mass (WL1 a b c (fun _ : Fin 1 => 0) θ) + s * ∑ i, cc (θ i) ≤ capQ B1 B2 I k + capQ B1 B2 I l := by
  obtain ⟨K, τ, h1, h2, h3, -⟩ := split (a := a) (b := b) (c := c) θ
  refine ⟨K.card, Kᶜ.card, by rw [Finset.card_add_card_compl, Fintype.card_fin], ?_⟩
  have a1 := quarter P h _ K rfl fun k _ => h2 k
  have a2 := quarter P (frame_q h) _ Kᶜ rfl fun k _ => h2 k
  have : ∑ i, cc (θ i) = ∑ k ∈ K, cc (τ k) + ∑ k ∈ Kᶜ, cc (τ k) := by rw [Finset.sum_add_sum_compl]; exact Finset.sum_congr rfl fun i _ => by rw [cc_abs, cc_abs, h3 i]
  rw [this]; linarith

/-- The bounds for the two weights. -/
def cap1 : ℕ → ℝ
  | 0 => 0 | 1 => 151945 | 2 => 303890 | 3 => 347345 | 4 => 390800 | 5 => 423800 | 6 => 456800 | _ => 0
def cap2 : ℕ → ℝ
  | 0 => 0 | 1 => 148330 | 2 => 296660 | 3 => 373230 | 4 => 449800 | 5 => 508675 | _ => 0

theorem local1 (h : Frame a b c) (hm : m ≤ 6) (θ : Fin m → ℝ) : mass (WL1 a b c (fun _ : Fin 1 => 0) θ) + ∑ i, cc (θ i) ≤ cap1 m := by
  obtain ⟨k, l, e, hle⟩ := quarters pr1 h θ
  rw [one_mul] at hle
  refine hle.trans ?_
  obtain rfl : l = m - k := by omega
  have hk : k ≤ m := by omega
  clear hle e
  interval_cases m <;> interval_cases k <;> norm_num [capQ, cap1]

theorem local2 (h : Frame a b c) (hm : m ≤ 5) (θ : Fin m → ℝ) : mass (WL1 a b c (fun _ : Fin 1 => 0) θ) + 2 * ∑ i, cc (θ i) ≤ cap2 m := by
  obtain ⟨k, l, e, hle⟩ := quarters pr2 h θ
  refine hle.trans ?_
  obtain rfl : l = m - k := by omega
  have hk : k ≤ m := by omega
  clear hle e
  interval_cases m <;> interval_cases k <;> norm_num [capQ, cap2]

/-- **Two blockers, with their turn.** -/
theorem local_pair (h : Frame a b c) (θ : Fin 2 → ℝ) :
    mass (WL1 a b c (fun _ : Fin 1 => 0) θ) + 2 * ∑ i, cc (θ i) - 2 * max 0 (18000 * rew (θ 0) (θ 1) - 11400) ≤ 294230 := by
  have z := le_max_left 0 (18000 * rew (θ 0) (θ 1) - 11400)
  obtain ⟨K, τ, h1, h2, h3, h4⟩ := split (a := a) (b := b) (c := c) θ
  have a1 := quarter pr2 h _ K rfl fun k _ => h2 k
  have a2 := quarter pr2 (frame_q h) _ Kᶜ rfl fun k _ => h2 k
  have e : ∑ i, cc (θ i) = ∑ k ∈ K, cc (τ k) + ∑ k ∈ Kᶜ, cc (τ k) := by rw [Finset.sum_add_sum_compl]; exact Finset.sum_congr rfl fun i _ => by rw [cc_abs, cc_abs, h3 i]
  have ck : K.card + Kᶜ.card = 2 := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  by_cases one : K.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 one
    obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (show ({i} : Finset (Fin 2))ᶜ.card = 1 by omega)
    have ij := h4 i (by simp) j (by rw [hj]; simp)
    have hne : j ≠ i := by have : j ∈ ({i} : Finset (Fin 2))ᶜ := by rw [hj]; simp
                           simpa using this
    have q1 := ql_one (τ := τ) h (h2 i).1 (h2 i).2
    have q2 := ql_one (τ := τ) (frame_q h) (h2 j).1 (h2 j).2
    rw [hj] at h1 e
    rw [Finset.sum_singleton, Finset.sum_singleton] at e
    have t := two_apart (h2 i).1 (h2 i).2 (h2 j).1 (h2 j).2
    have r : rew (θ 0) (θ 1) = max 0 (1 - 2 * |sin (τ i - τ j)|) := by
      rw [← ij]; unfold rew gg
      have : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rw [show θ 1 - θ 0 = -(θ 0 - θ 1) by ring, cos_neg]
    have r2 : max 0 (13200 - 72000 * |sin (τ i - τ j)|) ≤ 2 * max 0 (18000 * rew (θ 0) (θ 1) - 11400) := by
      refine max_le (by linarith) ?_
      have := le_max_right 0 (18000 * rew (θ 0) (θ 1) - 11400)
      have k := le_max_right 0 (1 - 2 * |sin (τ i - τ j)|)
      rw [← r] at k; linarith
    unfold LowOverlap.one2 at t
    rw [e]; linarith
  · have : capQ 148330 224900 58875 K.card + capQ 148330 224900 58875 Kᶜ.card ≤ 224900 := by
      have : (K.card = 0 ∧ Kᶜ.card = 2) ∨ (K.card = 2 ∧ Kᶜ.card = 0) := by omega
      rcases this with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> norm_num [capQ]
    rw [e]; linarith

lemma wl_blocker {ι κ : Type} {φ : ι → ℝ} {θ : κ → ℝ} {p : E} (h : p ∈ WL1 a b c φ θ) : ∃ k, ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c (θ k)⟫_ℝ ^ 2 := by
  obtain ⟨-, k, hk⟩ := h; rw [one_pow, one_mul] at hk; exact ⟨k, hk⟩

/-- **A terminal in one base.** -/
theorem term_one (h : Frame a b c) {L : Set E} (H : Ev a (Win a b c) L) (hm : m ≤ 5) (θ : Fin m → ℝ) (hL : L ⊆ WL1 a b c (fun _ : Fin 1 => 0) θ)
    {y : E} (hy : ‖y‖ = 1) (hc : |⟪a, y⟫_ℝ| ≤ 1 / 3) : ∃ M : Finset (Fin m × Fin m), Pairing M ∧
      mass L + mass (Rest a y (Win a b c) L) + ∑ i, cc (θ i) - ∑ p ∈ M, max 0 (18000 * rew (θ p.1) (θ p.2) - 11400) ≤ 445500 + 44920 * m := by
  have l1 := low_one h
  have mL := mass_mono hL
  have R := ranges H hy h.na hc
  by_cases h2 : m = 2
  · subst h2
    refine ⟨{(0, 1)}, ⟨by simp, by simp⟩, ?_⟩
    rw [Finset.sum_singleton]
    have p := local_pair h θ
    have q := local1 h (by norm_num) θ
    have w := win_below K1 (by norm_num [y1]) (by norm_num [y1]) h
    have u := lose_above K1 h θ fun p hp => wl_blocker (hL hp)
    have z := le_max_left 0 (18000 * rew (θ 0) (θ 1) - 11400)
    rw [Fin.sum_univ_two] at p
    norm_num [cap1, y1] at q w u ⊢
    rcases R with ⟨-, r, -⟩ | ⟨r, -⟩ | ⟨r, -⟩
    · unfold y1 at r; linarith
    · linarith
    · linarith
  · refine ⟨∅, ⟨by simp, by simp⟩, ?_⟩
    rw [Finset.sum_empty, sub_zero]
    have p := local2 h hm θ
    have q := local1 h (by omega) θ
    have := mass_nonneg L
    rcases R with ⟨r, -⟩ | ⟨r, -⟩ | ⟨r, -⟩ <;> interval_cases m <;> first | exact absurd rfl h2 | (norm_num [cap1, cap2] at p q ⊢; linarith)

/-! ### Two bases -/

lemma frame_at (h : Frame a b c) (t : ℝ) : Frame a (at' b c t) (at' b c (t + π / 2)) := h.turn t

/-- A penalty above `3/5` puts the blocker near a mate. -/
lemma near_mate {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π / 2) (hp : 3 / 5 < pen t) :
    10 ^ 7 * (F t + F (π / 2 - t) - 1 / 3) ≤ 100 + 430000 / 1.4142 * (1 - pen t) := by
  have key : ∀ β, 0 ≤ β → β ≤ π / 4 → 3 / 5 < pen β → 10 ^ 7 * (F β + F (π / 2 - β) - 1 / 3) ≤ 100 + 430000 / 1.4142 * (1 - pen β) := fun β a0 a1 hp => by
    have e := MarkedComparisons.pen_eq (θ := β) (by rwa [abs_of_nonneg a0])
    rw [abs_of_nonneg a0] at e
    have t := Real.le_tan a0 (by linarith [pi_pos])
    have hs := sqrt_two_lo
    have t2 : 1.4142 * β ≤ √2 * tan β := mul_le_mul (by linarith) t a0 (sqrt_nonneg 2)
    have e' : pen β = 1 - √2 * tan β := by
      rw [e] at hp ⊢
      exact max_eq_right (by by_contra hn; rw [max_eq_left (by linarith)] at hp; norm_num at hp)
    have b : β ≤ (1 - pen β) / 1.4142 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have := raw_near a0 (b.trans (by rw [div_le_iff₀ (by norm_num)]; linarith))
    refine this.trans ?_
    have : 430000 / 1.4142 * (1 - pen β) = 430000 * ((1 - pen β) / 1.4142) := by ring
    rw [this]; linarith
  rcases le_total t (π / 4) with h | h
  · exact key t h0 h hp
  · have e : pen (π / 2 - t) = pen t := by
      unfold pen; rw [show 2 * (π / 2 - t) = π - 2 * t by ring, cos_pi_sub, abs_neg]
    have := key (π / 2 - t) (by linarith) (by linarith) (by rw [e]; exact hp)
    rw [e, show π / 2 - (π / 2 - t) = t by ring] at this; linarith

/-- One base and one blocker near a mate. -/
lemma single_near (h : Frame a b c) (t : ℝ) (hp : 3 / 5 < pen t) :
    mass (WL1 a b c (fun _ : Fin 1 => 0) (fun _ : Fin 1 => t)) ≤ 100 + 430000 / 1.4142 * (1 - pen t) := by
  obtain ⟨K, τ, h1, h2, h3, -⟩ := split (a := a) (b := b) (c := c) fun _ : Fin 1 => t
  have e : pen (τ 0) = pen t := by unfold pen; rw [h3 0]
  have k := near_mate (h2 0).1 (h2 0).2 (by rw [e]; exact hp)
  rw [e] at k
  refine h1.trans ?_
  by_cases h0 : (0 : Fin 1) ∈ K
  · have k1 : K = {0} := by ext i; rw [Subsingleton.elim i 0]; simp [h0]
    have k2 : Kᶜ = ∅ := by rw [k1]; rfl
    rw [k2, k1, ql_empty, add_zero]; exact (ql_one h (h2 0).1 (h2 0).2).trans k
  · have k1 : K = ∅ := by ext i; rw [Subsingleton.elim i 0]; simp [h0]
    have k2 : Kᶜ = {0} := by rw [k1]; rfl
    rw [k2, k1, ql_empty, zero_add]; exact (ql_one (frame_q h) (h2 0).1 (h2 0).2).trans k

lemma pen_le_one (θ : ℝ) : pen θ ≤ 1 := by
  unfold pen MarkedComparisons.pn; exact max_le zero_le_one (by linarith [sqrt_nonneg (2 * (1 - |cos (2 * θ)|) / (1 + |cos (2 * θ)|))])

/-- The bounds for the losses of a ray in two bases, without shared mates (046f). -/
def cap3 : ℕ → ℝ
  | 0 => 0 | 1 => 234938 | 2 => 469875 | 3 => 562925 | 4 => 622096 | _ => 0

/-- **A terminal in two bases.** -/
theorem term_two (h : Frame a b c) (α : ℝ) {L : Set E}
    (H : Ev a (Win a b c ∪ Win a (at' b c α) (at' b c (α + π / 2))) L) (hm : m ≤ 4) (θ : Fin m → ℝ) (hL : L ⊆ WL1 a b c ![0, α] θ)
    (h3 : mass L ≤ cap3 m) {y : E} (hy : ‖y‖ = 1) (hc : |⟪a, y⟫_ℝ| ≤ 1 / 3) :
      mass L + mass (Rest a y (Win a b c ∪ Win a (at' b c α) (at' b c (α + π / 2))) L) + 18000 * ∑ i, min (pen (θ i)) (pen (θ i - α)) ≤ 571950 + 111135 * m := by
  have h' := frame_at h α
  have l2 := low_two h h'
  have R := ranges H hy h.na hc
  have mL := mass_nonneg L
  have D1 : ∀ i, min (pen (θ i)) (pen (θ i - α)) ≤ 1 := fun i => (min_le_left _ _).trans (pen_le_one _)
  have S1 : ∑ i, min (pen (θ i)) (pen (θ i - α)) ≤ m := by
    refine (Finset.sum_le_sum fun i _ => D1 i).trans ?_; simp
  have w : mass ((Win a b c ∪ Win a (at' b c α) (at' b c (α + π / 2))) \ Cc a y2) ≤ 2 * (10 ^ 7 * (1 / 3) - 10 ^ 7 * (1 - y2) + 4 * 17604) := by
    rw [union_sdiff_distrib]
    have := mass_union (Win a b c \ Cc a y2) (Win a (at' b c α) (at' b c (α + π / 2)) \ Cc a y2)
    have := win_below K2 (by norm_num [y2]) (by norm_num [y2]) h
    have := win_below K2 (by norm_num [y2]) (by norm_num [y2]) h'
    linarith
  have u := lose_above K2 h θ fun p hp => wl_blocker (hL hp)
  by_cases h2 : m = 2
  · subst h2
    norm_num [cap3, y2] at w u h3 S1 ⊢
    unfold y2 at R
    rcases R with ⟨r, -, r'⟩ | ⟨-, r⟩ | ⟨-, r⟩
    · by_cases near : 8 / 5 < min (pen (θ 0)) (pen (θ 0 - α)) + min (pen (θ 1)) (pen (θ 1 - α))
      · -- both blockers near mates in both bases
        have d0 := D1 0
        have d1 := D1 1
        have a0 := min_le_left (pen (θ 0)) (pen (θ 0 - α))
        have a1 := min_le_right (pen (θ 0)) (pen (θ 0 - α))
        have b0 := min_le_left (pen (θ 1)) (pen (θ 1 - α))
        have b1 := min_le_right (pen (θ 1)) (pen (θ 1 - α))
        have s1 := single_near h (θ 0) (by linarith)
        have s2 := single_near h (θ 1) (by linarith)
        have s3 := single_near h' (θ 0 - α) (by linarith)
        have s4 := single_near h' (θ 1 - α) (by linarith)
        have sub : L ⊆ (WL1 a b c (fun _ : Fin 1 => 0) (fun _ : Fin 1 => θ 0) ∪ WL1 a b c (fun _ : Fin 1 => 0) (fun _ : Fin 1 => θ 1)) ∪
            (WL1 a (at' b c α) (at' b c (α + π / 2)) (fun _ : Fin 1 => 0) (fun _ : Fin 1 => θ 0 - α) ∪
              WL1 a (at' b c α) (at' b c (α + π / 2)) (fun _ : Fin 1 => 0) (fun _ : Fin 1 => θ 1 - α)) := by
          intro p hp
          obtain ⟨⟨i, wi⟩, k, hk⟩ := hL hp
          have e : ∀ t, at' (at' b c α) (at' b c (α + π / 2)) t = at' b c (α + t) := fun t => at_turn _ _
          fin_cases i
          · left
            fin_cases k
            · exact Or.inl ⟨⟨0, wi⟩, 0, hk⟩
            · exact Or.inr ⟨⟨0, wi⟩, 0, hk⟩
          · right
            have wi' : p ∈ {p | ∃ i : Fin 1, ⟪p, at' (at' b c α) (at' b c (α + π / 2)) ((fun _ : Fin 1 => (0:ℝ)) i)⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧
                ⟪p, at' (at' b c α) (at' b c (α + π / 2)) ((fun _ : Fin 1 => (0:ℝ)) i + π / 2)⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2} :=
              ⟨0, by rw [e, e]; simpa using wi⟩
            fin_cases k
            · exact Or.inl ⟨wi', 0, by rw [e, show α + (θ 0 - α) = θ 0 by ring]; exact hk⟩
            · exact Or.inr ⟨wi', 0, by rw [e, show α + (θ 1 - α) = θ 1 by ring]; exact hk⟩
        have t := (mass_mono sub).trans ((mass_union _ _).trans (add_le_add (mass_union _ _) (mass_union _ _)))
        have : mass L ≤ 400 + 430000 / 1.4142 * (4 / 5) := by
          norm_num at s1 s2 s3 s4 t ⊢; linarith
        norm_num at this
        linarith
      · have near := not_lt.1 near
        linarith
    · linarith
    · linarith
  · generalize ∑ i, min (pen (θ i)) (pen (θ i - α)) = S at S1 ⊢
    rcases R with ⟨r, -, r'⟩ | ⟨r, r'⟩ | ⟨r, r'⟩ <;> interval_cases m <;> first | exact absurd rfl h2 | (norm_num [cap3] at h3 S1 ⊢; norm_num [y2] at w u; (try unfold y2 at r'); linarith)

end LowOverlap
