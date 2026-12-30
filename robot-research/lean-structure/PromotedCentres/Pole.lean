import PromotedCentres.Statement
import CentreDegrees.Rules

/-!
# From rays to the frame of a pole

`priv_loss`: a private ray and any of its blockers; `centre_loss`: a ray in two bases.
-/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical TriangleRules

namespace PromotedCentres

open TakeOver (share Position)
open SharedWinner StarBases PatternRule Polygon Mates
open WeightedWinners (cosq quart frame_of coords)

section
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

/-- `v` wins a base with the weights `ρ`, and one of the `u k`, with its strength multiplied by `s k`, beats it. -/
def Hit {κ : Type} (T : Finset (Finset V)) (x : V → E) (ρ : V → ℝ) (v : V) (u : κ → V) (s : κ → ℝ) : Set E :=
  {p | (∃ t ∈ T, WinsW ρ x p t v) ∧ ∃ k, share p (x v) < s k ^ 2 * share p (x (u k))}

variable (hx : Position G x)
include hx

/-- **A private ray `v`** in the base `v, e, f`; `v` and `f` have the weight 1.  All blockers get azimuths between 0 and
180 degrees, counted from `e`; those with `ε · quart ≥ 0` lie in the first quarter, the others in the second. -/
theorem priv_loss {κ : Type} {ρ : V → ℝ} {v e f : V} (ht : ({v, e, f} : Finset V) ∈ T) (hv : ¬Shared T v)
    (h1 : G.Adj v e) (h2 : G.Adj v f) (h3 : G.Adj e f) (r1 : ρ v = 1) (r2 : ρ f = 1) (u : κ → V)
    (hu : ∀ k, G.Adj v (u k)) (s : κ → ℝ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ (a b c : E) (θ : κ → ℝ), Frame a b c ∧
      (∀ k, 0 ≤ θ k ∧ θ k ≤ Real.pi ∧ (0 ≤ ε * quart x e f (u k) → θ k ≤ Real.pi / 2) ∧
        (ε * quart x e f (u k) < 0 → Real.pi / 2 ≤ θ k) ∧ Real.cos (θ k) ^ 2 = cosq (x (u k)) (x e)) ∧
      Hit T x ρ v u s ⊆ Loss a b c (ρ e) 1 (fun _ : Fin 1 => 0) θ s := by
  have fr := frame_of hx h1 h2 h3
  have n := hx.ne_zero
  have e2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have aε : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> norm_num
  have fr' : Frame (un (x v)) (un (x e)) (ε • un (x f)) := ⟨fr.na, fr.nb, by rw [norm_smul, aε, fr.nc, one_mul], fr.ab,
    by rw [inner_smul_right, fr.ac, mul_zero], by rw [inner_smul_right, fr.bc, mul_zero]⟩
  have one : ∀ k, ∃ θ : ℝ, (0 ≤ θ ∧ θ ≤ Real.pi ∧ (0 ≤ ε * quart x e f (u k) → θ ≤ Real.pi / 2) ∧
        (ε * quart x e f (u k) < 0 → Real.pi / 2 ≤ θ) ∧ Real.cos θ ^ 2 = cosq (x (u k)) (x e)) ∧
        ∀ p, share p (x (u k)) = ⟪p, at' (un (x e)) (ε • un (x f)) θ⟫_ℝ ^ 2 := by
    intro k
    obtain ⟨c1, c2⟩ := coords hx h1 h2 h3 (hu k)
    rw [← WeightedWinners.cosq_un]
    unfold quart
    generalize ⟪un (x (u k)), un (x e)⟫_ℝ = C at *
    generalize ⟪un (x (u k)), un (x f)⟫_ℝ = S at *
    have C1 : |C| ≤ 1 := by rw [abs_le_one_iff_mul_self_le_one]; nlinarith
    have C0 := abs_nonneg C
    have sh : ∀ p, share p (x (u k)) = (C * ⟪p, un (x e)⟫_ℝ + S * ⟪p, un (x f)⟫_ℝ) ^ 2 := fun p => by
      rw [share_un p (n _), c1, inner_add_right, inner_smul_right, inner_smul_right]
    have sn : √(1 - |C| ^ 2) = |ε * S| := by
      rw [sq_abs, show 1 - C ^ 2 = (ε * S) ^ 2 by rw [mul_pow, e2]; linarith, Real.sqrt_sq_eq_abs]
    have t1 := Real.arccos_nonneg |C|
    have t2 := Real.arccos_le_pi_div_two.2 C0
    have m : |C| * |ε * S| = |ε * (C * S)| := by rw [← abs_mul]; congr 1; ring
    have q1 : |C| ^ 2 = C ^ 2 := sq_abs C
    have q2 : |ε * S| ^ 2 = S ^ 2 := by rw [sq_abs, mul_pow, e2, one_mul]
    by_cases hq : 0 ≤ ε * (C * S)
    · refine ⟨Real.arccos |C|, ⟨t1, by linarith [Real.pi_pos], fun _ => t2, fun h => absurd h (not_lt.2 hq), ?_⟩, fun p => ?_⟩
      · rw [Real.cos_arccos (by linarith) C1, sq_abs]
      · rw [sh, inner_at, inner_smul_right, Real.cos_arccos (by linarith) C1, Real.sin_arccos, sn]
        rw [abs_of_nonneg hq] at m
        generalize ⟪p, un (x e)⟫_ℝ = X
        generalize ⟪p, un (x f)⟫_ℝ = Y
        have : (|C| * X + |ε * S| * (ε * Y)) ^ 2 = |C| ^ 2 * X ^ 2 + 2 * (|C| * |ε * S|) * ε * X * Y + |ε * S| ^ 2 * ε ^ 2 * Y ^ 2 := by ring
        rw [this, m, q1, q2, e2]; linear_combination (-2 * C * S * X * Y) * e2
    · refine ⟨Real.pi - Real.arccos |C|, ⟨by linarith, by linarith, fun h => absurd h hq, fun _ => by linarith, ?_⟩, fun p => ?_⟩
      · rw [Real.cos_pi_sub, neg_sq, Real.cos_arccos (by linarith) C1, sq_abs]
      · rw [sh, inner_at, inner_smul_right, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_arccos (by linarith) C1,
          Real.sin_arccos, sn]
        rw [abs_of_neg (not_le.1 hq)] at m
        generalize ⟪p, un (x e)⟫_ℝ = X
        generalize ⟪p, un (x f)⟫_ℝ = Y
        have : (-|C| * X + |ε * S| * (ε * Y)) ^ 2 = |C| ^ 2 * X ^ 2 - 2 * (|C| * |ε * S|) * ε * X * Y + |ε * S| ^ 2 * ε ^ 2 * Y ^ 2 := by ring
        rw [this, m, q1, q2, e2]; linear_combination (-2 * C * S * X * Y) * e2
  choose θ h h' using one
  refine ⟨_, _, _, θ, fr', h, ?_⟩
  rintro p ⟨⟨t, htT, hw⟩, k, hk⟩
  obtain rfl := eq_of_not_shared hv htT ht hw.1 (by simp)
  have a1 := hw.2 e (by simp) h1.ne'
  have a2 := hw.2 f (by simp) h2.ne'
  rw [r1, one_pow, one_mul, share_un p (n _), share_un p (n _)] at a1
  rw [r1, r2, one_pow, one_mul, one_mul, share_un p (n _), share_un p (n _)] at a2
  rw [share_un p (n v), h'] at hk
  refine ⟨⟨0, ?_, ?_⟩, k, hk⟩
  · simpa [at'] using a1
  · simpa [at', inner_smul_right, mul_pow, e2] using a2

/-- **A ray in two bases** whose mates have the weight 1; its own weight is `1 / r`. -/
theorem centre_loss (hc : ∀ t ∈ T, G.IsNClique 3 t) {κ : Type} {ρ : V → ℝ} {v : V} (h2 : (basesAt T v).card = 2)
    {r : ℝ} (r0 : 0 < r) (r1 : ρ v = r⁻¹) (r2 : ∀ t ∈ T, v ∈ t → ∀ w ∈ t, w ≠ v → ρ w = 1) (u : κ → V)
    (hu : ∀ k, G.Adj v (u k)) (s : κ → ℝ) :
    ∃ (a b c : E) (φ : Fin 2 → ℝ) (θ : κ → ℝ), Frame a b c ∧ Hit T x ρ v u s ⊆ Loss a b c r r φ θ s := by
  obtain ⟨t₀, ht₀⟩ := Finset.card_pos.1 (by omega : 0 < (basesAt T v).card)
  obtain ⟨hT₀, hv₀⟩ := mem_basesAt.1 ht₀
  obtain ⟨q, w, hq, hr, hqr, -⟩ := TakeOver.others (hc t₀ hT₀) hv₀
  have n := hx.ne_zero
  have fr := frame_of hx hq hr hqr
  have pole : ∀ w, G.Adj v w → ⟪un (x v), x w⟫_ℝ = 0 := by
    intro w hw
    rw [un, real_inner_smul_left, hx.orth _ _ hw, mul_zero]
  have rs : ∀ y z : ℝ, y < r⁻¹ ^ 2 * z → r ^ 2 * y < z := fun y z h => by
    have := mul_lt_mul_of_pos_left h (pow_pos r0 2)
    rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ r0.ne', one_pow, one_mul] at this
  have base : ∀ t : {t // t ∈ basesAt T v}, ∃ φ : ℝ, ∀ p, WinsW ρ x p t.1 v →
      r ^ 2 * ⟪p, at' (un (x q)) (un (x w)) φ⟫_ℝ ^ 2 < share p (x v) ∧
      r ^ 2 * ⟪p, at' (un (x q)) (un (x w)) (φ + Real.pi / 2)⟫_ℝ ^ 2 < share p (x v) := by
    rintro ⟨t, ht⟩
    obtain ⟨hT, hv⟩ := mem_basesAt.1 ht
    obtain ⟨e, f, he, hf, hef, rfl⟩ := TakeOver.others (hc t hT) hv
    obtain ⟨φ, h1, h2⟩ := azimuth_two fr (n e) (n f) (pole e he) (pole f hf) (hx.orth _ _ hef)
    refine ⟨φ, fun p hp => ?_⟩
    rw [← h1, ← h2]
    have a1 := hp.2 e (by simp) he.ne'
    have a2 := hp.2 f (by simp) hf.ne'
    rw [r1, r2 _ hT hv e (by simp) he.ne', one_pow, one_mul] at a1
    rw [r1, r2 _ hT hv f (by simp) hf.ne', one_pow, one_mul] at a2
    exact ⟨rs _ _ a1, rs _ _ a2⟩
  choose φ hφ using base
  have nb : ∀ k, ∃ θ : ℝ, ∀ p, share p (x (u k)) = ⟪p, at' (un (x q)) (un (x w)) θ⟫_ℝ ^ 2 :=
    fun k => azimuth fr (n _) (pole _ (hu k))
  choose θ hθ using nb
  let e : Fin 2 ≃ {t // t ∈ basesAt T v} := (Finset.equivFinOfCardEq h2).symm
  refine ⟨_, _, _, fun i => φ (e i), θ, fr, fun p hp => ?_⟩
  obtain ⟨⟨t, ht, hw⟩, k, hk⟩ := hp
  have h1 := hφ ⟨t, mem_basesAt.2 ⟨ht, hw.1⟩⟩ p hw
  have h1 := And.intro (h1.1.trans_eq (share_un p (n v))) (h1.2.trans_eq (share_un p (n v)))
  rw [share_un p (n v), hθ k p] at hk
  exact ⟨⟨e.symm ⟨t, mem_basesAt.2 ⟨ht, hw.1⟩⟩, by simpa using h1⟩, k, hk⟩

end

/-- The event with other names for the blockers. -/
lemma loss_one {κ : Type} (a b c : E) (Φ : Fin 1 → ℝ) (Θ : κ → ℝ) :
    Loss a b c 1 1 Φ Θ (fun _ => 1) = WeightedWinners.WLoss a b c Φ Θ fun _ => 1 := by
  ext p; simp only [Loss, WeightedWinners.WLoss, mem_ofPred_eq, one_pow, one_mul]

end PromotedCentres
