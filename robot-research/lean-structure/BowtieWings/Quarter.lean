import BowtieWings.Simplex
import BowtieWings.Gap
import TwoStars.Numbers

/-!
# One quarter of a private ray

`a` a private ray, `z` the shared ray of its base, `d` the third ray; `z, b, b'` the other base of `z`.  With
`X, Y, Z` the coordinates of a direction along `a, z, d`, the strengths of `b, b'` are
`|cos s X - ε sin s Z|`, `|sin s X + ε cos s Z|`, `s` the angle between the two bases about `z`, `ε = ±1`.
`Stay`: `a` wins its base, is beaten by one of the lines at the angles `J`, and `z` does not win its other base.
`quarter`: the bound for the quarter `Y Z > 0`.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace BowtieWings

open TriangleRules (E)
open StarBases Polygon Mates

/-- The price of the first extra neighbour of a private ray in one quarter. -/
noncomputable def pA : ℝ := 0.0155524
/-- The price of each further one. -/
noncomputable def pB : ℝ := 0.002624

/-- `z` wins its other base: both of its other rays are weaker. -/
def Up (s ε : ℝ) (a z d p : E) : Prop :=
  (Real.cos s * ⟪p, a⟫_ℝ - ε * Real.sin s * ⟪p, d⟫_ℝ) ^ 2 < ⟪p, z⟫_ℝ ^ 2 ∧
    (Real.sin s * ⟪p, a⟫_ℝ + ε * Real.cos s * ⟪p, d⟫_ℝ) ^ 2 < ⟪p, z⟫_ℝ ^ 2

/-- Won, beaten by one of the lines `J`, and kept: `z` does not win its other base. -/
def Stay (s ε : ℝ) (a z d : E) (J : Finset ℝ) : Set E :=
  {p | (⟪p, z⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, d⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) ∧
    (∃ θ ∈ J, ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' z d θ⟫_ℝ ^ 2) ∧ ¬Up s ε a z d p}

/-- Won, beaten by the line at `θ`, and suppressed, in the quarter `Y Z > 0`. -/
def Supp (s ε : ℝ) (a z d : E) (θ : ℝ) : Set E :=
  {p | 0 < ⟪p, z⟫_ℝ * ⟪p, d⟫_ℝ ∧ (⟪p, z⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, d⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) ∧
    ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' z d θ⟫_ℝ ^ 2 ∧ Up s ε a z d p}

lemma measurable_Supp (s ε : ℝ) (a z d : E) (θ : ℝ) : MeasurableSet (Supp s ε a z d θ) := by
  unfold Supp Up
  simp only [ofPred_and]
  exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter (((measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))).inter ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
    ((measurableSet_lt (by fun_prop) (by fun_prop)).inter (measurableSet_lt (by fun_prop) (by fun_prop)))))

/-! ### The suppressed triangle -/

/-- A corner that is suppressed and beaten at the angles `s` and `θ`. -/
structure Corner (s θ y t : ℝ) : Prop where
  y0 : 0 < y
  y1 : y < 1
  t0 : 0 < t
  t1 : t < 1
  b1 : |Real.cos s - Real.sin s * t| < y
  b2 : |Real.sin s + Real.cos s * t| < y
  beat : 1 < Real.cos θ * y + Real.sin θ * t

/-- **The share of the suppressed triangle.** -/
theorem supp_ge {a z d : E} (h : Frame a z d) {s ε θ : ℝ} (hε : ε = 1 ∨ ε = -1) {y t : Fin 3 → ℝ}
    (hc : ∀ i, Corner s θ (y i) (t i)) :
    |(y 1 - y 0) * (t 2 - t 0) - (y 2 - y 0) * (t 1 - t 0)| /
      (4 * Real.pi * ∏ i, √(1 + y i ^ 2 + t i ^ 2)) ≤ sh (Supp s ε a z d θ) := by
  have hπ := Real.pi_pos
  have e2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h' : Frame (ε • a) z d := by
    refine ⟨?_, h.nb, h.nc, ?_, ?_, h.bc⟩
    · rw [norm_smul, h.na]; rcases hε with rfl | rfl <;> norm_num
    · rw [inner_smul_left, h.ab]; simp
    · rw [inner_smul_left, h.ac]; simp
  set A : Set E := {p | p ∈ Supp s ε a z d θ ∧ 0 < ⟪p, ε • a⟫_ℝ} with hA
  have one : sh A + sh {p | -p ∈ A} ≤ sh (Supp s ε a z d θ) := by
    have mA : MeasurableSet A := (measurable_Supp s ε a z d θ).inter
      (measurableSet_lt (f := fun _ => (0:ℝ)) (g := fun p : E => ⟪p, ε • a⟫_ℝ) (by fun_prop) (by fun_prop))
    have mA' : MeasurableSet {p : E | -p ∈ A} := measurable_neg mA
    rw [← sh_union _ mA']
    · refine sh_mono ?_
      rintro p (hp | hp)
      · exact hp.1
      · have := hp.1
        simp only [Supp, Up, mem_ofPred_eq, inner_neg_left, neg_sq, mul_neg] at this ⊢
        refine ⟨by linarith [this.1], this.2.1, this.2.2.1, ?_, ?_⟩
        · have := this.2.2.2.1; nlinarith
        · have := this.2.2.2.2; nlinarith
    · refine disjoint_left.2 fun p h1 h2 => ?_
      have := h1.2; have := h2.2
      rw [inner_neg_left] at this; linarith
  rw [sh_neg] at one
  have key := simplex_share h' y t (A := A) (by
    intro r hr
    set p := ∑ i, r i • pt (ε • a) z d (y i) (t i) with hp
    have aa := inner_self_one h'.na
    have zz := inner_self_one h.nb
    have dd := inner_self_one h.nc
    have za : ⟪z, ε • a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h'.ab
    have da : ⟪d, ε • a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h'.ac
    have dz : ⟪d, z⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.bc
    have eX : ⟪p, ε • a⟫_ℝ = ∑ i, r i := by
      rw [hp, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [pt, inner_add_left, real_inner_smul_left]
      simp only [real_inner_smul_left] at aa
      rw [aa, za, da]; ring
    have eY : ⟪p, z⟫_ℝ = ∑ i, r i * y i := by
      rw [hp, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := h'.ab
      simp only [pt, inner_add_left, real_inner_smul_left] at this ⊢
      rw [this, zz, dz]; ring
    have eZ : ⟪p, d⟫_ℝ = ∑ i, r i * t i := by
      rw [hp, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := h'.ac
      simp only [pt, inner_add_left, real_inner_smul_left] at this ⊢
      rw [this, h.bc, dd]; ring
    have xa : ⟪p, a⟫_ℝ = ε * ⟪p, ε • a⟫_ℝ := by rw [inner_smul_right, ← mul_assoc, e2, one_mul]
    have lt : ∀ {g k : Fin 3 → ℝ}, (∀ i, g i < k i) → ∑ i, r i * g i < ∑ i, r i * k i := fun hg =>
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => mul_lt_mul_of_pos_left (hg i) (hr i)
    have X0 : 0 < ∑ i, r i := Finset.sum_pos (fun i _ => hr i) Finset.univ_nonempty
    have Y0 : 0 < ∑ i, r i * y i := Finset.sum_pos (fun i _ => mul_pos (hr i) (hc i).y0) Finset.univ_nonempty
    have Z0 : 0 < ∑ i, r i * t i := Finset.sum_pos (fun i _ => mul_pos (hr i) (hc i).t0) Finset.univ_nonempty
    have Y1 : ∑ i, r i * y i < ∑ i, r i := by simpa using lt (k := fun _ => 1) fun i => (hc i).y1
    have Z1 : ∑ i, r i * t i < ∑ i, r i := by simpa using lt (k := fun _ => 1) fun i => (hc i).t1
    have B := lt (g := fun _ => 1) fun i => (hc i).beat
    have P1 := lt fun i => (abs_lt.1 (hc i).b1).1
    have P2 := lt fun i => (abs_lt.1 (hc i).b1).2
    have Q1 := lt fun i => (abs_lt.1 (hc i).b2).1
    have Q2 := lt fun i => (abs_lt.1 (hc i).b2).2
    simp only [Fin.sum_univ_three] at eX eY eZ X0 Y0 Z0 Y1 Z1 B P1 P2 Q1 Q2
    refine ⟨⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    · rw [eY, eZ]; exact mul_pos Y0 Z0
    · rw [xa, mul_pow, sq ε, e2, one_mul, eX, eY]; exact pow_lt_pow_left₀ Y1 Y0.le two_ne_zero
    · rw [xa, mul_pow, sq ε, e2, one_mul, eX, eZ]; exact pow_lt_pow_left₀ Z1 Z0.le two_ne_zero
    · rw [xa, mul_pow, sq ε, e2, one_mul, inner_at, eX, eY, eZ]
      exact pow_lt_pow_left₀ (by linarith) X0.le two_ne_zero
    · rw [xa, show Real.cos s * (ε * ⟪p, ε • a⟫_ℝ) - ε * Real.sin s * ⟪p, d⟫_ℝ =
        ε * (Real.cos s * ⟪p, ε • a⟫_ℝ - Real.sin s * ⟪p, d⟫_ℝ) by ring, mul_pow, sq ε, e2, one_mul, eX, eY, eZ]
      exact sq_lt_sq' (by linarith) (by linarith)
    · rw [xa, show Real.sin s * (ε * ⟪p, ε • a⟫_ℝ) + ε * Real.cos s * ⟪p, d⟫_ℝ =
        ε * (Real.sin s * ⟪p, ε • a⟫_ℝ + Real.cos s * ⟪p, d⟫_ℝ) by ring, mul_pow, sq ε, e2, one_mul, eX, eY, eZ]
      exact sq_lt_sq' (by linarith) (by linarith)
    · rw [eX]; exact X0)
  have np : 0 < ∏ i, √(1 + y i ^ 2 + t i ^ 2) := Finset.prod_pos fun i _ => Real.sqrt_pos.2 (by positivity)
  refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left key zero_le_two) (by linarith))
  field_simp; ring

/-! ### The bound for a quarter -/

lemma f_half : f (Real.pi / 2) = 1 / 6 := by
  have := s_zero; rw [Mates.s_eq] at this; norm_num at this; linarith

/-- **One quarter.**  `θ₀ ≤ θ ≤ θ₁`: the angles of the first line for which the triangle is used; outside, the
unequal gaps save `w`. -/
theorem quarter {a z d : E} (h : Frame a z d) {s ε w θ₀ θ₁ : ℝ} {J : Finset ℝ}
    (hJ : ∀ θ ∈ J, 0 < θ ∧ θ < Real.pi / 2)
    (tri : ∀ θ, θ₀ ≤ θ → θ ≤ θ₁ → w ≤ sh (Supp s ε a z d θ))
    (p1 : ∀ θ, 0 < θ → θ < Real.pi / 2 → (θ < θ₀ ∨ θ₁ < θ) → 1 / 6 - pA + w ≤ f θ + f (Real.pi / 2 - θ))
    (p2 : ∀ θ, 0 < θ → θ < Real.pi / 2 → (θ < θ₀ ∨ θ₁ < θ) →
      1 / 6 - pA - pB + w ≤ f θ + 2 * f ((Real.pi / 2 - θ) / 2))
    (p3 : 1 / 6 - pA - 2 * pB + w ≤ Mates.s 3) (w1 : w ≤ pA - pB) :
    sh {p | p ∈ Stay s ε a z d J ∧ 0 < ⟪p, z⟫_ℝ * ⟪p, d⟫_ℝ} ≤ pA + ((J.card : ℝ) - 1) * pB - w := by
  have hπ := Real.pi_pos
  rcases J.eq_empty_or_nonempty with rfl | ne
  · have : {p | p ∈ Stay s ε a z d ∅ ∧ 0 < ⟪p, z⟫_ℝ * ⟪p, d⟫_ℝ} = ∅ := by
      ext p; simp [Stay]
    rw [this]
    have z0 : sh (∅ : Set E) = 0 := by unfold sh; simp
    rw [z0]; push_cast [Finset.card_empty]; linarith
  set m := J.min' ne with hm
  have mJ := J.min'_mem ne
  obtain ⟨m0, m1⟩ := hJ m mJ
  -- won in the quarter: kept, free, or suppressed
  have all : sh {p | p ∈ Stay s ε a z d J ∧ 0 < ⟪p, z⟫_ℝ * ⟪p, d⟫_ℝ} + sh (Free a z d 0 (Real.pi / 2) J) +
      sh (Supp s ε a z d m) ≤ 1 / 6 := by
    have a0 : ∀ p, ⟪p, at' z d 0⟫_ℝ = ⟪p, z⟫_ℝ := fun p => by rw [inner_at]; simp
    have a1 : ∀ p, ⟪p, at' z d (Real.pi / 2)⟫_ℝ = ⟪p, d⟫_ℝ := fun p => by rw [inner_at]; simp
    have bt : ∀ p, p ∈ Between z d 0 (Real.pi / 2) ↔ 0 < ⟪p, z⟫_ℝ * ⟪p, d⟫_ℝ := fun p => by
      rw [mem_Between]; simp only [side]; simp [mul_comm]
    rw [← f_half, show Real.pi / 2 = Real.pi / 2 - 0 by ring, ← sh_part h (by linarith) (by linarith), sub_zero,
      ← sh_union _ (measurable_Free _ _ _ _ _ _), ← sh_union _ (measurable_Supp _ _ _ _ _ _)]
    · refine sh_mono ?_
      rintro p ((⟨hp, q⟩ | hp) | hp)
      · exact ⟨(bt p).2 q, by rw [a0]; exact hp.1.1, by rw [a1]; exact hp.1.2⟩
      · exact hp.1
      · exact ⟨(bt p).2 hp.1, by rw [a0]; exact hp.2.1.1, by rw [a1]; exact hp.2.1.2⟩
    · refine disjoint_left.2 ?_
      rintro p (hp | hp) hq
      · exact hp.1.2.2 hq.2.2.2
      · exact lt_asymm (hp.2 m mJ) hq.2.2.1
    · refine disjoint_left.2 fun p hp hq => ?_
      obtain ⟨θ, hθ, hb⟩ := hp.1.2.1
      exact lt_asymm (hq.2 θ hθ) hb
  have s0 := sh_nonneg (Supp s ε a z d m)
  have hJ' : ∀ θ ∈ J, (0:ℝ) < θ ∧ θ < Real.pi / 2 := hJ
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.2 ne).ne'
  have gen : Mates.s J.card ≤ sh (Free a z d 0 (Real.pi / 2) J) := by
    have := gap_ge h J.card (t := 0) (t' := Real.pi / 2) (by linarith) (by linarith) J rfl hJ'
    rw [Mates.s_eq]; rwa [sub_zero] at this
  have st := (TwoStars.s_steps J.card).2
  rcases le_or_gt θ₀ m with h0 | h0 <;> rcases le_or_gt m θ₁ with h1 | h1
  · have := tri m h0 h1
    unfold pA pB at *
    linarith
  all_goals
    have out : m < θ₀ ∨ θ₁ < m := by first | exact Or.inl h0 | exact Or.inr h1
    have fi := first_ge h (t := 0) (t' := Real.pi / 2) (by linarith) hn hJ' mJ (fun θ hθ => J.min'_le θ hθ)
    rw [sub_zero] at fi
    rw [hn] at gen ⊢
    match n with
    | 0 =>
      have := p1 m m0 m1 out
      norm_num at fi ⊢
      linarith
    | 1 =>
      have := p2 m m0 m1 out
      norm_num at fi ⊢
      linarith
    | k + 2 =>
      have mono : ∀ k : ℕ, Mates.s 3 - k * pB ≤ Mates.s (k + 3) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have d1 := (monotone_nat_of_le_succ (f := fun n => Mates.s (n + 1) - Mates.s n) s_diff)
            (show 1 ≤ k + 3 by omega)
          have d2 := TwoStars.s_two_step
          dsimp only at d1
          rw [show k + 1 + 3 = k + 3 + 1 by ring]
          push_cast; unfold pB at *; norm_num at d1; linarith
      have := mono k
      rw [show (k + 2).succ = k + 3 by omega] at gen ⊢
      push_cast
      linarith

end BowtieWings
