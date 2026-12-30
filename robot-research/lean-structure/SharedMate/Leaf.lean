import BowtieWings.Pair

/-!
# A leaf of a ray in three bases (math-model 024, "The centre and its six leaves")

`a` a private ray, `z` the centre, `d` the third ray of the base.  In a quarter between `z` and `d` the centre can win
the next base on either side (`ε = 1`, `ε = -1`); the two suppressed parts `SuppE` are disjoint.  `Half s w`: a gap `s` on
one side saves `w` in each quarter.  `quarter`, `leaf_le`.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace SharedMate

open TriangleRules (E)
open StarBases Polygon Mates BowtieWings

/-- Won, beaten by one of the lines `J`, and the centre wins no other base (`U`). -/
def StayU (U : E → Prop) (a z d : E) (J : Finset ℝ) : Set E :=
  {p | (⟪p, z⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, d⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) ∧
    (∃ θ ∈ J, ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' z d θ⟫_ℝ ^ 2) ∧ ¬U p}

/-- The suppressed part on one side. -/
def SuppE (s ε : ℝ) (a z d : E) (θ : ℝ) : Set E := {p | p ∈ Supp s ε a z d θ ∧ 0 < ε * (⟪p, a⟫_ℝ * ⟪p, z⟫_ℝ)}

lemma measurable_SuppE (s ε : ℝ) (a z d : E) (θ : ℝ) : MeasurableSet (SuppE s ε a z d θ) :=
  (measurable_Supp s ε a z d θ).inter (measurableSet_lt (f := fun _ => (0:ℝ)) (g := fun p : E => ε * (⟪p, a⟫_ℝ * ⟪p, z⟫_ℝ))
    (by fun_prop) (by fun_prop))

/-- **The share of the suppressed triangle.** -/
theorem suppE_ge {a z d : E} (h : Frame a z d) {s ε θ : ℝ} (hε : ε = 1 ∨ ε = -1) {y t : Fin 3 → ℝ}
    (hc : ∀ i, Corner s θ (y i) (t i)) :
    |(y 1 - y 0) * (t 2 - t 0) - (y 2 - y 0) * (t 1 - t 0)| /
      (4 * Real.pi * ∏ i, √(1 + y i ^ 2 + t i ^ 2)) ≤ sh (SuppE s ε a z d θ) := by
  have hπ := Real.pi_pos
  have e2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h' : Frame (ε • a) z d := by
    refine ⟨?_, h.nb, h.nc, ?_, ?_, h.bc⟩
    · rw [norm_smul, h.na]; rcases hε with rfl | rfl <;> norm_num
    · rw [inner_smul_left, h.ab]; simp
    · rw [inner_smul_left, h.ac]; simp
  set A : Set E := {p | p ∈ SuppE s ε a z d θ ∧ 0 < ⟪p, ε • a⟫_ℝ} with hA
  have one : sh A + sh {p | -p ∈ A} ≤ sh (SuppE s ε a z d θ) := by
    have mA : MeasurableSet A := (measurable_SuppE s ε a z d θ).inter
      (measurableSet_lt (f := fun _ => (0:ℝ)) (g := fun p : E => ⟪p, ε • a⟫_ℝ) (by fun_prop) (by fun_prop))
    have mA' : MeasurableSet {p : E | -p ∈ A} := measurable_neg mA
    rw [← sh_union _ mA']
    · refine sh_mono ?_
      rintro p (hp | hp)
      · exact hp.1
      · have := hp.1
        simp only [SuppE, Supp, Up, mem_ofPred_eq, inner_neg_left, neg_sq, mul_neg] at this ⊢
        obtain ⟨this, sg⟩ := this
        refine ⟨⟨by linarith [this.1], this.2.1, this.2.2.1, ?_, ?_⟩, by linarith⟩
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
    refine ⟨⟨⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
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
    · rw [xa, ← mul_assoc, ← mul_assoc, e2, one_mul, eX, eY]; exact mul_pos X0 Y0
    · rw [eX]; exact X0)
  have np : 0 < ∏ i, √(1 + y i ^ 2 + t i ^ 2) := Finset.prod_pos fun i _ => Real.sqrt_pos.2 (by positivity)
  refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left key zero_le_two) (by linarith))
  field_simp; ring

/-- A gap `s` saves `w` in each quarter: the unequal spacing (`e`) and the suppressed part (`r`). -/
def Half (s w : ℝ) : Prop := w ≤ 0.00085 ∧ ∀ θ, 0 < θ → θ < Real.pi / 2 → ∃ e r : ℝ, w ≤ e + r ∧
  2 * e ≤ f θ + f (Real.pi / 2 - θ) - 1 / 6 + pA ∧ 2 * e ≤ f θ + 2 * f ((Real.pi / 2 - θ) / 2) - 1 / 6 + pA + pB ∧
  ∀ {a z d : E}, Frame a z d → ∀ {ε : ℝ}, ε = 1 ∨ ε = -1 → r ≤ sh (SuppE s ε a z d θ)

/-- The allowance of a quarter with `k` lines. -/
noncomputable def alw (k : ℕ) : ℝ := if k = 0 then 0.0017 else pA + ((k : ℝ) - 1) * pB

/-- Three lines. -/
lemma s_three : 1 / 6 - pA - 2 * pB + 0.0017 ≤ Mates.s 3 := by
  have hπ := Real.pi_pos
  have h1 : (196337644144 / 10 ^ 12 : ℝ) < Real.arctan (1989/10000) ∧ Real.arctan (1989/10000) < 196337644149 / 10 ^ 12 :=
    SharedWinner.atan_bounds (l := 1989/10000) (r := 1989/10000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [SharedWinner.atanSum, Finset.sum_range_succ]) (by norm_num [SharedWinner.atanSum, Finset.sum_range_succ])
  have h2 : (138382682346 / 10 ^ 12 : ℝ) < Real.arctan √((1989/10000) ^ 2 / (2 + (1989/10000) ^ 2)) ∧
      Real.arctan √((1989/10000) ^ 2 / (2 + (1989/10000) ^ 2)) < 138382682353 / 10 ^ 12 :=
    SharedWinner.atan_bounds (l := 139272833477/1000000000000) (r := 139272833478/1000000000000) (by norm_num) (Real.le_sqrt_of_sq_le (by norm_num))
      (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩) (by norm_num [SharedWinner.atanSum, Finset.sum_range_succ])
      (by norm_num [SharedWinner.atanSum, Finset.sum_range_succ])
  have p1 := Real.pi_gt_d20; have p2 := Real.pi_lt_d20
  have m : f (2 * Real.arctan (1989/10000)) ≤ f (Real.pi / 2 / ((3:ℕ) + 1)) := f_mono (by push_cast; norm_num at *; linarith)
  rw [f_at (by norm_num)] at m
  rw [Mates.s_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left m (by positivity))
  rw [show (((3:ℕ):ℝ) + 1) * (2 * Real.arctan (1989/10000) / Real.pi - 2 / Real.pi * Real.arctan √((1989/10000) ^ 2 / (2 + (1989/10000) ^ 2))) =
    (8 * Real.arctan (1989/10000) - 8 * Real.arctan √((1989/10000) ^ 2 / (2 + (1989/10000) ^ 2))) / Real.pi by push_cast; ring, le_div_iff₀ hπ]
  unfold pA pB; norm_num at *; linarith

/-- **One quarter.** -/
theorem quarter {a z d : E} (h : Frame a z d) {s t ε w₁ w₂ : ℝ} (hε : ε = 1 ∨ ε = -1) (h1 : Half s w₁) (h2 : Half t w₂)
    {U : E → Prop} (u1 : ∀ p, Up s ε a z d p → U p) (u2 : ∀ p, Up t (-ε) a z d p → U p) {J : Finset ℝ}
    (hJ : ∀ θ ∈ J, 0 < θ ∧ θ < Real.pi / 2) :
    sh {p | p ∈ StayU U a z d J ∧ 0 < ⟪p, z⟫_ℝ * ⟪p, d⟫_ℝ} ≤ alw J.card - (w₁ + w₂) := by
  have hπ := Real.pi_pos
  have c1 := h1.1; have c2 := h2.1
  rcases J.eq_empty_or_nonempty with rfl | ne
  · have : {p | p ∈ StayU U a z d ∅ ∧ 0 < ⟪p, z⟫_ℝ * ⟪p, d⟫_ℝ} = ∅ := by
      ext p; simp [StayU]
    rw [this]
    have z0 : sh (∅ : Set E) = 0 := by unfold sh; simp
    rw [z0]; unfold alw; simp only [Finset.card_empty, ite_true]; linarith
  set m := J.min' ne with hm
  have mJ := J.min'_mem ne
  obtain ⟨m0, m1⟩ := hJ m mJ
  obtain ⟨e₁, r₁, k1, k2, k3, k4⟩ := h1.2 m m0 m1
  obtain ⟨e₂, r₂, l1, l2, l3, l4⟩ := h2.2 m m0 m1
  have hε' : -ε = 1 ∨ -ε = -1 := by rcases hε with rfl | rfl <;> norm_num
  have k4 := k4 h hε
  have l4 := l4 h hε'
  -- won in the quarter: kept, free, or suppressed on one side or the other
  have all : sh {p | p ∈ StayU U a z d J ∧ 0 < ⟪p, z⟫_ℝ * ⟪p, d⟫_ℝ} + sh (Free a z d 0 (Real.pi / 2) J) +
      sh (SuppE s ε a z d m) + sh (SuppE t (-ε) a z d m) ≤ 1 / 6 := by
    have a0 : ∀ p, ⟪p, at' z d 0⟫_ℝ = ⟪p, z⟫_ℝ := fun p => by rw [inner_at]; simp
    have a1 : ∀ p, ⟪p, at' z d (Real.pi / 2)⟫_ℝ = ⟪p, d⟫_ℝ := fun p => by rw [inner_at]; simp
    have bt : ∀ p, p ∈ Between z d 0 (Real.pi / 2) ↔ 0 < ⟪p, z⟫_ℝ * ⟪p, d⟫_ℝ := fun p => by
      rw [mem_Between]; simp only [side]; simp [mul_comm]
    rw [← f_half, show Real.pi / 2 = Real.pi / 2 - 0 by ring, ← sh_part h (by linarith) (by linarith), sub_zero,
      ← sh_union _ (measurable_Free _ _ _ _ _ _), ← sh_union _ (measurable_SuppE _ _ _ _ _ _),
      ← sh_union _ (measurable_SuppE _ _ _ _ _ _)]
    · refine sh_mono ?_
      rintro p (((⟨hp, q⟩ | hp) | ⟨hp, -⟩) | ⟨hp, -⟩)
      · exact ⟨(bt p).2 q, by rw [a0]; exact hp.1.1, by rw [a1]; exact hp.1.2⟩
      · exact hp.1
      · exact ⟨(bt p).2 hp.1, by rw [a0]; exact hp.2.1.1, by rw [a1]; exact hp.2.1.2⟩
      · exact ⟨(bt p).2 hp.1, by rw [a0]; exact hp.2.1.1, by rw [a1]; exact hp.2.1.2⟩
    · refine disjoint_left.2 ?_
      rintro p ((hp | hp) | hp) ⟨hq, sg⟩
      · exact hp.1.2.2 (u2 p hq.2.2.2)
      · exact lt_asymm (hp.2 m mJ) hq.2.2.1
      · have := hp.2; linarith
    · refine disjoint_left.2 ?_
      rintro p (hp | hp) ⟨hq, sg⟩
      · exact hp.1.2.2 (u1 p hq.2.2.2)
      · exact lt_asymm (hp.2 m mJ) hq.2.2.1
    · refine disjoint_left.2 fun p hp hq => ?_
      obtain ⟨θ, hθ, hb⟩ := hp.1.2.1
      exact lt_asymm (hq.2 θ hθ) hb
  have s1 := sh_nonneg (SuppE s ε a z d m)
  have s2 := sh_nonneg (SuppE t (-ε) a z d m)
  have hJ' : ∀ θ ∈ J, (0:ℝ) < θ ∧ θ < Real.pi / 2 := hJ
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.2 ne).ne'
  have gen : Mates.s J.card ≤ sh (Free a z d 0 (Real.pi / 2) J) := by
    have := gap_ge h J.card (t := 0) (t' := Real.pi / 2) (by linarith) (by linarith) J rfl hJ'
    rw [Mates.s_eq]; rwa [sub_zero] at this
  have fi := first_ge h (t := 0) (t' := Real.pi / 2) (by linarith) hn hJ' mJ (fun θ hθ => J.min'_le θ hθ)
  rw [sub_zero] at fi
  unfold alw
  rw [hn] at gen ⊢
  rw [ite_eq_right (Nat.succ_ne_zero n)]
  match n with
  | 0 =>
    norm_num at fi ⊢
    linarith
  | 1 =>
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
    have := s_three
    rw [show (k + 2).succ = k + 3 by omega] at gen ⊢
    push_cast
    linarith

/-- In a quarter only the lines of this quarter beat a winner. -/
lemma stayU_quarter {U : E → Prop} {a z d p : E} {J : Finset ℝ} (hJ : ∀ θ ∈ J, 0 ≤ θ ∧ θ ≤ Real.pi)
    (hp : p ∈ StayU U a z d J) (q : 0 < ⟪p, z⟫_ℝ * ⟪p, d⟫_ℝ) :
    p ∈ StayU U a z d (J.filter fun θ => 0 < θ ∧ θ < Real.pi / 2) := by
  have hπ := Real.pi_pos
  obtain ⟨⟨w1, w2⟩, ⟨θ, hθ, hb⟩, hu⟩ := hp
  refine ⟨⟨w1, w2⟩, ⟨θ, Finset.mem_filter.2 ⟨hθ, ?_⟩, hb⟩, hu⟩
  have a0 : ⟪p, at' z d 0⟫_ℝ = ⟪p, z⟫_ℝ := by rw [inner_at]; simp
  have a1 : ⟪p, at' z d (Real.pi / 2)⟫_ℝ = ⟪p, d⟫_ℝ := by rw [inner_at]; simp
  have bt : p ∈ Between z d 0 (Real.pi / 2) := by
    rw [mem_Between]; simp only [side]; simpa [mul_comm] using q
  constructor
  · refine lt_of_le_of_ne (hJ θ hθ).1 fun h => ?_
    rw [← h, a0] at hb; exact lt_asymm hb w1
  · by_contra hc
    exact lt_asymm hb (far_line (by linarith) (by linarith) (not_lt.1 hc) (by linarith [(hJ θ hθ).2]) bt
      (by rw [a0]; exact w1) (by rw [a1]; exact w2))

/-- The allowance of a leaf with `n` extra neighbours, as in the text: `0.0017` more for each missing one of two. -/
noncomputable def allow3 (n : ℕ) : ℝ := TwoStars.allow n + 0.0017 * ((2 - n : ℕ) : ℝ)

lemma allow3_of {k l n : ℕ} (h : k + l ≤ n) : alw k + alw l ≤ allow3 n := by
  have a : ∀ n : ℕ, 2 ≤ n → allow3 n = 2 * pA + ((n : ℝ) - 2) * pB := fun n hn => by
    unfold allow3 TwoStars.allow pA pB
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    rw [show 2 - n = 0 by omega, min_eq_right (by linarith)]; push_cast; ring
  have a0 : allow3 0 = 0.0034 := by unfold allow3 TwoStars.allow; norm_num
  have a1 : allow3 1 = pA + 0.0017 := by unfold allow3 TwoStars.allow pA; norm_num
  have b : ∀ k : ℕ, 1 ≤ k → alw k = pA + ((k : ℝ) - 1) * pB := fun k hk => by unfold alw; rw [ite_eq_right (by omega)]
  have b0 : alw 0 = 0.0017 := by simp [alw]
  have pb : 0 ≤ pB := by unfold pB; norm_num
  have hh : ((k:ℝ) + l) ≤ n := by exact_mod_cast h
  have up : ((k:ℝ) + l) * pB ≤ n * pB := mul_le_mul_of_nonneg_right hh pb
  have pab : pA = 0.0155524 := rfl
  have pbb : pB = 0.002624 := rfl
  rcases Nat.eq_zero_or_pos k with rfl | hk <;> rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [b0]
    rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | hn
    · rw [a0]; norm_num
    · rw [a1, pab]; norm_num
    · rw [a n hn, pab, pbb]; have : (2:ℝ) ≤ n := by exact_mod_cast hn
      linarith
  · rw [b0, b l hl]
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn
    · obtain rfl : l = 1 := by omega
      rw [a1]; norm_num [add_comm]
    · rw [a n hn]; push_cast at up; linarith
  · rw [b0, b k hk]
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn
    · obtain rfl : k = 1 := by omega
      rw [a1]; norm_num
    · rw [a n hn]; push_cast at up; linarith
  · rw [b k hk, b l hl, a n (by omega)]; linarith

/-- **A leaf**: gaps `s`, `t` on the two sides of its base. -/
theorem leaf_le {a z d : E} (h : Frame a z d) {s t ε w₁ w₂ : ℝ} (hε : ε = 1 ∨ ε = -1) (h1 : Half s w₁) (h2 : Half t w₂)
    {U : E → Prop} (u1 : ∀ p, Up s ε a z d p → U p) (u2 : ∀ p, Up t (-ε) a z d p → U p)
    {J : Finset ℝ} (hJ : ∀ θ ∈ J, 0 ≤ θ ∧ θ ≤ Real.pi) {n : ℕ} (hn : J.card ≤ n) :
    sh (StayU U a z d J) ≤ allow3 n - 2 * (w₁ + w₂) := by
  have hπ := Real.pi_pos
  have h' : Frame a z (-d) := ⟨h.na, h.nb, by rw [norm_neg]; exact h.nc, h.ab, by rw [inner_neg_right, h.ac, neg_zero],
    by rw [inner_neg_right, h.bc, neg_zero]⟩
  set J1 := J.filter fun θ => 0 < θ ∧ θ < Real.pi / 2 with hJ1
  set J' := J.image fun θ => Real.pi - θ with hJ'
  set J2 := J'.filter fun θ => 0 < θ ∧ θ < Real.pi / 2 with hJ2
  have hm : ∀ θ ∈ J', 0 ≤ θ ∧ θ ≤ Real.pi := by
    intro θ hθ
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hθ
    constructor <;> linarith [(hJ t ht).1, (hJ t ht).2]
  have turn : ∀ (p : E) (θ : ℝ), ⟪p, at' z (-d) (Real.pi - θ)⟫_ℝ ^ 2 = ⟪p, at' z d θ⟫_ℝ ^ 2 := by
    intro p θ; rw [inner_at, inner_at, Real.cos_pi_sub, Real.sin_pi_sub, inner_neg_right]; ring
  have flip : ∀ p, p ∈ StayU U a z d J → p ∈ StayU U a z (-d) J' := by
    rintro p ⟨⟨w1, w2⟩, ⟨θ, hθ, hb⟩, hu⟩
    exact ⟨⟨w1, by rw [inner_neg_right, neg_sq]; exact w2⟩,
      ⟨Real.pi - θ, Finset.mem_image_of_mem _ hθ, by rw [turn]; exact hb⟩, hu⟩
  have upn : ∀ {s ε : ℝ} {p : E}, Up s (-ε) a z (-d) p → Up s ε a z d p := by
    intro s ε p hh
    unfold Up at hh ⊢
    rw [inner_neg_right] at hh
    rw [show Real.cos s * ⟪p, a⟫_ℝ - ε * Real.sin s * ⟪p, d⟫_ℝ =
      Real.cos s * ⟪p, a⟫_ℝ - -ε * Real.sin s * -⟪p, d⟫_ℝ by ring,
      show Real.sin s * ⟪p, a⟫_ℝ + ε * Real.cos s * ⟪p, d⟫_ℝ =
      Real.sin s * ⟪p, a⟫_ℝ + -ε * Real.cos s * -⟪p, d⟫_ℝ by ring]
    exact hh
  have b1 := quarter h hε h1 h2 u1 u2 (J := J1) fun θ hθ => (Finset.mem_filter.1 hθ).2
  have b2 := quarter h' (show -ε = 1 ∨ -ε = -1 by rcases hε with rfl | rfl <;> norm_num) h1 h2 (U := U)
    (fun p hp => u1 p (upn hp)) (fun p hp => u2 p (upn hp)) (J := J2) fun θ hθ => (Finset.mem_filter.1 hθ).2
  have cov : StayU U a z d J ⊆ {p | p ∈ StayU U a z d J1 ∧ 0 < ⟪p, z⟫_ℝ * ⟪p, d⟫_ℝ} ∪
      {p | p ∈ StayU U a z (-d) J2 ∧ 0 < ⟪p, z⟫_ℝ * ⟪p, -d⟫_ℝ} ∪ ({p | ⟪p, z⟫_ℝ = 0} ∪ {p | ⟪p, d⟫_ℝ = 0}) := by
    intro p hp
    rcases lt_trichotomy (⟪p, z⟫_ℝ * ⟪p, d⟫_ℝ) 0 with q | q | q
    · have q : 0 < ⟪p, z⟫_ℝ * ⟪p, -d⟫_ℝ := by rw [inner_neg_right]; linarith
      exact Or.inl (Or.inr ⟨stayU_quarter hm (flip p hp) q, q⟩)
    · exact Or.inr (mul_eq_zero.1 q)
    · exact Or.inl (Or.inl ⟨stayU_quarter hJ hp q, q⟩)
  have c1 := (sh_mono cov).trans (sh_union_le _ _)
  have c2 := sh_union_le {p | p ∈ StayU U a z d J1 ∧ 0 < ⟪p, z⟫_ℝ * ⟪p, d⟫_ℝ}
      {p | p ∈ StayU U a z (-d) J2 ∧ 0 < ⟪p, z⟫_ℝ * ⟪p, -d⟫_ℝ}
  have c3 := sh_union_le {p : E | ⟪p, z⟫_ℝ = 0} {p | ⟪p, d⟫_ℝ = 0}
  rw [sh_plane (ne_zero_of_one h.nb), sh_plane (ne_zero_of_one h.nc)] at c3
  have cc : J1.card + J2.card ≤ J.card := by
    have e : J2.card ≤ (J.filter fun θ => ¬(0 < θ ∧ θ < Real.pi / 2)).card := by
      refine (Finset.card_le_card fun θ hθ => ?_).trans (Finset.card_image_le (f := fun θ => Real.pi - θ))
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hθ
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h1
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨ht, fun hh => by linarith [hh.2]⟩)
    have : J1.card + (J.filter fun θ => ¬(0 < θ ∧ θ < Real.pi / 2)).card = J.card :=
      Finset.card_filter_add_card_filter_not _
    omega
  have := allow3_of (cc.trans hn)
  linarith

end SharedMate
