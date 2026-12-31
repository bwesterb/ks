import Pentagons.Cells

/-! # The mean of the smallest projection on an odd cycle: section 4 -/

open MeasureTheory TriangleRules PatternRule OddHoles
open scoped InnerProductSpace

namespace Pentagons
open Box

/-- **The directed check**: the sum in (8) is at least `(19/25)(355/113) > (19/25) π`. -/
theorem walls_ge {a b : ℝ} (b0 : 0 ≤ b) (ba : b ≤ a) (a1 : a ≤ 1 / √2) : 19 / 25 * (355 / 113) ≤ walls a b := by
  have r : Reg a b := ⟨b0, ba, a1⟩
  have a0 : 0 ≤ a := b0.trans ba
  have h1 : a < 46 / 64 := by have := r.lt; have e : (M : ℝ) / S = 46341 / 65536 := by norm_num [M, S]
                              rw [e] at this; linarith
  have key : ∀ t : ℝ, 0 ≤ t → (⌊64 * t⌋₊ : ℝ) / 64 ≤ t ∧ t ≤ (⌊64 * t⌋₊ + 1) / 64 := fun t ht =>
    ⟨by have := Nat.floor_le (show 0 ≤ 64 * t by positivity); linarith, by have := (Nat.lt_floor_add_one (64 * t)).le; linarith⟩
  obtain ⟨a2, a3⟩ := key a a0
  obtain ⟨b2, b3⟩ := key b b0
  obtain ⟨n, hn⟩ := cells ⌊64 * a⌋₊ ⌊64 * b⌋₊ ((Nat.floor_lt (by positivity)).2 (by push_cast; linarith)) (Nat.floor_le_floor (by linarith))
  refine go_sound _ _ _ _ _ _ _ hn a b r ?_ ?_ ?_ ?_ <;> rw [S0] <;> push_cast <;> linarith

/-- The value of (8) is less than `2/25`, for all positions. -/
theorem value_lt {a b : ℝ} (b0 : 0 ≤ b) (ba : b ≤ a) (a1 : a ≤ 1 / √2) : 1 / 3 - 1 / (3 * Real.pi) * walls a b < 2 / 25 := by
  have h := walls_ge b0 ba a1
  have hπ := Real.pi_pos
  have h1 : Real.pi < 355 / 113 := lt_of_lt_of_le Real.pi_lt_d20 (by norm_num)
  have : 19 / 75 < 1 / (3 * Real.pi) * walls a b := by
    rw [one_div_mul_eq_div, lt_div_iff₀ (by positivity)]; linarith
  linarith

/-- **Three rays, from formula (8)**: `X ⊥ Y`, and `Z` at 45 degrees or more from both: the mean of the least squared cosine is less than `2/25`. -/
theorem three_rays (H : FormulaEight) {X Y Z : E} (nX : ‖X‖ = 1) (nY : ‖Y‖ = 1) (nZ : ‖Z‖ = 1) (xy : ⟪X, Y⟫_ℝ = 0)
    (hX : ⟪X, Z⟫_ℝ ^ 2 ≤ 1 / 2) (hY : ⟪Y, Z⟫_ℝ ^ 2 ≤ 1 / 2) : ∫ p, OddCycleMean.low3 X Y Z p ∂dir < 2 / 25 := by
  -- first with the larger inner product at `X`
  have main : ∀ {X Y : E}, ‖X‖ = 1 → ‖Y‖ = 1 → ⟪X, Y⟫_ℝ = 0 → ⟪X, Z⟫_ℝ ^ 2 ≤ 1 / 2 → ⟪Y, Z⟫_ℝ ^ 2 ≤ ⟪X, Z⟫_ℝ ^ 2 → ∫ p, OddCycleMean.low3 X Y Z p ∂dir < 2 / 25 := by
    intro X Y nX nY xy hX hYX
    obtain ⟨s, s2, s0⟩ := OddCycleMean.sign_of ⟪X, Z⟫_ℝ
    obtain ⟨t, t2, t0⟩ := OddCycleMean.sign_of ⟪Y, Z⟫_ℝ
    have ns : ∀ {s : ℝ} {v : E}, s ^ 2 = 1 → ‖v‖ = 1 → ‖s • v‖ = 1 := by
      intro s v hs hv
      have : |s| = 1 := by rw [← Real.sqrt_sq_eq_abs, hs, Real.sqrt_one]
      rw [norm_smul, Real.norm_eq_abs, this, hv, mul_one]
    have e : ∀ p, OddCycleMean.low3 X Y Z p = OddCycleMean.low3 (s • X) (t • Y) Z p := fun p => by
      simp only [OddCycleMean.low3, real_inner_smul_right, mul_pow, s2, t2, one_mul]
    have q1 : ⟪s • X, Z⟫_ℝ = s * ⟪X, Z⟫_ℝ := real_inner_smul_left _ _ _
    have q2 : ⟪t • Y, Z⟫_ℝ = t * ⟪Y, Z⟫_ℝ := real_inner_smul_left _ _ _
    have a0 : 0 ≤ ⟪s • X, Z⟫_ℝ := by rw [q1]; exact s0
    have b0 : 0 ≤ ⟪t • Y, Z⟫_ℝ := by rw [q2]; exact t0
    have sq1 : ⟪s • X, Z⟫_ℝ ^ 2 = ⟪X, Z⟫_ℝ ^ 2 := by rw [q1, mul_pow, s2, one_mul]
    have sq2 : ⟪t • Y, Z⟫_ℝ ^ 2 = ⟪Y, Z⟫_ℝ ^ 2 := by rw [q2, mul_pow, t2, one_mul]
    have ba : ⟪t • Y, Z⟫_ℝ ≤ ⟪s • X, Z⟫_ℝ := (pow_le_pow_iff_left₀ b0 a0 two_ne_zero).1 (by rwa [sq1, sq2])
    have a1 : ⟪s • X, Z⟫_ℝ ≤ 1 / √2 := (pow_le_pow_iff_left₀ a0 (by positivity) two_ne_zero).1 (by
      rw [sq1, div_pow, Real.sq_sqrt (by norm_num)]; linarith)
    simp only [e]
    rw [H _ _ _ (ns s2 nX) (ns t2 nY) nZ (by rw [real_inner_smul_left, real_inner_smul_right, xy]; ring) b0 ba a1]
    exact value_lt b0 ba a1
  rcases le_total (⟪Y, Z⟫_ℝ ^ 2) (⟪X, Z⟫_ℝ ^ 2) with h | h
  · exact main nX nY xy hX h
  · have e : ∀ p, OddCycleMean.low3 X Y Z p = OddCycleMean.low3 Y X Z p := fun p => by
      unfold OddCycleMean.low3; rw [min_left_comm]
    simp only [e]
    exact main nY nX (by rw [real_inner_comm]; exact xy) hY h

variable {V : Type} {x : V → E} {C : Finset V}

/-- Two unit vectors less than 45 degrees (as lines) from a third are not orthogonal. -/
lemma cap_not_orth {a v w : E} (na : ‖a‖ = 1) (nv : ‖v‖ = 1) (nw : ‖w‖ = 1) (hv : 1 / 2 < ⟪a, v⟫_ℝ ^ 2) (hw : 1 / 2 < ⟪a, w⟫_ℝ ^ 2) : ⟪v, w⟫_ℝ ≠ 0 := by
  intro h
  have k : 0 ≤ ‖a - ⟪a, v⟫_ℝ • v - ⟪a, w⟫_ℝ • w‖ ^ 2 := sq_nonneg _
  have wv : ⟪w, v⟫_ℝ = 0 := by rw [real_inner_comm]; exact h
  rw [← real_inner_self_eq_norm_sq] at k
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h, wv, real_inner_self_eq_norm_sq, na, nv, nw,
    real_inner_comm a v, real_inner_comm a w, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at k
  nlinarith

/-- **The choice of the third ray**: on an odd cycle some ray is at 45 degrees or more from both ends of a given edge. -/
theorem third_ray (h0 : ∀ v ∈ C, x v ≠ 0) (hC : OddCycleMean.HasOddCycle x C) : ∃ v ∈ C, ∃ w ∈ C, ∃ z ∈ C, ⟪x v, x w⟫_ℝ = 0 ∧
    ⟪StarBases.un (x v), StarBases.un (x z)⟫_ℝ ^ 2 ≤ 1 / 2 ∧ ⟪StarBases.un (x w), StarBases.un (x z)⟫_ℝ ^ 2 ≤ 1 / 2 := by
  obtain ⟨k, hk, y, hy, orth⟩ := hC
  let u : V → E := fun v => StarBases.un (x v)
  have nu : ∀ v ∈ C, ‖u v‖ = 1 := fun v hv => StarBases.norm_un (h0 v hv)
  by_contra hn
  push Not at hn
  have o := orth 0
  have hn := fun i => hn (y 0) (hy 0) (y (0 + 1)) (hy _) (y i) (hy i) o
  obtain ⟨i, hi⟩ := OddCycleMean.same_label hk fun i => decide (⟪u (y 0), u (y i)⟫_ℝ ^ 2 ≤ 1 / 2)
  rw [decide_eq_decide] at hi
  have oi : ⟪u (y i), u (y (i + 1))⟫_ℝ = 0 := StarBases.inner_un (orth i)
  by_cases l : ⟪u (y 0), u (y i)⟫_ℝ ^ 2 ≤ 1 / 2
  · exact cap_not_orth (nu _ (hy _)) (nu _ (hy i)) (nu _ (hy (i + 1))) (hn i l) (hn (i + 1) (hi.1 l)) oi
  · exact cap_not_orth (nu _ (hy _)) (nu _ (hy i)) (nu _ (hy (i + 1))) (not_le.1 l) (not_le.1 fun h => l (hi.2 h)) oi

/-- **(7) by the proof of the text**: from formula (8) and the directed check. -/
theorem odd_cycle_from_eight (H : FormulaEight) (h0 : ∀ v ∈ C, x v ≠ 0) (hC : OddCycleMean.HasOddCycle x C) : ∫ p, leastOn x C p ∂dir < 2 / 25 := by
  obtain ⟨v, hv, w, hw, z, hz, o, h1, h2⟩ := third_ray h0 hC
  have nu : ∀ v ∈ C, ‖StarBases.un (x v)‖ = 1 := fun v hv => StarBases.norm_un (h0 v hv)
  refine lt_of_le_of_lt ?_ (three_rays H (nu v hv) (nu w hw) (nu z hz) (StarBases.inner_un o) h1 h2)
  refine integral_mono_of_nonneg (.of_forall fun p => leastOn_nonneg C p) (OddCycleMean.int_low3 _ _ _) (.of_forall fun p => ?_)
  have s : 0 ≤ ‖p‖ ^ 2 := by positivity
  have c : ∀ w ∈ C, leastOn x C p ≤ ⟪p, StarBases.un (x w)⟫_ℝ ^ 2 / ‖p‖ ^ 2 := fun w hw => (leastOn_le hw p).trans (OddCycleMean.cos_un p w (h0 w hw)).le
  show _ ≤ min _ (min _ _) / _
  rw [← min_div_div_right s, ← min_div_div_right s]
  exact le_min (c v hv) (le_min (c w hw) (c z hz))

/-- **(7) without hypothesis**, from the sharper theorem of 052c (library `OddCycleMean`): the mean is at most `1/3 - 2(1 - 1/√3)/π < 1/15`. -/
theorem odd_cycle (h0 : ∀ v ∈ C, x v ≠ 0) (hC : OddCycleMean.HasOddCycle x C) : ∫ p, leastOn x C p ∂dir < 2 / 25 :=
  lt_of_le_of_lt (OddCycleMean.odd_cycle_mean h0 hC) (OddCycleMean.basisMean_lt.1.trans (by norm_num))

variable [Fintype V] {T : Finset (Finset V)}

/-- **The count for listed bases**: the largest listed multiplicities on the odd holes sum to at least 13; so at least 13, 7, 5, 4 odd holes if no
ray is in more than 1, 2, 3, 4 listed bases.  `HolesDecide` as in `OddHoles` (automatic for small systems, from the strong perfect graph theorem otherwise).
`OddCycleMean.sixteen` gives 16 in place of 13. -/
theorem thirteen (hd : HolesDecide (orthGraph x)) (hx : BowTies.IsRays x) (hT : Turns.Bases x T) (unc : GraphUncolourable (orthGraph x) T) :
    13 ≤ ∑ C ∈ oddHoles x, C.sup (mult T) ∧ ((∀ v, mult T v ≤ 1) → 13 ≤ (oddHoles x).card) ∧ ((∀ v, mult T v ≤ 2) → 7 ≤ (oddHoles x).card) ∧
    ((∀ v, mult T v ≤ 3) → 5 ≤ (oddHoles x).card) ∧ ((∀ v, mult T v ≤ 4) → 4 ≤ (oddHoles x).card) := by
  have hm : HoleMean (2 / 25) := fun _ _ hx hC => (odd_cycle (fun v _ => hx.ne_zero v) (OddCycleMean.hole_cycle hC)).le
  have h := sum_mean hd hm hx hT unc
  have e : 13 ≤ ∑ C ∈ oddHoles x, C.sup (mult T) := by
    have : (12 : ℝ) < ((∑ C ∈ oddHoles x, C.sup (mult T) : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨e, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> have := count_of_sum h e <;> omega

end Pentagons
