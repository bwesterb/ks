import AveragedFrames.Statement
import AveragedFrames.Tests
import ThreePoles.Main

/-!
# The theorem of 085

`frame_bound`: (1).  `frame_table`: the table.  `frame_of_good_poles`: existence (`ThreePoles.FrameOfGoodPoles`).
-/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical TriangleRules OneMistake Islands EveryDirection
open FrameCover (U3)
open TouchingIslands (mult)
open ThreePoles (covered GoodFrame FrameOfGoodPoles)
open OverlapIslands (Pr inc ry num same pe)

namespace AveragedFrames

/-! ### Section 6 -/

lemma cc_bounds : 0.7071067811 < cc ∧ cc < 0.7071067812 := by
  constructor
  · exact lt_of_pow_lt_pow_left₀ 2 cc_pos.le (by rw [cc_sq]; norm_num)
  · exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [cc_sq]; norm_num)

lemma pe_at_one (l : List ℤ) : pe l 1 = l.sum := by
  induction l with
  | nil => simp
  | cons c l ih => rw [OverlapIslands.pe_cons, ih, List.sum_cons]; push_cast; ring

lemma chk_K1 : 77500346 * SK ≤ KL.sum := by decide +kernel

lemma Kf_one : 0.00077500346 ≤ Kf 1 := by
  have h := KL_eq 1
  rw [one_pow, pe_at_one] at h
  have k : (77500346 : ℝ) * SK ≤ KL.sum := by exact_mod_cast chk_K1
  rw [h] at k
  have k : (SK : ℝ) * 77500346 ≤ SK * (10 ^ 11 * Kf 1) := by linarith
  have := le_of_mul_le_mul_left k SK_pos
  norm_num at this ⊢; linarith

/-- The last scalar estimate, for `0.544 ≤ a ≤ 0.645`; `H` cancels. -/
lemma scalar {a c D H K C : ℝ} (hc : 0.7071067811 < c ∧ c < 0.7071067812) (c2 : c ^ 2 = 1 / 2) (h0 : 26 - 36 * c ≤ a) (h1 : a ≤ 0.645) (hD : 44 ≤ D) (hK : 0.00077500346 ≤ K)
    (key : a ^ 2 + ZT / 10 ^ 11 * (a - a ^ 2) + ur * (a - a * (26 - 36 * c)) + rr * ((100 - 720 * (1 - c) + H) - (26 - 36 * c) ^ 2)
      - ZCHI / 10 ^ 11 * (a - (26 - 36 * c)) ^ 2
      + ((ZF1 - ZF0) / 10 ^ 11 * ((a - (26 - 36 * c)) + (100 - 720 * (1 - c) + H) - (26 - 36 * c)) + ZF0 / 10 ^ 11 * 12 * (a - (26 - 36 * c)))
      + ((36 ^ 2 - D) * (ZA0 / 10 ^ 11) + D * (ZJ / 10 ^ 11 * (1 - c) + K - ZA2 / 10 ^ 11) - ZJ / 10 ^ 11 * H) ≤ C) :
    0.001 + 0.0017 * (D - 44) < C - a / 2 := by
  obtain ⟨c0, c1⟩ := hc
  unfold ur rr ZT ZCHI ZF1 ZF0 ZJ ZA0 ZA2 Zu Zr at key
  norm_num at key
  have a0 : 0.544 ≤ a := by linarith
  have p1 := mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 h1)
  have p2 := mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 c0.le)
  have p3 := mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 c1.le)
  have p4 := mul_nonneg (sub_nonneg.2 hD) (sub_nonneg.2 c0.le)
  have p5 := mul_nonneg (sub_nonneg.2 hD) (sub_nonneg.2 c1.le)
  have p6 := mul_nonneg (sub_nonneg.2 hD) (sub_nonneg.2 hK)
  ring_nf at key p1 p2 p3 p4 p5 p6 ⊢
  rw [c2] at key
  linarith

lemma scalar_large {a c C : ℝ} (hc : 0.7071067811 < c ∧ c < 0.7071067812) (h0 : 0.645 ≤ a) (h1 : a ≤ 1)
    (key : a ^ 2 - 5 / 16 * (a - a ^ 2) - 15 / 16 * (a - (26 - 36 * c)) ^ 2 ≤ C) : 0.012 < C - a / 2 := by
  have k : (a - (26 - 36 * c)) ^ 2 ≤ (a - 0.54415) ^ 2 := pow_le_pow_left₀ (by linarith [hc.1, hc.2]) (by linarith [hc.1, hc.2]) 2
  nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0)]

/-! ### The theorem -/

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

lemma TwelveBases.noCap (h : TwelveBases x T) : NoCap x T where
  ne_zero := h.ne_zero
  triples := h.triples
  stuck := fun p hp => by
    obtain ⟨t, ht⟩ := h.missed p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    exact ⟨t, h1, h2⟩

lemma same_diag (hU : NoCap x T) : ((same T).card : ℝ) = diag T := by
  have a := IslandAreas.same_eq hU
  have b := IslandAreas.sum_mult_sq (T := T) fun t ht => (hU.triples t ht).card_eq
  have c : ((∑ v ∈ OverlapIslands.rays T, (IslandAreas.mult T v : ℤ) ^ 2 : ℤ) : ℝ) = 9 * T.card - 2 * IslandAreas.load T := by rw [b]; push_cast; ring
  rw [a, ← c]; unfold diag; push_cast; rfl

/-- **`D ≥ 9 |T| - 2n`** (`r² ≥ 3r - 2`). -/
lemma diag_ge (h3 : ∀ t ∈ T, t.card = 3) : 9 * T.card ≤ diag T + 2 * (covered T).card := by
  have s : ∑ v ∈ covered T, mult T v = 3 * T.card := IslandAreas.sum_mult h3
  have k : ∑ v ∈ covered T, 3 * mult T v ≤ ∑ v ∈ covered T, (mult T v ^ 2 + 2) := Finset.sum_le_sum fun v _ => by
    rcases Nat.lt_or_ge (mult T v) 2 with h | h
    · interval_cases mult T v <;> norm_num
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
      rw [hk]; nlinarith
  rw [← Finset.mul_sum, s, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at k
  unfold diag; omega

/-- **`C(0)` for twelve bases**. -/
theorem pair_bound (hU : NoCap x T) (hT : T.card = 12) (hD : 44 ≤ diag T) {u w : S2} (h : dot u w = 0) :
    min 0.012 (0.001 + 0.0017 * ((diag T : ℝ) - 44)) < gr (Af x T) u w - sa x T / 2 := by
  have bA := Af_bm hU
  have bY := Yf_bm hU
  have sy' := sy_eq hU
  have YY := YY_eq hU
  have MX := MX_eq hU
  have sx' := sx_eq hU
  rw [hT] at sy' YY
  have sy' : sy x T = 26 - 36 * cc := by rw [sy']; push_cast; ring
  have x0 : 0 ≤ sx x T := integral_nonneg fun p => (pointwise hU p).1
  have aB : 26 - 36 * cc ≤ sa x T := by rw [sx', sy'] at x0; linarith
  have a1' : sa x T ≤ 1 := by
    have := integral_mono (bA.int sg) ((BM.const 1).int sg) fun p => (show Af x T p ≤ 1 by unfold Af; split_ifs <;> norm_num)
    simpa [sa] using this
  rcases le_total (sa x T) 0.645 with ha | ha
  · refine lt_of_le_of_lt (min_le_right _ _) ?_
    have p := pair_ge hU h
    have t1 := excess_pairs hU
    have t2 := excess_base hU
    have t3 := two_rays hU
    have I : I1 = 1 :: I2 := by decide
    have c : (I1.map (corr x T)).sum = -(I1.map fun m => hr m * q (2 * m) (Xf x T) (Xf x T)).sum
        + (I2.map fun m => (Ur m - ur) * (q (2 * m) (Af x T) (Yf x T) - q (2 * m) (Yf x T) (Yf x T))).sum
        + (I2.map fun m => (Ur m + Rr m - ur - rr) * q (2 * m) (Yf x T) (Yf x T)).sum := by
      rw [I]
      simp only [List.map_cons, List.sum_cons]
      have z1 : corr x T 1 = -(hr 1 * q (2 * 1) (Xf x T) (Xf x T)) := by
        unfold corr; rw [mul_one, q_comm 2 bA bY, q_Y2 hU bA, q_Y2 hU bY]; ring
      rw [z1]
      have : ∀ l : List ℕ, (l.map (corr x T)).sum = -(l.map fun m => hr m * q (2 * m) (Xf x T) (Xf x T)).sum
          + (l.map fun m => (Ur m - ur) * (q (2 * m) (Af x T) (Yf x T) - q (2 * m) (Yf x T) (Yf x T))).sum
          + (l.map fun m => (Ur m + Rr m - ur - rr) * q (2 * m) (Yf x T) (Yf x T)).sum := fun l => by
        induction l with
        | nil => simp
        | cons m l ih => simp only [List.map_cons, List.sum_cons, ih]; unfold corr; ring
      rw [this I2]; ring
    rw [c] at p
    rw [MX, sx', sy', YY, hT] at t2
    rw [sx', sy'] at t1
    rw [sy', YY] at p
    rw [same_diag hU, hT] at t3
    unfold a1 at t3
    push_cast at p t2 t3
    refine scalar (H := HH hU) (K := Kf 1) cc_bounds cc_sq aB ha (by exact_mod_cast hD) Kf_one (le_trans ?_ p)
    norm_num at t1 t2 t3 ⊢
    linarith
  · refine lt_of_le_of_lt (min_le_left _ _) ?_
    have p := pair_ge_two hU h
    rw [show ∫ p, Xf x T p ∂sg = sa x T - (26 - 36 * cc) by rw [← sy']; exact sx'] at p
    exact scalar_large cc_bounds ha a1' p

/-- **(1) of 085.** -/
theorem frame_bound : FrameBound := by
  intro V x T h hD e he
  have hU := h.noCap
  let u : Fin 3 → S2 := fun i => ⟨e i, by rw [mem_sphere_zero_iff_norm]; exact he.1 i⟩
  have hu : ∀ i j, i ≠ j → dot (u i) (u j) = 0 := fun i j hij => he.2 hij
  have p := pair_bound hU h.twelve hD (hu 0 1 (by decide))
  have f := frame_ge (Af_bm hU) Af_01 u hu
  have s : {g : U3 | GoodFrame x T fun i => (g : E →L[ℝ] E) (e i)} = {g | ∀ i, Af x T (act g (u i)) = 1} := by
    ext g
    have k : ∀ i, Af x T (act g (u i)) = 1 ↔ (failing T (cap x ((g : E →L[ℝ] E) (e i)))).card = 1 := fun i => by
      have : Af x T (act g (u i)) = if (failing T (cap x ((g : E →L[ℝ] E) (e i)))).card = 1 then 1 else 0 := rfl
      rw [this]; split_ifs with h <;> simp [h]
    simp only [mem_ofPred_eq, k]
    refine ⟨fun h => h.good, fun h => ⟨?_, h⟩⟩
    exact he.comp_linearIsometry (Unitary.linearIsometryEquiv g).toLinearIsometry
  unfold frameProb; rw [s]
  refine lt_of_lt_of_le ?_ f
  change _ < 2 * _ - sa x T
  rcases min_lt_iff.1 p with p | p
  · exact min_lt_iff.2 (Or.inl (by linarith))
  · exact min_lt_iff.2 (Or.inr (by linarith))

/-- **The table of 085.** -/
theorem frame_table : FrameTable := by
  intro V x T h e he
  have g := diag_ge fun t ht => (h.triples t ht).card_eq
  rw [h.twelve] at g
  have k : ∀ n : ℕ, 44 ≤ n → n ≤ diag T → min 0.024 (0.002 + 0.0034 * ((n : ℝ) - 44)) < frameProb x T e := fun n h44 hn => by
    refine lt_of_le_of_lt (min_le_min le_rfl ?_) (frame_bound x T h (h44.trans hn) e he)
    have : (n : ℝ) ≤ diag T := by exact_mod_cast hn
    linarith
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · have : 50 ≤ diag T := by omega
    refine ⟨this, lt_of_le_of_lt ?_ (k 50 (by norm_num) this)⟩; norm_num
  · have : 48 ≤ diag T := by omega
    refine ⟨this, lt_of_le_of_lt ?_ (k 48 (by norm_num) this)⟩; norm_num
  · have : 46 ≤ diag T := by omega
    refine ⟨this, lt_of_le_of_lt ?_ (k 46 (by norm_num) this)⟩; norm_num
  · have : 44 ≤ diag T := by omega
    refine ⟨this, lt_of_le_of_lt ?_ (k 44 (by norm_num) this)⟩; norm_num

/-- **Existence**: the hypothesis `FrameOfGoodPoles` of the library `ThreePoles` holds. -/
theorem frame_of_good_poles : FrameOfGoodPoles := by
  intro V _ x T hx h3 h12 hc hm
  have h : TwelveBases x T := ⟨hx.ne_zero, h3, h12, hm⟩
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have p := ((frame_table x T h e e.orthonormal).2.2.2 hc).2
  by_contra no
  have : {g : U3 | GoodFrame x T fun i => (g : E →L[ℝ] E) (e i)} = ∅ := by
    ext g; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; exact fun hg => no ⟨_, hg⟩
  unfold frameProb at p; rw [this, measureReal_empty] at p; norm_num at p

/-! ### Section 1 of 085 without a hypothesis -/

/-- **Twelve bases on at most 32 rays without a colouring** (`ThreePoles.twelve_bases`): the frame and everything that follows from it. -/
theorem twelve_bases [Fintype V] (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t)
    (hU : GraphUncolourable (orthGraph x) T) (h12 : T.card = 12) (hn : (covered T).card ≤ 32) :
    ∃ p, GoodFrame x T p ∧ ThreePoles.Pattern (orthGraph x) T (ThreePoles.labels x T p) ∧ (∃ s, ThreePoles.Oriented x T p s) ∧
      ThreePoles.SeesAll (orthGraph x) T (ThreePoles.labels x T p) ∧ ThreePoles.DisjointBlockers (orthGraph x) T (ThreePoles.labels x T p) ∧
      (∀ i, ThreePoles.weight T {v ∈ covered T | v ∈ ThreePoles.labels x T p i} = 11) ∧ 9 ≤ {t ∈ T | ∀ i, ∃ v ∈ t, v ∈ ThreePoles.labels x T p i}.card :=
  ThreePoles.twelve_bases frame_of_good_poles hx hT hU h12 hn

/-- **The consequence for the graph** (`ThreePoles.twelve_bases_graph`): covered rays of total weight three can be deleted so that the rest is three-coloured, and each deleted ray
keeps neighbours of all three colours. -/
theorem twelve_bases_graph [Fintype V] (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t)
    (hU : GraphUncolourable (orthGraph x) T) (h12 : T.card = 12) (hn : (covered T).card ≤ 32) :
    ∃ (D : Finset V) (f : V → Fin 3), D ⊆ covered T ∧ ThreePoles.weight T D = 3 ∧
      (∀ v ∈ covered T \ D, ∀ w ∈ covered T \ D, (orthGraph x).Adj v w → f v ≠ f w) ∧
      ∀ v ∈ D, ∀ i, ∃ w ∈ covered T \ D, (orthGraph x).Adj v w ∧ f w = i :=
  ThreePoles.twelve_bases_graph frame_of_good_poles hx hT hU h12 hn

end AveragedFrames
