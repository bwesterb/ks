import EveryDirection.Cells
import OverlapIslands.Main
import IslandAreas.Statement

/-!
# The number of failing bases: moments, for lists that no cap hits

The first two sections repeat proofs of `OverlapIslands` (`Moments.lean`, `Energy.lean`) with the weaker hypothesis `NoCap`
in the place of `Uncolourable`.  New: `moment` for any quadratic test function, and `same_eq`: the number of ordered pairs
with the same ray is exactly `9 |T| - 2 b`.
-/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical TriangleRules OneMistake Islands EveryDirection

namespace IslandAreas

open StarBases (sh c45 un norm_un)
open OverlapIslands

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

section
variable (hU : NoCap x T)
include hU

lemma ry_norm (i : Pr V) : ‖ry x i‖ = 1 := norm_un (hU.ne_zero _)

lemma base_sum {A : Finset V} (hA : A ∈ T) {p : E} (hp : ‖p‖ = 1) : ∑ v ∈ A, ⟪p, un (x v)⟫_ℝ ^ 2 = 1 := by
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := Finset.card_eq_three.1 (hU.triples A hA).card_eq
  have cA := cliq hU _ hA
  have := StarBases.norm_sq_frame (norm_un (hU.ne_zero a)) (norm_un (hU.ne_zero b)) (norm_un (hU.ne_zero c))
    (StarBases.inner_un (cA a (by simp) b (by simp) ab).2) (StarBases.inner_un (cA a (by simp) c (by simp) ac).2)
    (StarBases.inner_un (cA b (by simp) c (by simp) bc).2) p p
  rw [real_inner_self_eq_norm_sq, hp] at this
  rw [Finset.sum_insert (by simp [ab, ac]), Finset.sum_insert (by simp [bc]), Finset.sum_singleton]
  linarith

lemma inc_card : (inc T).card = 3 * T.card := by
  unfold inc
  rw [Finset.card_sigma, Finset.sum_congr rfl fun A hA => (hU.triples A hA).card_eq, Finset.sum_const, smul_eq_mul, mul_comm]

/-- `∑ (p·v)² = |T|` over all pairs. -/
lemma sum_sq {p : E} (hp : ‖p‖ = 1) : ∑ i ∈ inc T, ⟪p, ry x i⟫_ℝ ^ 2 = T.card := by
  unfold inc
  rw [Finset.sum_sigma]
  exact (Finset.sum_congr rfl fun A hA => base_sum hU hA hp).trans (by simp)

lemma sum_sq2 : ∑ i ∈ inc T, ∑ j ∈ inc T, ⟪ry x i, ry x j⟫_ℝ ^ 2 = 3 * (T.card : ℝ) ^ 2 := by
  rw [Finset.sum_congr rfl fun i _ => sum_sq hU (ry_norm hU i), Finset.sum_const, inc_card hU, nsmul_eq_mul]
  push_cast; ring

/-- `m(p) + h(p) = |T|`. -/
lemma num_add (p : E) : (num x T p : ℝ) + ∑ i ∈ inc T, (StarBases.cap (x i.2)).indicator (1 : E → ℝ) p = T.card := by
  have e : ∀ A ∈ T, (if ∀ v ∈ A, v ∉ cap x p then (1:ℝ) else 0) +
      ∑ v ∈ A, (StarBases.cap (x v)).indicator (1 : E → ℝ) p = 1 := by
    intro A hA
    by_cases h : ∀ v ∈ A, v ∉ cap x p
    · rw [ite_eq_left h, Finset.sum_eq_zero fun v hv => indicator_of_notMem (show p ∉ StarBases.cap (x v) from h v hv) _]; norm_num
    · rw [ite_eq_right h]; push Not at h
      obtain ⟨v, hv, hn⟩ := h
      rw [Finset.sum_eq_single_of_mem v hv, indicator_of_mem (show p ∈ StarBases.cap (x v) from hn)]
      · simp
      · intro w hw hwv
        refine indicator_of_notMem (fun hn' => ?_) _
        exact StarBases.near_not_orth (hU.ne_zero w) (hU.ne_zero v) hn' hn (cliq hU A hA w hw v hv hwv).2
  unfold num failing inc
  rw [Finset.card_filter, Finset.sum_sigma]; push_cast
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl e]; simp

lemma num_pos (p : E) : 1 ≤ num x T p := by unfold num; rw [cap_eq]; exact fails_one hU p

omit hU in
lemma num_le (p : E) : num x T p ≤ T.card := Finset.card_filter_le _ _

/-- The number of hits. -/
lemma hits (p : E) : ∑ i ∈ inc T, (if (1 / 2 : ℝ) * ‖p‖ ^ 2 < ⟪p, ry x i⟫_ℝ ^ 2 then (1:ℝ) else 0) = T.card - num x T p := by
  rw [← num_add hU p, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (1 / 2 : ℝ) * ‖p‖ ^ 2 < ⟪p, ry x i⟫_ℝ ^ 2 ↔ p ∈ StarBases.cap (x i.2) := by
    rw [← StarBases.cap_un (hU.ne_zero _)]; exact (StarBases.near_unit (ry_norm hU i)).symm
  by_cases h : p ∈ StarBases.cap (x i.2)
  · rw [ite_eq_left (this.2 h), indicator_of_mem h]; rfl
  · rw [ite_eq_right (this.not.2 h), indicator_of_notMem h]

lemma measurable_num (k : ℕ) : MeasurableSet {p | num x T p = k} := by
  have : {p | num x T p = k} = {p | ∑ i ∈ inc T, (StarBases.cap (x i.2)).indicator (1 : E → ℝ) p = T.card - k} := by
    ext p; have := num_add hU p
    simp only [mem_ofPred_eq]
    constructor
    · intro h; rw [h] at this; linarith
    · intro h; rw [h] at this; exact_mod_cast (by linarith : (num x T p : ℝ) = k)
  rw [this]
  refine measurableSet_eq_fun (Finset.measurable_sum _ fun i _ => ?_) measurable_const
  exact measurable_one.indicator (StarBases.measurableSet_cap _)

/-- **Two moments.**  `S i` measurable sets with coefficients `c i`; if `A + B m + m² ≤ ∑ c i 1_{S i}` everywhere, the same
holds for the means. -/
theorem moment {ι : Type*} (s : Finset ι) (S : ι → Set E) (c : ι → ℝ) (mS : ∀ i ∈ s, MeasurableSet (S i)) (A B : ℝ)
    (h : ∀ p : E, p ≠ 0 → A + B * num x T p + (num x T p : ℝ) ^ 2 ≤ ∑ i ∈ s, c i * (S i).indicator 1 p) :
    A + B * (T.card - 3 * T.card * (1 - c45)) + (T.card ^ 2 - 6 * T.card ^ 2 * (1 - c45)
      + ∑ i ∈ inc T, ∑ j ∈ inc T, sh (StarBases.cap (ry x i) ∩ StarBases.cap (ry x j))) ≤ ∑ i ∈ s, c i * sh (S i) := by
  let A' : ι ⊕ (Pr V ⊕ (Pr V × Pr V)) → Set E := Sum.elim S
    (Sum.elim (fun i => StarBases.cap (x i.2)) fun q => StarBases.cap (x q.1.2) ∩ StarBases.cap (x q.2.2))
  let c' : ι ⊕ (Pr V ⊕ (Pr V × Pr V)) → ℝ := Sum.elim c (Sum.elim (fun _ => B + 2 * T.card) fun _ => -1)
  let s' : Finset (ι ⊕ (Pr V ⊕ (Pr V × Pr V))) := s.disjSum ((inc T).disjSum (inc T ×ˢ inc T))
  have key := avg s' c' A' ?_ (A + B * T.card + T.card ^ 2) ?_
  · simp only [s', c', A', Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, Finset.sum_product] at key
    have e1 : ∀ i : Pr V, sh (StarBases.cap (x i.2)) = 1 - c45 := fun i => StarBases.sh_cap (hU.ne_zero _)
    have e2 : ∀ i j : Pr V, StarBases.cap (ry x i) ∩ StarBases.cap (ry x j) =
        StarBases.cap (x i.2) ∩ StarBases.cap (x j.2) := fun i j => by
      unfold ry; rw [StarBases.cap_un (hU.ne_zero _), StarBases.cap_un (hU.ne_zero _)]
    simp only [e1, Finset.sum_const, inc_card hU, nsmul_eq_mul, ← Finset.mul_sum] at key
    simp only [e2]
    push_cast at key
    linarith
  · intro i hi
    rcases i with i | (i | q)
    exacts [mS i (Finset.inl_mem_disjSum.1 hi), StarBases.measurableSet_cap _,
      (StarBases.measurableSet_cap _).inter (StarBases.measurableSet_cap _)]
  · intro p hp
    simp only [s', c', A', Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_product, inter_indicator_one, Pi.mul_apply, ← Finset.mul_sum, ← Finset.sum_mul]
    have h1 := h p hp
    have h2 := num_add hU p
    set y := ∑ i ∈ inc T, (StarBases.cap (x i.2)).indicator (1 : E → ℝ) p
    have : (num x T p : ℝ) = T.card - y := by linarith
    rw [this] at h1
    linarith
end

/-- `∑ r(v) = 3 |T|`. -/
lemma sum_mult (h3 : ∀ t ∈ T, t.card = 3) : ∑ v ∈ rays T, mult T v = 3 * T.card := by
  unfold mult
  have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := rays T) (t := T) (fun v t => v ∈ t)
  unfold Finset.bipartiteAbove Finset.bipartiteBelow at this
  rw [this, Finset.sum_congr rfl fun t ht => ?_, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← h3 t ht]; congr 1; ext v
  simp only [Finset.mem_filter, and_iff_right_iff_imp]
  exact fun hv => Finset.mem_biUnion.2 ⟨t, ht, hv⟩

/-- **`∑ r(v)² = 9 |T| - 2 b`.** -/
lemma sum_mult_sq (h3 : ∀ t ∈ T, t.card = 3) : ∑ v ∈ rays T, (mult T v : ℤ) ^ 2 = 9 * T.card - 2 * load T := by
  have s1 := sum_mult h3
  have pos : ∀ v ∈ rays T, 1 ≤ mult T v := fun v hv => by
    obtain ⟨t, ht, hv⟩ := Finset.mem_biUnion.1 hv
    exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hv⟩⟩
  have e : ∀ v ∈ rays T, (mult T v : ℤ) ^ 2 = 3 * mult T v - 2 + 2 * ((mult T v - 1).choose 2 : ℤ) := fun v hv => by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (pos v hv)
    rw [hk, Nat.add_sub_cancel_left]
    have := Finset.sum_range_id_mul_two k
    rw [Finset.sum_range_id] at this
    have c : (2:ℤ) * (k.choose 2 : ℤ) = k * (k - 1) := by
      rw [Nat.choose_two_right]
      rcases k with _ | k
      · simp
      · have : (((k + 1) * (k + 1 - 1) / 2 * 2 : ℕ) : ℤ) = ((k + 1) * (k + 1 - 1) : ℕ) := by exact_mod_cast this
        push_cast at this ⊢; linarith
    rw [c]; push_cast; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const]
  have : (∑ v ∈ rays T, (mult T v : ℤ)) = 3 * T.card := by exact_mod_cast s1
  rw [this]; unfold load; simp only [nsmul_eq_mul]; ring

/-- Ordered pairs (base, ray), (base', ray) with the same ray. -/
lemma same_eq (hU : NoCap x T) : ((same T).card : ℝ) = 9 * T.card - 2 * load T := by
  let W := T.biUnion id
  let d : V → ℕ := fun v => (T.filter fun A => v ∈ A).card
  have fib : ∀ v, ((inc T).filter fun i => i.2 = v).card = d v := by
    intro v
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi; simp only [inc, Finset.mem_filter, Finset.mem_sigma] at hi ⊢; exact ⟨hi.1.1, hi.2 ▸ hi.1.2⟩
    · rintro ⟨A, a⟩ hi ⟨B, b⟩ hj e
      simp only [Finset.mem_filter] at hi hj e
      obtain ⟨-, rfl⟩ := hi; obtain ⟨-, rfl⟩ := hj; subst e; rfl
    · intro A hA; simp only [Finset.mem_filter] at hA
      exact ⟨⟨A, v⟩, by simp [inc, hA.1, hA.2], rfl⟩
  have mem : ∀ i ∈ inc T, i.2 ∈ W := fun i hi => by
    simp only [inc, Finset.mem_sigma] at hi; exact Finset.mem_biUnion.2 ⟨i.1, hi.1, hi.2⟩
  have s2 : (same T).card = ∑ v ∈ W, d v ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun q => q.1.2) (t := W) (s := same T) (fun q hq => by
      simp only [same, Finset.coe_filter, Finset.mem_product, mem_ofPred_eq] at hq; exact mem _ hq.1.1)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [pow_two, ← fib v, ← Finset.card_product]
    congr 1; ext q
    simp only [same, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨h1, h4⟩, h2, h3 ▸ h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨⟨h1, h3⟩, h2.trans h4.symm⟩, h2⟩
  have := sum_mult_sq fun t ht => (hU.triples t ht).card_eq
  have h : ((same T).card : ℤ) = ∑ v ∈ rays T, (mult T v : ℤ) ^ 2 := by exact_mod_cast s2
  rw [this] at h
  exact_mod_cast h

/-! ### Energy -/

/-- **Energy from below by the Legendre sums.** -/
lemma energy (hU : NoCap x T) {c : Cert} (hc : c.ok = true) :
    9 * (T.card : ℝ) ^ 2 * (c.U / 10 ^ 11) + 3 * (T.card : ℝ) ^ 2 * (c.V / 10 ^ 11)
      + (∑ i ∈ inc T, ∑ j ∈ inc T, pe (cmb (fun t => t.a) c.L) (⟪ry x i, ry x j⟫_ℝ ^ 2)) / (10 ^ 11 * 2 ^ 30)
      + (same T).card * (1 - c45 - pe c.Q 1 / (10 ^ 11 * 2 ^ 30)) ≤
      ∑ i ∈ inc T, ∑ j ∈ inc T, sh (StarBases.cap (ry x i) ∩ StarBases.cap (ry x j)) := by
  simp only [Cert.ok, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨-, h1⟩, h2⟩, -⟩, -⟩, -⟩ := hc
  have g : ∀ i j, pe c.Q (⟪ry x i, ry x j⟫_ℝ ^ 2) / (10 ^ 11 * 2 ^ 30) ≤ sh (StarBases.cap (ry x i) ∩ StarBases.cap (ry x j)) :=
    fun i j => by
      have := caps_ge (N := 10 ^ 11 * 2 ^ 30) (by norm_num) h1 h2 (ry_norm hU i) (ry_norm hU j)
      refine le_trans (le_of_eq ?_) this; congr 1; norm_num
  have g' : ∀ i j, pe c.Q (⟪ry x i, ry x j⟫_ℝ ^ 2) / (10 ^ 11 * 2 ^ 30) +
      (if i.2 = j.2 then 1 - c45 - pe c.Q 1 / (10 ^ 11 * 2 ^ 30) else 0) ≤
      sh (StarBases.cap (ry x i) ∩ StarBases.cap (ry x j)) := by
    intro i j
    by_cases h : i.2 = j.2
    · have e : ry x i = ry x j := by unfold ry; rw [h]
      have n0 : ry x j ≠ 0 := by intro h; have := ry_norm hU j; rw [h] at this; simp at this
      rw [ite_eq_left h, e, Set.inter_self, StarBases.sh_cap n0, real_inner_self_eq_norm_sq, ry_norm hU j]; norm_num
    · rw [ite_eq_right h, add_zero]; exact g i j
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => g' i j)
  have e1 : ((same T).card : ℝ) * (1 - c45 - pe c.Q 1 / (10 ^ 11 * 2 ^ 30)) =
      ∑ i ∈ inc T, ∑ j ∈ inc T, if i.2 = j.2 then 1 - c45 - pe c.Q 1 / (10 ^ 11 * 2 ^ 30) else 0 := by
    rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
  rw [e1]
  simp only [Finset.sum_add_distrib]
  congr 1
  simp only [Cert.Q, add_pe, pe_cons, pe_nil, add_div, Finset.sum_add_distrib, Finset.sum_div]
  have e2 := sum_sq2 hU
  have e3 : ∀ z : ℝ, z * (((c.V * 2 ^ 30 : ℤ) : ℝ) + z * 0) / (10 ^ 11 * 2 ^ 30) = z * (c.V / 10 ^ 11) := fun z => by
    push_cast; field_simp; ring
  simp only [e3, ← Finset.sum_mul, e2, Finset.sum_const, inc_card hU, nsmul_eq_mul]
  push_cast; field_simp; ring

/-- **The test sum** at a direction where `m` bases fail. -/
lemma test_sum (hU : NoCap x T) {c : Cert} (hc : c.ok = true) {p : E} (hp : ‖p‖ = 1) :
    (3 * c.μ + c.lam) / 10 ^ 8 * T.card - (T.card - num x T p) * ((c.μ - c.μ') / 10 ^ 8) ≤
      (∑ i ∈ inc T, pe c.S (⟪p, ry x i⟫_ℝ ^ 2)) / (10 ^ 14 * 2 ^ 30) := by
  simp only [Cert.ok, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨-, h1⟩, h2⟩, h3⟩ := hc
  have h3' : (c.μ' : ℝ) ≤ c.μ := by exact_mod_cast h3
  have key : ∀ i, (c.μ / 10 ^ 8 - (if (1 / 2 : ℝ) * ‖p‖ ^ 2 < ⟪p, ry x i⟫_ℝ ^ 2 then (1:ℝ) else 0) * ((c.μ - c.μ') / 10 ^ 8)
      + c.lam / 10 ^ 8 * ⟪p, ry x i⟫_ℝ ^ 2 : ℝ) ≤ pe c.S (⟪p, ry x i⟫_ℝ ^ 2) / (10 ^ 14 * 2 ^ 30) := by
    intro i
    have n := abs_real_inner_le_norm p (ry x i)
    rw [hp, ry_norm hU i, mul_one] at n
    have w0 : 0 ≤ ⟪p, ry x i⟫_ℝ ^ 2 := sq_nonneg _
    have w1 : ⟪p, ry x i⟫_ℝ ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) n
    set w := ⟪p, ry x i⟫_ℝ ^ 2
    rw [hp, le_div_iff₀ (by positivity)]
    by_cases h : (1 / 2 : ℝ) * 1 ^ 2 < w
    · have := pos_pe h2 (by norm_num) (by norm_num) (x := 1 - w) (by linarith) (by push_cast; linarith)
      rw [flip_pe, sub_sub_cancel, add_pe, sm_pe] at this
      simp only [pe_cons, pe_nil] at this
      push_cast at this
      rw [ite_eq_left h]; linarith
    · have := pos_pe h1 (by norm_num) (by norm_num) (x := w) w0 (by push_cast; linarith)
      rw [add_pe, sm_pe] at this
      simp only [pe_cons, pe_nil] at this
      push_cast at this
      rw [ite_eq_right h]; linarith
  rw [Finset.sum_div]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => key i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hits hU, ← Finset.mul_sum, sum_sq hU hp,
    Finset.sum_const, inc_card hU, nsmul_eq_mul]
  push_cast; ring

/-- **The energy, given test directions** `p k` with weights `w k` at each of which at least `M` bases fail. -/
theorem energy_test (hU : NoCap x T) {c : Cert} (hc : c.ok = true) {κ : Type*} (r : Finset κ) (p : κ → E) (w : κ → ℝ)
    (hp : ∀ k ∈ r, ‖p k‖ = 1) (w0 : ∀ k ∈ r, 0 ≤ w k) (w1 : ∑ k ∈ r, w k = 1) {M : ℝ} (hM : ∀ k ∈ r, M ≤ num x T (p k))
    {R : ℝ} (hR : ∑ k ∈ r, ∑ l ∈ r, w k * w l * pe c.K (⟪p k, p l⟫_ℝ ^ 2) ≤ R * (10 ^ 17 * 2 ^ 30)) {t : ℝ} (ht : 0 ≤ t) :
    2 * t * ((3 * c.μ + c.lam) / 10 ^ 8 * T.card - (T.card - M) * ((c.μ - c.μ') / 10 ^ 8)) - t ^ 2 * R ≤
      (∑ i ∈ inc T, ∑ j ∈ inc T, pe (cmb (fun t => t.a) c.L) (⟪ry x i, ry x j⟫_ℝ ^ 2)) / (10 ^ 11 * 2 ^ 30) := by
  have hc' := hc
  simp only [Cert.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc'
  obtain ⟨⟨⟨⟨⟨h0, -⟩, -⟩, -⟩, -⟩, h3⟩ := hc'
  have h3' : (c.μ' : ℝ) ≤ c.μ := by exact_mod_cast h3
  have sq := square c.L h0 (inc T) r (ry x) p w (fun i _ => ry_norm hU i) hp (t / 1000)
  have b : (3 * c.μ + c.lam) / 10 ^ 8 * T.card - (T.card - M) * ((c.μ - c.μ') / 10 ^ 8) ≤
      (∑ k ∈ r, w k * ∑ i ∈ inc T, pe c.S (⟪p k, ry x i⟫_ℝ ^ 2)) / (10 ^ 14 * 2 ^ 30) := by
    rw [Finset.sum_div]
    set q := (3 * c.μ + c.lam) / 10 ^ 8 * (T.card:ℝ) - (T.card - M) * ((c.μ - c.μ') / 10 ^ 8)
    calc q = ∑ k ∈ r, w k * q := by rw [← Finset.sum_mul, w1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun k hk => by
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (test_sum hU hc (hp k hk))) (w0 k hk)
        have : 0 ≤ ((c.μ:ℝ) - c.μ') / 10 ^ 8 := div_nonneg (by linarith) (by norm_num)
        have := mul_le_mul_of_nonneg_right (hM k hk) this
        simp only [q]; linarith
  have b' := mul_le_mul_of_nonneg_left b (mul_nonneg zero_le_two ht)
  have r' := mul_le_mul_of_nonneg_left hR (sq_nonneg t)
  rw [le_div_iff₀ (by positivity)]
  change 0 ≤ _ - 2 * (t / 1000) * (∑ k ∈ r, w k * ∑ i ∈ inc T, pe c.S (⟪p k, ry x i⟫_ℝ ^ 2)) + (t / 1000) ^ 2 *
    (∑ k ∈ r, ∑ l ∈ r, w k * w l * pe c.K (⟪p k, p l⟫_ℝ ^ 2)) at sq
  set A := ∑ k ∈ r, w k * ∑ i ∈ inc T, pe c.S (⟪p k, ry x i⟫_ℝ ^ 2)
  set B := ∑ k ∈ r, ∑ l ∈ r, w k * w l * pe c.K (⟪p k, p l⟫_ℝ ^ 2)
  set q := (3 * c.μ + c.lam) / 10 ^ 8 * (T.card:ℝ) - (T.card - M) * ((c.μ - c.μ') / 10 ^ 8)
  have e1 : 2 * t * (A / (10 ^ 14 * 2 ^ 30)) = 2 * (t / 1000) * A / (10 ^ 11 * 2 ^ 30) := by field_simp; norm_num
  rw [e1, le_div_iff₀ (by positivity)] at b'
  linarith

end IslandAreas
