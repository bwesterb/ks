import OverlapIslands.Lens
import Islands.Count

/-!
# The number of failing bases: mean and second moment

`m(p)` = number of failing bases, `h(p) = |T| - m(p)` = number of pairs (base, ray of it) with the ray near `p`.
Everything is written with shares of sets: `avg` turns an inequality between step functions into one between
shares.  `moment`: the inequality for the area with one failure in terms of the shares of two caps.
-/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical TriangleRules OneMistake Islands

namespace OverlapIslands

open StarBases (sh c45 un norm_un)
open TenBases (ballMeasure)

/-- From step functions to shares. -/
lemma avg {ι : Type*} (s : Finset ι) (c : ι → ℝ) (A : ι → Set E) (mA : ∀ i ∈ s, MeasurableSet (A i)) (c0 : ℝ)
    (h : ∀ p : E, p ≠ 0 → c0 ≤ ∑ i ∈ s, c i * (A i).indicator 1 p) : c0 ≤ ∑ i ∈ s, c i * sh (A i) := by
  have fin : IsFiniteMeasure ballMeasure := ⟨by rw [TenBases.ballMeasure_univ]; exact ENNReal.ofReal_lt_top⟩
  have i1 : ∀ i ∈ s, Integrable (fun p => c i * (A i).indicator (1 : E → ℝ) p) ballMeasure := fun i hi =>
    ((integrable_const (1:ℝ)).indicator (mA i hi)).const_mul _
  have ae : ∀ᵐ p ∂ballMeasure, p ≠ 0 := by
    unfold TenBases.ballMeasure
    exact ae_restrict_of_ae (by rw [ae_iff]; simp)
  have h1 := integral_mono_ae (integrable_const c0) (integrable_finsetSum s i1) (ae.mono h)
  rw [integral_finsetSum s i1, integral_const, smul_eq_mul] at h1
  have e : ∀ i ∈ s, ∫ p, c i * (A i).indicator (1 : E → ℝ) p ∂ballMeasure = 4 / 3 * Real.pi * (c i * sh (A i)) := by
    intro i hi
    rw [integral_const_mul, integral_indicator_one (mA i hi)]
    unfold StarBases.sh; field_simp
  have v : ballMeasure.real univ = 4 / 3 * Real.pi := by
    rw [Measure.real, TenBases.ballMeasure_univ, ENNReal.toReal_ofReal StarBases.ball_pos.le]
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, v] at h1
  exact le_of_mul_le_mul_left h1 StarBases.ball_pos

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- Pairs (set, ray). -/
abbrev Pr (V : Type) := Σ _ : Finset V, V

/-- All pairs (base, ray of it). -/
def inc (T : Finset (Finset V)) : Finset (Pr V) := T.sigma fun A => A

/-- The unit vector of the ray of such a pair. -/
noncomputable def ry (x : V → E) (i : Pr V) : E := un (x i.2)

/-- The number of failing bases at `p`. -/
noncomputable def num (x : V → E) (T : Finset (Finset V)) (p : E) : ℕ := (failing T (cap x p)).card

/-- Ordered pairs with the same ray: `∑ d_v²`. -/
noncomputable def same (T : Finset (Finset V)) : Finset (Pr V × Pr V) :=
  {q ∈ inc T ×ˢ inc T | q.1.2 = q.2.2}

section
variable (hU : Uncolourable x T)
include hU

lemma ry_norm (i : Pr V) : ‖ry x i‖ = 1 := norm_un (hU.ne_zero _)

lemma base_sum {A : Finset V} (hA : A ∈ T) {p : E} (hp : ‖p‖ = 1) : ∑ v ∈ A, ⟪p, un (x v)⟫_ℝ ^ 2 = 1 := by
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := Finset.card_eq_three.1 (hU.triples A hA).card_eq
  have cA := cliques hU _ hA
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
        exact StarBases.near_not_orth (hU.ne_zero w) (hU.ne_zero v) hn' hn (cliques hU A hA w hw v hv hwv).2
  unfold num failing inc
  rw [Finset.card_filter, Finset.sum_sigma]; push_cast
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl e]; simp

lemma num_pos (p : E) : 1 ≤ num x T p := by unfold num; rw [cap_eq]; exact one_fails hU p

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

/-- **The second moment and the area with one failure.**  `S` is any measurable set, `α` a number with
`α (1{m = 1} + 1_S) ≥ α (2 - m) + (m - 1)(m - 2)` everywhere. -/
theorem moment {S : Set E} (mS : MeasurableSet S) (α : ℝ)
    (h : ∀ p : E, p ≠ 0 → α * (2 - num x T p) + ((num x T p : ℝ) - 1) * (num x T p - 2) ≤
      α * (single x T).indicator 1 p + α * S.indicator 1 p) :
    α * (2 - T.card + 3 * T.card * (1 - c45)) + (T.card ^ 2 - 6 * T.card ^ 2 * (1 - c45)
      + ∑ i ∈ inc T, ∑ j ∈ inc T, sh (StarBases.cap (ry x i) ∩ StarBases.cap (ry x j)))
      - 3 * T.card + 9 * T.card * (1 - c45) + 2 ≤ α * (sh (single x T) + sh S) := by
  have m1 : MeasurableSet (single x T) := measurable_num hU 1
  -- all sets in one list
  let A : (Unit ⊕ Unit) ⊕ (Pr V ⊕ (Pr V × Pr V)) → Set E := Sum.elim (Sum.elim (fun _ => single x T) fun _ => S)
    (Sum.elim (fun i => StarBases.cap (x i.2)) fun q => StarBases.cap (x q.1.2) ∩ StarBases.cap (x q.2.2))
  let c : (Unit ⊕ Unit) ⊕ (Pr V ⊕ (Pr V × Pr V)) → ℝ := Sum.elim (Sum.elim (fun _ => α) fun _ => α) (Sum.elim (fun _ => 2 * T.card - 3 - α) fun _ => -1)
  let s : Finset ((Unit ⊕ Unit) ⊕ (Pr V ⊕ (Pr V × Pr V))) := (Finset.univ.disjSum Finset.univ).disjSum ((inc T).disjSum (inc T ×ˢ inc T))
  have key := avg s c A ?_ (α * (2 - T.card) + T.card ^ 2 - 3 * T.card + 2) ?_
  · simp only [s, c, A, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton,
      Finset.sum_product] at key
    have e1 : ∀ i : Pr V, sh (StarBases.cap (x i.2)) = 1 - c45 := fun i => StarBases.sh_cap (hU.ne_zero _)
    have e2 : ∀ i j : Pr V, StarBases.cap (ry x i) ∩ StarBases.cap (ry x j) =
        StarBases.cap (x i.2) ∩ StarBases.cap (x j.2) := fun i j => by
      unfold ry; rw [StarBases.cap_un (hU.ne_zero _), StarBases.cap_un (hU.ne_zero _)]
    simp only [e1, Finset.sum_const, inc_card hU, nsmul_eq_mul, ← Finset.mul_sum] at key
    simp only [e2]
    push_cast at key
    linarith
  · intro i _
    rcases i with (_ | _) | (i | q)
    exacts [m1, mS, StarBases.measurableSet_cap _, (StarBases.measurableSet_cap _).inter (StarBases.measurableSet_cap _)]
  · intro p hp
    simp only [s, c, A, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton,
      Finset.sum_product, inter_indicator_one, Pi.mul_apply, ← Finset.mul_sum, ← Finset.sum_mul]
    have h1 := h p hp
    have h2 := num_add hU p
    set y := ∑ i ∈ inc T, (StarBases.cap (x i.2)).indicator (1 : E → ℝ) p
    have : (num x T p : ℝ) = T.card - y := by linarith
    rw [this] at h1
    linarith
end

/-- `∑ d_v² ≥ 9 |T| - 2 n` for `n` rays in the bases. -/
lemma same_ge (hU : Uncolourable x T) : 9 * (T.card : ℝ) - 2 * (T.biUnion id).card ≤ (same T).card := by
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
  have s1 : ∑ v ∈ W, d v = 3 * T.card := by
    rw [← inc_card hU, Finset.card_eq_sum_card_fiberwise (f := fun i : Pr V => i.2) (t := W) (s := inc T) fun i hi => mem i hi]
    exact Finset.sum_congr rfl fun v _ => (fib v).symm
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
  have s3 : ∀ v ∈ W, 3 * (d v : ℝ) - 2 ≤ (d v : ℝ) ^ 2 := by
    intro v _
    rcases Nat.lt_or_ge (d v) 2 with h | h
    · have : d v = 0 ∨ d v = 1 := by omega
      rcases this with h | h <;> rw [h] <;> norm_num
    · have : (2:ℝ) ≤ d v := by exact_mod_cast h
      nlinarith
  have s4 := Finset.sum_le_sum s3
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at s4
  have s1' : ∑ v ∈ W, (d v : ℝ) = 3 * T.card := by exact_mod_cast s1
  have s2' : ((same T).card : ℝ) = ∑ v ∈ W, (d v : ℝ) ^ 2 := by exact_mod_cast s2
  rw [s2']; rw [s1'] at s4; linarith

end OverlapIslands
