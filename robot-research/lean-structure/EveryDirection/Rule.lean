import EveryDirection.Moments
import EveryDirection.Statement

/-!
# The rule for an arbitrary even density

`rule`: `K ≥ 0` a polynomial density.  The integral of `K(p·q)` over `region x T Q P Z` is at least
`2 D - ∑ (gaps) - ∑_P (D - cap) - ∑_Z cap`, `D` the mean of `K`.
-/

open MeasureTheory Set
open Polygon PatternRule
open scoped InnerProductSpace ENNReal
open Classical TriangleRules OneMistake Islands Exchange

namespace EveryDirection

open StarBases (gap g c45 un norm_un)

variable {V : Type} {x : V → E} {T Q : Finset (Finset V)}

lemma near_cap (y : E) : {q | Near q y} = StarBases.cap y := rfl

lemma cs_un {p y : E} (hp : ‖p‖ = 1) : ⟪p, un y⟫_ℝ ^ 2 = cs p y := by
  unfold cs un; rw [inner_smul_right, hp]; field_simp

lemma cs_mem {p y : E} (hp : ‖p‖ = 1) (hy : y ≠ 0) : cs p y ∈ Icc (0:ℝ) 1 := by
  have := sq_mem hp (un y)
  rwa [norm_un hy, one_pow, div_one, cs_un hp] at this

/-- The members of an orthogonal triple. -/
lemma triple {t : Finset V} (ht : (orthGraph x).IsNClique 3 t) : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ t = {a, b, c} ∧
    ⟪x a, x b⟫_ℝ = 0 ∧ ⟪x a, x c⟫_ℝ = 0 ∧ ⟪x b, x c⟫_ℝ = 0 := by
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := Finset.card_eq_three.1 ht.card_eq
  have k := ht.isClique
  exact ⟨a, b, c, ab, ac, bc, rfl, (k (by simp) (by simp) ab).2, (k (by simp) (by simp) ac).2, (k (by simp) (by simp) bc).2⟩

/-- The squared cosines with a base add up to 1. -/
lemma cs_sum (h0 : ∀ v, x v ≠ 0) {t : Finset V} (ht : (orthGraph x).IsNClique 3 t) {p : E} (hp : ‖p‖ = 1) :
    ∑ v ∈ t, cs p (x v) = 1 := by
  obtain ⟨a, b, c, ab, ac, bc, rfl, o1, o2, o3⟩ := triple ht
  have := StarBases.norm_sq_frame (norm_un (h0 a)) (norm_un (h0 b)) (norm_un (h0 c)) (StarBases.inner_un o1)
    (StarBases.inner_un o2) (StarBases.inner_un o3) p p
  rw [real_inner_self_eq_norm_sq, hp] at this
  rw [Finset.sum_insert (by simp [ab, ac]), Finset.sum_insert (by simp [bc]), Finset.sum_singleton,
    ← cs_un hp, ← cs_un hp, ← cs_un hp]
  linarith

/-- The gap of a base as a function. -/
lemma gap_ind (h0 : ∀ v, x v ≠ 0) {t : Finset V} (ht : (orthGraph x).IsNClique 3 t) (q : E) :
    (if ∀ v ∈ t, ¬Near q (x v) then (1:ℝ) else 0) = 1 - ∑ v ∈ t, (StarBases.cap (x v)).indicator (1 : E → ℝ) q := by
  by_cases h : ∀ v ∈ t, ¬Near q (x v)
  · rw [ite_eq_left h, Finset.sum_eq_zero fun v hv => indicator_of_notMem (show q ∉ StarBases.cap (x v) from h v hv) _, sub_zero]
  · rw [ite_eq_right h]; push Not at h
    obtain ⟨v, hv, hn⟩ := h
    rw [Finset.sum_eq_single_of_mem v hv, indicator_of_mem (show q ∈ StarBases.cap (x v) from hn)]
    · simp
    · intro w hw hwv
      refine indicator_of_notMem (fun hn' => ?_) _
      exact StarBases.near_not_orth (h0 w) (h0 v) hn' hn (ht.isClique hw hv hwv).2

/-- The mean of the density over the gap of `t`. -/
noncomputable def gapMean (k : List ℚ) (x : V → E) (p : E) (t : Finset V) : ℝ := tot k 0 - ∑ v ∈ t, sel k (cs p (x v))

lemma cap_int (k : List ℚ) {p : E} (hp : ‖p‖ = 1) (y : E) :
    Integrable (fun q => (StarBases.cap y).indicator 1 q * dens k p q) dir := by
  have : (fun q => (StarBases.cap y).indicator (1 : E → ℝ) q * dens k p q) = (StarBases.cap y).indicator (dens k p) := by
    funext q; by_cases h : q ∈ StarBases.cap y <;> simp [h]
  rw [this]; exact (dens_int k hp).indicator (StarBases.measurableSet_cap y)

lemma cap_val (k : List ℚ) {p : E} (hp : ‖p‖ = 1) {y : E} (hy : y ≠ 0) :
    ∫ q, (StarBases.cap y).indicator 1 q * dens k p q ∂dir = sel k (cs p y) := by
  have : (fun q => (StarBases.cap y).indicator (1 : E → ℝ) q * dens k p q) = (StarBases.cap y).indicator (dens k p) := by
    funext q; by_cases h : q ∈ StarBases.cap y <;> simp [h]
  rw [this, integral_indicator (StarBases.measurableSet_cap y), ← StarBases.cap_un hy, cap_dens k hp (norm_un hy), cs_un hp]

/-- **Every gap.** -/
lemma gap_val (h0 : ∀ v, x v ≠ 0) (k : List ℚ) {p : E} (hp : ‖p‖ = 1) {t : Finset V} (ht : (orthGraph x).IsNClique 3 t) :
    Integrable (fun q => (if ∀ v ∈ t, ¬Near q (x v) then (1:ℝ) else 0) * dens k p q) dir ∧
    ∫ q, (if ∀ v ∈ t, ¬Near q (x v) then (1:ℝ) else 0) * dens k p q ∂dir = gapMean k x p t := by
  simp only [gap_ind h0 ht, sub_mul, one_mul, Finset.sum_mul]
  have i := integrable_finsetSum t fun v _ => cap_int k hp (x v)
  refine ⟨(dens_int k hp).sub i, ?_⟩
  rw [integral_sub (dens_int k hp) i, mean_dens k hp, integral_finsetSum t fun v _ => cap_int k hp (x v), gapMean]
  exact congrArg _ (Finset.sum_congr rfl fun v _ => cap_val k hp (h0 v))

lemma sh_null {X : Set E} (h : StarBases.sh X ≤ 0) : TenBases.ballMeasure X = 0 := by
  have fin : IsFiniteMeasure TenBases.ballMeasure := ⟨by rw [TenBases.ballMeasure_univ]; exact ENNReal.ofReal_lt_top⟩
  have : StarBases.sh X = 0 := le_antisymm h (StarBases.sh_nonneg X)
  unfold StarBases.sh at this
  rcases div_eq_zero_iff.1 this with q | q
  · exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 q
  · exact absurd q StarBases.ball_pos.ne'

/-- The circle at 45 degrees from an axis is a null set (as in `FrameCover`, copied to avoid that import). -/
lemma circle_null {a : E} (ha : ‖a‖ = 1) : TenBases.ballMeasure {p | ⟪p, a⟫_ℝ ^ 2 = 1 / 2 * ‖p‖ ^ 2} = 0 := by
  have z : TenBases.ballMeasure {(0:E)} = 0 := by
    unfold TenBases.ballMeasure; exact le_antisymm ((Measure.restrict_apply_le _ _).trans (measure_singleton _).le) zero_le
  have m : ∀ t : ℝ, MeasurableSet {p : E | t * ‖p‖ ^ 2 < ⟪p, a⟫_ℝ ^ 2} := fun t =>
    (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  refine sh_null (le_of_forall_pos_le_add fun ε hε => ?_)
  let s := √(1 / 2 : ℝ)
  have s0 : 0 < s := by positivity
  have ss : s ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have s1 : s < 1 := by nlinarith
  let q := max (s - ε) (s / 2)
  have q0 : 0 < q := lt_max_of_lt_right (by linarith)
  have q1 : q < s := max_lt (by linarith) (by linarith)
  have c1 := StarBases.sh_cone (q ^ 2) (by positivity) (by nlinarith) a ha
  have c2 := StarBases.sh_cone (1 / 2) (by norm_num) (by norm_num) a ha
  rw [Real.sqrt_sq q0.le] at c1
  have u := StarBases.sh_union (A := {p : E | ⟪p, a⟫_ℝ ^ 2 = 1 / 2 * ‖p‖ ^ 2} \ {0}) (B := {p : E | 1 / 2 * ‖p‖ ^ 2 < ⟪p, a⟫_ℝ ^ 2})
    (Set.disjoint_left.2 fun p h1 h2 => (ne_of_gt h2) h1.1) (m _)
  have sub : ({p : E | ⟪p, a⟫_ℝ ^ 2 = 1 / 2 * ‖p‖ ^ 2} \ {0}) ∪ {p : E | 1 / 2 * ‖p‖ ^ 2 < ⟪p, a⟫_ℝ ^ 2} ⊆
      {p : E | q ^ 2 * ‖p‖ ^ 2 < ⟪p, a⟫_ℝ ^ 2} := by
    have qq : q ^ 2 < 1 / 2 := by rw [← ss]; nlinarith
    rintro p (⟨h1, h2⟩ | h1)
    · have : 0 < ‖p‖ := norm_pos_iff.2 h2
      have h1 : ⟪p, a⟫_ℝ ^ 2 = 1 / 2 * ‖p‖ ^ 2 := h1
      show q ^ 2 * ‖p‖ ^ 2 < ⟪p, a⟫_ℝ ^ 2
      rw [h1]; have : 0 < ‖p‖ ^ 2 := by positivity
      nlinarith
    · have h1 : 1 / 2 * ‖p‖ ^ 2 < ⟪p, a⟫_ℝ ^ 2 := h1
      show q ^ 2 * ‖p‖ ^ 2 < ⟪p, a⟫_ℝ ^ 2
      nlinarith [sq_nonneg ‖p‖]
  have v := StarBases.sh_mono sub
  rw [u, c1, c2] at v
  have w : StarBases.sh {p : E | ⟪p, a⟫_ℝ ^ 2 = 1 / 2 * ‖p‖ ^ 2} ≤ StarBases.sh ({p : E | ⟪p, a⟫_ℝ ^ 2 = 1 / 2 * ‖p‖ ^ 2} \ {0}) := by
    unfold StarBases.sh Measure.real
    rw [measure_sdiff_null z]
  have : s - ε ≤ q := le_max_left _ _
  show _ ≤ 0 + ε
  linarith

/-- The circle around `z` is a null set. -/
lemma circle_ae {z : E} (hz : z ≠ 0) : ∀ᵐ q ∂dir, Near q z ∨ Far q z := by
  have h := circle_null (norm_un hz)
  have h' : dir {p : E | ⟪p, un z⟫_ℝ ^ 2 = 1 / 2 * ‖p‖ ^ 2} = 0 := by rw [OddCycleMean.dir_apply, h, mul_zero]
  have : ∀ᵐ q ∂dir, ¬⟪q, un z⟫_ℝ ^ 2 = 1 / 2 * ‖q‖ ^ 2 := by rw [ae_iff]; simpa using h'
  filter_upwards [this] with q hq
  have nz := norm_pos_iff.2 hz
  rcases lt_trichotomy (‖q‖ ^ 2 * ‖z‖ ^ 2) (2 * ⟪q, z⟫_ℝ ^ 2) with h | h | h
  · exact Or.inl h
  · refine absurd ?_ hq
    unfold un; rw [inner_smul_right, mul_pow]; field_simp; linarith
  · exact Or.inr h

lemma measurable_far (z : E) : MeasurableSet {q | Far q z} := (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet

lemma not_both {q z : E} (h1 : Near q z) (h2 : Far q z) : False := lt_asymm h1 h2

lemma measurable_failing (x : V → E) (T : Finset (Finset V)) : MeasurableSet (single x T) := by
  have : single x T = {q | ∑ t ∈ T, (if ∀ v ∈ t, ¬Near q (x v) then (1:ℝ) else 0) = 1} := by
    ext q
    show (failing T (cap x q)).card = 1 ↔ _
    unfold failing
    rw [Finset.card_filter, mem_ofPred_eq]
    have e : (∑ t ∈ T, (if ∀ v ∈ t, ¬Near q (x v) then (1:ℝ) else 0)) =
      ((∑ t ∈ T, if ∀ v ∈ t, v ∉ cap x q then 1 else 0 : ℕ) : ℝ) := by push_cast; rfl
    rw [e]; exact_mod_cast Iff.rfl
  rw [this]
  refine measurableSet_eq_fun (Finset.measurable_sum _ fun t _ => Measurable.ite ?_ measurable_const measurable_const) measurable_const
  have : {q : E | ∀ v ∈ t, ¬Near q (x v)} = ⋂ v ∈ t, (StarBases.cap (x v))ᶜ := by ext q; simp; rfl
  rw [this]
  exact Finset.measurableSet_biInter _ fun v _ => (StarBases.measurableSet_cap _).compl

lemma measurable_region (x : V → E) (T Q : Finset (Finset V)) (P Z : Finset E) : MeasurableSet (region x T Q P Z) := by
  have : region x T Q P Z = single x T ∩ ((⋂ t ∈ Q, ⋃ v ∈ t, StarBases.cap (x v)) ∩ ((⋂ y ∈ P, StarBases.cap y) ∩
      ⋂ z ∈ Z, {q | Far q z})) := by
    ext q; simp only [region, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]; rfl
  rw [this]
  exact (measurable_failing x T).inter ((Finset.measurableSet_biInter _ fun t _ => Finset.measurableSet_biUnion _ fun v _ =>
    StarBases.measurableSet_cap _).inter ((Finset.measurableSet_biInter _ fun y _ => StarBases.measurableSet_cap y).inter
    (Finset.measurableSet_biInter _ fun z _ => measurable_far z)))

/-- At every direction except 0 a base fails. -/
lemma NoCap.pos (h : NoCap x T) {q : E} (hq : q ≠ 0) : 1 ≤ (failing T (cap x q)).card := by
  obtain ⟨t, ht, hf⟩ := h.stuck q hq
  exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hf⟩⟩

/-- The inequality at one direction. -/
lemma pointwise (h : NoCap x T) {P Z : Finset E} {q : E} (hq : q ≠ 0) (hZ : ∀ z ∈ Z, Near q z ∨ Far q z) :
    2 - ∑ t ∈ T, (if ∀ v ∈ t, ¬Near q (x v) then (1:ℝ) else 0) - ∑ t ∈ Q, (if ∀ v ∈ t, ¬Near q (x v) then (1:ℝ) else 0)
      - ∑ y ∈ P, (1 - (StarBases.cap y).indicator (1 : E → ℝ) q) - ∑ z ∈ Z, (StarBases.cap z).indicator (1 : E → ℝ) q ≤
      (region x T Q P Z).indicator 1 q := by
  have e : ∑ t ∈ T, (if ∀ v ∈ t, ¬Near q (x v) then (1:ℝ) else 0) = ((failing T (cap x q)).card : ℝ) := by
    unfold failing; rw [Finset.card_filter]; push_cast; rfl
  have h1 := h.pos hq
  have q0 : ∀ t ∈ Q, (0:ℝ) ≤ (if ∀ v ∈ t, ¬Near q (x v) then (1:ℝ) else 0) := fun t _ => by split_ifs <;> norm_num
  have p0 : ∀ y ∈ P, (0:ℝ) ≤ 1 - (StarBases.cap y).indicator (1 : E → ℝ) q := fun y _ => by
    by_cases k : q ∈ StarBases.cap y <;> simp [k]
  have z0 : ∀ z ∈ Z, (0:ℝ) ≤ (StarBases.cap z).indicator (1 : E → ℝ) q := fun z _ =>
    indicator_nonneg (fun _ _ => zero_le_one) _
  have s1 := Finset.sum_nonneg q0
  have s2 := Finset.sum_nonneg p0
  have s3 := Finset.sum_nonneg z0
  have i0 : (0:ℝ) ≤ (region x T Q P Z).indicator (1 : E → ℝ) q := indicator_nonneg (fun _ _ => zero_le_one) _
  rw [e]
  by_cases c : (failing T (cap x q)).card = 1
  swap
  · have : (2:ℝ) ≤ (failing T (cap x q)).card := by exact_mod_cast (show 2 ≤ (failing T (cap x q)).card by omega)
    linarith
  rw [c]; push_cast
  by_cases c1 : ∀ t ∈ Q, ∃ v ∈ t, Near q (x v)
  swap
  · push Not at c1
    obtain ⟨t, ht, hf⟩ := c1
    have := Finset.single_le_sum q0 ht
    rw [ite_eq_left hf] at this; linarith
  by_cases c2 : ∀ y ∈ P, Near q y
  swap
  · push Not at c2
    obtain ⟨y, hy, hf⟩ := c2
    have := Finset.single_le_sum p0 hy
    rw [indicator_of_notMem (show q ∉ StarBases.cap y from hf)] at this; linarith
  by_cases c3 : ∀ z ∈ Z, Far q z
  swap
  · push Not at c3
    obtain ⟨z, hz, hf⟩ := c3
    have := Finset.single_le_sum z0 hz
    rw [indicator_of_mem (show q ∈ StarBases.cap z from (hZ z hz).resolve_right hf)] at this
    simp only [Pi.one_apply] at this; linarith
  rw [indicator_of_mem (show q ∈ region x T Q P Z from ⟨c, c1, c2, c3⟩)]
  simp only [Pi.one_apply]; linarith

/-- **The rule for any density.** -/
theorem rule (h : NoCap x T) (hQ : Triples x Q) {P Z : Finset E} (hP : ∀ y ∈ P, y ≠ 0) (hZ : ∀ z ∈ Z, z ≠ 0)
    {k : List ℚ} (hk : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ pq k s) {p : E} (hp : ‖p‖ = 1) :
    2 * (tot k 0 : ℝ) - ∑ t ∈ T, gapMean k x p t - ∑ t ∈ Q, gapMean k x p t - ∑ y ∈ P, (tot k 0 - sel k (cs p y)) -
      ∑ z ∈ Z, sel k (cs p z) ≤ ∫ q in region x T Q P Z, dens k p q ∂dir := by
  have mR := measurable_region x T Q P Z
  have iD := dens_int k hp
  have hZ' : ∀ᵐ q ∂dir, ∀ z ∈ Z, Near q z ∨ Far q z := (Finset.eventually_all Z).2 fun z hz => circle_ae (hZ z hz)
  have key : ∀ᵐ q ∂dir, 2 * dens k p q - ∑ t ∈ T, (if ∀ v ∈ t, ¬Near q (x v) then (1:ℝ) else 0) * dens k p q
      - ∑ t ∈ Q, (if ∀ v ∈ t, ¬Near q (x v) then (1:ℝ) else 0) * dens k p q
      - ∑ y ∈ P, (dens k p q - (StarBases.cap y).indicator (1 : E → ℝ) q * dens k p q)
      - ∑ z ∈ Z, (StarBases.cap z).indicator (1 : E → ℝ) q * dens k p q ≤ (region x T Q P Z).indicator (dens k p) q := by
    filter_upwards [OddCycleMean.dir_ne, hZ'] with q hq hz
    have h1 := mul_le_mul_of_nonneg_right (pointwise (Q := Q) (P := P) h hq hz) (hk _ (sq_mem hp q))
    have e : (region x T Q P Z).indicator (dens k p) q = (region x T Q P Z).indicator (1 : E → ℝ) q * pq k (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2) := by
      by_cases k' : q ∈ region x T Q P Z <;> simp [k', dens]
    rw [e]
    refine le_trans (le_of_eq ?_) h1
    simp only [sub_mul, Finset.sum_mul, one_mul, dens]
  have iT := integrable_finsetSum T fun t ht => (gap_val h.ne_zero k hp (h.triples t ht)).1
  have iQ := integrable_finsetSum Q fun t ht => (gap_val h.ne_zero k hp (hQ t ht)).1
  have iP1 : ∀ y : E, Integrable (fun q => dens k p q - (StarBases.cap y).indicator (1 : E → ℝ) q * dens k p q) dir := fun y =>
    iD.sub (cap_int k hp y)
  have iP := integrable_finsetSum P fun y _ => iP1 y
  have iZ := integrable_finsetSum Z fun z _ => cap_int k hp z
  have i2 := iD.const_mul 2
  have := integral_mono_ae ((((i2.sub iT).sub iQ).sub iP).sub iZ) (iD.indicator mR) key
  rw [integral_indicator mR] at this
  refine le_trans (le_of_eq ?_) this
  rw [integral_sub' (((i2.sub iT).sub iQ).sub iP) iZ, integral_sub' ((i2.sub iT).sub iQ) iP, integral_sub' (i2.sub iT) iQ,
    integral_sub' i2 iT, integral_const_mul, mean_dens k hp, integral_finsetSum T fun t ht => (gap_val h.ne_zero k hp (h.triples t ht)).1,
    integral_finsetSum Q fun t ht => (gap_val h.ne_zero k hp (hQ t ht)).1, integral_finsetSum P fun y _ => iP1 y,
    integral_finsetSum Z fun z _ => cap_int k hp z, Finset.sum_congr rfl fun t ht => (gap_val h.ne_zero k hp (h.triples t ht)).2,
    Finset.sum_congr rfl fun t ht => (gap_val h.ne_zero k hp (hQ t ht)).2,
    Finset.sum_congr rfl fun z hz => cap_val k hp (hZ z hz)]
  congr 2
  refine Finset.sum_congr rfl fun y hy => ?_
  have := integral_sub iD (cap_int k hp y)
  rw [mean_dens k hp, cap_val k hp (hP y hy)] at this
  exact this.symm

end EveryDirection
