import OddHoles.Count

/-!
# Bound (4) of 052 from Lévy's inequality

`holeMean_levy`: on every odd hole the least squared cosine has mean at most `(2 - √2)/6`.
-/

open MeasureTheory Set TriangleRules Classical
open StarBases PatternRule SharedWinner
open scoped InnerProductSpace

namespace OddHoles

/-! ### 1. Caps -/

lemma dir_ne : ∀ᵐ p : E ∂dir, p ≠ 0 := TakeOver.dir_ac.ae_le (Measure.ae_ne volume 0)

lemma un_eq (p : E) : un p = ‖p‖⁻¹ • p := by simp [un]

lemma measurable_un : Measurable (un : E → E) := by
  have : (un : E → E) = fun p => ‖p‖⁻¹ • p := funext un_eq
  rw [this]; fun_prop

lemma share_nonneg (A : Set E) : 0 ≤ share A := measureReal_nonneg

lemma share_mono {A B : Set E} (h : A ⊆ B) : share A ≤ share B := measureReal_mono fun _ hp => h hp

lemma share_neg (A : Set E) (mA : MeasurableSet A) : share {q | -q ∈ A} = share A := by
  have h := (dir_preserving (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E)).measureReal_preimage (s := {p | un p ∈ A}) (measurable_un mA).nullMeasurableSet
  rw [share, share, ← h]
  congr 1; ext p
  simp [un_eq]

lemma share_disj {A B : Set E} (h : Disjoint A B) (mB : MeasurableSet B) : share (A ∪ B) = share A + share B :=
  measureReal_union (disjoint_left.2 fun _ h1 h2 => disjoint_left.1 h h1 h2) (measurable_un mB)

lemma share_le_one (A : Set E) : share A ≤ 1 := measureReal_le_one

lemma share_ht {a : E} (ha : ‖a‖ = 1) {I : Set ℝ} (mI : MeasurableSet I) : share {q | ‖q‖ = 1 ∧ |⟪a, q⟫_ℝ| ∈ I} = (volume (I ∩ Icc 0 1)).toReal := by
  have h : dir (ht a ⁻¹' I) = volume (I ∩ Icc 0 1) := by
    rw [← Measure.map_apply (measurable_ht a) mI, map_ht ha, Measure.restrict_apply mI]
  rw [← h, share, measureReal_def]
  congr 1
  refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [dir_ne] with p hp
  have e : |⟪a, un p⟫_ℝ| = ht a p := by
    rw [un_eq, real_inner_smul_right, abs_mul, abs_inv, abs_norm, ht, real_inner_comm]; ring
  show (‖un p‖ = 1 ∧ |⟪a, un p⟫_ℝ| ∈ I) ↔ ht a p ∈ I
  rw [e, norm_un hp]; simp

/-- Two opposite caps. -/
lemma share_two {a : E} (_ : ‖a‖ = 1) {J : Set ℝ} (mJ : MeasurableSet J) (pos : ∀ z ∈ J, 0 < z) :
    share {q | ‖q‖ = 1 ∧ |⟪a, q⟫_ℝ| ∈ J} = 2 * share {q | ‖q‖ = 1 ∧ ⟪a, q⟫_ℝ ∈ J} := by
  have m1 : MeasurableSet {q : E | ‖q‖ = 1 ∧ ⟪a, q⟫_ℝ ∈ J} :=
    (measurableSet_eq_fun measurable_norm measurable_const).inter ((by fun_prop : Measurable fun q : E => ⟪a, q⟫_ℝ) mJ)
  have m2 : MeasurableSet {q : E | -q ∈ {q : E | ‖q‖ = 1 ∧ ⟪a, q⟫_ℝ ∈ J}} := measurable_neg m1
  have e : {q : E | ‖q‖ = 1 ∧ |⟪a, q⟫_ℝ| ∈ J} = {q | ‖q‖ = 1 ∧ ⟪a, q⟫_ℝ ∈ J} ∪ {q | -q ∈ {q : E | ‖q‖ = 1 ∧ ⟪a, q⟫_ℝ ∈ J}} := by
    ext q
    simp only [mem_union, mem_ofPred_eq, norm_neg, inner_neg_right]
    constructor
    · rintro ⟨h1, h2⟩
      rcases abs_choice ⟪a, q⟫_ℝ with h | h <;> rw [h] at h2
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨h1, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by rwa [abs_of_pos (pos _ h2)]⟩
      · refine ⟨h1, ?_⟩
        have := pos _ h2
        rwa [abs_of_neg (by linarith)]
  rw [e, share_disj _ m2, share_neg _ m1]
  · ring
  · rw [disjoint_left]
    rintro q ⟨-, h2⟩ ⟨-, h4⟩
    have := pos _ h2; have := pos _ h4
    rw [inner_neg_right] at this
    linarith

lemma cap_open' {a : E} (ha : ‖a‖ = 1) {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : share {q | ‖q‖ = 1 ∧ z < ⟪a, q⟫_ℝ} = (1 - z) / 2 := by
  have h := share_two ha (J := Ioi z) measurableSet_Ioi (fun w hw => h0.trans_lt hw)
  rw [share_ht ha measurableSet_Ioi, show Ioi z ∩ Icc (0:ℝ) 1 = Ioc z 1 by ext w; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]; constructor <;> intro h <;> [exact ⟨h.1, h.2.2⟩; exact ⟨h.1, by linarith [h.1], h.2⟩],
    Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)] at h
  simp only [mem_Ioi] at h
  linarith

lemma share_all : share {q : E | ‖q‖ = 1} = 1 := by
  have : dir {p : E | un p ∈ {q : E | ‖q‖ = 1}} = dir univ := by
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [dir_ne] with p hp
    exact iff_of_true (norm_un hp) trivial
  rw [share, measureReal_def, this, measure_univ, ENNReal.toReal_one]

lemma share_compl {P : E → Prop} (mP : MeasurableSet {q : E | ‖q‖ = 1 ∧ P q}) : share {q | ‖q‖ = 1 ∧ ¬P q} = 1 - share {q | ‖q‖ = 1 ∧ P q} := by
  rw [eq_sub_iff_add_eq, ← share_disj _ mP]
  · refine Eq.trans ?_ share_all; congr 1; ext q; simp only [mem_union, mem_ofPred_eq]; tauto
  · rw [disjoint_left]; rintro q ⟨-, h⟩ ⟨-, h'⟩; exact h h'

lemma cap_closed {a : E} (ha : ‖a‖ = 1) {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : share {q | ‖q‖ = 1 ∧ z ≤ ⟪a, q⟫_ℝ} = (1 - z) / 2 := by
  rcases h0.eq_or_lt with rfl | h0
  · have h := cap_open' (a := -a) (by rwa [norm_neg]) le_rfl zero_le_one
    have m : MeasurableSet {q : E | ‖q‖ = 1 ∧ 0 < ⟪-a, q⟫_ℝ} :=
      (measurableSet_eq_fun measurable_norm measurable_const).inter (measurableSet_lt measurable_const (by fun_prop : Measurable fun q : E => ⟪-a, q⟫_ℝ))
    have := share_compl m
    rw [h] at this
    simp only [inner_neg_left, Left.neg_pos_iff, not_lt] at this
    rw [this]; norm_num
  · have h := share_two ha (J := Ici z) measurableSet_Ici (fun w hw => h0.trans_le hw)
    rw [share_ht ha measurableSet_Ici, show Ici z ∩ Icc (0:ℝ) 1 = Icc z 1 by ext w; simp only [mem_inter_iff, mem_Ici, mem_Icc]; constructor <;> intro h <;> [exact ⟨h.1, h.2.2⟩; exact ⟨h.1, by linarith [h.1], h.2⟩],
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at h
    simp only [mem_Ici] at h
    linarith

lemma cap_open {a : E} (ha : ‖a‖ = 1) {z : ℝ} (h0 : -1 ≤ z) (h1 : z ≤ 1) : share {q | ‖q‖ = 1 ∧ z < ⟪a, q⟫_ℝ} = (1 - z) / 2 := by
  rcases le_total 0 z with h | h
  · exact cap_open' ha h h1
  · have h' := cap_closed (a := -a) (by rwa [norm_neg]) (z := -z) (by linarith) (by linarith)
    have m : MeasurableSet {q : E | ‖q‖ = 1 ∧ -z ≤ ⟪-a, q⟫_ℝ} :=
      (measurableSet_eq_fun measurable_norm measurable_const).inter (measurableSet_le measurable_const (by fun_prop : Measurable fun q : E => ⟪-a, q⟫_ℝ))
    have := share_compl m
    rw [h'] at this
    simp only [inner_neg_left, neg_le_neg_iff, not_le] at this
    rw [this]; ring

lemma angle_lt_iff {a q : E} (ha : ‖a‖ = 1) (hq : ‖q‖ = 1) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ Real.pi) :
    InnerProductGeometry.angle a q < ρ ↔ Real.cos ρ < ⟪a, q⟫_ℝ := by
  have e : Real.cos (InnerProductGeometry.angle a q) = ⟪a, q⟫_ℝ := by rw [InnerProductGeometry.cos_angle, ha, hq]; simp
  rw [← e]
  exact (Real.strictAntiOn_cos.lt_iff_gt ⟨h0, h1⟩ ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩).symm

lemma angle_le_iff {a q : E} (ha : ‖a‖ = 1) (hq : ‖q‖ = 1) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ Real.pi) :
    InnerProductGeometry.angle a q ≤ ρ ↔ Real.cos ρ ≤ ⟪a, q⟫_ℝ := by
  have e : Real.cos (InnerProductGeometry.angle a q) = ⟪a, q⟫_ℝ := by rw [InnerProductGeometry.cos_angle, ha, hq]; simp
  rw [← e]
  exact (Real.strictAntiOn_cos.le_iff_ge ⟨h0, h1⟩ ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩).symm

/-- **Lévy with numbers**: a set of share `(1 - cos ρ)/2`, `ρ ≤ π/2`, has a `t`-neighbourhood of share at least `(1 - cos (ρ + t))/2`. -/
lemma levy_num (L : Levy) {A : Set E} (mA : MeasurableSet A) (ne : A.Nonempty) (uA : ∀ q ∈ A, ‖q‖ = 1) {ρ t : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ Real.pi / 2)
    (t0 : 0 < t) (t1 : t ≤ Real.pi / 2) (hA : share A = (1 - Real.cos ρ) / 2) :
    (1 - Real.cos (ρ + t)) / 2 ≤ share {q | ‖q‖ = 1 ∧ ∃ r ∈ A, InnerProductGeometry.angle q r < t} := by
  obtain ⟨a, ha⟩ := ne
  have na := uA a ha
  have hπ := Real.pi_pos
  have h := L A mA ⟨a, ha⟩ uA a na ρ t h0 t0 (by linarith) (by
    rw [hA, ← cap_closed na (Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩) (Real.cos_le_one ρ)]
    congr 1; ext q
    exact and_congr_right fun hq => (angle_le_iff na hq h0 (by linarith)).symm)
  refine le_of_eq_of_le ?_ h
  rw [← cap_open na (Real.neg_one_le_cos _) (Real.cos_le_one _)]
  congr 1; ext q
  exact and_congr_right fun hq => (angle_lt_iff na hq (by linarith) (by linarith)).symm

/-! ### 2. Cells -/

variable {V : Type} {x : V → E}

/-- The directions `p` for which `p·v` is positive for the rays `v ∈ P` and negative for the other rays of `C`. -/
def cell (x : V → E) (C P : Finset V) : Set E := {p | ∀ v ∈ C, if v ∈ P then 0 < ⟪p, x v⟫_ℝ else ⟪p, x v⟫_ℝ < 0}

/-- The identity behind the diameter bound (a Gram determinant). -/
lemma gram (p q y z : E) : ∃ n : E, ⟪y, n⟫_ℝ * ⟪z, n⟫_ℝ = (‖p‖ ^ 2 * ‖q‖ ^ 2 - ⟪p, q⟫_ℝ ^ 2) * ⟪y, z⟫_ℝ -
    (⟪p, y⟫_ℝ * ⟪p, z⟫_ℝ * ‖q‖ ^ 2 + ⟪q, y⟫_ℝ * ⟪q, z⟫_ℝ * ‖p‖ ^ 2 - ⟪p, q⟫_ℝ * (⟪p, y⟫_ℝ * ⟪q, z⟫_ℝ + ⟪q, y⟫_ℝ * ⟪p, z⟫_ℝ)) ∧
    n = !₂[p 1 * q 2 - p 2 * q 1, p 2 * q 0 - p 0 * q 2, p 0 * q 1 - p 1 * q 0] := by
  refine ⟨_, ?_, rfl⟩
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp
  ring

/-- **A cell of an odd hole has diameter at most 90 degrees.** -/
theorem cell_diam {C : Finset V} (hC : IsOddHole (orthGraph x) C) {P : Finset V} {p q : E} (hp : p ∈ cell x C P) (hq : q ∈ cell x C P) : 0 ≤ ⟪p, q⟫_ℝ := by
  by_contra hn
  push Not at hn
  obtain ⟨k, hk, ho, e, he⟩ := hC
  let n : E := !₂[p 1 * q 2 - p 2 * q 1, p 2 * q 0 - p 0 * q 2, p 0 * q 1 - p 1 * q 0]
  have p0 : 0 < ‖p‖ ^ 2 := by
    have : p ≠ 0 := by rintro rfl; simp at hn
    have := norm_pos_iff.2 this; positivity
  have q0 : 0 < ‖q‖ ^ 2 := by
    have : q ≠ 0 := by rintro rfl; simp at hn
    have := norm_pos_iff.2 this; positivity
  let s : V → ℝ := fun v => if v ∈ P then 1 else -1
  have pos : ∀ r ∈ cell x C P, ∀ i, 0 < s (e i) * ⟪r, x (e i)⟫_ℝ := by
    intro r hr i
    have := hr (e i) ((he _).2 ⟨i, rfl⟩)
    simp only [s]
    split_ifs with h
    · simpa [h] using this
    · simp only [h, ite_false] at this; linarith
  have alt : ∀ i j, (SimpleGraph.cycleGraph k).Adj i j → (s (e i) * ⟪x (e i), n⟫_ℝ) * (s (e j) * ⟪x (e j), n⟫_ℝ) < 0 := by
    intro i j hij
    have o : ⟪x (e i), x (e j)⟫_ℝ = 0 := (e.map_adj_iff.2 hij).2
    obtain ⟨n', h, rfl⟩ := gram p q (x (e i)) (x (e j))
    rw [o, mul_zero, zero_sub] at h
    have a1 := pos p hp i; have a2 := pos p hp j; have b1 := pos q hq i; have b2 := pos q hq j
    have t1 := mul_pos (mul_pos a1 a2) q0
    have t2 := mul_pos (mul_pos b1 b2) p0
    have t3 := mul_pos (neg_pos.2 hn) (add_pos (mul_pos a1 b2) (mul_pos b1 a2))
    calc _ = s (e i) * s (e j) * (⟪x (e i), n⟫_ℝ * ⟪x (e j), n⟫_ℝ) := by ring
      _ = -(s (e i) * ⟪p, x (e i)⟫_ℝ * (s (e j) * ⟪p, x (e j)⟫_ℝ) * ‖q‖ ^ 2 + s (e i) * ⟪q, x (e i)⟫_ℝ * (s (e j) * ⟪q, x (e j)⟫_ℝ) * ‖p‖ ^ 2 +
          -⟪p, q⟫_ℝ * (s (e i) * ⟪p, x (e i)⟫_ℝ * (s (e j) * ⟪q, x (e j)⟫_ℝ) + s (e i) * ⟪q, x (e i)⟫_ℝ * (s (e j) * ⟪p, x (e j)⟫_ℝ))) := by
        rw [h]; ring
      _ < 0 := by linarith
  have col : (SimpleGraph.cycleGraph k).Colorable 2 := by
    refine ⟨SimpleGraph.Coloring.mk (fun i => if 0 < s (e i) * ⟪x (e i), n⟫_ℝ then (0 : Fin 2) else 1) fun {i j} hij => ?_⟩
    have := alt i j hij
    split_ifs with h1 h2 h2
    · exact absurd (mul_pos h1 h2) (not_lt.2 this.le)
    · decide
    · decide
    · push Not at h1 h2
      exact absurd (mul_nonneg_of_nonpos_of_nonpos h1 h2) (not_le.2 this)
  have h3 := SimpleGraph.chromaticNumber_cycleGraph_of_odd k (by omega) ho
  have h2 := col.chromaticNumber_le
  rw [h3] at h2
  exact absurd h2 (by decide)

lemma measurableSet_cell (C P : Finset V) : MeasurableSet (cell x C P) := by
  have : cell x C P = ⋂ v ∈ C, {p | if v ∈ P then 0 < ⟪p, x v⟫_ℝ else ⟪p, x v⟫_ℝ < 0} := by ext p; simp [cell]
  rw [this]
  refine Finset.measurableSet_biInter _ fun v _ => ?_
  split_ifs
  · exact measurableSet_lt measurable_const (by fun_prop)
  · exact measurableSet_lt (by fun_prop) measurable_const

lemma cell_un {C P : Finset V} {p : E} (hp : p ≠ 0) : un p ∈ cell x C P ↔ p ∈ cell x C P := by
  have h := inv_pos.2 (norm_pos_iff.2 hp)
  refine forall₂_congr fun v _ => ?_
  rw [un_eq, real_inner_smul_left]
  split_ifs
  · exact mul_pos_iff_of_pos_left h
  · constructor
    · intro h'; by_contra hn; push Not at hn; exact absurd (mul_nonneg h.le hn) (not_le.2 h')
    · exact fun h' => mul_neg_of_pos_of_neg h h'

lemma leastOn_un {C : Finset V} {p : E} (hp : p ≠ 0) : leastOn x C (un p) = leastOn x C p := by
  have e : cosSq x (un p) = cosSq x p := by
    funext v
    have h1 := norm_ne_zero_iff.2 hp
    simp only [cosSq, norm_un hp]
    rw [un_eq, real_inner_smul_left]
    by_cases h2 : ‖x v‖ = 0
    · simp [h2]
    · field_simp
  simp only [leastOn, e]

/-- The unit vectors of a cell where the least squared cosine is larger than `s`. -/
def core (x : V → E) (C P : Finset V) (s : ℝ) : Set E := {q | ‖q‖ = 1 ∧ q ∈ cell x C P ∧ s < leastOn x C q}

lemma share_core (C P : Finset V) (s : ℝ) : share (core x C P s) = dir.real {p | p ∈ cell x C P ∧ s < leastOn x C p} := by
  rw [share, measureReal_def, measureReal_def]
  congr 1
  refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [dir_ne] with p hp
  simp only [core, mem_ofPred_eq, norm_un hp, cell_un hp, leastOn_un hp, true_and]

lemma measurableSet_core (C P : Finset V) (s : ℝ) : MeasurableSet (core x C P s) :=
  (measurableSet_eq_fun measurable_norm measurable_const).inter ((measurableSet_cell C P).inter (measurableSet_lt measurable_const (measurable_leastOn C)))

/-- Around a point of `core s` the cell contains the open disc of radius `arcsin √s`. -/
lemma core_near (hx : BowTies.IsRays x) {C P : Finset V} {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ Real.pi / 2) {q r : E} (nq : ‖q‖ = 1)
    (hr : r ∈ core x C P (Real.sin t ^ 2)) (h : InnerProductGeometry.angle q r < t) : q ∈ cell x C P := by
  obtain ⟨nr, hc, hs⟩ := hr
  have st : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi t0 (by linarith [Real.pi_pos])
  have key : ∀ u : E, ‖u‖ = 1 → Real.sin t < ⟪r, u⟫_ℝ → 0 < ⟪q, u⟫_ℝ := by
    intro u nu hu
    have h1 : InnerProductGeometry.angle r u < Real.pi / 2 - t := by
      rw [angle_lt_iff nr nu (by linarith) (by linarith [Real.pi_pos]), Real.cos_pi_div_two_sub]; exact hu
    have h2 := InnerProductGeometry.angle_le_angle_add_angle q r u
    have h3 : InnerProductGeometry.angle q u < Real.pi / 2 := by linarith
    rwa [angle_lt_iff nq nu (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]), Real.cos_pi_div_two] at h3
  intro v hv
  have h1 := hs.trans_le (leastOn_le hv r)
  have r0 : r ≠ 0 := by rintro rfl; simp at nr
  have hu := norm_un (hx.ne_zero v)
  have vpos := norm_pos_iff.2 (hx.ne_zero v)
  have e : ∀ w : E, ⟪w, x v⟫_ℝ = ‖x v‖ * ⟪w, un (x v)⟫_ℝ := by
    intro w; rw [un_eq, real_inner_smul_right]; field_simp
  have e2 : cosSq x r v = ⟪r, un (x v)⟫_ℝ ^ 2 := by
    rw [cosSq, e r, nr]; field_simp
  rw [e2] at h1
  have h4 : Real.sin t < |⟪r, un (x v)⟫_ℝ| := by
    rw [← abs_of_nonneg st]; exact sq_lt_sq.1 h1
  have h5 := hc v hv
  split_ifs at h5 ⊢ with hP
  · rw [e] at h5 ⊢
    have h6 := pos_of_mul_pos_right h5 vpos.le
    rw [abs_of_pos h6] at h4
    exact mul_pos vpos (key _ hu h4)
  · rw [e] at h5 ⊢
    have h6 : ⟪r, un (x v)⟫_ℝ < 0 := by
      by_contra hn; push Not at hn; exact absurd (mul_nonneg vpos.le hn) (not_le.2 h5)
    rw [abs_of_neg h6, ← inner_neg_right] at h4
    have := key _ (by rwa [norm_neg]) h4
    rw [inner_neg_right] at this
    exact mul_neg_of_pos_of_neg vpos (by linarith)

/-- A number between 0 and 1/2 as the share of a cap. -/
lemma exists_radius {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1 / 2) : ∃ ρ, 0 ≤ ρ ∧ ρ ≤ Real.pi / 2 ∧ m = (1 - Real.cos ρ) / 2 :=
  ⟨Real.arccos (1 - 2 * m), Real.arccos_nonneg _, Real.arccos_le_pi_div_two.2 (by linarith), by
    rw [Real.cos_arccos (by linarith) (by linarith)]; ring⟩

/-- **The distribution inside a cell** of an odd hole, as in the text. -/
theorem core_le (L : Levy) (hx : BowTies.IsRays x) {C : Finset V} (hC : IsOddHole (orthGraph x) C) (P : Finset V) {s : ℝ} (s0 : 0 < s) (s1 : s < 1) :
    share (core x C P s) ≤ share {q | ‖q‖ = 1 ∧ q ∈ cell x C P} *
      (if s < 1 / 2 then (1 - (√(1 - s) + √s) / √2) / (1 - 1 / √2) else 0) := by
  have hπ := Real.pi_pos
  set K : Set E := {q | ‖q‖ = 1 ∧ q ∈ cell x C P} with hK
  have mK : MeasurableSet K := (measurableSet_eq_fun measurable_norm measurable_const).inter (measurableSet_cell C P)
  have s2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have s2p : 0 < √2 := by positivity
  have s21 : 1 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have den : 0 < 1 - 1 / √2 := by rw [sub_pos, div_lt_one s2p]; exact s21
  have rt : √(1 - s) + √s ≤ √2 := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [Real.sq_sqrt s0.le, Real.sq_sqrt (show 0 ≤ 1 - s by linarith), sq_nonneg (√(1 - s) - √s)]
  have F0 : 0 ≤ (if s < 1 / 2 then (1 - (√(1 - s) + √s) / √2) / (1 - 1 / √2) else 0) := by
    split_ifs
    · refine div_nonneg ?_ den.le
      rw [sub_nonneg, div_le_one s2p]; exact rt
    · exact le_rfl
  rcases (share_nonneg (core x C P s)).eq_or_lt with h | hpos
  · rw [← h]; exact mul_nonneg (share_nonneg _) F0
  have sub : core x C P s ⊆ K := fun q hq => ⟨hq.1, hq.2.1⟩
  have ne : (core x C P s).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    rw [hn] at hpos; simp [share] at hpos
  -- a set that is disjoint from its antipodal set
  have half : ∀ A : Set E, MeasurableSet A → (∀ q ∈ A, -q ∉ A) → share A ≤ 1 / 2 := by
    intro A mA hA
    have := share_disj (A := A) (B := {q | -q ∈ A}) (disjoint_left.2 hA) (measurable_neg mA)
    rw [share_neg A mA] at this
    linarith [share_le_one (A ∪ {q | -q ∈ A})]
  have diam : ∀ q ∈ K, ∀ r ∈ K, InnerProductGeometry.angle q r ≤ Real.pi / 2 := fun q hq r hr => by
    rw [angle_le_iff hq.1 hr.1 (by linarith) (by linarith), Real.cos_pi_div_two]; exact cell_diam hC hq.2 hr.2
  have anti : ∀ q r : E, InnerProductGeometry.angle (-q) r = Real.pi - InnerProductGeometry.angle q r := fun q r =>
    InnerProductGeometry.angle_neg_left q r
  have K2 : share K ≤ 1 / 2 := half K mK fun q hq h => by
    have h1 := diam q hq (-q) h
    have h2 := diam q hq q hq
    rw [InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_self (by rintro rfl; simpa using hq.1)] at h1
    linarith
  obtain ⟨ρ, r0, r1, hρ⟩ := exists_radius (share_nonneg K) K2
  -- the radius is at most 45 degrees
  have r2 : ρ ≤ Real.pi / 4 := by
    have h1 := levy_num L mK (ne.mono sub) (fun q h => h.1) r0 r1 (t := Real.pi / 4) (by linarith) (by linarith) hρ
    set N : Set E := {q | ‖q‖ = 1 ∧ ∃ r ∈ K, InnerProductGeometry.angle q r < Real.pi / 4} with hN
    have mN : MeasurableSet N := by
      have : N = {q | ‖q‖ = 1} ∩ ⋃ r ∈ K, {q : E | ‖q‖ = 1 → Real.cos (Real.pi / 4) < ⟪q, r⟫_ℝ} := by
        ext q
        simp only [hN, mem_ofPred_eq, mem_inter_iff, mem_iUnion, exists_prop]
        refine and_congr_right fun nq => exists_congr fun r => and_congr_right fun hr => ?_
        rw [angle_lt_iff nq hr.1 (by linarith) (by linarith)]
        exact ⟨fun h _ => h, fun h => h nq⟩
      have e : N = {q | ‖q‖ = 1} ∩ ⋃ r ∈ K, {q : E | Real.cos (Real.pi / 4) < ⟪q, r⟫_ℝ} := by
        rw [this]; ext q
        simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, exists_prop]
        exact and_congr_right fun nq => exists_congr fun r => and_congr_right fun _ => ⟨fun h => h nq, fun h _ => h⟩
      rw [e]
      exact (measurableSet_eq_fun measurable_norm measurable_const).inter
        (isOpen_biUnion fun r _ => isOpen_lt continuous_const (by fun_prop)).measurableSet
    have h2 := half N mN (by
      rintro q ⟨-, r, hr, h⟩ ⟨-, r', hr', h'⟩
      rw [anti] at h'
      have h3 := InnerProductGeometry.angle_le_angle_add_angle q r r'
      have h4 := diam r hr r' hr'
      linarith)
    have h3 : 0 ≤ Real.cos (ρ + Real.pi / 4) := by linarith
    by_contra hn
    push Not at hn
    exact absurd h3 (not_le.2 (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)))
  -- the smaller set
  obtain ⟨σ, q0, q1, hσ⟩ := exists_radius hpos.le ((share_mono sub).trans K2)
  set t := Real.arcsin (√s) with ht
  have rs0 : 0 < √s := Real.sqrt_pos.2 s0
  have rs1 : √s ≤ 1 := Real.sqrt_le_one.2 s1.le
  have t0 : 0 < t := Real.arcsin_pos.2 rs0
  have t1 : t ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have sint : Real.sin t = √s := Real.sin_arcsin (by linarith) rs1
  have cost : Real.cos t = √(1 - s) := by rw [ht, Real.cos_arcsin, Real.sq_sqrt s0.le]
  have h1 := levy_num L (measurableSet_core C P s) ne (fun q h => h.1) q0 q1 t0 t1 hσ
  have h2 : share {q | ‖q‖ = 1 ∧ ∃ r ∈ core x C P s, InnerProductGeometry.angle q r < t} ≤ share K := share_mono (by
    rintro q ⟨nq, r, hr, h⟩
    exact ⟨nq, core_near hx t0.le t1 nq (by rw [sint, Real.sq_sqrt s0.le]; exact hr) h⟩)
  have h3 : σ + t ≤ ρ := by
    by_contra hn
    push Not at hn
    have := Real.cos_lt_cos_of_nonneg_of_le_pi r0 (by linarith) hn
    linarith
  have σpos : 0 < σ := by
    rcases q0.eq_or_lt with e | h
    · rw [← e] at hσ; simp at hσ; linarith
    · exact h
  have tq : t < Real.pi / 4 := by linarith
  have sh : s < 1 / 2 := by
    have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) tq
    rw [sint, Real.sin_pi_div_four] at this
    have h4 := pow_lt_pow_left₀ this rs0.le two_ne_zero
    rw [Real.sq_sqrt s0.le, div_pow, s2] at h4
    linarith
  rw [ite_eq_left sh]
  have c4 : (√(1 - s) + √s) / √2 = Real.cos (Real.pi / 4 - t) := by
    rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, sint, cost]
    field_simp; rw [s2]
  have c5 : 1 / √2 = Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; field_simp; rw [s2]
  rw [c4, c5, ← mul_div_assoc, le_div_iff₀ (by rw [← c5]; exact den), hσ, hρ]
  have c6 : 1 - Real.cos σ ≤ 1 - Real.cos (ρ - t) := by
    have := Real.cos_le_cos_of_nonneg_of_le_pi q0 (show ρ - t ≤ Real.pi by linarith) (by linarith)
    linarith
  have hs : ∀ y, 1 - Real.cos y = 2 * Real.sin (y / 2) ^ 2 := by
    intro y; have := Real.cos_sq (y / 2); have h := Real.sin_sq_add_cos_sq (y / 2)
    rw [show 2 * (y / 2) = y by ring] at this; linarith
  have key : Real.sin ((ρ - t) / 2) * Real.sin (Real.pi / 4 / 2) ≤ Real.sin (ρ / 2) * Real.sin ((Real.pi / 4 - t) / 2) := by
    have e : Real.sin (ρ / 2) * Real.sin ((Real.pi / 4 - t) / 2) - Real.sin ((ρ - t) / 2) * Real.sin (Real.pi / 4 / 2) =
        Real.sin (t / 2) * Real.sin (Real.pi / 4 / 2 - ρ / 2) := by
      rw [show (Real.pi / 4 - t) / 2 = Real.pi / 4 / 2 - t / 2 by ring, show (ρ - t) / 2 = ρ / 2 - t / 2 by ring, Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
    have := mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ t / 2 by linarith) (by linarith))
      (Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ Real.pi / 4 / 2 - ρ / 2 by linarith) (by linarith))
    linarith
  have k0 : 0 ≤ Real.sin ((ρ - t) / 2) * Real.sin (Real.pi / 4 / 2) :=
    mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have k2 := pow_le_pow_left₀ k0 key 2
  have d4 : 0 ≤ 1 - Real.cos (Real.pi / 4) := by linarith [Real.cos_le_one (Real.pi / 4)]
  calc (1 - Real.cos σ) / 2 * (1 - Real.cos (Real.pi / 4)) ≤ (1 - Real.cos (ρ - t)) / 2 * (1 - Real.cos (Real.pi / 4)) :=
        mul_le_mul_of_nonneg_right (by linarith) d4
    _ = 2 * (Real.sin ((ρ - t) / 2) * Real.sin (Real.pi / 4 / 2)) ^ 2 := by rw [hs, hs (Real.pi / 4)]; ring
    _ ≤ 2 * (Real.sin (ρ / 2) * Real.sin ((Real.pi / 4 - t) / 2)) ^ 2 := by linarith
    _ = _ := by rw [hs, hs (Real.pi / 4 - t)]; ring

/-! ### 3. The mean -/

lemma share_cell (C P : Finset V) : share {q | ‖q‖ = 1 ∧ q ∈ cell x C P} = dir.real (cell x C P) := by
  rw [share, measureReal_def, measureReal_def]
  congr 1
  refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [dir_ne] with p hp
  show (‖un p‖ = 1 ∧ un p ∈ cell x C P) ↔ p ∈ cell x C P
  rw [cell_un hp]; exact and_iff_right (norm_un hp)

lemma sqrt_int : ∫ s in (0:ℝ)..(1 / 2), (√(1 - s) + √s) = 2 / 3 := by
  have I : ∀ a b : ℝ, IntervalIntegrable (fun s : ℝ => √s) volume a b := fun a b => Real.continuous_sqrt.intervalIntegrable a b
  have J : ∫ s in (0:ℝ)..(1 / 2), √(1 - s) = ∫ s in (1 / 2 : ℝ)..1, √s := by
    rw [intervalIntegral.integral_comp_sub_left (fun s => √s) 1]; norm_num
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun s : ℝ => √(1 - s)).intervalIntegrable _ _) (I _ _), J, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (I _ _) (I _ _)]
  simp only [Real.sqrt_eq_rpow]
  rw [integral_rpow (.inl (by norm_num))]
  norm_num

/-- The mean inside one cell. -/
theorem cell_mean (L : Levy) (hx : BowTies.IsRays x) {C : Finset V} (hC : IsOddHole (orthGraph x) C) (P : Finset V) :
    ∫ p, (cell x C P).indicator (leastOn x C) p ∂dir ≤ dir.real (cell x C P) * ((2 - √2) / 6) := by
  have s2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have s2p : 0 < √2 := by positivity
  have s21 : 1 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have ne := hole_nonempty hC
  have g0 : ∀ p, 0 ≤ (cell x C P).indicator (leastOn x C) p := fun p => indicator_nonneg (fun p _ => leastOn_nonneg C p) p
  rw [((integrable_leastOn hx C).indicator (measurableSet_cell C P)).integral_eq_integral_meas_lt (.of_forall g0)]
  let f : ℝ → ℝ := fun s => (1 - (√(1 - s) + √s) / √2) / (1 - 1 / √2)
  have cf : Continuous f := by fun_prop
  have b : ∀ s ∈ Ioi (0:ℝ), dir.real {p | s < (cell x C P).indicator (leastOn x C) p} ≤ (Ioo (0:ℝ) (1 / 2)).indicator (fun s => dir.real (cell x C P) * f s) s := by
    intro s hs
    have hs : 0 < s := hs
    have e : {p | s < (cell x C P).indicator (leastOn x C) p} = {p | p ∈ cell x C P ∧ s < leastOn x C p} := by
      ext p
      simp only [mem_ofPred_eq, indicator]
      split_ifs with h
      · simp [h]
      · simp [h, hs.le]
    rw [e]
    by_cases h1 : s < 1
    · have := core_le L hx hC P hs h1
      rw [share_core, share_cell] at this
      refine this.trans (le_of_eq ?_)
      by_cases h : s < 1 / 2
      · rw [ite_eq_left h, indicator_of_mem (show s ∈ Ioo (0:ℝ) (1 / 2) from ⟨hs, h⟩)]
      · rw [ite_eq_right h, mul_zero, indicator_of_notMem fun h' => h h'.2]
    · have : {p | p ∈ cell x C P ∧ s < leastOn x C p} = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro p ⟨-, h⟩
        obtain ⟨v, -, e⟩ := exists_least (x := x) ne p
        have := cosSq_le_one hx p v
        linarith
      rw [this, measureReal_empty, indicator_of_notMem fun h' => h1 (by linarith [h'.2])]
  have If : IntegrableOn (fun s => dir.real (cell x C P) * f s) (Ioo 0 (1 / 2)) := (cf.const_mul _ |>.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  refine (integral_mono_of_nonneg (.of_forall fun s => measureReal_nonneg) ((integrable_indicator_iff measurableSet_Ioo).2 If).integrableOn
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall b))).trans (le_of_eq ?_)
  rw [setIntegral_indicator measurableSet_Ioo, show Ioi (0:ℝ) ∩ Ioo 0 (1 / 2) = Ioo 0 (1 / 2) from inter_eq_right.2 fun s h => h.1,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const_mul]
  congr 1
  simp only [f]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (by simp) ((by fun_prop : Continuous fun s : ℝ => (√(1 - s) + √s) / √2).intervalIntegrable _ _),
    intervalIntegral.integral_div, sqrt_int]
  have d : √2 - 1 ≠ 0 := by linarith
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  rw [show 1 - 1 / √2 = (√2 - 1) / √2 by field_simp]
  field_simp
  nlinarith

/-- **Bound (4) of 052 from Lévy's inequality.** -/
theorem holeMean_levy (L : Levy) : HoleMean ((2 - √2) / 6) := by
  intro V x C hx hC
  have b0 : 0 ≤ (2 - √2) / 6 := by
    have : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have uniq : ∀ P ⊆ C, ∀ p ∈ cell x C P, P = C.filter fun v => 0 < ⟪p, x v⟫_ℝ := by
    intro P hP p hp
    ext v
    simp only [Finset.mem_filter]
    constructor
    · intro h; have := hp v (hP h); rw [ite_eq_left h] at this; exact ⟨hP h, this⟩
    · rintro ⟨h, h'⟩; by_contra hn; have := hp v h; rw [ite_eq_right hn] at this; linarith
  have pt : ∀ p, leastOn x C p = ∑ P ∈ C.powerset, (cell x C P).indicator (leastOn x C) p := by
    intro p
    by_cases h : ∀ v ∈ C, ⟪p, x v⟫_ℝ ≠ 0
    · rw [Finset.sum_eq_single (C.filter fun v => 0 < ⟪p, x v⟫_ℝ)]
      · rw [indicator_of_mem]
        intro v hv
        split_ifs with h'
        · exact (Finset.mem_filter.1 h').2
        · exact lt_of_le_of_ne (not_lt.1 fun q => h' (Finset.mem_filter.2 ⟨hv, q⟩)) (h v hv)
      · intro P hP hne
        exact indicator_of_notMem (fun hp => hne (uniq P (Finset.mem_powerset.1 hP) p hp)) _
      · intro h'; exact absurd (Finset.mem_powerset.2 (Finset.filter_subset _ _)) h'
    · push Not at h
      obtain ⟨v, hv, h0⟩ := h
      have z : leastOn x C p = 0 := le_antisymm ((leastOn_le hv p).trans_eq (cosSq_zero h0)) (leastOn_nonneg C p)
      rw [z]
      refine (Finset.sum_eq_zero fun P _ => ?_).symm
      simp only [indicator]; split_ifs <;> [exact z; rfl]
  calc ∫ p, leastOn x C p ∂dir = ∑ P ∈ C.powerset, ∫ p, (cell x C P).indicator (leastOn x C) p ∂dir := by
        rw [← integral_finsetSum _ fun P _ => (integrable_leastOn hx C).indicator (measurableSet_cell C P)]
        exact integral_congr_ae (.of_forall pt)
    _ ≤ ∑ P ∈ C.powerset, dir.real (cell x C P) * ((2 - √2) / 6) := Finset.sum_le_sum fun P _ => cell_mean L hx hC P
    _ = dir.real (⋃ P ∈ C.powerset, cell x C P) * ((2 - √2) / 6) := by
        rw [measureReal_biUnion_finset _ fun P _ => measurableSet_cell C P, Finset.sum_mul]
        intro P hP Q hQ hne
        rw [Function.onFun, disjoint_left]
        intro p hp hq
        exact hne ((uniq P (Finset.mem_powerset.1 hP) p hp).trans (uniq Q (Finset.mem_powerset.1 hQ) p hq).symm)
    _ ≤ 1 * ((2 - √2) / 6) := mul_le_mul_of_nonneg_right measureReal_le_one b0
    _ = _ := one_mul _

end OddHoles
