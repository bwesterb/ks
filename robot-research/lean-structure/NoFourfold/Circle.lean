import NoFourfold.Select
import Mates.Area
import TakeOver.Numbers

/-!
# The share of the event of one ray

`a` the ray, `w` a parameter.  Inside the double cap `Cone2 w a` we count the parts in which one of the
`m` rays beats `a`; outside it the parts in which `a` wins one of its `k` bases.  Each part has a share that
does not depend on the position of the rays (`cut_le` of `Polygon`), so the event has at most the share
`k lossBase w + m lossBeater w`.  At `w = πk/(2(2k+m))` this is `F(k,m)`.  This replaces the
integral of `min(2k(1-u), mu)` in the text by one cut at the height at which the two terms are equal.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace NoFourfold

open Classical TriangleRules
open TakeOver PatternRule StarBases Polygon

lemma cone2_eq {w : ℝ} (hc : 0 < Real.cos w) (a : E) :
    Cone2 w a = {u : E | Real.cos w ^ 2 / (1 + Real.cos w ^ 2) * ‖u‖ ^ 2 < ⟪u, a⟫_ℝ ^ 2} := by
  ext p
  have h1 : (Real.cos w ^ 2 / (1 + Real.cos w ^ 2) * ‖p‖ ^ 2 < ⟪p, a⟫_ℝ ^ 2) ↔
      Real.cos w ^ 2 * (‖p‖ ^ 2 - ⟪p, a⟫_ℝ ^ 2) < ⟪p, a⟫_ℝ ^ 2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  simp only [Cone2, Cone, mem_ofPred_eq, h1, inner_neg_right, neg_sq]
  constructor
  · rintro (h | h) <;> exact h.2
  · intro h
    have h0 : ⟪p, a⟫_ℝ ≠ 0 := by
      intro h0
      rw [h0] at h
      have : 0 ≤ Real.cos w ^ 2 * ‖p‖ ^ 2 := by positivity
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h
      linarith
    rcases lt_or_gt_of_ne h0 with h2 | h2
    · exact Or.inr ⟨by linarith, h⟩
    · exact Or.inl ⟨h2, h⟩

lemma sh_cone2 {w : ℝ} (hc : 0 < Real.cos w) {a : E} (na : ‖a‖ = 1) : sh (Cone2 w a) = cap w := by
  rw [cone2_eq hc, sh_cone _ (by positivity) (by rw [div_lt_one (by positivity)]; linarith) a na]
  rfl

lemma two_sh_cone {w : ℝ} (hc : 0 < Real.cos w) {a : E} (na : ‖a‖ = 1) :
    2 * sh (Cone w a) = cap w := by
  rw [← sh_cone2 hc na]
  have c := sh_union (A := Cone w a) (B := Cone w (-a)) (disjoint_left.2 fun p h h' => by
    have := h.1; have := h'.1; rw [inner_neg_right] at this; linarith) (measurable_Cone _ _)
  rw [sh_Cone_neg] at c
  have : Cone2 w a = Cone w a ∪ Cone w (-a) := rfl
  rw [this, c]; ring

/-- The part of the double cap in which `u` beats `a`. -/
lemma beater_le {a u : E} (na : ‖a‖ = 1) (nu : ‖u‖ = 1) (au : ⟪a, u⟫_ℝ = 0) {w : ℝ} (w0 : 0 < w)
    (w1 : w < Real.pi / 2) :
    sh {p | p ∈ Cone2 w a ∧ ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, u⟫_ℝ ^ 2} ≤ lossBeater w := by
  have hπ := Real.pi_pos
  refine (cut_le na nu au w0 w1).trans (le_of_eq ?_)
  unfold lossBeater
  rw [← two_sh_cone (Real.cos_pos_of_mem_Ioo ⟨by linarith, w1⟩) na]
  unfold tt Mates.f
  rw [show 2 * w / 2 = w by ring]
  field_simp
  ring

/-- The directions nearer to `a` than to `b` and `c`. -/
def Win (a b c : E) : Set E := {p | ⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2}

lemma measurable_Win (a b c : E) : MeasurableSet (Win a b c) := by
  unfold Win; rw [ofPred_and]
  exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))

/-- `a` wins a base for one third of the directions. -/
lemma sh_Win {a b c : E} (h : Frame a b c) : sh (Win a b c) = 1 / 3 := by
  have hπ := Real.pi_pos
  have k := Mates.polygon_eq h le_rfl (θ := fun i : ℕ => (i : ℝ) * (Real.pi / 2))
    (fun i j hij => by
      have : (i : ℝ) < j := by exact_mod_cast hij
      exact mul_lt_mul_of_pos_right this (by positivity)) (by push_cast; ring)
  have e : Win a b c = Polygon.Poly a fun i : Fin 2 => Mates.at' b c (((i : ℕ) : ℝ) * (Real.pi / 2)) := by
    ext p; simp [Win, Polygon.Poly, Fin.forall_fin_two, Mates.at']
  rw [e, k]
  have s0 := Mates.s_zero
  rw [Mates.s_eq] at s0
  norm_num at s0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  norm_num at s0 ⊢
  rw [show 2 * (Real.pi / 2) - Real.pi / 2 = Real.pi / 2 by ring, s0]
  norm_num

/-- The part outside the double cap in which `a` wins a given base. -/
lemma base_le {a b c : E} (h : Frame a b c) {w : ℝ} (w0 : 0 < w) (w1 : w < Real.pi / 2) :
    sh (Win a b c \ Cone2 w a) ≤ lossBase w := by
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], w1⟩
  have mC : MeasurableSet (Cone2 w a) := (measurable_Cone w a).union (measurable_Cone w (-a))
  have c1 := sh_union (A := Win a b c \ Cone2 w a) (B := Win a b c ∩ Cone2 w a)
    (disjoint_left.2 fun p h1 h2 => h1.2 h2.2) ((measurable_Win a b c).inter mC)
  rw [sdiff_union_inter, sh_Win h] at c1
  have m := sh_mono (A := Cone2 w a) (B := Win a b c ∩ Cone2 w a ∪
      {p | p ∈ Cone2 w a ∧ ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, b⟫_ℝ ^ 2} ∪
      {p | p ∈ Cone2 w a ∧ ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, c⟫_ℝ ^ 2}) (by
    intro p hp
    by_cases h1 : ⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2
    · by_cases h2 : ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2
      · exact Or.inl (Or.inl ⟨⟨h1, h2⟩, hp⟩)
      · exact Or.inr ⟨hp, not_lt.1 h2⟩
    · exact Or.inl (Or.inr ⟨hp, not_lt.1 h1⟩))
  have u1 := sh_union_le (Win a b c ∩ Cone2 w a ∪
      {p | p ∈ Cone2 w a ∧ ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, b⟫_ℝ ^ 2})
      {p | p ∈ Cone2 w a ∧ ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, c⟫_ℝ ^ 2}
  have u2 := sh_union_le (Win a b c ∩ Cone2 w a)
      {p | p ∈ Cone2 w a ∧ ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, b⟫_ℝ ^ 2}
  have b1 := beater_le h.na h.nb h.ab w0 w1
  have b2 := beater_le h.na h.nc h.ac w0 w1
  rw [sh_cone2 hc h.na] at m
  unfold lossBase
  linarith

/-- **The affine bound** for unit vectors: `k` bases `a, b i, c i`, and `m` rays `u j` orthogonal to
`a`.  Nothing else is assumed: the bases may coincide, the `u j` may be rays of the bases. -/
theorem affine {ι κ : Type} (I : Finset ι) (J : Finset κ) {a : E} {b c : ι → E} {u : κ → E}
    (na : ‖a‖ = 1) (hI : ∀ i ∈ I, Frame a (b i) (c i)) (nu : ∀ j ∈ J, ‖u j‖ = 1)
    (au : ∀ j ∈ J, ⟪a, u j⟫_ℝ = 0) {w : ℝ} (w0 : 0 < w) (w1 : w < Real.pi / 2) :
    sh {p | (∃ i ∈ I, p ∈ Win a (b i) (c i)) ∧ ∃ j ∈ J, ⟪p, a⟫_ℝ ^ 2 < ⟪p, u j⟫_ℝ ^ 2}
      ≤ I.card * lossBase w + J.card * lossBeater w := by
  have m := sh_mono
    (A := {p | (∃ i ∈ I, p ∈ Win a (b i) (c i)) ∧ ∃ j ∈ J, ⟪p, a⟫_ℝ ^ 2 < ⟪p, u j⟫_ℝ ^ 2})
    (B := (⋃ i ∈ I, Win a (b i) (c i) \ Cone2 w a) ∪
      ⋃ j ∈ J, {p | p ∈ Cone2 w a ∧ ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, u j⟫_ℝ ^ 2}) (by
    rintro p ⟨⟨i, hi, hp⟩, j, hj, hpj⟩
    by_cases h : p ∈ Cone2 w a
    · exact Or.inr (mem_biUnion (Finset.mem_coe.2 hj) ⟨h, hpj.le⟩)
    · exact Or.inl (mem_biUnion (Finset.mem_coe.2 hi) ⟨hp, h⟩))
  have u0 := sh_union_le (⋃ i ∈ I, Win a (b i) (c i) \ Cone2 w a)
      (⋃ j ∈ J, {p | p ∈ Cone2 w a ∧ ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, u j⟫_ℝ ^ 2})
  have u1 := (sh_biUnion_le I fun i => Win a (b i) (c i) \ Cone2 w a).trans
    (Finset.sum_le_sum fun i hi => base_le (hI i hi) w0 w1)
  have u2 := (sh_biUnion_le J fun j => {p | p ∈ Cone2 w a ∧ ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, u j⟫_ℝ ^ 2}).trans
    (Finset.sum_le_sum fun j hj => beater_le na (nu j hj) (au j hj) w0 w1)
  rw [Finset.sum_const, nsmul_eq_mul] at u1 u2
  linarith

/-- At `w = πk/(2(2k+m))` the affine bound is `F(k,m)`: the cap cancels. -/
theorem affine_eq_F {k m : ℕ} (hk : 0 < k) :
    k * lossBase (Real.pi * k / (2 * (2 * k + m))) + m * lossBeater (Real.pi * k / (2 * (2 * k + m)))
      = F k m := by
  have hπ := Real.pi_pos
  have : (0:ℝ) < 2 * k + m := by positivity
  unfold F lossBase lossBeater
  rw [show 2 * (Real.pi * k / (2 * (2 * k + m))) = Real.pi * k / (2 * k + (m:ℝ)) by field_simp]
  field_simp
  ring

/-- **The formula of the text** (math-model 011 and 019). -/
theorem F_eq (k m : ℕ) (hk : 0 < k) :
    F k m = ((2 * k + m) * G (2 * k / (2 * k + m)) - 2 * k * G 1) / 2 := by
  have hπ := Real.pi_pos
  have h0 : (0:ℝ) < 2 * k + m := by positivity
  have g1 : G 1 = 2 / 3 := by
    have s0 := Mates.s_zero
    unfold Mates.s Mates.f at s0
    rw [Real.arccos_eq_pi_div_two_sub_arcsin] at s0
    norm_num at s0
    unfold G
    rw [show Real.pi * 1 / 4 = Real.pi / 2 / 2 by ring]
    field_simp at s0 ⊢
    linarith
  rw [g1]
  unfold F Mates.f G
  rw [Real.arccos_eq_pi_div_two_sub_arcsin,
    show Real.pi * (2 * k / (2 * k + m)) / 4 = Real.pi * k / (2 * k + (m:ℝ)) / 2 by field_simp; norm_num]
  field_simp
  ring

/-! ### The event of a ray -/

section
variable {V : Type} [Fintype V] {x : V → E} {G : SimpleGraph V} {T : Finset (Finset V)}

omit [Fintype V] in
/-- The mates of `v` in a base, as a frame. -/
lemma mates (hx : TakeOver.Position G x) {t : Finset V} (ht : G.IsNClique 3 t) {v : V} (hv : v ∈ t) :
    ∃ q : V × V, t = {v, q.1, q.2} ∧ v ≠ q.1 ∧ v ≠ q.2 ∧
      Frame (un (x v)) (un (x q.1)) (un (x q.2)) := by
  obtain ⟨q, r, h1, h2, h3, e⟩ := others ht hv
  exact ⟨(q, r), e, h1.ne, h2.ne, norm_un (hx.ne_zero _), norm_un (hx.ne_zero _),
    norm_un (hx.ne_zero _), inner_un (hx.orth _ _ h1), inner_un (hx.orth _ _ h2),
    inner_un (hx.orth _ _ h3)⟩

omit [Fintype V] in
/-- The bases through `v` with their mates. -/
lemma mates_all (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (v : V) :
    ∃ q : Finset V → V × V, ∀ t ∈ through T v, t = {v, (q t).1, (q t).2} ∧ v ≠ (q t).1 ∧ v ≠ (q t).2 ∧
      Frame (un (x v)) (un (x (q t).1)) (un (x (q t).2)) := by
  have h : ∀ t : Finset V, ∃ q : V × V, t ∈ through T v → t = {v, q.1, q.2} ∧ v ≠ q.1 ∧ v ≠ q.2 ∧
      Frame (un (x v)) (un (x q.1)) (un (x q.2)) := by
    intro t
    by_cases ht : t ∈ through T v
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
      obtain ⟨q, hq⟩ := mates hx (hT t h1) h2
      exact ⟨q, fun _ => hq⟩
    · exact ⟨(v, v), fun h => absurd h ht⟩
  choose q hq using h
  exact ⟨q, fun t ht => hq t ht⟩

lemma event_sub {v : V} {q : Finset V → V × V}
    (hq : ∀ t ∈ through T v, t = {v, (q t).1, (q t).2} ∧ v ≠ (q t).1 ∧ v ≠ (q t).2 ∧
      Frame (un (x v)) (un (x (q t).1)) (un (x (q t).2))) :
    Event G T x v ⊆ {p | (∃ t ∈ through T v, p ∈ Win (un (x v)) (un (x (q t).1)) (un (x (q t).2))) ∧
      ∃ u ∈ Finset.univ.filter (MayBeat G T v), ⟪p, un (x v)⟫_ℝ ^ 2 < ⟪p, un (x u)⟫_ℝ ^ 2} := by
  rintro p ⟨⟨t, ht, hv, hw⟩, u, hu, hlt⟩
  have ht' : t ∈ through T v := Finset.mem_filter.2 ⟨ht, hv⟩
  obtain ⟨e, n1, n2, -⟩ := hq t ht'
  have m1 : (q t).1 ∈ t := e.symm.subset (by simp)
  have m2 : (q t).2 ∈ t := e.symm.subset (by simp)
  refine ⟨⟨t, ht', ?_, ?_⟩, u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩, ?_⟩
  · have := hw (q t).1 m1 n1.symm
    simpa only [share_un] using this
  · have := hw (q t).2 m2 n2.symm
    simpa only [share_un] using this
  · simpa only [share_un] using hlt

/-- **The bounds for one ray.** -/
theorem bounds : Bounds := by
  intro V _ x G T hx hT v hv
  obtain ⟨q, hq⟩ := mates_all hx hT v
  have aff : ∀ w, 0 < w → w < Real.pi / 2 → dir.real (Event G T x v) ≤
      (through T v).card * lossBase w + beaters G T v * lossBeater w := by
    intro w w0 w1
    rw [dir_real]
    refine (sh_mono (event_sub hq)).trans ?_
    exact affine (through T v) (Finset.univ.filter (MayBeat G T v)) (norm_un (hx.ne_zero v))
      (fun t ht => (hq t ht).2.2.2) (fun u _ => norm_un (hx.ne_zero u))
      (fun u hu => inner_un (hx.orth _ _ (Finset.mem_filter.1 hu).2.1)) w0 w1
  have k0 : 0 < (through T v).card := by
    obtain ⟨t, ht, hvt⟩ := hv
    exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hvt⟩⟩
  refine ⟨?_, aff, fun hs => ?_⟩
  · have k1 : (0:ℝ) < (through T v).card := by exact_mod_cast k0
    have hπ := Real.pi_pos
    rcases Nat.eq_zero_or_pos (beaters G T v) with h0 | h0
    · -- no ray may beat `v`: the event is empty
      have e : Event G T x v = ∅ := by
        refine eq_empty_of_forall_notMem fun p hp => ?_
        obtain ⟨-, u, hu, -⟩ := hp
        have := Finset.card_eq_zero.1 h0
        exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩) (by rw [this]; simp)
      rw [e, measureReal_empty, F_eq _ _ k0, h0]
      push_cast
      rw [add_zero, div_self (by positivity)]
      linarith
    · have h1 : (0:ℝ) < beaters G T v := by exact_mod_cast h0
      rw [← affine_eq_F k0]
      refine aff _ (by positivity) ?_
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_pos hπ k1, mul_pos hπ h1]
  · obtain ⟨t, ht, hvt⟩ := hv
    have ht' : t ∈ through T v := Finset.mem_filter.2 ⟨ht, hvt⟩
    have fr := (hq t ht').2.2.2
    set a := un (x v)
    set b := un (x (q t).1)
    set c := un (x (q t).2)
    let κ := {u // u ∈ Finset.univ.filter (MayBeat G T v)}
    have ml := Mates.mates_le (ι := κ) fr (u := fun j => un (x j.1))
      (fun j => norm_un (hx.ne_zero _))
      (fun j => inner_un (hx.orth _ _ (Finset.mem_filter.1 j.2).2.1))
    rw [Fintype.card_coe] at ml
    set S := {p : E | (⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) ∧
      ∀ j : κ, ⟪p, un (x j.1)⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2} with hS
    have mS : MeasurableSet S := by
      rw [hS, ofPred_and]
      refine (measurable_Win a b c).inter ?_
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun j => measurableSet_lt (by fun_prop) (by fun_prop)
    have m := sh_mono (A := Event G T x v ∪ S) (B := Win a b c) (by
      rintro p (hp | hp)
      · obtain ⟨⟨t', ht2, hw⟩, -⟩ := event_sub hq hp
        have : t' = t := not_shared hs (Finset.mem_filter.1 ht2).1 ht (Finset.mem_filter.1 ht2).2 hvt
        subst this; exact hw
      · exact hp.1)
    rw [sh_union (disjoint_left.2 fun p h1 h2 => by
      obtain ⟨-, u, hu, hlt⟩ := event_sub hq h1
      exact lt_asymm hlt (h2.2 ⟨u, hu⟩)) mS, sh_Win fr] at m
    rw [dir_real]
    unfold P beaters
    linarith

end

/-- **Charging.** -/
theorem charging : Charging := by
  intro V _ x G T hx hT hG
  refine (shares_ge_one dir dir_ac hx (fun t ht => ?_) hG).trans (Finset.sum_le_sum fun v hv => ?_)
  · refine ⟨Finset.card_pos.1 (by rw [(hT t ht).card_eq]; norm_num), fun v hv w hw hvw =>
      (hT t ht).isClique hv hw hvw⟩
  · have b := bounds x G T hx hT v (Finset.mem_filter.1 hv).2
    split_ifs with hs
    · exact b.1
    · exact b.2.2 hs

end NoFourfold
