import CentreDegrees.Bounds
import CentreDegrees.Statement
import WeightedWinners.Count

/-!
# What each ray costs with the strengths of 026e

Unit `10⁻⁷`.  A centre of extra degree three has the weight `1.037` against its private neighbours, a centre of extra
degree two with at most one CC has `1.04` against those with at most three extra neighbours (the text: `1.037`
without CC, `1.055` with one); treated rays as in 026d.
-/

open MeasureTheory Set
open Classical TriangleRules

namespace CentreDegrees

open EndPrices WeightedWinners
open SharedWinner (basesAt Shared Extra extraDeg mem_basesAt)
open TakeOver (share Position)
open PatternRule (dir)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ### One blocker of a ray in two bases -/

section
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}
open scoped InnerProductSpace
open StarBases Polygon Mates SharedWinner

lemma hit_wloss (hx : Position G x) (hc : ∀ t ∈ T, G.IsNClique 3 t) {v u : V} (h0 : (basesAt T v).Nonempty)
    (hu : G.Adj v u) (s : ℝ) :
    ∃ (a b c : E) (φ : {t // t ∈ basesAt T v} → ℝ) (θ : Fin 1 → ℝ), Frame a b c ∧
      HitW T x s v u ⊆ WLoss a b c φ θ fun _ => s := by
  obtain ⟨t₀, ht₀⟩ := h0
  obtain ⟨hT₀, hv₀⟩ := mem_basesAt.1 ht₀
  obtain ⟨q, r, hq, hr, hqr, -⟩ := TakeOver.others (hc t₀ hT₀) hv₀
  have n := hx.ne_zero
  have fr := frame_of hx hq hr hqr
  have pole : ∀ w, G.Adj v w → ⟪un (x v), x w⟫_ℝ = 0 := by
    intro w hw
    rw [un, real_inner_smul_left, hx.orth _ _ hw, mul_zero]
  have base : ∀ t : {t // t ∈ basesAt T v}, ∃ φ : ℝ, ∀ p, SharedWinner.Wins x p t.1 v →
      ⟪p, at' (un (x q)) (un (x r)) φ⟫_ℝ ^ 2 < share p (x v) ∧
      ⟪p, at' (un (x q)) (un (x r)) (φ + Real.pi / 2)⟫_ℝ ^ 2 < share p (x v) := by
    rintro ⟨t, ht⟩
    obtain ⟨hT, hv⟩ := mem_basesAt.1 ht
    obtain ⟨e, f, he, hf, hef, rfl⟩ := TakeOver.others (hc t hT) hv
    obtain ⟨φ, h1, h2⟩ := azimuth_two fr (n e) (n f) (pole e he) (pole f hf) (hx.orth _ _ hef)
    refine ⟨φ, fun p hp => ?_⟩
    rw [← h1, ← h2]
    exact ⟨hp.2 e (by simp) he.ne', hp.2 f (by simp) hf.ne'⟩
  choose φ hφ using base
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, ∀ p, share p (x u) = ⟪p, at' (un (x q)) (un (x r)) θ⟫_ℝ ^ 2 :=
    azimuth fr (n _) (pole _ hu)
  refine ⟨_, _, _, φ, fun _ => θ, fr, fun p hp => ?_⟩
  obtain ⟨⟨t, ht, hw⟩, hb⟩ := hp
  have h1 := hφ ⟨t, mem_basesAt.2 ⟨ht, hw.1⟩⟩ p hw
  have h1 := And.intro (h1.1.trans_eq (share_un p (n v))) (h1.2.trans_eq (share_un p (n v)))
  rw [share_un p (n v), hθ p] at hb
  exact ⟨⟨_, h1⟩, 0, hb⟩

/-- **One blocker of a ray in two bases**: factor `25/26`, or at most 1. -/
lemma hit_two [Fintype V] (hx : Position G x) (hc : ∀ t ∈ T, G.IsNClique 3 t) {v u : V}
    (h2 : (basesAt T v).card = 2) (hu : G.Adj v u) :
    dir.real (HitW T x (25 / 26) v u) ≤ 189868 / 10 ^ 7 ∧ dir.real (HitW T x 1 v u) ≤ 234944 / 10 ^ 7 := by
  constructor
  · obtain ⟨a, b, c, φ, θ, fr, hsub⟩ := hit_wloss hx hc (Finset.card_pos.1 (by omega : 0 < (basesAt T v).card)) hu (25 / 26)
    let e : Fin 2 ≃ {t // t ∈ basesAt T v} := (Finset.equivFinOfCardEq h2).symm
    exact (measureReal_mono (hsub.trans (wloss_reindex e (Equiv.refl _)))).trans (share_low fr _ _)
  · refine (measureReal_mono ?_).trans (FlatBudget.lf_two_one hx (S := basesAt T v) (U := {u})
      (fun t ht => ⟨hc t (mem_basesAt.1 ht).1, (mem_basesAt.1 ht).2⟩) (fun w hw => by
        rw [Finset.mem_singleton.1 hw]; exact hu) h2 (Finset.card_singleton u))
    rintro p ⟨⟨t, ht, hw⟩, hb⟩
    exact ⟨⟨t, mem_basesAt.2 ⟨ht, hw.1⟩, hw.2⟩, u, Finset.mem_singleton_self u, by simpa using hb⟩

end

/-! ### The weights -/

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E}

/-- A centre of extra degree three. -/
def Str7 (G : SimpleGraph V) (v : V) : Prop := IsShared G v ∧ mm G v = 3
/-- A centre of extra degree two with at most one CC. -/
def Str4 (G : SimpleGraph V) (v : V) : Prop := IsShared G v ∧ mm G v = 2 ∧ qq G v ≤ 1

lemma str_not {v : V} (h : Str7 G v) : ¬Str4 G v := fun h' => by have := h.2; have := h'.2.1; omega

noncomputable def wt (G : SimpleGraph V) (Tr : V → V → Prop) (v u : V) : ℝ :=
  if Str7 G v ∧ ¬IsShared G u then 1037 / 1000 else
    if Str4 G v ∧ ¬IsShared G u ∧ mm G u ≤ 3 then 26 / 25 else if Tr v u then 39 / 40 else 1

lemma wt_pos (Tr : V → V → Prop) (v u : V) : 0 < wt G Tr v u := by unfold wt; split_ifs <;> norm_num

noncomputable def cost (G : SimpleGraph V) (x : V → E) (Tr : V → V → Prop) (v : V) : ℝ :=
  10 ^ 7 * dir.real (BeatenW G (bases G) x (wt G Tr) v)

/-- The price of one blocker `u` of a private ray `v`. -/
noncomputable def pr (G : SimpleGraph V) (Tr : V → V → Prop) (v u : V) : ℝ :=
  if Str7 G u then 189600 else if Str4 G u ∧ mm G v ≤ 3 then 192434 else if Tr u v then 133700 else 311049 / 2

noncomputable def j7 (G : SimpleGraph V) (v : V) : ℕ := {u ∈ partners G v | Str7 G u}.card
noncomputable def j4 (G : SimpleGraph V) (v : V) : ℕ := {u ∈ partners G v | Str4 G u ∧ mm G v ≤ 3}.card

/-- The allowance of a private ray. -/
noncomputable def bnd (G : SimpleGraph V) (Tr : V → V → Prop) (v : V) : ℝ :=
  311049 + ((mm G v : ℝ) - 2) * 26240 + 68151 / 2 * j7 G v + 73819 / 2 * j4 G v
    - 258569 / 2 * ((2 - mm G v : ℕ) : ℝ) - 43649 / 2 * chosenBy G Tr v + 64285 / 2 * (if Treated Tr v then 1 else 0)

section
variable {Tr : V → V → Prop} (hT : IsTreat G x Tr)
include hT

lemma tr_shared {v u : V} (h : IsShared G v ∨ IsShared G u) : ¬Tr v u := fun h' =>
  h.elim (hT.not_shared h').1 (hT.not_shared h').2

omit hT in
lemma wt_priv {v u : V} (hv : ¬IsShared G v) : wt G Tr v u = if Tr v u then 39 / 40 else 1 := by
  unfold wt; rw [if_neg (fun h => hv h.1.1), if_neg (fun h => hv h.1.1)]

lemma wt_to_shared {v u : V} (hu : IsShared G u) : wt G Tr v u = 1 := by
  unfold wt
  rw [if_neg (fun h => h.2 hu), if_neg (fun h => h.2.1 hu), if_neg (tr_shared hT (Or.inr hu))]

lemma factor {v u : V} (hv : ¬IsShared G v) (hn : ¬Tr v u) :
    SingleOK (wt G Tr u v / wt G Tr v u) (pr G Tr v u) 58800 := by
  rw [wt_priv hv, if_neg hn, div_one]
  unfold wt pr
  by_cases h7 : Str7 G u
  · rw [if_pos ⟨h7, hv⟩, if_pos h7]; exact single_high
  · rw [if_neg (fun h => h7 h.1), if_neg h7]
    by_cases h4 : Str4 G u ∧ mm G v ≤ 3
    · rw [if_pos ⟨h4.1, hv, h4.2⟩, if_pos h4]; exact single_four
    · rw [if_neg (fun h => h4 ⟨h.1, h.2.2⟩), if_neg h4]
      split_ifs
      · exact single_low
      · exact single_ord

end

namespace Bows
variable {s : ℕ} (S : WeightedWinners.Bows s G x)
include S

lemma sum_pr {Tr : V → V → Prop} (hT : IsTreat G x Tr) (v : V) :
    ∑ u ∈ partners G v, pr G Tr v u =
      311049 / 2 * mm G v + 68151 / 2 * j7 G v + 73819 / 2 * j4 G v - 43649 / 2 * chosenBy G Tr v := by
  have e : ∀ u ∈ partners G v, pr G Tr v u = 311049 / 2 + 68151 / 2 * (if Str7 G u then 1 else 0) +
      73819 / 2 * (if Str4 G u ∧ mm G v ≤ 3 then 1 else 0) - 43649 / 2 * (if Tr u v then 1 else 0) := by
    intro u _
    unfold pr
    by_cases h1 : Str7 G u
    · have h2 := tr_shared hT (v := u) (u := v) (Or.inl h1.1)
      rw [if_pos h1, if_pos h1, if_neg h2, if_neg (fun h => str_not h1 h.1)]; norm_num
    · by_cases h4 : Str4 G u ∧ mm G v ≤ 3
      · have h2 := tr_shared hT (v := u) (u := v) (Or.inl h4.1.1)
        rw [if_neg h1, if_neg h1, if_pos h4, if_pos h4, if_neg h2]; norm_num
      · rw [if_neg h1, if_neg h1, if_neg h4, if_neg h4]; split_ifs <;> norm_num
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole,
    Finset.sum_boole, nsmul_eq_mul]
  unfold j7 j4 chosenBy
  rw [show ((partners G v).card : ℝ) = mm G v from rfl]; ring

lemma one_hit {Tr : V → V → Prop} (hT : IsTreat G x Tr) {v e u : V} (hv : ¬IsShared G v) {t : Finset V}
    (ht : t ∈ bases G) (hvt : v ∈ t) (het : e ∈ t) (hne : e ≠ v) (hu : Partner G v u) (hn : ¬Tr v u) :
    10 ^ 7 * dir.real (HitW (bases G) x (wt G Tr u v / wt G Tr v u) v u) ≤ pr G Tr v u - 58800 * Fd (x u) (x e) := by
  have := hit_single (WeightedWinners.Bows.pos S) Bows.tri ht hvt het hne hv hu.1 (factor hT hv hn)
  rw [le_div_iff₀ (by norm_num)] at this
  linarith

/-- **A private ray that is not treated**: the sum over its blockers, each with its gain. -/
theorem cost_sum {Tr : V → V → Prop} (hT : IsTreat G x Tr) {v e : V} (hv : ¬IsShared G v) {t : Finset V}
    (ht : t ∈ bases G) (hvt : v ∈ t) (het : e ∈ t) (hne : e ≠ v) (hn : ¬Treated Tr v) :
    cost G x Tr v ≤ ∑ u ∈ partners G v, (pr G Tr v u - 58800 * Fd (x u) (x e)) := by
  have sub : BeatenW G (bases G) x (wt G Tr) v ⊆
      ⋃ u ∈ partners G v, HitW (bases G) x (wt G Tr u v / wt G Tr v u) v u := fun p hp => by
    obtain ⟨u, hu, h⟩ := beatenW_sub (wt_pos Tr) hp
    exact mem_biUnion (x := u) (by exact mem_partners.2 (extra_iff.1 hu)) h
  have h1 := (measureReal_mono (μ := dir) sub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
  unfold cost
  refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun u hu => one_hit S hT hv ht hvt het hne (mem_partners.1 hu) fun h => hn ⟨u, h⟩

/-- Two blockers in one quarter and a third one. -/
lemma cost_trip {Tr : V → V → Prop} (hT : IsTreat G x Tr) {v e u₁ u₂ u₃ : V} (hv : ¬IsShared G v) {t : Finset V}
    (ht : t ∈ bases G) (hvt : v ∈ t) (het : e ∈ t) (hne : e ≠ v) (h : Trip G x v u₁ u₂ u₃) (hn : ¬Tr v u₃)
    {s₁ s₂ B : ℝ} (ok : PairOK s₁ s₂ B) (e₁ : wt G Tr u₁ v / wt G Tr v u₁ = s₁)
    (e₂ : wt G Tr u₂ v / wt G Tr v u₂ = s₂) :
    cost G x Tr v ≤ B + (pr G Tr v u₃ - 58800 * Fd (x u₃) (x e)) := by
  obtain ⟨hp, -, -, -, a, b, a1, a2, a3, hq⟩ := h
  have P : ∀ u, u = u₁ ∨ u = u₂ ∨ u = u₃ → Partner G v u := fun u hu => by
    rw [← mem_partners, hp]; simpa using hu
  have h12 := hit_pair (WeightedWinners.Bows.pos S) (base_of a1 a2 a3) a1 a2 a3 rfl hv (P u₁ (by simp)).1
    (P u₂ (by simp)).1 hq ok
  have h3 := one_hit S hT hv ht hvt het hne (P u₃ (by simp)) hn
  have sub : BeatenW G (bases G) x (wt G Tr) v ⊆
      (HitW (bases G) x s₁ v u₁ ∪ HitW (bases G) x s₂ v u₂) ∪
        HitW (bases G) x (wt G Tr u₃ v / wt G Tr v u₃) v u₃ := fun p hp' => by
    obtain ⟨u, hu, h⟩ := beatenW_sub (wt_pos Tr) hp'
    have : u ∈ partners G v := mem_partners.2 (extra_iff.1 hu)
    rw [hp] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl
    · rw [e₁] at h; exact Or.inl (Or.inl h)
    · rw [e₂] at h; exact Or.inl (Or.inr h)
    · exact Or.inr h
  have h1 := (measureReal_mono (μ := dir) sub).trans (measureReal_union_le _ _)
  rw [le_div_iff₀ (by norm_num)] at h12
  unfold cost
  linarith

/-- **A private ray with three extra neighbours, all private, not treated**; `e` is a mate. -/
lemma cost_three {Tr : V → V → Prop} (hT : IsTreat G x Tr) {v e u₁ u₂ u₃ : V} (hv : ¬IsShared G v) {t : Finset V}
    (ht : t ∈ bases G) (hvt : v ∈ t) (het : e ∈ t) (hne : e ≠ v) (h : Trip G x v u₁ u₂ u₃) (hm : mm G v = 3)
    (hq : qq G v = 0) (hn : ¬Treated Tr v) :
    cost G x Tr v ≤ 674577 / 2 - 58800 * Fd (x u₃) (x e) := by
  have np : ∀ u, u ∈ partners G v → ¬IsShared G u ∧ ¬Tr u v := fun u hu =>
    ⟨fun h => by
      have := Finset.card_eq_zero.1 hq
      exact absurd (Finset.mem_filter.2 ⟨hu, h⟩) (by rw [this]; simp), fun h => by have := hT.two h; omega⟩
  have hp := h.1
  have w1 : ∀ u, u ∈ partners G v → wt G Tr u v / wt G Tr v u = 1 := fun u hu => by
    rw [wt_priv hv, wt_priv (np u hu).1, if_neg (np u hu).2, if_neg fun h => hn ⟨u, h⟩]; norm_num
  have c := cost_trip S hT hv ht hvt het hne h (fun h => hn ⟨_, h⟩) pair_ord
    (w1 _ (by rw [hp]; simp)) (w1 _ (by rw [hp]; simp))
  obtain ⟨n1, n2⟩ := np u₃ (by rw [hp]; simp)
  unfold pr at c
  rw [if_neg (fun h => n1 h.1), if_neg (fun h => n1 h.1.1), if_neg n2] at c
  linarith

/-- **A treated ray.** -/
lemma cost_treated {Tr : V → V → Prop} (hT : IsTreat G x Tr) {v e u₁ u₂ u₃ : V} (hv : ¬IsShared G v) {t : Finset V}
    (ht : t ∈ bases G) (hvt : v ∈ t) (het : e ∈ t) (hne : e ≠ v) (h : Trip G x v u₁ u₂ u₃)
    (hq : qq G v = 0) (hd : ∀ z, Tr v z ↔ z = u₁ ∨ z = u₂) :
    cost G x Tr v ≤ 738863 / 2 - 58800 * Fd (x u₃) (x e) := by
  have hm := hT.three ((hd u₁).2 (Or.inl rfl))
  have np : ∀ u, u ∈ partners G v → ¬IsShared G u ∧ ¬Tr u v := fun u hu =>
    ⟨fun h => by
      have := Finset.card_eq_zero.1 hq
      exact absurd (Finset.mem_filter.2 ⟨hu, h⟩) (by rw [this]; simp), fun h => by have := hT.two h; omega⟩
  have hp := h.1
  have w1 : ∀ u, u ∈ partners G v → Tr v u → wt G Tr u v / wt G Tr v u = 40 / 39 := fun u hu ht => by
    rw [wt_priv hv, wt_priv (np u hu).1, if_neg (np u hu).2, if_pos ht]; norm_num
  have n3 : ¬Tr v u₃ := fun h' => by
    rcases (hd u₃).1 h' with e | e
    · exact h.2.2.1 e.symm
    · exact h.2.2.2.1 e.symm
  have c := cost_trip S hT hv ht hvt het hne h n3 pair_strong
    (w1 _ (by rw [hp]; simp) ((hd u₁).2 (Or.inl rfl))) (w1 _ (by rw [hp]; simp) ((hd u₂).2 (Or.inr rfl)))
  obtain ⟨n1, n2⟩ := np u₃ (by rw [hp]; simp)
  unfold pr at c
  rw [if_neg (fun h => n1 h.1), if_neg (fun h => n1 h.1.1), if_neg n2] at c
  linarith

/-- **Three extra neighbours, one or two of them strong** with the same factor `σ`. -/
lemma cost_strong {Tr : V → V → Prop} (hT : IsTreat G x Tr) {v : V} (hv : ¬IsShared G v) (hm : mm G v = 3)
    (hn : ¬Treated Tr v) {Q : V → Prop} [DecidablePred Q] {σ A₁ B₁ B₂ : ℝ}
    (wQ : ∀ u ∈ partners G v, wt G Tr u v = if Q u then σ else 1)
    (pQ : ∀ u ∈ partners G v, pr G Tr v u = if Q u then A₁ else 311049 / 2) (o1 : PairOK σ 1 B₁) (o2 : PairOK σ σ B₂)
    (n1 : B₁ + 311049 / 2 ≤ 181764 + A₁)
    (hj : {u ∈ partners G v | Q u}.card = 1 ∨ {u ∈ partners G v | Q u}.card = 2) :
    cost G x Tr v ≤ if {u ∈ partners G v | Q u}.card = 1 then 181764 + A₁ else max (B₁ + A₁) (B₂ + 311049 / 2) := by
  obtain ⟨t, ht, hvt⟩ := WeightedWinners.Bows.cov S v
  obtain ⟨e, f, k1, k2, k3, htd⟩ := TakeOver.others (Bows.tri t ht) hvt
  have het : e ∈ t := by rw [htd]; simp
  obtain ⟨u₁, u₂, u₃, h⟩ := WeightedWinners.Bows.exists_trip S hm
  have hp := h.1
  have m1 : u₁ ∈ partners G v := by rw [hp]; simp
  have m2 : u₂ ∈ partners G v := by rw [hp]; simp
  have m3 : u₃ ∈ partners G v := by rw [hp]; simp
  have wv : ∀ u, wt G Tr v u = 1 := fun u => by rw [wt_priv hv, if_neg fun h => hn ⟨u, h⟩]
  have F0 := Fd_nonneg (x u₃) (x e)
  have n3 : ¬Tr v u₃ := fun h => hn ⟨_, h⟩
  have cd : {u ∈ partners G v | Q u}.card = (if Q u₁ then 1 else 0) + (if Q u₂ then 1 else 0) + (if Q u₃ then 1 else 0) := by
    rw [Finset.card_filter, hp, Finset.sum_insert (by simp [h.2.1, h.2.2.1]), Finset.sum_insert (by simp [h.2.2.2.1]),
      Finset.sum_singleton]; ring
  have h' : Trip G x v u₂ u₁ u₃ := by
    obtain ⟨a1, a2, a3, a4, e, f, b1, b2, b3, b4⟩ := h
    exact ⟨by rw [a1]; ext z; simp; tauto, a2.symm, a4, a3, e, f, b1, b2, b3, by rw [mul_comm]; exact b4⟩
  rw [cd] at hj ⊢
  have r : ∀ u ∈ partners G v, wt G Tr u v / wt G Tr v u = if Q u then σ else 1 := fun u hu => by
    rw [wv, div_one, wQ u hu]
  have r1 := r _ m1
  have r2 := r _ m2
  have p3 := pQ _ m3
  by_cases q1 : Q u₁ <;> by_cases q2 : Q u₂ <;> by_cases q3 : Q u₃ <;>
    simp only [q1, q2, q3, if_true, if_false] at hj r1 r2 p3 ⊢ <;>
    first | (exfalso; revert hj; norm_num; done) | norm_num
  · have c := cost_trip S hT hv ht hvt het k1.ne' h n3 o2 r1 r2
    right; linarith
  · have c := cost_trip S hT hv ht hvt het k1.ne' h n3 o1 r1 r2
    left; linarith
  · have c := cost_trip S hT hv ht hvt het k1.ne' h n3 o1 r1 r2
    linarith
  · have c := cost_trip S hT hv ht hvt het k1.ne' h' n3 o1 r2 r1
    left; linarith
  · have c := cost_trip S hT hv ht hvt het k1.ne' h' n3 o1 r2 r1
    linarith
  · have c := cost_trip S hT hv ht hvt het k1.ne' h n3 pair_ord r1 r2
    linarith

lemma j_le (v : V) : j7 G v + j4 G v ≤ qq G v := by
  unfold j7 j4 qq
  rw [← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun u hu => ?_
    simp only [Finset.mem_union, Finset.mem_filter] at hu ⊢
    rcases hu with h | h
    · exact ⟨h.1, h.2.1⟩
    · exact ⟨h.1, h.2.1.1⟩
  · exact Finset.disjoint_left.2 fun u h1 h2 => str_not (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2.1

/-- **Every private ray.** -/
theorem cost_private {Tr : V → V → Prop} (hT : IsTreat G x Tr) {v : V} (hv : ¬IsShared G v) :
    cost G x Tr v ≤ bnd G Tr v := by
  obtain ⟨t, ht, hvt⟩ := WeightedWinners.Bows.cov S v
  obtain ⟨e, f, k1, k2, k3, htd⟩ := TakeOver.others (Bows.tri t ht) hvt
  have het : e ∈ t := by rw [htd]; simp
  have ch : chosenBy G Tr v ≠ 0 → mm G v = 2 := fun h => by
    obtain ⟨u, hu⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h)
    exact hT.two (Finset.mem_filter.1 hu).2
  have jq := j_le S v
  have qm := WeightedWinners.Bows.qq_le' S v
  unfold bnd
  by_cases hn : Treated Tr v
  · obtain ⟨w, hw⟩ := hn
    have m3 := hT.three hw
    obtain ⟨-, q0, u₁, u₂, u₃, h, hd, -⟩ := hT v w hw
    have c := cost_treated S hT hv ht hvt het k1.ne' h q0 hd
    have F0 := Fd_nonneg (x u₃) (x e)
    have c0 : chosenBy G Tr v = 0 := by by_contra hc; have := ch hc; omega
    rw [if_pos ⟨w, hw⟩, m3, c0, show j7 G v = 0 by omega, show j4 G v = 0 by omega]
    norm_num; linarith
  rw [if_neg hn]
  rcases Nat.lt_or_ge (mm G v) 3 with h | h
  · have c := cost_sum S hT hv ht hvt het k1.ne' hn
    have F0 : 0 ≤ ∑ u ∈ partners G v, Fd (x u) (x e) := Finset.sum_nonneg fun u _ => Fd_nonneg _ _
    rw [Finset.sum_sub_distrib, sum_pr S hT, ← Finset.mul_sum] at c
    have key : (311049 / 2 : ℝ) * mm G v ≤ 311049 + ((mm G v : ℝ) - 2) * 26240 - 258569 / 2 * ((2 - mm G v : ℕ) : ℝ) := by
      interval_cases mm G v <;> norm_num
    linarith
  have c0 : chosenBy G Tr v = 0 := by by_contra hc; have := ch hc; omega
  have nt : ∀ u, ¬Tr u v := fun u h => by have := hT.two h; omega
  rw [c0, show 2 - mm G v = 0 by omega]
  have K : ∀ u ∈ partners G v, kk G v + kk G u ≤ 7 := fun u hu => WeightedWinners.Bows.pair S (mem_partners.1 hu)
  have wu : ∀ u, wt G Tr u v = if Str7 G u then 1037 / 1000 else if Str4 G u ∧ mm G v ≤ 3 then 26 / 25 else 1 := by
    intro u; unfold wt; simp only [hv, not_false_eq_true, and_true, true_and, nt u, if_false]
  have pu : ∀ u, pr G Tr v u = if Str7 G u then 189600 else if Str4 G u ∧ mm G v ≤ 3 then 192434 else 311049 / 2 := by
    intro u; unfold pr; simp only [nt u, if_false]
  rcases Nat.eq_zero_or_pos (j7 G v + j4 G v) with j | j
  · -- no strong neighbour
    have np : ∀ u ∈ partners G v, ¬Str7 G u ∧ ¬(Str4 G u ∧ mm G v ≤ 3) := fun u hu => by
      have a := Finset.card_eq_zero.1 (show j7 G v = 0 by omega)
      have b := Finset.card_eq_zero.1 (show j4 G v = 0 by omega)
      exact ⟨fun h => absurd (Finset.mem_filter.2 ⟨hu, h⟩) (by rw [a]; simp),
        fun h => absurd (Finset.mem_filter.2 ⟨hu, h⟩) (by rw [b]; simp)⟩
    have w0 : ∀ u ∈ partners G v, wt G Tr u v = 1 := fun u hu => by
      rw [wu, if_neg (np u hu).1, if_neg (np u hu).2]
    have wv : ∀ u, wt G Tr v u = 1 := fun u => by rw [wt_priv hv, if_neg fun h => hn ⟨u, h⟩]
    rw [show j7 G v = 0 by omega, show j4 G v = 0 by omega]
    rcases Nat.lt_or_ge (mm G v) 4 with h4 | h4
    · have m3 : mm G v = 3 := by omega
      obtain ⟨u₁, u₂, u₃, htr⟩ := WeightedWinners.Bows.exists_trip S m3
      have hp := htr.1
      have c := cost_trip S hT hv ht hvt het k1.ne' htr (fun h => hn ⟨_, h⟩) pair_ord
        (by rw [wv, w0 _ (by rw [hp]; simp)]; norm_num) (by rw [wv, w0 _ (by rw [hp]; simp)]; norm_num)
      have n3 := np u₃ (by rw [hp]; simp)
      rw [pu, if_neg n3.1, if_neg n3.2] at c
      have F0 := Fd_nonneg (x u₃) (x e)
      rw [m3]; norm_num; linarith
    · have c := private_plain (WeightedWinners.Bows.pos S) Bows.tri (wt_pos (G := G) Tr)
        (WeightedWinners.Bows.cov S) (WeightedWinners.Bows.num_private S hv) (fun u hu => by
          rw [wv, w0 _ (mem_partners.2 (extra_iff.1 hu))])
      rw [extraDeg_eq, le_div_iff₀ (by norm_num)] at c
      unfold cost; norm_num; linarith
  · rcases Nat.eq_zero_or_pos (j7 G v) with j' | j'
    · -- neighbours of degree two
      obtain ⟨u, hu⟩ := Finset.card_pos.1 (show 0 < j4 G v by omega)
      obtain ⟨hu, h4, h3⟩ := Finset.mem_filter.1 hu
      have k := K u hu
      have m3 : mm G v = 3 := by omega
      have q2 : j4 G v ≤ 2 := by have := h4.2.1; unfold kk at k; omega
      have n7 : ∀ u ∈ partners G v, ¬Str7 G u := fun u hu h => by
        have a := Finset.card_eq_zero.1 j'
        exact absurd (Finset.mem_filter.2 ⟨hu, h⟩) (by rw [a]; simp)
      have c := cost_strong S hT hv m3 hn (Q := fun u => Str4 G u ∧ mm G v ≤ 3) (σ := 26 / 25) (A₁ := 192434)
        (fun u hu => by rw [wu, if_neg (n7 u hu)]) (fun u hu => by rw [pu, if_neg (n7 u hu)]) pair_four pair_fours
        (by norm_num) (by change j4 G v = 1 ∨ j4 G v = 2; omega)
      change cost G x Tr v ≤ if j4 G v = 1 then _ else _ at c
      rcases (by omega : j4 G v = 1 ∨ j4 G v = 2) with e | e <;> rw [e] at c ⊢ <;> rw [j', m3] <;> norm_num at c ⊢
      · linarith
      · linarith
    · obtain ⟨u, hu⟩ := Finset.card_pos.1 j'
      obtain ⟨hu, h7⟩ := Finset.mem_filter.1 hu
      have k := K u hu
      have k3 := h7.2
      have m3 : mm G v = 3 := by unfold kk at k; omega
      have q1 : j7 G v = 1 ∧ j4 G v = 0 := by unfold kk at k; omega
      have n4 : ∀ u ∈ partners G v, ¬(Str4 G u ∧ mm G v ≤ 3) := fun u hu h => by
        have a := Finset.card_eq_zero.1 q1.2
        exact absurd (Finset.mem_filter.2 ⟨hu, h⟩) (by rw [a]; simp)
      have o2 : PairOK (1037 / 1000) (1037 / 1000) (10 ^ 7) := fun _ _ _ _ _ => by
        rw [div_self (by norm_num)]; exact measureReal_le_one
      have c := cost_strong S hT hv m3 hn (Q := Str7 G) (σ := 1037 / 1000) (A₁ := 189600)
        (fun u hu => by rw [wu, if_neg (n4 u hu)]) (fun u hu => by rw [pu, if_neg (n4 u hu)]) pair_mixed o2
        (by norm_num) (Or.inl q1.1)
      change cost G x Tr v ≤ if j7 G v = 1 then _ else _ at c
      rw [if_pos q1.1] at c
      rw [q1.1, q1.2, m3]; norm_num; linarith

/-- The number of private extra neighbours with at most three extra neighbours. -/
noncomputable def lt (G : SimpleGraph V) (v : V) : ℕ := {u ∈ partners G v | ¬IsShared G u ∧ mm G u ≤ 3}.card

/-- The allowance of a centre. -/
noncomputable def bndS (G : SimpleGraph V) (v : V) : ℝ :=
  (if mm G v = 1 then (234944 : ℝ) else if mm G v = 2 then (469888 : ℝ) else
    if mm G v = 3 then (if qq G v = 0 then (437737 : ℝ) else 481736) else if mm G v = 4 then (622096 : ℝ) else 0) -
    (if Str4 G v then (45076 : ℝ) * (lt G v : ℝ) else 0)

/-- **Every centre.** -/
theorem cost_shared {Tr : V → V → Prop} (hT : IsTreat G x Tr) {v : V} (hv : IsShared G v) :
    cost G x Tr v ≤ bndS G v := by
  unfold bndS
  have b2 := WeightedWinners.Bows.num_shared S hv
  have k := WeightedWinners.Bows.kk_shared S hv
  have qm := WeightedWinners.Bows.qq_le' S v
  have m4 : mm G v ≤ 4 := by unfold kk at k; omega
  have w1 : ∀ u, wt G Tr u v = 1 := fun u => wt_to_shared hT hv
  have nt : ∀ u, ¬Tr v u := fun u => tr_shared hT (Or.inl hv)
  have P : ∀ {u}, Extra G (bases G) v u → u ∈ partners G v := fun hu => mem_partners.2 (extra_iff.1 hu)
  have plain : ¬Str7 G v → ¬Str4 G v → ∀ u, Extra G (bases G) v u → wt G Tr u v ≤ wt G Tr v u := fun h7 h4 u hu => by
    rw [w1]; unfold wt; rw [if_neg (fun h => h7 h.1), if_neg (fun h => h4 h.1), if_neg (nt u)]
  have pl := fun h7 h4 => centre_plain (WeightedWinners.Bows.pos S) Bows.tri (wt_pos (G := G) Tr) b2 (plain h7 h4)
  rw [extraDeg_eq] at pl
  unfold cost
  by_cases h7 : Str7 G v
  · have h3 := h7.2
    have wv : ∀ u, wt G Tr v u = if IsShared G u then 1 else 1037 / 1000 := fun u => by
      by_cases hu : IsShared G u
      · rw [if_pos hu]; exact wt_to_shared hT hu
      · rw [if_neg hu]; unfold wt; rw [if_pos ⟨h7, hu⟩]
    simp only [h3, if_neg (str_not h7)]; norm_num
    split_ifs with q0
    · have c := centre_protected (WeightedWinners.Bows.pos S) Bows.tri (wt_pos (G := G) Tr) b2
        (by rw [extraDeg_eq]; exact h3) (fun u hu => by
          have : ¬IsShared G u := fun h => by
            have := Finset.card_eq_zero.1 q0
            exact absurd (Finset.mem_filter.2 ⟨P hu, h⟩) (by rw [this]; simp)
          rw [w1, wv, if_neg this]; norm_num)
      rw [le_div_iff₀ (by norm_num)] at c; linarith
    · have q1 : qq G v = 1 := by unfold kk at k; omega
      obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.1 (show {u ∈ partners G v | IsShared G u}.card = 1 from q1)
      have sh : ∀ u, u ∈ partners G v → (IsShared G u ↔ u = u₀) := fun u hu => by
        have : u ∈ {u ∈ partners G v | IsShared G u} ↔ u ∈ ({u₀} : Finset V) := by rw [hu₀]
        simpa [hu] using this
      have u0 : u₀ ∈ partners G v := by
        have : u₀ ∈ {u ∈ partners G v | IsShared G u} := by rw [hu₀]; simp
        exact (Finset.mem_filter.1 this).1
      obtain ⟨a, b, c, φ, θ, fr, hsub⟩ := to_wloss (WeightedWinners.Bows.pos S) Bows.tri (wt_pos (G := G) Tr)
        (Finset.card_pos.1 (by omega : 0 < (basesAt (bases G) v).card))
      let e : Fin 2 ≃ {t // t ∈ basesAt (bases G) v} := (Finset.equivFinOfCardEq b2).symm
      let f₀ : Fin 3 ≃ {u // Extra G (bases G) v u} :=
        (Fintype.equivFinOfCardEq ((extraDeg_eq v).trans h3)).symm
      let z : {u // Extra G (bases G) v u} := ⟨u₀, extra_iff.2 (mem_partners.1 u0)⟩
      let f : Fin 3 ≃ {u // Extra G (bases G) v u} := (Equiv.swap 2 (f₀.symm z)).trans f₀
      have f2 : f 2 = z := by simp [f]
      have ne : ∀ i, i ≠ 2 → (f i).1 ≠ u₀ := fun i hi h => hi (f.injective ((Subtype.ext h).trans f2.symm))
      have r : (fun u : {u // Extra G (bases G) v u} => wt G Tr u.1 v / wt G Tr v u.1) ∘ f =
          ![(1000 : ℝ) / 1037, 1000 / 1037, 1] := by
        funext i
        simp only [Function.comp, w1, wv, sh _ (P (f i).2)]
        fin_cases i
        · show (1:ℝ) / (if (f 0).1 = u₀ then (1:ℝ) else 1037 / 1000) = 1000 / 1037
          rw [if_neg (ne 0 (by decide))]; norm_num
        · show (1:ℝ) / (if (f 1).1 = u₀ then (1:ℝ) else 1037 / 1000) = 1000 / 1037
          rw [if_neg (ne 1 (by decide))]; norm_num
        · show 1 / (if (f 2).1 = u₀ then (1:ℝ) else 1037 / 1000) = 1
          rw [f2, if_pos rfl]; norm_num
      have m := (measureReal_mono (μ := dir) (hsub.trans (wloss_reindex e f)))
      rw [r] at m
      have := m.trans (share_mix fr _ _)
      rw [le_div_iff₀ (by norm_num)] at this; linarith
  by_cases h4 : Str4 G v
  · obtain ⟨-, m2, q1⟩ := h4
    have h4 : Str4 G v := ⟨hv, m2, q1⟩
    simp only [m2, if_pos h4]; norm_num
    have wv : ∀ u, wt G Tr v u = if ¬IsShared G u ∧ mm G u ≤ 3 then 26 / 25 else 1 := fun u => by
      unfold wt; rw [if_neg (fun h => h7 h.1)]
      by_cases hu : ¬IsShared G u ∧ mm G u ≤ 3
      · rw [if_pos ⟨h4, hu⟩, if_pos hu]
      · rw [if_neg (fun h => hu h.2), if_neg hu, if_neg (nt u)]
    have sub : BeatenW G (bases G) x (wt G Tr) v ⊆
        ⋃ u ∈ partners G v, HitW (bases G) x (wt G Tr u v / wt G Tr v u) v u := fun p hp => by
      obtain ⟨u, hu, h⟩ := beatenW_sub (wt_pos Tr) hp
      exact mem_biUnion (x := u) (by exact P hu) h
    have h1 := (measureReal_mono (μ := dir) sub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    have h2 := h1.trans (Finset.sum_le_sum (g := fun u =>
        (234944 : ℝ) / 10 ^ 7 - 45076 / 10 ^ 7 * (if ¬IsShared G u ∧ mm G u ≤ 3 then 1 else 0)) fun u hu => by
      have t := hit_two (WeightedWinners.Bows.pos S) Bows.tri b2 (mem_partners.1 hu).1
      rw [w1, wv]
      split_ifs
      · rw [show (1:ℝ) / (26 / 25) = 25 / 26 by norm_num]; refine t.1.trans (by norm_num)
      · rw [div_one]; refine t.2.trans (by norm_num))
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.sum_boole, nsmul_eq_mul,
      show ((partners G v).card : ℝ) = 2 by exact_mod_cast m2] at h2
    unfold lt
    linarith
  · obtain ⟨c0, c1, c2, c3, c4⟩ := pl h7 h4
    have n3 : mm G v ≠ 3 := fun h => h7 ⟨hv, h⟩
    have n2 : mm G v = 2 → ¬qq G v ≤ 1 := fun h h' => h4 ⟨hv, h, h'⟩
    rw [if_neg h4, sub_zero]
    interval_cases hm : mm G v
    · have := c0 rfl; norm_num; linarith
    · have := c1 rfl; norm_num; rw [le_div_iff₀ (by norm_num)] at this; linarith
    · have := c2 rfl; norm_num [n2 rfl]; rw [le_div_iff₀ (by norm_num)] at this; linarith
    · exact absurd rfl n3
    · have := c4 le_rfl; norm_num at this ⊢; linarith

/-- The costs add up to at least 1. -/
theorem cost_total (Tr : V → V → Prop) :
    (10:ℝ) ^ 7 ≤ ∑ v with IsShared G v, cost G x Tr v + ∑ v with ¬IsShared G v, cost G x Tr v := by
  rw [Finset.sum_filter_add_sum_filter_not]
  have := shares_ge_one_w (wt_pos (G := G) Tr) (WeightedWinners.Bows.pos S) S.unc Bows.tri
    (fun t ht v hv w hw h1 h2 => WeightedWinners.Bows.shared_eq S ht hv hw h1 h2)
  unfold cost
  rw [← Finset.mul_sum]; linarith

end Bows

end CentreDegrees
