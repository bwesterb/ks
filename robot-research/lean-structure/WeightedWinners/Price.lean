import WeightedWinners.Local
import WeightedWinners.Graph

/-!
# What a private ray costs, with weights

Unit `10⁻⁷`.  `155525`: one blocker; `189600`: one blocker with the factor `1.037` (a protected ray);
`133700`: one blocker with the factor `0.975` (a treated ray); `182032 = 155525 + 26507`: two blockers in a
quarter; `210757`, `213907`: the same with the factors `1.037, 1` and `40/39, 40/39`; `K = 58800`.
-/

open MeasureTheory Set
open Classical TriangleRules

namespace WeightedWinners

open EndPrices
open SharedWinner (basesAt Shared Extra extraDeg)
open TakeOver (share Position)
open PatternRule (dir)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E}

/-- `u₁ u₂ u₃` are the three extra neighbours of `v`, and `u₁`, `u₂` lie in the same quarter between the
mates of `v`. -/
def Trip (G : SimpleGraph V) (x : V → E) (v u₁ u₂ u₃ : V) : Prop :=
  partners G v = {u₁, u₂, u₃} ∧ u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
    ∃ e f, G.Adj v e ∧ G.Adj v f ∧ G.Adj e f ∧ 0 ≤ quart x e f u₁ * quart x e f u₂

/-- **Treated rays**: `Tr v u` means that the weight of `v` against `u` is `0.975`.  A treated ray has three
extra neighbours, all private; the weight is given against two in the same quarter, and these have two extra
neighbours each. -/
def IsTreat (G : SimpleGraph V) (x : V → E) (Tr : V → V → Prop) : Prop :=
  ∀ v w, Tr v w → ¬IsShared G v ∧ qq G v = 0 ∧ ∃ u₁ u₂ u₃, Trip G x v u₁ u₂ u₃ ∧
    (∀ z, Tr v z ↔ z = u₁ ∨ z = u₂) ∧ mm G u₁ = 2 ∧ mm G u₂ = 2

/-- The weights: `1.037` for a protected ray, `0.975` for a treated ray against the two chosen rays, else 1. -/
noncomputable def wt (G : SimpleGraph V) (Tr : V → V → Prop) (v u : V) : ℝ :=
  if Prot G v then 1037 / 1000 else if Tr v u then 39 / 40 else 1

lemma wt_pos (Tr : V → V → Prop) (v u : V) : 0 < wt G Tr v u := by unfold wt; split_ifs <;> norm_num

/-- The share of the event of `v`, in `10⁻⁷`. -/
noncomputable def cost (G : SimpleGraph V) (x : V → E) (Tr : V → V → Prop) (v : V) : ℝ :=
  10 ^ 7 * dir.real (BeatenW G (bases G) x (wt G Tr) v)

/-- The price of one blocker. -/
noncomputable def pr (G : SimpleGraph V) (Tr : V → V → Prop) (v u : V) : ℝ :=
  if Prot G u then 189600 else if Tr u v then 133700 else 155525

/-- Number of treated rays that have chosen `v`. -/
noncomputable def chosenBy (G : SimpleGraph V) (Tr : V → V → Prop) (v : V) : ℕ := {u ∈ partners G v | Tr u v}.card

/-- `v` is treated. -/
def Treated (Tr : V → V → Prop) (v : V) : Prop := ∃ u, Tr v u

lemma Fd_nonneg (a b : E) : 0 ≤ Fd a b := sq_nonneg _

namespace IsTreat
variable {Tr : V → V → Prop} (hT : IsTreat G x Tr)
include hT

lemma three {v w : V} (h : Tr v w) : mm G v = 3 := by
  obtain ⟨-, -, a, b, c, ⟨h1, h2, h3, h4, -⟩, -⟩ := hT v w h
  unfold mm; rw [h1, Finset.card_eq_three]; exact ⟨a, b, c, h2, h3, h4, rfl⟩

lemma two {v w : V} (h : Tr v w) : mm G w = 2 := by
  obtain ⟨-, -, a, b, c, -, h1, h2, h3⟩ := hT v w h
  rcases (h1 w).1 h with rfl | rfl <;> assumption

lemma partner {v w : V} (h : Tr v w) : Partner G v w := by
  obtain ⟨-, -, a, b, c, ⟨h1, -⟩, h2, -⟩ := hT v w h
  rw [← mem_partners, h1]
  rcases (h2 w).1 h with rfl | rfl <;> simp

lemma not_shared {v w : V} (h : Tr v w) : ¬IsShared G v ∧ ¬IsShared G w := by
  obtain ⟨h1, h2, -⟩ := hT v w h
  refine ⟨h1, fun hw => ?_⟩
  have := Finset.card_eq_zero.1 h2
  exact absurd (Finset.mem_filter.2 ⟨mem_partners.2 (hT.partner h), hw⟩) (by rw [this]; simp)

lemma factor {v u : V} (hv : ¬IsShared G v) (hn : ¬Tr v u) :
    SingleOK (wt G Tr u v / wt G Tr v u) (pr G Tr v u) 58800 := by
  have h1 : wt G Tr v u = 1 := by
    unfold wt; rw [if_neg (fun h => hv h.1), if_neg hn]
  rw [h1, div_one]
  unfold wt pr
  split_ifs
  · exact single_high
  · exact single_low
  · exact single_one

end IsTreat

lemma cost_empty {Tr : V → V → Prop} {v : V} (h : mm G v = 0) : cost G x Tr v = 0 := by
  have : BeatenW G (bases G) x (wt G Tr) v = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨-, u, hu, -⟩ := hp
    have : u ∈ partners G v := mem_partners.2 (extra_iff.1 hu)
    rw [Finset.card_eq_zero.1 h] at this
    simp at this
  rw [cost, this, measureReal_empty, mul_zero]

namespace Bows
variable {s : ℕ} (S : Bows s G x)
include S

lemma pos : Position G x := ⟨S.emb.ne_zero, S.emb.orth⟩

omit S in
lemma tri : ∀ t ∈ bases G, G.IsNClique 3 t := fun _ h => EndPrices.mem_bases.1 h

/-- Prices of the blockers of one ray add up. -/
lemma sum_pr {Tr : V → V → Prop} (hT : IsTreat G x Tr) (v : V) :
    ∑ u ∈ partners G v, pr G Tr v u = 155525 * mm G v + 34075 * jj G v - 21825 * chosenBy G Tr v := by
  have e : ∀ u ∈ partners G v, pr G Tr v u =
      155525 + 34075 * (if Prot G u then 1 else 0) - 21825 * (if Tr u v then 1 else 0) := by
    intro u _
    unfold pr
    by_cases h1 : Prot G u
    · have : ¬Tr u v := fun h => (hT.not_shared h).1 h1.1
      rw [if_pos h1, if_pos h1, if_neg this]; norm_num
    · rw [if_neg h1, if_neg h1]; split_ifs <;> norm_num
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole, nsmul_eq_mul]
  unfold mm jj chosenBy; ring

/-- One blocker. -/
lemma one_hit {Tr : V → V → Prop} (hT : IsTreat G x Tr) {v e u : V} (hv : ¬IsShared G v) {t : Finset V}
    (ht : t ∈ bases G) (hvt : v ∈ t) (het : e ∈ t) (hne : e ≠ v) (hu : Partner G v u) (hn : ¬Tr v u) :
    10 ^ 7 * dir.real (HitW (bases G) x (wt G Tr u v / wt G Tr v u) v u) ≤ pr G Tr v u - 58800 * Fd (x u) (x e) := by
  have := hit_single S.pos tri ht hvt het hne hv hu.1 (hT.factor hv hn)
  rw [le_div_iff₀ (by norm_num)] at this
  linarith

/-- **A private ray that is not treated**: the sum over its blockers, each with its gain `K F`. -/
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
  exact Finset.sum_le_sum fun u hu => S.one_hit hT hv ht hvt het hne (mem_partners.1 hu) fun h => hn ⟨u, h⟩

/-- Two blockers in one quarter and a third one. -/
lemma cost_trip {Tr : V → V → Prop} (hT : IsTreat G x Tr) {v e u₁ u₂ u₃ : V} (hv : ¬IsShared G v) {t : Finset V}
    (ht : t ∈ bases G) (hvt : v ∈ t) (het : e ∈ t) (hne : e ≠ v) (h : Trip G x v u₁ u₂ u₃) (hn : ¬Tr v u₃)
    {s₁ s₂ B : ℝ} (ok : PairOK s₁ s₂ B) (e₁ : wt G Tr u₁ v / wt G Tr v u₁ = s₁)
    (e₂ : wt G Tr u₂ v / wt G Tr v u₂ = s₂) :
    cost G x Tr v ≤ B + (pr G Tr v u₃ - 58800 * Fd (x u₃) (x e)) := by
  obtain ⟨hp, -, -, -, a, b, a1, a2, a3, hq⟩ := h
  have P : ∀ u, u = u₁ ∨ u = u₂ ∨ u = u₃ → Partner G v u := fun u hu => by
    rw [← mem_partners, hp]; simpa using hu
  have h12 := hit_pair S.pos (base_of a1 a2 a3) a1 a2 a3 rfl hv (P u₁ (by simp)).1 (P u₂ (by simp)).1 hq ok
  have h3 := S.one_hit hT hv ht hvt het hne (P u₃ (by simp)) hn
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

/-- The three extra neighbours can be ordered such that the first two are in one quarter. -/
lemma exists_trip {v : V} (h3 : mm G v = 3) : ∃ u₁ u₂ u₃, Trip G x v u₁ u₂ u₃ := by
  obtain ⟨a, b, c, h1, h2, h4, h⟩ := Finset.card_eq_three.1 h3
  obtain ⟨t, ht, hvt⟩ := S.cov v
  obtain ⟨e, f, k1, k2, k3, -⟩ := TakeOver.others (tri t ht) hvt
  by_cases q1 : 0 ≤ quart x e f a * quart x e f b
  · exact ⟨a, b, c, h, h1, h2, h4, e, f, k1, k2, k3, q1⟩
  by_cases q2 : 0 ≤ quart x e f a * quart x e f c
  · exact ⟨a, c, b, by rw [h]; congr 1; exact Finset.pair_comm _ _, h2, h1, h4.symm, e, f, k1, k2, k3, q2⟩
  · refine ⟨b, c, a, by rw [h]; ext z; simp; tauto, h4, h1.symm, h2.symm, e, f, k1, k2, k3, ?_⟩
    push Not at q1 q2
    by_contra q3
    push Not at q3
    have := mul_pos_of_neg_of_neg q1 q2
    nlinarith [sq_nonneg (quart x e f a)]

/-- **A private ray with three extra neighbours, not treated, none protected**; `e` is a mate. -/
lemma cost_three {Tr : V → V → Prop} (hT : IsTreat G x Tr) {v e u₁ u₂ u₃ : V} (hv : ¬IsShared G v) {t : Finset V}
    (ht : t ∈ bases G) (hvt : v ∈ t) (het : e ∈ t) (hne : e ≠ v) (h : Trip G x v u₁ u₂ u₃) (hm : mm G v = 3)
    (hq : qq G v = 0) (hn : ¬Treated Tr v) :
    cost G x Tr v ≤ 337557 - 58800 * Fd (x u₃) (x e) := by
  have np : ∀ u, u ∈ partners G v → wt G Tr u v = 1 ∧ ¬Prot G u ∧ ¬Tr u v := fun u hu => by
    have h1 : ¬Prot G u := fun h => by
      have := Finset.card_eq_zero.1 hq
      exact absurd (Finset.mem_filter.2 ⟨hu, h.1⟩) (by rw [this]; simp)
    have h2 : ¬Tr u v := fun h => by have := hT.two h; omega
    exact ⟨by unfold wt; rw [if_neg h1, if_neg h2], h1, h2⟩
  have nv : ∀ u, wt G Tr v u = 1 := fun u => by
    unfold wt; rw [if_neg (fun h => hv h.1), if_neg fun h => hn ⟨u, h⟩]
  have hp := h.1
  have c := S.cost_trip hT hv ht hvt het hne h (fun h => hn ⟨_, h⟩) pair_one
    (by rw [(np u₁ (by rw [hp]; simp)).1, nv]; norm_num) (by rw [(np u₂ (by rw [hp]; simp)).1, nv]; norm_num)
  obtain ⟨-, n1, n2⟩ := np u₃ (by rw [hp]; simp)
  unfold pr at c
  rw [if_neg n1, if_neg n2] at c
  linarith

/-- **A treated ray.** -/
lemma cost_treated {Tr : V → V → Prop} (hT : IsTreat G x Tr) {v e u₁ u₂ u₃ : V} (hv : ¬IsShared G v) {t : Finset V}
    (ht : t ∈ bases G) (hvt : v ∈ t) (het : e ∈ t) (hne : e ≠ v) (h : Trip G x v u₁ u₂ u₃)
    (hq : qq G v = 0) (hd : ∀ z, Tr v z ↔ z = u₁ ∨ z = u₂) :
    cost G x Tr v ≤ 369432 - 58800 * Fd (x u₃) (x e) := by
  have hm := hT.three ((hd u₁).2 (Or.inl rfl))
  have np : ∀ u, u ∈ partners G v → wt G Tr u v = 1 ∧ ¬Prot G u ∧ ¬Tr u v := fun u hu => by
    have h1 : ¬Prot G u := fun h => by
      have := Finset.card_eq_zero.1 hq
      exact absurd (Finset.mem_filter.2 ⟨hu, h.1⟩) (by rw [this]; simp)
    have h2 : ¬Tr u v := fun h => by have := hT.two h; omega
    exact ⟨by unfold wt; rw [if_neg h1, if_neg h2], h1, h2⟩
  have nv : ∀ u, Tr v u → wt G Tr v u = 39 / 40 := fun u h => by
    unfold wt; rw [if_neg (fun h => hv h.1), if_pos h]
  have hp := h.1
  have n3 : ¬Tr v u₃ := fun h' => by
    rcases (hd u₃).1 h' with e | e
    · exact h.2.2.1 e.symm
    · exact h.2.2.2.1 e.symm
  have c := S.cost_trip hT hv ht hvt het hne h n3 pair_strong
    (by rw [(np u₁ (by rw [hp]; simp)).1, nv _ ((hd u₁).2 (Or.inl rfl))]; norm_num)
    (by rw [(np u₂ (by rw [hp]; simp)).1, nv _ ((hd u₂).2 (Or.inr rfl))]; norm_num)
  obtain ⟨-, n1, n2⟩ := np u₃ (by rw [hp]; simp)
  unfold pr at c
  rw [if_neg n1, if_neg n2] at c
  linarith

/-- One of three extra neighbours is protected: bound 3 of 026. -/
lemma cost_three_prot {Tr : V → V → Prop} (hT : IsTreat G x Tr) {v : V} (hv : ¬IsShared G v) (hm : mm G v = 3)
    (hj : jj G v = 1) : cost G x Tr v ≤ 371632 := by
  obtain ⟨t, ht, hvt⟩ := S.cov v
  obtain ⟨e, f, k1, k2, k3, htd⟩ := TakeOver.others (tri t ht) hvt
  have het : e ∈ t := by rw [htd]; simp
  obtain ⟨u₁, u₂, u₃, h⟩ := S.exists_trip hm
  have hp := h.1
  have hn : ¬Treated Tr v := fun ⟨u, hu⟩ => by
    have := (hT v u hu).2.1
    have := S.jj_le v; omega
  have nv : ∀ u, wt G Tr v u = 1 := fun u => by
    unfold wt; rw [if_neg (fun h => hv h.1), if_neg fun h => hn ⟨u, h⟩]
  have nt : ∀ u, ¬Tr u v := fun u h => by have := hT.two h; omega
  have w1 : ∀ u, Prot G u → wt G Tr u v = 1037 / 1000 := fun u h => by unfold wt; rw [if_pos h]
  have w0 : ∀ u, ¬Prot G u → wt G Tr u v = 1 := fun u h => by unfold wt; rw [if_neg h, if_neg (nt u)]
  have uq : ∀ a b, a ∈ partners G v → b ∈ partners G v → Prot G a → Prot G b → a = b := fun a b ha hb pa pb =>
    Finset.card_le_one.1 hj.le a (Finset.mem_filter.2 ⟨ha, pa⟩) b (Finset.mem_filter.2 ⟨hb, pb⟩)
  have m1 : u₁ ∈ partners G v := by rw [hp]; simp
  have m2 : u₂ ∈ partners G v := by rw [hp]; simp
  have m3 : u₃ ∈ partners G v := by rw [hp]; simp
  have F0 := Fd_nonneg (x u₃) (x e)
  have n3 : ¬Tr v u₃ := fun h => hn ⟨_, h⟩
  by_cases p1 : Prot G u₁
  · have p2 : ¬Prot G u₂ := fun h' => h.2.1 (uq _ _ m1 m2 p1 h')
    have p3 : ¬Prot G u₃ := fun h' => h.2.2.1 (uq _ _ m1 m3 p1 h')
    have c := S.cost_trip hT hv ht hvt het k1.ne' h n3 pair_mixed (by rw [w1 _ p1, nv]; norm_num)
      (by rw [w0 _ p2, nv]; norm_num)
    unfold pr at c
    rw [if_neg p3, if_neg (nt _)] at c
    linarith
  · by_cases p2 : Prot G u₂
    · have p3 : ¬Prot G u₃ := fun h' => h.2.2.2.1 (uq _ _ m2 m3 p2 h')
      have h' : Trip G x v u₂ u₁ u₃ := by
        obtain ⟨a1, a2, a3, a4, e, f, b1, b2, b3, b4⟩ := h
        exact ⟨by rw [a1]; ext z; simp; tauto, a2.symm, a4, a3, e, f, b1, b2, b3, by rw [mul_comm]; exact b4⟩
      have c := S.cost_trip hT hv ht hvt het k1.ne' h' n3 pair_mixed (by rw [w1 _ p2, nv]; norm_num)
        (by rw [w0 _ p1, nv]; norm_num)
      unfold pr at c
      rw [if_neg p3, if_neg (nt _)] at c
      linarith
    · have c := S.cost_trip hT hv ht hvt het k1.ne' h n3 pair_one (by rw [w0 _ p1, nv]; norm_num)
        (by rw [w0 _ p2, nv]; norm_num)
      have : pr G Tr v u₃ ≤ 189600 := by unfold pr; split_ifs <;> norm_num
      linarith

/-- **Every private ray**: `2 A + (m - 2) B + D j`, with a gain for `m < 2` and for chosen rays, and a loss
for treated rays. -/
theorem cost_private {Tr : V → V → Prop} (hT : IsTreat G x Tr) {v : V} (hv : ¬IsShared G v) :
    cost G x Tr v ≤ 311050 + ((mm G v : ℝ) - 2) * 26507 + 34075 * jj G v - 129018 * ((2 - mm G v : ℕ) : ℝ)
      - 21825 * chosenBy G Tr v + 31875 * (if Treated Tr v then 1 else 0) := by
  obtain ⟨t, ht, hvt⟩ := S.cov v
  obtain ⟨e, f, k1, k2, k3, htd⟩ := TakeOver.others (tri t ht) hvt
  have het : e ∈ t := by rw [htd]; simp
  have ch : chosenBy G Tr v ≠ 0 → mm G v = 2 := fun h => by
    obtain ⟨u, hu⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h)
    exact hT.two (Finset.mem_filter.1 hu).2
  have j0 := S.jj_le v
  have j1 := S.qq_le' v
  by_cases hn : Treated Tr v
  · obtain ⟨w, hw⟩ := hn
    have m3 := hT.three hw
    obtain ⟨-, q0, u₁, u₂, u₃, h, hd, -⟩ := hT v w hw
    have c := S.cost_treated hT hv ht hvt het k1.ne' h q0 hd
    have F0 := Fd_nonneg (x u₃) (x e)
    have c0 : chosenBy G Tr v = 0 := by by_contra hc; have := ch hc; omega
    rw [if_pos ⟨w, hw⟩, m3, c0, show jj G v = 0 by omega]
    norm_num; linarith
  rw [if_neg hn]
  rcases Nat.lt_or_ge (mm G v) 3 with h | h
  · have c := S.cost_sum hT hv ht hvt het k1.ne' hn
    have F0 : 0 ≤ ∑ u ∈ partners G v, Fd (x u) (x e) := Finset.sum_nonneg fun u _ => Fd_nonneg _ _
    rw [Finset.sum_sub_distrib, S.sum_pr hT, ← Finset.mul_sum] at c
    have key : (155525 : ℝ) * mm G v ≤ 311050 + ((mm G v : ℝ) - 2) * 26507 - 129018 * ((2 - mm G v : ℕ) : ℝ) := by
      interval_cases mm G v <;> norm_num
    linarith
  · have c0 : chosenBy G Tr v = 0 := by by_contra hc; have := ch hc; omega
    have e2 : 2 - mm G v = 0 := by omega
    rw [c0, e2]
    rcases Nat.eq_zero_or_pos (jj G v) with j | j
    · -- no protected neighbour
      rw [j]
      have nt : ∀ u, ¬Tr u v := fun u h => by have := hT.two h; omega
      have c := private_plain S.pos tri (wt_pos (G := G) Tr) S.cov (S.num_private hv) (fun u hu => ?_)
      · rw [extraDeg_eq, le_div_iff₀ (by norm_num)] at c
        rcases Nat.lt_or_ge (mm G v) 4 with h4 | h4
        · have m3 : mm G v = 3 := by omega
          obtain ⟨u₁, u₂, u₃, htr⟩ := S.exists_trip m3
          have np : ∀ u ∈ partners G v, ¬Prot G u := fun u hu hp => by
            have := Finset.card_eq_zero.1 j
            exact absurd (Finset.mem_filter.2 ⟨hu, hp⟩) (by rw [this]; simp)
          have w0 : ∀ u ∈ partners G v, wt G Tr u v / wt G Tr v u = 1 := fun u hu => by
            unfold wt
            rw [if_neg (np u hu), if_neg (nt u), if_neg fun h => hv h.1, if_neg fun h => hn ⟨u, h⟩]; norm_num
          have hp := htr.1
          have c := S.cost_trip hT hv ht hvt het k1.ne' htr (fun h => hn ⟨_, h⟩) pair_one
            (w0 _ (by rw [hp]; simp)) (w0 _ (by rw [hp]; simp))
          unfold pr at c
          rw [if_neg (np _ (by rw [hp]; simp)), if_neg (nt _)] at c
          have F0 := Fd_nonneg (x u₃) (x e)
          rw [m3]; norm_num; linarith
        · have h4 : (4:ℝ) ≤ mm G v := by exact_mod_cast h4
          unfold cost; norm_num; linarith
      · have hu := mem_partners.2 (extra_iff.1 hu)
        have np : ¬Prot G u := fun hp => by
          have := Finset.card_eq_zero.1 j
          exact absurd (Finset.mem_filter.2 ⟨hu, hp⟩) (by rw [this]; simp)
        unfold wt
        rw [if_neg np, if_neg (nt u), if_neg fun h => hv h.1, if_neg fun h => hn ⟨u, h⟩]
    · have := S.jj_pos j
      have m3 : mm G v = 3 := by omega
      have j1 : jj G v = 1 := by omega
      have := S.cost_three_prot hT hv m3 j1
      rw [m3, j1]; norm_num; linarith

/-- **Every shared ray.** -/
theorem cost_shared {Tr : V → V → Prop} (hT : IsTreat G x Tr) {v : V} (hv : IsShared G v) :
    cost G x Tr v ≤ 234944 * (if mm G v = 1 then 1 else 0) + 469888 * (if mm G v = 2 then 1 else 0) +
      437737 * (if Prot G v then 1 else 0) + 555942 * (if mm G v = 3 ∧ ¬Prot G v then 1 else 0) +
      622096 * (if mm G v = 4 then 1 else 0) := by
  have b2 := S.num_shared hv
  have k := S.kk_shared hv
  have m4 : mm G v ≤ 4 := by unfold kk at k; omega
  have nt : ∀ u, ¬Tr v u ∧ ¬Tr u v := fun u =>
    ⟨fun h => (hT.not_shared h).1 hv, fun h => (hT.not_shared h).2 hv⟩
  by_cases hp : Prot G v
  · have m3 := hp.2.1
    have c := centre_protected S.pos tri (wt_pos (G := G) Tr) b2 (by rw [extraDeg_eq]; exact m3) (fun u hu => ?_)
    · rw [le_div_iff₀ (by norm_num)] at c
      simp only [m3, hp]; unfold cost; norm_num; linarith
    · have hu := mem_partners.2 (extra_iff.1 hu)
      have np : ¬Prot G u := fun h => by
        have := Finset.card_eq_zero.1 hp.2.2
        exact absurd (Finset.mem_filter.2 ⟨hu, h.1⟩) (by rw [this]; simp)
      unfold wt
      rw [if_neg np, if_neg (nt u).2, if_pos hp]; norm_num
  · have hle : ∀ u, Extra G (bases G) v u → wt G Tr u v ≤ wt G Tr v u := fun u hu => by
      have hu := extra_iff.1 hu
      -- a protected neighbour of a shared ray does not exist
      have np : ¬Prot G u := fun h => by
        have := Finset.card_eq_zero.1 h.2.2
        exact absurd (Finset.mem_filter.2 ⟨mem_partners.2 (partner_symm hu), hv⟩) (by rw [this]; simp)
      unfold wt
      rw [if_neg np, if_neg (nt u).2, if_neg hp, if_neg (nt u).1]
    obtain ⟨c0, c1, c2, c3, c4⟩ := centre_plain S.pos tri (wt_pos (G := G) Tr) b2 hle
    rw [extraDeg_eq] at c0 c1 c2 c3 c4
    unfold cost
    simp only [hp, if_false, not_false_eq_true, and_true]
    interval_cases mm G v
    · have := c0 rfl; norm_num; linarith
    · have := c1 rfl; norm_num; rw [le_div_iff₀ (by norm_num)] at this; linarith
    · have := c2 rfl; norm_num; rw [le_div_iff₀ (by norm_num)] at this; linarith
    · have := c3 rfl; norm_num; rw [le_div_iff₀ (by norm_num)] at this; linarith
    · have := c4 le_rfl; norm_num at this ⊢; linarith

/-- The costs add up to at least 1. -/
theorem cost_total (Tr : V → V → Prop) :
    (10:ℝ) ^ 7 ≤ ∑ v with IsShared G v, cost G x Tr v + ∑ v with ¬IsShared G v, cost G x Tr v := by
  rw [Finset.sum_filter_add_sum_filter_not]
  have := shares_ge_one_w (wt_pos (G := G) Tr) S.pos S.unc tri
    (fun t ht v hv w hw h1 h2 => S.shared_eq ht hv hw h1 h2)
  unfold cost
  rw [← Finset.mul_sum]; linarith

end Bows

end WeightedWinners
