import PromotedCentres.Pole
import PromotedCentres.Select

/-!
# What each ray costs with promoted centres  (math-model 043, section 2)

Unit `10⁻⁸`.  The angular allowances are the hypothesis `A : Angular`.  `Gn e u`: the saving (2) at the blocker `u`
of a wing with centre `e`; for an ordinary blocker it is cut off at 20200, which pays for the savings that a wing of
degree three loses.
-/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical TriangleRules

namespace PromotedCentres

open EndPrices
open TakeOver (share Position)
open SharedWinner (basesAt Shared mem_basesAt)
open PatternRule (dir)
open WeightedWinners (cosq quart Sys mem_partners)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E}

/-- The weights that decide who wins: `1 / r = 200 / 189` for a centre. -/
noncomputable def adv (G : SimpleGraph V) (v : V) : ℝ := if IsShared G v then 200 / 189 else 1
/-- The weights that decide who is charged: `λ = 219 / 200` for a centre. -/
noncomputable def lam (G : SimpleGraph V) (v : V) : ℝ := if IsShared G v then 219 / 200 else 1

lemma adv_pos (v : V) : 0 < adv G v := by unfold adv; split_ifs <;> norm_num
lemma lam_pos (v : V) : 0 < lam G v := by unfold lam; split_ifs <;> norm_num

/-- The share of the event of `v`, in `10⁻⁸`. -/
noncomputable def cost (G : SimpleGraph V) (x : V → E) (v : V) : ℝ :=
  10 ^ 8 * dir.real (Charged G (bases G) x (adv G) (fun v _ => lam G v) v)

/-- The saving at the blocker `u` of a wing with centre `e`. -/
noncomputable def Gn (G : SimpleGraph V) (x : V → E) (e u : V) : ℝ :=
  if IsShared G u then 2 * qC (cosq (x u) (x e)) else min (2 * qW (cosq (x u) (x e))) 20200

lemma qW_nonneg (a : ℝ) : 0 ≤ qW a := by unfold qW; positivity
lemma qC_nonneg (a : ℝ) : 0 ≤ qC a := by unfold qC; positivity

lemma Gn_nonneg (e u : V) : 0 ≤ Gn G x e u := by
  unfold Gn; split_ifs
  · linarith [qC_nonneg (cosq (x u) (x e))]
  · exact le_min (by linarith [qW_nonneg (cosq (x u) (x e))]) (by norm_num)

lemma Gn_private {e u : V} (h : ¬IsShared G u) : Gn G x e u ≤ 20200 := by
  unfold Gn; rw [if_neg h]; exact min_le_right _ _

/-- Three things of which at most one is marked: two unmarked ones with the same sign, or a marked one and two
unmarked ones with different signs. -/
lemma arrange {P : Finset V} (h3 : P.card = 3) {Q : V → Prop} (hq : (P.filter Q).card ≤ 1) (g : V → ℝ) :
    ∃ a b c, P = {a, b, c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬Q a ∧ ¬Q b ∧ (0 ≤ g a * g b ∨ Q c ∧ g a * g b < 0) := by
  obtain ⟨a, b, c, h1, h2, h4, h⟩ := Finset.card_eq_three.1 h3
  have uq : ∀ y ∈ P, ∀ z ∈ P, Q y → Q z → y = z := fun y hy z hz qy qz =>
    Finset.card_le_one.1 hq y (Finset.mem_filter.2 ⟨hy, qy⟩) z (Finset.mem_filter.2 ⟨hz, qz⟩)
  have ma : a ∈ P := by rw [h]; simp
  have mb : b ∈ P := by rw [h]; simp
  have mc : c ∈ P := by rw [h]; simp
  have e1 : P = {a, c, b} := by rw [h]; congr 1; exact Finset.pair_comm _ _
  have e2 : P = {b, c, a} := by rw [h]; ext z; simp; tauto
  by_cases qa : Q a
  · refine ⟨b, c, a, e2, h4, h1.symm, h2.symm, fun q => h1 (uq _ ma _ mb qa q), fun q => h2 (uq _ ma _ mc qa q), ?_⟩
    rcases le_or_gt 0 (g b * g c) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨qa, h⟩
  by_cases qb : Q b
  · refine ⟨a, c, b, e1, h2, h1, h4.symm, qa, fun q => h4 (uq _ mb _ mc qb q), ?_⟩
    rcases le_or_gt 0 (g a * g c) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨qb, h⟩
  by_cases qc : Q c
  · refine ⟨a, b, c, h, h1, h2, h4, qa, qb, ?_⟩
    rcases le_or_gt 0 (g a * g b) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨qc, h⟩
  by_cases q1 : 0 ≤ g a * g b
  · exact ⟨a, b, c, h, h1, h2, h4, qa, qb, Or.inl q1⟩
  by_cases q2 : 0 ≤ g a * g c
  · exact ⟨a, c, b, e1, h2, h1, h4.symm, qa, qc, Or.inl q2⟩
  · refine ⟨b, c, a, e2, h4, h1.symm, h2.symm, qb, qc, Or.inl ?_⟩
    push Not at q1 q2
    by_contra q3
    push Not at q3
    have := mul_pos_of_neg_of_neg q1 q2
    nlinarith [sq_nonneg (g a)]

section
variable (S : Sys G x)
include S

lemma pos : Position G x := WeightedWinners.Bows.pos S

lemma rival {v u : V} (h : Rival G (bases G) v u) : Partner G v u := by
  refine partner_iff.2 ⟨h.1, fun ⟨t, ht, a, b⟩ => h.1.ne ?_⟩
  obtain ⟨h1, h2⟩ := h.2 t ht a b
  exact WeightedWinners.Bows.shared_eq S ht a b h1 h2

/-- The costs add up to at least 1. -/
theorem cost_total : (10:ℝ) ^ 8 ≤ ∑ v, cost G x v := by
  have := winnerSum G (bases G) x (adv G) (fun v _ => lam G v) adv_pos (fun v _ => lam_pos v) (pos S) S.unc
    fun t ht => ⟨Finset.card_pos.1 (by rw [(mem_bases.1 ht).card_eq]; norm_num), (mem_bases.1 ht).isClique⟩
  unfold cost
  rw [← Finset.mul_sum]; linarith

/-- The event of `v` is covered by the blockers. -/
lemma charged_sub {v : V} {κ : Type} (u : κ → V) (h : ∀ w ∈ partners G v, ∃ k, u k = w) :
    Charged G (bases G) x (adv G) (fun v _ => lam G v) v ⊆ Hit (bases G) x (adv G) v u fun k => lam G (u k) / lam G v := by
  rintro p ⟨hw, w, hr, hlt⟩
  obtain ⟨k, rfl⟩ := h w (mem_partners.2 (rival S hr))
  refine ⟨hw, k, ?_⟩
  have := lam_pos (G := G) v
  rw [div_pow, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]; linarith

omit S in
lemma hit_union {v : V} {κ κ₁ κ₂ : Type} {ρ : V → ℝ} {T : Finset (Finset V)} {u : κ → V} {s : κ → ℝ} {u₁ : κ₁ → V}
    {s₁ : κ₁ → ℝ} {u₂ : κ₂ → V} {s₂ : κ₂ → ℝ}
    (h : ∀ k, (∃ i, u₁ i = u k ∧ s₁ i = s k) ∨ ∃ i, u₂ i = u k ∧ s₂ i = s k) :
    dir.real (Hit T x ρ v u s) ≤ dir.real (Hit T x ρ v u₁ s₁) + dir.real (Hit T x ρ v u₂ s₂) := by
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  rintro p ⟨hw, k, hk⟩
  rcases h k with ⟨i, a, b⟩ | ⟨i, a, b⟩
  · exact Or.inl ⟨hw, i, by rw [a, b]; exact hk⟩
  · exact Or.inr ⟨hw, i, by rw [a, b]; exact hk⟩

/-- One blocker after the other. -/
lemma cost_sum {v : V} (hv : ¬IsShared G v) :
    cost G x v ≤ ∑ u ∈ partners G v, 10 ^ 8 * dir.real (Hit (bases G) x (adv G) v (fun _ : Fin 1 => u) fun _ => lam G u) := by
  have lv : lam G v = 1 := by unfold lam; rw [if_neg hv]
  have sub : Charged G (bases G) x (adv G) (fun v _ => lam G v) v ⊆
      ⋃ u ∈ partners G v, Hit (bases G) x (adv G) v (fun _ : Fin 1 => u) fun _ => lam G u := by
    rintro p ⟨hw, w, hr, hlt⟩
    refine mem_biUnion (x := w) (by exact mem_partners.2 (rival S hr)) ⟨hw, 0, ?_⟩
    simp only [lv] at hlt; linarith
  have h1 := (measureReal_mono (μ := dir) sub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
  unfold cost
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h1 (by norm_num)

/-- The base of a private ray: `e` is the centre, if there is one. -/
structure Home (G : SimpleGraph V) (v e f : V) : Prop where
  mem : ({v, e, f} : Finset V) ∈ bases G
  ve : G.Adj v e
  vf : G.Adj v f
  ef : G.Adj e f
  pv : ¬IsShared G v
  pf : ¬IsShared G f

lemma home {v : V} (hv : ¬IsShared G v) : ∃ e f, Home G v e f ∧ (IsShared G e ↔ zz G v = 1) := by
  obtain ⟨t, ht, hvt⟩ := WeightedWinners.Bows.cov S v
  obtain ⟨e, f, k1, k2, k3, rfl⟩ := TakeOver.others (WeightedWinners.Bows.tri t ht) hvt
  have z1 := WeightedWinners.Bows.zz_private S hv
  have mt : ∀ w, IsShared G w → w ∈ ({v, e, f} : Finset V) → w ≠ v → zz G v = 1 := fun w hw hwt hne =>
    le_antisymm z1 (Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨WeightedWinners.mem_mates.2
      ⟨WeightedWinners.tri_adj ht hvt hwt hne.symm, _, ht, hvt, hwt⟩, hw⟩⟩)
  have ex : zz G v = 1 → IsShared G e ∨ IsShared G f := fun h => by
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (by rw [show ({u ∈ mates G v | IsShared G u}).card = 1 from h]; norm_num)
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hw
    obtain ⟨a1, r, hr, c, d⟩ := WeightedWinners.mem_mates.1 a
    obtain rfl := SharedWinner.eq_of_not_shared hv hr ht c hvt
    simp only [Finset.mem_insert, Finset.mem_singleton] at d
    rcases d with rfl | rfl | rfl
    · exact absurd b hv
    · exact Or.inl b
    · exact Or.inr b
  by_cases hf : IsShared G f
  · have hne : ¬IsShared G e := fun he => k3.ne (WeightedWinners.Bows.shared_eq S ht (by simp) (by simp) he hf)
    exact ⟨f, e, ⟨by rw [show ({v, f, e} : Finset V) = {v, e, f} by congr 1; exact Finset.pair_comm _ _]; exact ht,
      k2, k1, k3.symm, hv, hne⟩, fun _ => mt f hf (by simp) k2.ne', fun _ => hf⟩
  · exact ⟨e, f, ⟨ht, k1, k2, k3, hv, hf⟩, fun he => mt e he (by simp) k1.ne', fun h => (ex h).resolve_right hf⟩

/-- The price of one blocker of a wing, of a loose ray. -/
noncomputable def pW (G : SimpleGraph V) (u : V) : ℝ := if IsShared G u then 2155910 else 1312090
noncomputable def pL (G : SimpleGraph V) (u : V) : ℝ := if IsShared G u then 2462420 else 1555240

omit S in
lemma sum_price (v : V) : ∑ u ∈ partners G v, pW G u = 1312090 * mm G v + 843820 * qq G v ∧
    ∑ u ∈ partners G v, pL G u = 1555240 * mm G v + 907180 * qq G v := by
  have e : ∀ a b : ℝ, ∑ u ∈ partners G v, (if IsShared G u then a + b else a) = a * mm G v + b * qq G v := fun a b => by
    have : ∀ u ∈ partners G v, (if IsShared G u then a + b else a) = a + b * (if IsShared G u then 1 else 0) :=
      fun u _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.sum_boole,
      nsmul_eq_mul]
    unfold mm qq; ring
  have e1 := e 1312090 843820
  have e2 := e 1555240 907180
  norm_num at e1 e2
  exact ⟨e1, e2⟩

omit S in
lemma sgn (y : ℝ) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 ≤ ε * y := by
  rcases le_total 0 y with h | h
  · exact ⟨1, Or.inl rfl, by linarith⟩
  · exact ⟨-1, Or.inr rfl, by linarith⟩

variable (A : Angular)
include A

/-- **One blocker.** -/
lemma one_hit {v e f u : V} (H : Home G v e f) (hu : Partner G v u) :
    10 ^ 8 * dir.real (Hit (bases G) x (adv G) v (fun _ : Fin 1 => u) fun _ => lam G u) ≤
      if IsShared G e then pW G u - Gn G x e u else pL G u := by
  obtain ⟨ε, hε, h0⟩ := sgn (quart x e f u)
  obtain ⟨a, b, c, θ, fr, hθ, sub⟩ := priv_loss (pos S) (ρ := adv G) H.mem H.pv H.ve H.vf H.ef (by unfold adv; rw [if_neg H.pv])
    (by unfold adv; rw [if_neg H.pf]) (fun _ : Fin 1 => u) (fun _ => hu.1) (fun _ => lam G u) hε
  obtain ⟨t0, -, t1, -, tc⟩ := hθ 0
  have t1 := t1 h0
  have tt : θ = fun _ => θ 0 := by funext k; fin_cases k; rfl
  have m := measureReal_mono (μ := dir) sub
  rw [tt] at m
  unfold adv lam at m
  split_ifs with he
  · rw [if_pos he] at m
    unfold pW Gn lam
    by_cases hs : IsShared G u
    · simp only [if_pos hs] at m ⊢
      have := m.trans (A.wingC fr _ t0 t1)
      rw [tc, le_div_iff₀ (by norm_num)] at this
      unfold qC; unfold adv; linarith
    · simp only [if_neg hs] at m ⊢
      have := m.trans (A.wing fr _ t0 t1)
      rw [tc, le_div_iff₀ (by norm_num)] at this
      have h2 := min_le_left (2 * qW (cosq (x u) (x e))) 20200
      unfold qW at h2 ⊢; unfold adv; linarith
  · rw [if_neg he] at m
    unfold pL lam
    by_cases hs : IsShared G u
    · simp only [if_pos hs] at m ⊢
      have := m.trans (A.looseC fr _ t0 t1)
      rw [le_div_iff₀ (by norm_num)] at this
      unfold adv; linarith
    · simp only [if_neg hs] at m ⊢
      rw [loss_one] at m
      have := m.trans (CentreDegrees.share_ordinary (n := 0) fr 0 (fun _ => θ 0) (fun _ => by linarith) (fun _ => by linarith))
      norm_num at this
      unfold adv; linarith

/-- **Two ordinary blockers in one quarter.** -/
lemma two_hit {v e f u₁ u₂ : V} (H : Home G v e f) (h₁ : Partner G v u₁) (h₂ : Partner G v u₂)
    (hq : 0 ≤ quart x e f u₁ * quart x e f u₂) :
    10 ^ 8 * dir.real (Hit (bases G) x (adv G) v ![u₁, u₂] fun _ => 1) ≤ if IsShared G e then 1507310 else 1817640 := by
  obtain ⟨ε, hε, q1, q2⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 ≤ ε * quart x e f u₁ ∧ 0 ≤ ε * quart x e f u₂ := by
    rcases mul_nonneg_iff.1 hq with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨1, Or.inl rfl, by linarith, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith, by linarith⟩
  obtain ⟨a, b, c, θ, fr, hθ, sub⟩ := priv_loss (pos S) (ρ := adv G) H.mem H.pv H.ve H.vf H.ef (by unfold adv; rw [if_neg H.pv])
    (by unfold adv; rw [if_neg H.pf]) ![u₁, u₂] (fun k => by fin_cases k; exacts [h₁.1, h₂.1]) (fun _ => 1) hε
  have t : ∀ k, 0 ≤ θ k ∧ θ k ≤ Real.pi / 2 := fun k =>
    ⟨(hθ k).1, (hθ k).2.2.1 (by fin_cases k; exacts [q1, q2])⟩
  have m := measureReal_mono (μ := dir) sub
  have ae : adv G e = if IsShared G e then 200 / 189 else 1 := rfl
  rw [ae] at m
  split_ifs with he
  · rw [if_pos he] at m
    have := m.trans (A.wing2 fr θ t)
    rw [le_div_iff₀ (by norm_num)] at this; linarith
  · rw [if_neg he, loss_one] at m
    have := m.trans (CentreDegrees.share_ordinary (n := 1) fr 0 θ (fun k => by linarith [(t k).1]) (fun k => by linarith [(t k).2]))
    norm_num at this; linarith

/-- **A centre and two ordinary blockers in different quarters.** -/
lemma three_hit {v e f u₁ u₂ u₃ : V} (H : Home G v e f) (h₁ : Partner G v u₁) (h₂ : Partner G v u₂) (h₃ : Partner G v u₃)
    (hq : quart x e f u₁ * quart x e f u₂ < 0) :
    10 ^ 8 * dir.real (Hit (bases G) x (adv G) v ![u₃, u₁, u₂] ![219 / 200, 1, 1]) ≤
      if IsShared G e then 3663220 else 4280060 := by
  obtain ⟨ε, hε, q3⟩ := sgn (quart x e f u₃)
  have key : ∀ {u₁ u₂ : V}, Partner G v u₁ → Partner G v u₂ → 0 ≤ ε * quart x e f u₁ → ε * quart x e f u₂ < 0 →
      10 ^ 8 * dir.real (Hit (bases G) x (adv G) v ![u₃, u₁, u₂] ![219 / 200, 1, 1]) ≤
        if IsShared G e then 3663220 else 4280060 := by
    intro u₁ u₂ h₁ h₂ q1 q2
    obtain ⟨a, b, c, θ, fr, hθ, sub⟩ := priv_loss (pos S) (ρ := adv G) H.mem H.pv H.ve H.vf H.ef (by unfold adv; rw [if_neg H.pv])
      (by unfold adv; rw [if_neg H.pf]) ![u₃, u₁, u₂] (fun k => by fin_cases k; exacts [h₃.1, h₁.1, h₂.1]) ![219 / 200, 1, 1] hε
    have m := measureReal_mono (μ := dir) sub
    have ae : adv G e = if IsShared G e then 200 / 189 else 1 := rfl
    rw [ae] at m
    have c0 := (hθ 0).2.2.1 q3
    have c1 := (hθ 1).2.2.1 q1
    have c2 := (hθ 2).2.2.2.1 q2
    split_ifs with he
    · rw [if_pos he] at m
      have := m.trans (A.wing3 fr θ (hθ 0).1 c0 (hθ 1).1 c1 c2 (hθ 2).2.1)
      rw [le_div_iff₀ (by norm_num)] at this; linarith
    · rw [if_neg he] at m
      have := m.trans (A.loose3 fr θ (hθ 0).1 c0 (hθ 1).1 c1 c2 (hθ 2).2.1)
      rw [le_div_iff₀ (by norm_num)] at this; linarith
  have e2 : 0 < ε * ε := by rcases hε with rfl | rfl <;> norm_num
  have hq' : (ε * quart x e f u₁) * (ε * quart x e f u₂) < 0 := by
    have := mul_neg_of_pos_of_neg e2 hq; nlinarith
  rcases mul_neg_iff.1 hq' with ⟨a, b⟩ | ⟨a, b⟩
  · exact key h₁ h₂ a.le b
  · have := key h₂ h₁ b.le a
    have sw : Hit (bases G) x (adv G) v ![u₃, u₁, u₂] ![219 / 200, 1, 1] ⊆ Hit (bases G) x (adv G) v ![u₃, u₂, u₁] ![219 / 200, 1, 1] := by
      rintro p ⟨hw, k, hk⟩
      refine ⟨hw, ?_⟩
      fin_cases k
      · exact ⟨0, hk⟩
      · exact ⟨2, hk⟩
      · exact ⟨1, hk⟩
    have m := measureReal_mono (μ := dir) sw
    linarith

/-- **Three blockers, at most one a centre.**  `W`: a wing; the second bound keeps the savings when all blockers are
ordinary. -/
lemma cost_three {v e f : V} (H : Home G v e f) (h3 : mm G v = 3) (hq : qq G v ≤ 1) :
    cost G x v ≤ (if IsShared G e then 2819400 + 843820 * (qq G v : ℝ) else 3372880 + 907180 * (qq G v : ℝ)) ∧
    (IsShared G e → qq G v = 0 → cost G x v ≤ 2819400 + 40400 - ∑ u ∈ partners G v, Gn G x e u) := by
  obtain ⟨a, b, c, h, n1, n2, n3, qa, qb, hs⟩ := arrange (P := partners G v) h3 (Q := IsShared G) hq (quart x e f)
  have pa : Partner G v a := mem_partners.1 (by rw [h]; simp)
  have pb : Partner G v b := mem_partners.1 (by rw [h]; simp)
  have pc : Partner G v c := mem_partners.1 (by rw [h]; simp)
  have la : lam G a = 1 := by unfold lam; rw [if_neg qa]
  have lb : lam G b = 1 := by unfold lam; rw [if_neg qb]
  have lv : lam G v = 1 := by unfold lam; rw [if_neg H.pv]
  have q : (qq G v : ℝ) = if IsShared G c then 1 else 0 := by
    have : qq G v = if IsShared G c then 1 else 0 := by
      unfold qq
      rw [Finset.card_filter, h, Finset.sum_insert (by simp [n1, n2]), Finset.sum_insert (by simp [n3]), Finset.sum_singleton,
        if_neg qa, if_neg qb]; ring
    rw [this]; split_ifs <;> simp
  have sG : ∑ u ∈ partners G v, Gn G x e u = Gn G x e a + (Gn G x e b + Gn G x e c) := by
    rw [h, Finset.sum_insert (by simp [n1, n2]), Finset.sum_insert (by simp [n3]), Finset.sum_singleton]
  have sub := measureReal_mono (μ := dir) (charged_sub S (v := v) ![c, a, b] (fun w hw => by
    rw [h] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨0, rfl⟩))
  have G0 := Gn_nonneg (G := G) (x := x) e c
  have Ga := Gn_private (x := x) (e := e) qa
  have Gb := Gn_private (x := x) (e := e) qb
  -- the case of one quarter
  have same : 0 ≤ quart x e f a * quart x e f b → cost G x v ≤
      (if IsShared G e then 1507310 else 1817640) + (if IsShared G e then pW G c - Gn G x e c else pL G c) := fun hs => by
    have t1 := two_hit S A H pa pb hs
    have t2 := one_hit S A H pc
    have un := hit_union (x := x) (v := v) (ρ := adv G) (T := bases G) (u := ![c, a, b]) (s := fun k => lam G (![c, a, b] k) / lam G v)
      (u₁ := ![a, b]) (s₁ := fun _ => 1) (u₂ := fun _ : Fin 1 => c) (s₂ := fun _ => lam G c) (fun k => by
        fin_cases k
        · exact Or.inr ⟨0, rfl, by simp [lv]⟩
        · exact Or.inl ⟨0, rfl, by simp [lv, la]⟩
        · exact Or.inl ⟨1, rfl, by simp [lv, lb]⟩)
    unfold cost
    have := sub.trans un
    linarith
  constructor
  · rcases hs with hs | ⟨sc, hs⟩
    · have := same hs
      rw [q]
      unfold pW pL at this
      split_ifs at this ⊢ <;> linarith
    · have t := three_hit S A H pa pb pc hs
      have es : (fun k => lam G (![c, a, b] k) / lam G v) = ![219 / 200, 1, 1] := by
        funext k; fin_cases k
        · show lam G c / lam G v = 219 / 200
          rw [lv]; unfold lam; rw [if_pos sc]; norm_num
        · show lam G a / lam G v = 1
          rw [lv, la]; norm_num
        · show lam G b / lam G v = 1
          rw [lv, lb]; norm_num
      rw [es] at sub
      rw [q, if_pos sc]
      unfold cost
      split_ifs at t ⊢ <;> linarith
  · intro he q0
    have sc : ¬IsShared G c := fun sc => by rw [if_pos sc, q0] at q; norm_num at q
    have := same (hs.resolve_right fun h => sc h.1)
    rw [if_pos he, if_pos he] at this
    unfold pW at this
    rw [if_neg sc] at this
    rw [sG]; linarith

/-- **A wing.** -/
theorem cost_wing {v e f : V} (H : Home G v e f) (he : IsShared G e) (hm : mm G v = 2 ∨ mm G v = 3 ∧ qq G v ≤ 1) :
    cost G x v ≤ 2624180 + ((mm G v : ℝ) - 2) * 195220 + 843820 * qq G v ∧
    (mm G v = 2 ∨ qq G v = 0 → cost G x v ≤ 2624180 + ((mm G v : ℝ) - 2) * 235620 + 843820 * qq G v -
      ∑ u ∈ partners G v, Gn G x e u) := by
  rcases hm with h2 | ⟨h3, hq⟩
  · have c := (cost_sum S H.pv).trans (Finset.sum_le_sum fun u hu => one_hit S A H (mem_partners.1 hu))
    simp only [if_pos he, Finset.sum_sub_distrib, (sum_price v).1] at c
    have G0 : 0 ≤ ∑ u ∈ partners G v, Gn G x e u := Finset.sum_nonneg fun u _ => Gn_nonneg _ _
    rw [h2] at c ⊢
    push_cast at c ⊢
    exact ⟨by linarith, fun _ => by linarith⟩
  · obtain ⟨c1, c2⟩ := cost_three S A H h3 hq
    rw [if_pos he] at c1
    refine ⟨by rw [h3]; push_cast; linarith, fun h => ?_⟩
    have q0 : qq G v = 0 := by omega
    have := c2 he q0
    rw [h3, q0]; push_cast; linarith

/-- **A loose ray.** -/
theorem cost_loose {v e f : V} (H : Home G v e f) (he : ¬IsShared G e) (hm : mm G v = 2 ∨ mm G v = 3 ∧ qq G v ≤ 1 ∨ qq G v = 0) :
    cost G x v ≤ 3110480 + ((mm G v : ℝ) - 2) * 262400 + 907180 * qq G v := by
  rcases hm with h2 | ⟨h3, hq⟩ | q0
  · have c := (cost_sum S H.pv).trans (Finset.sum_le_sum fun u hu => one_hit S A H (mem_partners.1 hu))
    simp only [if_neg he, (sum_price v).2] at c
    rw [h2] at c ⊢
    push_cast at c ⊢; linarith
  · obtain ⟨c1, -⟩ := cost_three S A H h3 hq
    rw [if_neg he] at c1
    rw [h3]; push_cast; linarith
  · have c := WeightedWinners.private_plain (pos S) WeightedWinners.Bows.tri (ω := fun _ _ => 1) (fun _ _ => one_pos)
      (WeightedWinners.Bows.cov S) (WeightedWinners.Bows.num_private S H.pv) (fun _ _ => le_rfl)
    rw [WeightedWinners.extraDeg_eq, le_div_iff₀ (by norm_num)] at c
    have sub : Charged G (bases G) x (adv G) (fun v _ => lam G v) v ⊆ WeightedWinners.BeatenW G (bases G) x (fun _ _ => 1) v := by
      rintro p ⟨⟨t, ht, hw⟩, u, hr, hlt⟩
      obtain rfl := SharedWinner.eq_of_not_shared H.pv ht H.mem hw.1 (by simp)
      have pr := rival S hr
      have su : ¬IsShared G u := fun h => by
        have := Finset.card_eq_zero.1 (show ({u ∈ partners G v | IsShared G u}).card = 0 from q0)
        exact absurd (Finset.mem_filter.2 ⟨mem_partners.2 pr, h⟩) (by rw [this]; simp)
      refine ⟨⟨_, ht, hw.1, fun w hwt hne => ?_⟩, u, WeightedWinners.extra_iff.2 pr, ?_⟩
      · have := hw.2 w hwt hne
        have sw : ¬IsShared G w := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwt
          rcases hwt with rfl | rfl | rfl
          · exact absurd rfl hne
          · exact he
          · exact H.pf
        unfold adv at this
        rw [if_neg sw, if_neg H.pv] at this
        linarith
      · simp only [lam, if_neg H.pv, if_neg su] at hlt
        exact hlt
    have m := measureReal_mono (μ := dir) sub
    unfold cost
    rw [q0]; push_cast; linarith

/-- **A centre.** -/
theorem cost_centre {v : V} (hv : IsShared G v) (hm : mm G v = 2 ∨ mm G v = 3) (hq : qq G v ≤ 1) :
    cost G x v ≤ (if mm G v = 2 then 3972300 else 4498750) + 1183350 * qq G v := by
  have b2 := WeightedWinners.Bows.num_shared S hv
  have lv : lam G v = 219 / 200 := by unfold lam; rw [if_pos hv]
  have loss := fun {κ : Type} (u : κ → V) (hu : ∀ k, G.Adj v (u k)) (s : κ → ℝ) =>
    centre_loss (pos S) WeightedWinners.Bows.tri (ρ := adv G) b2 (r := 189 / 200) (by norm_num)
      (by unfold adv; rw [if_pos hv]; norm_num) (fun t ht hvt w hw hne => by
        unfold adv; rw [if_neg fun h => hne (WeightedWinners.Bows.shared_eq S ht hw hvt h hv)]) u hu s
  -- the private neighbours first
  have ord : ∀ n, mm G v = n + 1 → ∃ u : Fin (n + 1) → V, (∀ w ∈ partners G v, ∃ k, u k = w) ∧ (∀ k, u k ∈ partners G v) ∧
      ∀ k, k ≠ Fin.last n → ¬IsShared G (u k) := by
    intro n hn
    let f₀ : Fin (n + 1) ≃ {u // u ∈ partners G v} := (Finset.equivFinOfCardEq hn).symm
    by_cases h : ∃ c ∈ partners G v, IsShared G c
    · obtain ⟨c, hc, sc⟩ := h
      let f := (Equiv.swap (Fin.last n) (f₀.symm ⟨c, hc⟩)).trans f₀
      refine ⟨fun k => (f k).1, fun w hw => ⟨f.symm ⟨w, hw⟩, by simp⟩, fun k => (f k).2, fun k hk hs => hk (f.injective ?_)⟩
      have e : f (Fin.last n) = ⟨c, hc⟩ := by simp [f]
      rw [e]
      exact Subtype.ext (Finset.card_le_one.1 hq _ (Finset.mem_filter.2 ⟨(f k).2, hs⟩) _ (Finset.mem_filter.2 ⟨hc, sc⟩))
    · push Not at h
      exact ⟨fun k => (f₀ k).1, fun w hw => ⟨f₀.symm ⟨w, hw⟩, by simp⟩, fun k => (f₀ k).2, fun k _ => h _ (f₀ k).2⟩
  have last : ∀ n (u : Fin (n + 1) → V), (∀ w ∈ partners G v, ∃ k, u k = w) → (∀ k, u k ∈ partners G v) →
      (∀ k, k ≠ Fin.last n → ¬IsShared G (u k)) → (qq G v = 0 ∧ ¬IsShared G (u (Fin.last n)) ∨ qq G v = 1 ∧ IsShared G (u (Fin.last n))) := by
    intro n u h1 h2 h3
    rcases Nat.eq_zero_or_pos (qq G v) with h | h
    · left; refine ⟨h, fun hs => ?_⟩
      have := Finset.card_eq_zero.1 (show ({u ∈ partners G v | IsShared G u}).card = 0 from h)
      exact absurd (Finset.mem_filter.2 ⟨h2 _, hs⟩) (by rw [this]; simp)
    · right; refine ⟨by omega, ?_⟩
      obtain ⟨w, hw⟩ := Finset.card_pos.1 h
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hw
      obtain ⟨k, rfl⟩ := h1 w a
      by_cases hk : k = Fin.last n
      · rw [← hk]; exact b
      · exact absurd b (h3 k hk)
  have fac : ∀ u, lam G u / lam G v = if IsShared G u then 1 else 200 / 219 := fun u => by
    rw [lv]; unfold lam; split_ifs <;> norm_num
  rcases hm with h2 | h3
  · obtain ⟨u, u1, u2, u3⟩ := ord 1 h2
    obtain ⟨a, b, c, φ, θ, fr, sub⟩ := loss u (fun k => (mem_partners.1 (u2 k)).1) fun k => lam G (u k) / lam G v
    have m := measureReal_mono (μ := dir) ((charged_sub S u u1).trans sub)
    have p0 := u3 0 (by decide)
    rw [if_pos h2]
    unfold cost
    rcases last 1 u u1 u2 u3 with ⟨q0, l⟩ | ⟨q1, l⟩
    · have e : (fun k => lam G (u k) / lam G v) = fun _ => 200 / 219 := by
        funext k; rw [fac]; fin_cases k; exacts [if_neg p0, if_neg l]
      rw [e] at m
      have := m.trans (A.centre2 fr φ θ)
      rw [le_div_iff₀ (by norm_num)] at this
      rw [q0]; push_cast; linarith
    · have e : (fun k => lam G (u k) / lam G v) = ![200 / 219, 1] := by
        funext k; rw [fac]; fin_cases k; exacts [if_neg p0, if_pos l]
      rw [e] at m
      have := m.trans (A.centre2C fr φ θ)
      rw [le_div_iff₀ (by norm_num)] at this
      rw [q1]; push_cast; linarith
  · obtain ⟨u, u1, u2, u3⟩ := ord 2 h3
    obtain ⟨a, b, c, φ, θ, fr, sub⟩ := loss u (fun k => (mem_partners.1 (u2 k)).1) fun k => lam G (u k) / lam G v
    have m := measureReal_mono (μ := dir) ((charged_sub S u u1).trans sub)
    have p0 := u3 0 (by decide)
    have p1 := u3 1 (by decide)
    rw [if_neg (by omega)]
    unfold cost
    rcases last 2 u u1 u2 u3 with ⟨q0, l⟩ | ⟨q1, l⟩
    · have e : (fun k => lam G (u k) / lam G v) = fun _ => 200 / 219 := by
        funext k; rw [fac]; fin_cases k; exacts [if_neg p0, if_neg p1, if_neg l]
      rw [e] at m
      have := m.trans (A.centre3 fr φ θ)
      rw [le_div_iff₀ (by norm_num)] at this
      rw [q0]; push_cast; linarith
    · have e : (fun k => lam G (u k) / lam G v) = ![200 / 219, 200 / 219, 1] := by
        funext k; rw [fac]; fin_cases k; exacts [if_neg p0, if_neg p1, if_pos l]
      rw [e] at m
      have := m.trans (A.centre3C fr φ θ)
      rw [le_div_iff₀ (by norm_num)] at this
      rw [q1]; push_cast; linarith

end

end PromotedCentres
