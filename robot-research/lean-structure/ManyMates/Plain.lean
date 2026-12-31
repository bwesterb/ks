import ManyMates.Count
import ManyMates.Cases
import ManyMates.Table
import ManyMates.HighRow

/-!
# At least 64 right angles on 29 rays and 65 on 30, without hypotheses

The sharper table for the private rays (042c, with marked comparisons) is needed for the last three extra pairs of the lines 2 to 4,
but not for the bound for all systems.  Here no comparison is marked, the private rays have the bounds of 040c (`TangentTurns`, M43),
and only one new private row is needed, for a centre with `k = 4` (`HighRow.lean`).
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace ManyMates

open TurnsHarmonic hiding rat azi cost cost_private cost_centre CentreBound PrivateBound capC capP CentreTable PrivateTable
  LocalEstimates total_raw bound ExtraPairs contacts_at untouched_eq capP_le total_count gain gainN gainN_le
open MarkedComparisons hiding cost_private cost_centre CentreBound PrivateBound capC CentreTable PrivateTable LocalBounds
  ExtraPairs total_raw exists_marks total_count mid_le
open Turns hiding mates
open TakeOver (share Position)
open SharedWinner (basesAt Shared Wins)
open WeightedWinners Polygon Mates
open EndPrices
open EndpointCaps (numWith Sh mem_Sh)
open ThreeLoose (numExtra)

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

/-! ### The private rays -/

/-- `PrivateBound` without marks. -/
def PlainBound {m : ℕ} (k : Fin m → Nbr) (cap : ℝ) : Prop :=
  ∀ a b c : E, Polygon.Frame a b c → ∀ θ : Fin m → ℝ, ∃ M : Finset (Fin m × Fin m), Pairing M ∧
      10 ^ 7 * PatternRule.dir.real (WeightedWinners.WLoss a b c (fun _ : Fin 1 => 0) θ fun i => lratio (k i) false false)
        + ∑ i, max 0 (18000 * pen (θ i) - lres (k i) false false)
        + 3000 * ∑ i, lmult (k i) * jc (F2 (θ i))
        - ∑ p ∈ M, max 0 (18000 * rew (θ p.1) (θ p.2) - lres (k p.1) false false - lres (k p.2) false false)
        + ∑ i, lmove m (k i) false false
        + ∑ i, (if k i = .high then 2625 * F2 (θ i) else 0) ≤ cap

/-- The same kinds in the other library. -/
def tk : Nbr → TangentTurns.Nbr
  | .priv => .priv
  | .low => .low
  | .high => .high

theorem lratio_tk (k : Nbr) : lratio k false false = TangentTurns.nRatio (tk k) := by cases k <;> rfl
theorem lmult_tk (k : Nbr) : lmult k = TangentTurns.nMult (tk k) := by cases k <;> rfl
theorem lres_tk (k : Nbr) : lres k false false = 0 := by cases k <;> rfl
theorem cntN_tk {m : ℕ} (k : Fin m → Nbr) : TangentTurns.cntN (fun i => tk (k i)) = cnum k := by
  have : ∀ n : Nbr, tk n ≠ .priv ↔ n ≠ .priv := by intro n; cases n <;> simp [tk]
  unfold TangentTurns.cntN cnum; simp only [this]

theorem max_pen (θ : ℝ) : max 0 (18000 * pen θ - 0) = 18000 * TangentTurns.pen θ := by
  have : 0 ≤ pen θ := pn_nonneg _
  rw [sub_zero, max_eq_right (by positivity)]; rfl

theorem max_rew (θ θ' : ℝ) : max 0 (18000 * rew θ θ' - 0 - 0) = 18000 * TangentTurns.rew θ θ' := by
  have : 0 ≤ rew θ θ' := le_max_left _ _
  rw [sub_zero, sub_zero, max_eq_right (by positivity)]; rfl

/-- **The bounds of 040c for the private rays**, with the new terms. -/
theorem plain_table (m : ℕ) (k : Fin m → Nbr) (hk : m + cnum k ≤ 5) (hh : ∀ i, k i = .high → m + cnum k ≤ 3) :
    PlainBound k (TangentTurns.capP m) := by
  have hc : cnum k ≤ m := (Finset.card_le_univ _).trans (by simp)
  by_cases hi : ∃ i, k i = .high
  · obtain ⟨i, hi⟩ := hi
    have h3 := hh i hi
    have mi := i.2
    have pos : 0 < cnum k := Finset.card_pos.2 ⟨i, by simp [hi]⟩
    have one : cnum k = 1 := by omega
    obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
    · intro a b c hF θ
      obtain ⟨S, hS, h⟩ := private_one' k a b c hF θ
      have S0 : ∀ i, S i = false := fun i => by
        by_contra hn
        have := (hS i (by simpa using hn)).2
        omega
      have := h (fun _ => false) (by simp)
      simp only [S0] at this
      exact this
    · have ot : ∀ j, k j = .priv ∨ k j = .high := fun j => by
        by_contra hn
        push Not at hn
        have := Finset.card_le_one.1 one.le i (by simp [hi]) j (by simp [hn.1])
        exact hn.2 (this ▸ hi)
      intro a b c hF θ
      obtain ⟨M, hM, h⟩ := ManyMatesHigh.row_h21 (fun i => tk (k i)) (fun i => by rcases ot i with h | h <;> simp [h, tk])
        (by rw [cntN_tk]; exact one) a b c hF θ
      refine ⟨M, hM, ?_⟩
      simp only [lres_tk, max_pen, max_rew, lratio_tk, lmult_tk, ← Finset.mul_sum]
      have e1 : ∑ i, lmove 2 (k i) false false = 3100 := by
        have : ∀ i, lmove 2 (k i) false false = if k i ≠ .priv then 3100 else 0 := fun i => by
          rcases ot i with h | h <;> simp [h, lmove]
        simp only [this]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have : (Finset.univ.filter fun i => k i ≠ .priv).card = 1 := one
        rw [this]; norm_num
      have e2 : ∑ i, (if k i = .high then 2625 * F2 (θ i) else 0) ≤ 1312.5 * ∑ i, TangentTurns.nMult (tk (k i)) * F2 (θ i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have := F2_nonneg (θ i)
        rcases ot i with h | h <;> simp only [h, tk, TangentTurns.nMult] <;> norm_num <;> linarith
      rw [e1]
      have e3 : TangentTurns.capP 2 = 289300 := rfl
      rw [e3]
      linarith
  · have ot : ∀ j, k j = .priv ∨ k j = .low := fun j => by
      have := fun h => hi ⟨j, h⟩
      cases h : k j <;> simp_all
    intro a b c hF θ
    obtain ⟨M, hM, h⟩ := TangentTurns.privateTable m (fun i => tk (k i)) (by rw [cntN_tk]; exact hk)
      (fun i h => by rcases ot i with h' | h' <;> simp [h', tk] at h) a b c hF θ
    refine ⟨M, hM, ?_⟩
    simp only [lres_tk, max_pen, max_rew, lratio_tk, lmult_tk, ← Finset.mul_sum]
    have e1 : ∑ i, lmove m (k i) false false = -∑ i, TangentTurns.nSur (tk (k i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases ot i with h | h <;> simp [h, lmove, tk, TangentTurns.nSur]
    have e2 : ∑ i, (if k i = .high then 2625 * F2 (θ i) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by rcases ot i with h | h <;> simp [h]
    rw [e1, e2]
    linarith

section
variable (hx : BowTies.IsRays x) (hf : Flat (orthGraph x))
include hx hf

/-- **A private ray without marks**: copy of `cost_private`. -/
theorem cost_plain (hk4 : ∀ u, IsShared (orthGraph x) u → kk (orthGraph x) u ≤ 4) {v : V} (hv : ¬IsShared (orthGraph x) v) {m : ℕ}
    (g : Fin m ≃ {u // u ∈ partners (orthGraph x) v}) {cap : ℝ}
    (h : PlainBound (fun i => kd x (g i).1) cap) :
      ∀ ω r : V → V → ℝ, (∀ a b, 0 < ω a b) → (∀ u, Partner (orthGraph x) v u → ω u v / ω v u = lratio (kd x u) false false) →
        (∀ u, Partner (orthGraph x) v u → r v u = lres (kd x u) false false) →
        ∃ M, GoodM x v M ∧ costS x ω r v M + ∑ u ∈ partners (orthGraph x) v, lmove m (kd x u) false false ≤ cap := by
  have h0 := hx.ne_zero
  obtain ⟨t, ht, hvt⟩ := covered hf v
  have hc := mem_bases.1 ht
  obtain ⟨e, he, hev⟩ := Finset.exists_mem_ne (by rw [hc.card_eq]; norm_num) v
  obtain ⟨a, b, c, ang, A, ang0⟩ := exists_azi h0 hc hvt he hev
  have one : basesAt (bases (orthGraph x)) v = {t} := by
    have : numBases (orthGraph x) v = 1 := by rw [numBases_eq hf, ite_eq_right hv]
    obtain ⟨s, hs⟩ := Finset.card_eq_one.1 this
    have hm : t ∈ basesAt (bases (orthGraph x)) v := mem_basesAt.2 ⟨ht, hvt⟩
    rw [hs, Finset.mem_singleton] at hm
    rw [hs, hm]
  have oe : ⟪x v, x e⟫_ℝ = 0 := (hc.1 hvt he hev.symm).2
  have hp : ∀ i, Partner (orthGraph x) v (g i).1 := fun i => mem_par.1 (g i).2
  have hNb : Nb x v = partners (orthGraph x) v := by
    ext u; rw [mem_Nb, blocks_iff]
    simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and, hv, false_and, and_false, or_false]
  intro ω r hω hrat hres
  obtain ⟨M, hM, hle⟩ := h a b c A.frame fun i => ang (g i).1
  obtain ⟨M', hM', hgain⟩ := matching_img hx hf (fun h => absurd h hv) (fun i => (g i).1)
    (Subtype.val_injective.comp g.injective) (fun i => by rw [hNb]; exact (g i).2) hM
  refine ⟨M', hM', ?_⟩
  have sumg : ∀ f : V → ℝ, ∑ u ∈ partners (orthGraph x) v, f u = ∑ i, f (g i).1 := by
    intro f
    rw [← Finset.sum_coe_sort]
    exact (Equiv.sum_comp g fun u => f u.1).symm
  -- the event
  have h1 : PatternRule.dir.real (BeatB (orthGraph x) (bases (orthGraph x)) x ω v) ≤
      PatternRule.dir.real (WLoss a b c (fun _ : Fin 1 => 0) (fun i => ang (g i).1)
        fun i => lratio (kd x (g i).1) false false) := by
    refine measureReal_mono ?_
    convert A.beat_sub h0 bases_ok hω (fun _ : Fin 1 => 0) ?_ (fun i => (g i).1) ?_ using 1
    · congr 1
      funext i
      rw [hrat _ (hp i)]
    · intro s hs hvs
      have : s ∈ basesAt (bases (orthGraph x)) v := mem_basesAt.2 ⟨hs, hvs⟩
      rw [one, Finset.mem_singleton] at this
      subst this
      exact ⟨0, e, he, hev, ang0.symm⟩
    · intro u hu
      have : u ∈ partners (orthGraph x) v := by rw [← hNb, mem_Nb]; exact hu
      exact ⟨g.symm ⟨u, this⟩, by simp⟩
  -- the penalties
  have h2 : ∑ y ∈ Nb x v, max 0 (18000 * pD x (bases (orthGraph x)) v y - r v y) ≤
      ∑ i, max 0 (18000 * pen (ang (g i).1) - lres (kd x (g i).1) false false) := by
    rw [hNb, sumg]
    refine Finset.sum_le_sum fun i _ => ?_
    have := D_le (x := x) ht hvt (fun h => (partner_iff.1 (hp i)).2 ⟨t, ht, hvt, h⟩) he hev
    rw [A.cosTwoSq_eq h0 (hp i).1.2 oe, ang0, sub_zero] at this
    have := pD_le_pen this
    rw [hres _ (hp i)]
    exact max_le_max le_rfl (by linarith)
  -- the contacts
  have h3 : con x (bases (orthGraph x)) v = ∑ i, (numBases (orthGraph x) (g i).1 : ℝ) * jc (F2 (ang (g i).1)) := by
    rw [con, conG_eq h0, one, Finset.sum_singleton, sum_adj, sumg]
    rw [Finset.sum_eq_zero (s := mates (orthGraph x) v), add_zero]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [free_partner hx (hp i) ht hvt, Fend_eq h0 hc hvt he hev (hp i).1.2,
        A.cosTwoSq_eq h0 (hp i).1.2 oe, ang0, sub_zero]
    · intro u hu
      obtain ⟨huv, s, hs, hvs, hus⟩ := mate_base hu
      have : s ∈ basesAt (bases (orthGraph x)) v := mem_basesAt.2 ⟨hs, hvs⟩
      rw [one, Finset.mem_singleton] at this
      subst this
      rw [free_self hus]; simp
  have h4 : sh x (bases (orthGraph x)) v = 0 := by
    have : {B ∈ bases (orthGraph x) | v ∈ B} = {t} := by rw [← one]; rfl
    rw [sh, this, Finset.powersetCard_eq_empty.2 (by simp)]; simp
  have h5 : ∀ i, lmult (kd x (g i).1) = (numBases (orthGraph x) (g i).1 : ℝ) := by
    intro i; rw [numBases_ite hf]; unfold kd; split_ifs <;> rfl
  have h6 : ∑ p ∈ M', max 0 (18000 * rw' x p.1 p.2 - r v p.1 - r v p.2) =
      ∑ p ∈ M, max 0 (18000 * rew (ang (g p.1).1) (ang (g p.2).1) - lres (kd x (g p.1).1) false false
        - lres (kd x (g p.2).1) false false) := by
    rw [hgain]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [rw_eq hx A (hp _).1.2 (hp _).1.2, hres _ (hp _), hres _ (hp _)]
  have h7 : ∑ u ∈ partners (orthGraph x) v, dv x v u =
      -∑ i, (if kd x (g i).1 = .high then 2625 * F2 (ang (g i).1) else 0) := by
    rw [sumg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : sm x v (g i).1 = F2 (ang (g i).1) := by
      rw [sm, one, Finset.sum_singleton, Fend_eq h0 hc hvt he hev (hp i).1.2, A.cosTwoSq_eq h0 (hp i).1.2 oe, ang0,
        sub_zero]
    rw [dv, ite_eq_right hv, e1]
    unfold kd
    by_cases hs : IsShared (orthGraph x) (g i).1
    · have := hk4 _ hs
      by_cases hk : kk (orthGraph x) (g i).1 ≤ 3
      · have : kk (orthGraph x) (g i).1 ≠ 4 := by omega
        simp [hs, hk, this]
      · have : kk (orthGraph x) (g i).1 = 4 := by omega
        simp [hs, this]
    · simp [hs]
  simp only [h5] at hle
  unfold costS cost
  rw [h7]
  rw [h6, h3, h4, sumg fun u => lmove m (kd x u) false false]
  linarith [h1, h2]

end

/-- (2) without marks. -/
theorem total_plain_raw (S : Flat11 x) (hz : ∀ v, IsShared 𝔾 v → zz 𝔾 v ≤ 3) :
    10 ^ 7 ≤ ∑ v ∈ Sh 𝔾, capV x v
      + ∑ v with ¬IsShared 𝔾 v, (TangentTurns.capP (mm 𝔾 v)
          + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then pay (kk 𝔾 u) else 0) + 3100 * ((2 - mm 𝔾 v : ℕ) : ℝ))
      + 15850 * (untouched x (bases 𝔾) : ℝ) + 86625 := by
  refine total_raw_of S centreTable (cp := fun m _ => TangentTurns.capP m) (Q := fun _ _ => false) (by simp)
    (fun v hv _ ω r hω hr hs => ?_) hz
  obtain ⟨g⟩ := listing (x := x) v
  have hk := S.kk_private hv
  have h := plain_table (mm 𝔾 v) (fun i => kd x (g i).1) (by rw [cnum_eq]; unfold kk at hk; omega) (fun i hi => by
    have hp : Partner 𝔾 v (g i).1 := mem_par.1 (g i).2
    have h3 := S.pair hp
    have h4 : ¬kk 𝔾 (g i).1 ≤ 3 := fun h => by
      simp only [kd, h, ite_true] at hi; split_ifs at hi
    have h5 : kk 𝔾 v = zz 𝔾 v + mm 𝔾 v + qq 𝔾 v := rfl
    rw [cnum_eq]; omega)
  exact cost_plain S.rays S.flat (fun u hu => S.kk_centre hu) hv g h ω r hω hr hs

/-! ### Counting -/

theorem capP43_le {m : ℕ} (h : m ≤ 5) :
    TangentTurns.capP m ≤ 289300 + 50400 * ((m : ℝ) - 2) - 86800 * ((2 - m : ℕ) : ℝ) := by
  interval_cases m <;> norm_num [TangentTurns.capP]

/-- `R` for the bounds of 040c. -/
noncomputable def rv0 (x : V → E) (v : V) : ℝ :=
  capV x v + ((mm (orthGraph x) v : ℝ) - qq (orthGraph x) v) * pay (kk (orthGraph x) v)
    - 66250 * mm (orthGraph x) v - 7925 * qq (orthGraph x) v

/-- **(3), counted**: `r` private rays, `w` centres, `E` extra pairs. -/
theorem total_count0 (S : Flat11 x) (hz : ∀ v, IsShared 𝔾 v → zz 𝔾 v ≤ 3) {r w : ℕ} (hr : numPrivate 𝔾 = r) (hw : (Sh 𝔾).card = w) :
    (10 : ℝ) ^ 7 ≤ r * 289300 + 50400 * (2 * (numExtra 𝔾 : ℝ) - 2 * r) + 15850 * (55 - w - numExtra 𝔾) + 86625
      + ∑ v ∈ Sh 𝔾, rv0 x v - 7925 * ∑ v ∈ Sh 𝔾, (zz 𝔾 v : ℝ) + 0 * ((mid 𝔾).card : ℝ)
      - 83700 * lack 𝔾 := by
  have h := total_plain_raw S hz
  have hE : ∑ v, (mm 𝔾 v : ℝ) = 2 * numExtra 𝔾 := by exact_mod_cast sum_mm (G := 𝔾)
  have hQ : ∑ v, (qq 𝔾 v : ℝ) = ∑ v ∈ Sh 𝔾, (mm 𝔾 v : ℝ) := by
    have e1 : ∀ v, (qq 𝔾 v : ℝ) = ∑ u ∈ Sh 𝔾, if Partner 𝔾 v u then 1 else 0 := by
      intro v
      rw [Finset.sum_boole]
      congr 1; unfold qq; congr 1; ext u; simp only [Finset.mem_filter, mem_par, mem_Sh]; tauto
    have e2 : ∀ u, (mm 𝔾 u : ℝ) = ∑ v, if Partner 𝔾 v u then 1 else 0 := by
      intro u
      rw [Finset.sum_boole]
      congr 1; unfold mm; congr 1; ext v; simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨partner_symm, partner_symm⟩
    rw [Finset.sum_congr rfl fun v _ => e1 v, Finset.sum_comm, Finset.sum_congr rfl fun u _ => (e2 u).symm]
  have hmq : ∀ v, mq x v = mm 𝔾 v + qq 𝔾 v := mq_eq S.flat
  -- the private rays
  have hp : ∑ v with ¬IsShared 𝔾 v, (TangentTurns.capP (mm 𝔾 v)
          + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then pay (kk 𝔾 u) else 0) + 3100 * ((2 - mm 𝔾 v : ℕ) : ℝ)) ≤
      r * 289300 + 50400 * (∑ v with ¬IsShared 𝔾 v, (mm 𝔾 v : ℝ) - 2 * r) - 83700 * lack 𝔾 + 0 * (mid 𝔾).card
      + ∑ u ∈ Sh 𝔾, ((mm 𝔾 u : ℝ) - qq 𝔾 u) * pay (kk 𝔾 u) := by
    have h1 : ∀ v ∈ Finset.univ.filter (fun v => ¬IsShared 𝔾 v), (TangentTurns.capP (mm 𝔾 v)
          + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then pay (kk 𝔾 u) else 0) + 3100 * ((2 - mm 𝔾 v : ℕ) : ℝ)) ≤
        289300 + 50400 * ((mm 𝔾 v : ℝ) - 2) - 83700 * ((2 - mm 𝔾 v : ℕ) : ℝ)
          + (if mm 𝔾 v = 3 ∧ qq 𝔾 v = 2 then 0 else 0)
          + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then pay (kk 𝔾 u) else 0) := by
      intro v hv
      have hv := (Finset.mem_filter.1 hv).2
      have hk := S.kk_private hv
      have z0 : (if mm 𝔾 v = 3 ∧ qq 𝔾 v = 2 then (0 : ℝ) else 0) = 0 := ite_self _
      have := capP43_le (show mm 𝔾 v ≤ 5 by unfold kk at hk; omega)
      linarith
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    have hc : ((Finset.univ.filter fun v => ¬IsShared 𝔾 v).card : ℝ) = r := by rw [← hr]; rfl
    have hm : ∑ v with ¬IsShared 𝔾 v, (if mm 𝔾 v = 3 ∧ qq 𝔾 v = 2 then (0 : ℝ) else 0) = 0 * (mid 𝔾).card := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.filter_filter]; rfl
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, hm,
      swap_sum fun u => pay (kk 𝔾 u),
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, hc, lack]
    push_cast; ring
  -- the centres
  have hg : ∑ v ∈ Sh 𝔾, rv0 x v = ∑ v ∈ Sh 𝔾, capV x v
      + ∑ u ∈ Sh 𝔾, ((mm 𝔾 u : ℝ) - qq 𝔾 u) * pay (kk 𝔾 u) - 66250 * ∑ v ∈ Sh 𝔾, (mm 𝔾 v : ℝ)
      - 7925 * ∑ v ∈ Sh 𝔾, (qq 𝔾 v : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    rfl
  -- the pairs of bases
  have hU := untouched_eq S
  have hcon : ∑ v, conG x (bases 𝔾) (fun _ _ _ => 1) v =
      2 * ∑ v ∈ Sh 𝔾, mq x v + ∑ v ∈ Sh 𝔾, (zz 𝔾 v : ℝ) + ∑ v with ¬IsShared 𝔾 v, mq x v := by
    rw [split_sh (x := x), Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun v hv => by rw [contacts_at S, ite_eq_left (mem_Sh.1 hv)]
    · exact Finset.sum_congr rfl fun v hv => by rw [contacts_at S, ite_eq_right (Finset.mem_filter.1 hv).2]
  have m1 : ∑ v ∈ Sh 𝔾, mq x v = ∑ v ∈ Sh 𝔾, (mm 𝔾 v : ℝ) + ∑ v ∈ Sh 𝔾, (qq 𝔾 v : ℝ) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => hmq v
  have m2 : ∑ v with ¬IsShared 𝔾 v, mq x v =
      ∑ v with ¬IsShared 𝔾 v, (mm 𝔾 v : ℝ) + ∑ v with ¬IsShared 𝔾 v, (qq 𝔾 v : ℝ) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => hmq v
  rw [split_sh (x := x)] at hE hQ
  rw [hcon, m1, m2] at hU
  rw [hw] at hU
  rw [hg]
  linarith

section
variable (S : Flat11 x) {v : V} (hv : IsShared (orthGraph x) v)
include S hv

/-- The maxima, for the number of centre mates and the kind of the bases. -/
theorem rv0_le (hz : zz 𝔾 v ≤ 3) :
    rv0 x v - 7925 * zz 𝔾 v ≤ if zz 𝔾 v = 0 then 368625 else if zz 𝔾 v = 1 then 414050 else if zz 𝔾 v = 2 then 453630 else 510875 := by
  have hk := S.kk_centre hv
  have hq := qq_le (G := 𝔾) v
  have h1 : Tri x v → 2 ≤ zz 𝔾 v := fun h => h.two_le
  have h2 : zz 𝔾 v = 3 → Tri x v := tri_of_three S hv
  unfold rv0 capV
  unfold kk at *
  generalize mm 𝔾 v = m at *
  generalize qq 𝔾 v = q at *
  generalize zz 𝔾 v = z at *
  have : m ≤ 4 := by omega
  have : q ≤ 4 := by omega
  by_cases hT : Tri x v
  · have := h1 hT
    rw [ite_eq_left hT]
    interval_cases z <;> interval_cases m <;> interval_cases q <;> first
      | omega
      | (norm_num [capC, MarkedComparisons.capC, pay])
  · rw [ite_eq_right hT]
    interval_cases z <;> interval_cases m <;> interval_cases q <;> first
      | omega
      | exact absurd (h2 rfl) hT
      | (norm_num [capC, MarkedComparisons.capC, pay])

/-- The same without a base of three centres. -/
theorem rv0_le' (hz : zz 𝔾 v ≤ 2) (hT : ¬Tri x v) : rv0 x v - 7925 * zz 𝔾 v ≤ 378125 + 35925 * zz 𝔾 v := by
  have hk := S.kk_centre hv
  have hq := qq_le (G := 𝔾) v
  unfold rv0 capV
  unfold kk at *
  generalize mm 𝔾 v = m at *
  generalize qq 𝔾 v = q at *
  generalize zz 𝔾 v = z at *
  have : m ≤ 4 := by omega
  have : q ≤ 4 := by omega
  rw [ite_eq_right hT]
  interval_cases z <;> interval_cases m <;> interval_cases q <;> first
    | omega
    | (norm_num [capC, MarkedComparisons.capC, pay])

end

/-- The final inequality, for at most `n` extra pairs. -/
theorem key_plain (S : Flat11 x) {r w : ℕ} (hr : numPrivate 𝔾 = r) (hw : (Sh 𝔾).card = w) (hw4 : w ≤ 4) {n : ℕ} (hn : numExtra 𝔾 ≤ n) {D : ℝ}
    (hD : ∑ v ∈ Sh 𝔾, (rv0 x v - 7925 * zz 𝔾 v) ≤ D) :
    (10 : ℝ) ^ 7 ≤ r * 289300 + 50400 * (2 * (n : ℝ) - 2 * r) + 15850 * (55 - w - n) + 86625 + D := by
  have h := total_count0 S (fun v hv => by have := zz_lt v hv; omega) hr hw
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hD
  have hn' : (numExtra 𝔾 : ℝ) ≤ n := by exact_mod_cast hn
  have l0 : (0 : ℝ) ≤ lack 𝔾 := Nat.cast_nonneg _
  linarith

/-- At most six centre mates in all. -/
theorem sum_six (S : Flat11 x) (hw : (Sh 𝔾).card = 4) {N : ℕ} (h : ∑ v ∈ Sh 𝔾, zz 𝔾 v ≤ N) :
    ∑ v ∈ Sh 𝔾, (rv0 x v - 7925 * zz 𝔾 v) ≤ 1474500 + 47417 * (N : ℝ) := by
  have h1 : ∀ v ∈ Sh 𝔾, rv0 x v - 7925 * zz 𝔾 v ≤ 368625 + 47417 * (zz 𝔾 v : ℝ) := by
    intro v hv
    have z3 : zz 𝔾 v ≤ 3 := by have := zz_lt v (mem_Sh.1 hv); omega
    have b := rv0_le S (mem_Sh.1 hv) z3
    generalize zz 𝔾 v = z at *
    interval_cases z <;> norm_num at b ⊢ <;> linarith
  have h4 := Finset.sum_le_sum h1
  have h' : ∑ v ∈ Sh 𝔾, (zz 𝔾 v : ℝ) ≤ N := by exact_mod_cast h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hw, nsmul_eq_mul] at h4
  push_cast at h4
  linarith

/-- **At least 31 extra pairs on 29 rays, 32 on 30 rays.**  No hypotheses. -/
theorem extra_plain (S : Flat11 x) :
    (Fintype.card V = 29 → 31 ≤ numExtra 𝔾) ∧ (Fintype.card V = 30 → 32 ≤ numExtra 𝔾) := by
  obtain ⟨n1, n2⟩ := counts S.flat
  rw [S.eleven] at n2
  have hsh : numShared 𝔾 = (Sh 𝔾).card := rfl
  have hs := EndpointCaps.sum_zz S.sq S.flat
  refine ⟨fun hV => ?_, fun hV => ?_⟩ <;> by_contra hn
  · have hr : numPrivate 𝔾 = 25 := by omega
    have hw : (Sh 𝔾).card = 4 := by omega
    have h3 := EndpointCaps.three_le S.sq hw
    have hc := EndpointCaps.centre_pairs S.sq hw
    rw [Finset.sum_add_distrib, hs] at hc
    have hz : ∀ v ∈ Sh 𝔾, zz 𝔾 v ≤ 3 := fun v hv => by have := zz_lt v (mem_Sh.1 hv); omega
    have hsR : ∑ v ∈ Sh 𝔾, (zz 𝔾 v : ℝ) = 2 * numWith 𝔾 2 + 6 * numWith 𝔾 3 := by exact_mod_cast hs
    by_cases h8 : numWith 𝔾 3 = 1 ∧ numWith 𝔾 2 = 1
    · obtain ⟨a3, a2⟩ := h8
      obtain ⟨t, ht, hall, t3, -⟩ := three_base a3
      have h1 : ∀ v ∈ Sh 𝔾, rv0 x v - 7925 * zz 𝔾 v ≤ 356805 + 57245 * (zz 𝔾 v : ℝ) - if Tri x v then 17665 else 0 := by
        intro v hv
        have hv' := mem_Sh.1 hv
        have b := rv0_le S hv' (hz v hv)
        have z1 := EndpointCaps.zz_pos S.sq S.flat hw a3 a2 hv'
        have z3 := hz v hv
        have hT : Tri x v → 2 ≤ zz 𝔾 v := fun h => h.two_le
        generalize zz 𝔾 v = z at *
        by_cases T : Tri x v
        · have := hT T
          rw [ite_eq_left T]
          interval_cases z <;> norm_num at b ⊢ <;> linarith
        · rw [ite_eq_right T]
          interval_cases z <;> first | exact absurd rfl z1 | (norm_num at b ⊢; linarith)
      have h4 := Finset.sum_le_sum h1
      have h5 : 3 * 17665 ≤ ∑ v ∈ Sh 𝔾, (if Tri x v then (17665 : ℝ) else 0) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have : 3 ≤ ({v ∈ Sh 𝔾 | Tri x v} : Finset V).card := by
          rw [← t3]
          exact Finset.card_le_card fun v hv => Finset.mem_filter.2 ⟨mem_Sh.2 (hall v hv), t, ht, hv, hall⟩
        have : (3 : ℝ) ≤ ({v ∈ Sh 𝔾 | Tri x v} : Finset V).card := by exact_mod_cast this
        linarith
      have h6 : ∑ v ∈ Sh 𝔾, (356805 + 57245 * (zz 𝔾 v : ℝ) - if Tri x v then 17665 else 0) =
          4 * 356805 + 57245 * 8 - ∑ v ∈ Sh 𝔾, (if Tri x v then (17665 : ℝ) else 0) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsR, a2, a3, Finset.sum_const, hw, nsmul_eq_mul]
        norm_num
      rw [h6] at h4
      have := key_plain S hr hw le_rfl (n := 30) (by omega) (D := 1832185) (by linarith)
      norm_num at this
    · have h6 : 2 * numWith 𝔾 2 + 6 * numWith 𝔾 3 ≤ 6 := by omega
      have := key_plain S hr hw le_rfl (n := 30) (by omega) (sum_six S hw (N := 6) (by rw [hs]; omega))
      norm_num at this
  · have hr : numPrivate 𝔾 = 27 := by omega
    have hw : (Sh 𝔾).card = 3 := by omega
    have h1 := Finset.sum_le_card_nsmul (Sh 𝔾) (fun v => rv0 x v - 7925 * zz 𝔾 v) 453630 fun v hv => by
      have z2 := zz_lt v (mem_Sh.1 hv)
      have b := rv0_le S (mem_Sh.1 hv) (by omega)
      have z2 : zz 𝔾 v ≤ 2 := by omega
      show rv0 x v - 7925 * zz 𝔾 v ≤ 453630
      generalize zz 𝔾 v = z at *
      interval_cases z <;> norm_num at b ⊢ <;> linarith
    rw [hw, nsmul_eq_mul] at h1
    have := key_plain S hr hw (by norm_num) (n := 31) (by omega) (D := 1360890) (by push_cast at h1; linarith)
    norm_num at this

/-- **The six lines without hypotheses**: 31, 32, 32, 33 extra pairs on 29 rays (the text: 31, 34, 33, 34), and 32, 33 on 30 rays
(the text: 32, 34). -/
theorem lines_plain (S : Flat11 x) :
    (Fintype.card V = 29 →
      (numWith 𝔾 3 = 1 → numWith 𝔾 2 = 1 → 31 ≤ numExtra 𝔾) ∧ (numWith 𝔾 3 = 1 → numWith 𝔾 2 = 0 → 32 ≤ numExtra 𝔾) ∧
      (numWith 𝔾 3 = 0 → numWith 𝔾 2 = 3 → 32 ≤ numExtra 𝔾) ∧ (numWith 𝔾 3 = 0 → numWith 𝔾 2 = 2 → 33 ≤ numExtra 𝔾)) ∧
    (Fintype.card V = 30 →
      (numWith 𝔾 3 = 1 → 32 ≤ numExtra 𝔾) ∧ (numWith 𝔾 3 = 0 → numWith 𝔾 2 = 2 → 33 ≤ numExtra 𝔾)) := by
  obtain ⟨n1, n2⟩ := counts S.flat
  rw [S.eleven] at n2
  have hsh : numShared 𝔾 = (Sh 𝔾).card := rfl
  have hs := EndpointCaps.sum_zz S.sq S.flat
  obtain ⟨h29, h30⟩ := extra_plain S
  refine ⟨fun hV => ?_, fun hV => ?_⟩
  · have hr : numPrivate 𝔾 = 25 := by omega
    have hw : (Sh 𝔾).card = 4 := by omega
    refine ⟨fun _ _ => h29 hV, fun h3 h2 => ?_, fun h3 h2 => ?_, fun h3 h2 => ?_⟩ <;> by_contra hn
    · have := key_plain S hr hw le_rfl (n := 31) (by omega) (sum_six S hw (N := 6) (by rw [hs]; omega))
      norm_num at this
    · have := key_plain S hr hw le_rfl (n := 31) (by omega) (sum_six S hw (N := 6) (by rw [hs]; omega))
      norm_num at this
    · have := key_plain S hr hw le_rfl (n := 32) (by omega) (sum_six S hw (N := 4) (by rw [hs]; omega))
      norm_num at this
  · have hr : numPrivate 𝔾 = 27 := by omega
    have hw : (Sh 𝔾).card = 3 := by omega
    refine ⟨fun _ => h30 hV, fun h3 h2 => ?_⟩
    by_contra hn
    have h1 := Finset.sum_le_sum fun v (hv : v ∈ Sh 𝔾) => rv0_le' S (mem_Sh.1 hv) (by have := zz_lt v (mem_Sh.1 hv); omega) (no_tri h3 v)
    have hsR : ∑ v ∈ Sh 𝔾, (zz 𝔾 v : ℝ) = 4 := by rw [h3, h2] at hs; exact_mod_cast hs
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsR, Finset.sum_const, hw, nsmul_eq_mul] at h1
    have := key_plain S hr hw (by norm_num) (n := 32) (by omega) (D := 1278075) (by push_cast at h1; linarith)
    norm_num at this

end ManyMates
