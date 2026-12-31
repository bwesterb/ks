import LowOverlap.Count
import MarkedComparisons.Total
import AngleTables.Main

/-!
# The sum of all charges

Marks: a nonterminal ray in one base with at most four extra neighbours marks by the table of 042c; every other ray marks a comparison if and only
if the other end does.
-/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical TriangleRules

namespace LowOverlap

open TurnsHarmonic hiding cost cost_private cost_centre CentreBound PrivateBound capC capP LocalEstimates total_raw bound
open Turns hiding mates
open MarkedComparisons (pen rew cost pD PrivateBound capP lratio lres lmove Nbr cnum)
open TakeOver (share Position Counts)
open SharedWinner (basesAt Wins)
open WeightedWinners EndPrices Polygon Mates
open StarBases (un norm_un inner_un)
open ReflectedRepairs (mass mass_mono mass_union mass_nonneg)
open VirtualContact (Wn Ev Rest Low)
open NoFourfold (through Win)
open PentagonCut (PairExample)

variable {V : Type} [Fintype V] {x : V → E} {a b : V}

local notation "𝔾" => orthGraph x
local notation "𝔹" => bases (orthGraph x)

lemma posn (hx : BowTies.IsRays x) : TakeOver.Position 𝔾 x := ⟨hx.ne_zero, fun _ _ h => h.2⟩

/-! ### Losing without weights -/

/-- With equal weights and no shared neighbour, "wins and loses to a blocker" is the event of `FlatBudget`. -/
lemma beat_lo (cov : ∀ v, 1 ≤ numBases 𝔾 v) {v : V} (hn : ∀ u, (𝔾).Adj v u → ¬IsShared 𝔾 u) {ω : V → V → ℝ} (hω : ∀ u, ω v u = 1 ∧ ω u v = 1) :
    BeatB 𝔾 𝔹 x ω v = FlatBudget.Lo 𝔾 𝔹 x v := by
  ext p
  constructor
  · rintro ⟨⟨t, ht, hw⟩, u, hu, hlt⟩
    rw [(hω u).1, (hω u).2, one_pow, one_mul, one_mul] at hlt
    obtain ⟨h1, h2⟩ := partner_iff.1 (blocks_partner hu fun u hu k => hn u hu k.2)
    obtain ⟨s, hs⟩ := Finset.card_pos.1 (cov u)
    obtain ⟨s1, s2⟩ := mem_basesAt.1 hs
    exact ⟨t, FlatBudget.mem_through.2 ⟨ht, hw.1⟩, hw.2, u, ⟨h1, fun hut => h2 ⟨t, ht, hw.1, hut⟩, fun hpr => h2 ⟨s, s1, hpr s s1 s2, s2⟩⟩, hlt⟩
  · rintro ⟨t, ht, hw, u, ⟨h1, h2, h3⟩, hlt⟩
    obtain ⟨t1, t2⟩ := FlatBudget.mem_through.1 ht
    refine ⟨⟨t, t1, t2, hw⟩, u, ⟨h1, Or.inl ?_⟩, by rw [(hω u).1, (hω u).2, one_pow, one_mul, one_mul]; exact hlt⟩
    rintro ⟨s, s1, s2, s3⟩
    refine h3 fun r r1 r2 => ?_
    by_cases e : s = r
    · rw [← e]; exact s2
    · exact absurd (shared_of_two s1 r1 e s3 r2) (hn u h1)

/-- The losses of a ray in two bases without shared neighbours. -/
lemma lo_centre (hx : BowTies.IsRays x) (hf : Flat 𝔾) {v : V} (hv : IsShared 𝔾 v) (hn : ∀ u, (𝔾).Adj v u → ¬IsShared 𝔾 u) (hm : mm 𝔾 v ≤ 5) :
    mass (FlatBudget.Lo 𝔾 𝔹 x v) ≤ (if mm 𝔾 v = 5 then 777620 else cap3 (mm 𝔾 v)) := by
  have hT : ∀ t ∈ 𝔹, (𝔾).IsNClique 3 t := fun t ht => mem_bases.1 ht
  have hL : FlatBudget.Linear 𝔹 := FlatBudget.linear_of_embedding (x := x) (⟨hx.ne_zero, hx.not_parallel, fun _ _ h => h.2⟩ : IsEmbedding 𝔾 x) hT
  have h2 : HighMultiplicity.mult 𝔹 v = 2 := by
    have := numBases_eq hf v; rw [ite_eq_left hv] at this; rw [← this]; unfold HighMultiplicity.mult numBases basesAt NoFourfold.through; congr
  have z0 : HighMultiplicity.zz 𝔹 v = 0 := by
    rw [← HighMultiplicity.card_mates hL, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨t, ht, h1, h2, h3, s1, hs1, s2, hs2, hne, k1, k2⟩ := HighMultiplicity.mem_mates.1 hu
    exact hn u (adj_of ht h1 h2 h3.symm) (shared_of_two hs1 hs2 hne k1 k2)
  have mo : HighMultiplicity.most 𝔹 v = 0 := by
    unfold HighMultiplicity.most; exact (Finset.sup_eq_bot_iff _ _).2 fun t ht => (Finset.sum_eq_zero_iff.1 z0) t ht
  have cv : ∀ u, NoFourfold.Covered 𝔹 u := fun u => by obtain ⟨t, h1, h2⟩ := covered hf u; exact ⟨t, h1, h2⟩
  have ex : ReflectedRepairs.ex 𝔾 𝔹 v = mm 𝔾 v := by
    show (FlatBudget.ext 𝔾 𝔹 v).card = _
    unfold mm; congr 1; ext u
    rw [mem_par, partner_iff, FlatBudget.mem_ext]
    exact ⟨fun ⟨h, _⟩ => ⟨h.1, fun ⟨t, h1, h2, h3⟩ => h.2 t h1 h2 h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, fun t h3 h4 h5 => h2 ⟨t, h3, h4, h5⟩⟩, cv _, cv _⟩⟩
  have c := HighMultiplicity.lo_two (posn hx) hT hL h2
  rw [mo, z0, ex] at c
  refine c.trans ?_
  unfold HighMultiplicity.costTwo
  rw [ite_eq_right (by norm_num)]
  simp only [add_zero, Nat.sub_zero, Nat.cast_zero]
  generalize mm 𝔾 v = m at hm ⊢
  rcases Nat.lt_or_ge m 4 with h | h
  · rw [ite_eq_left h]; interval_cases m <;> norm_num [ReflectedRepairs.uu, cap3]
  · rw [ite_eq_right (by omega)]
    refine (min_le_left _ _).trans ?_
    interval_cases m <;> norm_num [cap3]

/-! ### The charges -/

variable (S : PairExample x a b) (h29 : 29 ≤ Fintype.card V)

/-- A terminal. -/
def Te (a b v : V) : Prop := v = a ∨ v = b

/-- The rays that mark by the table. -/
def Strong (x : V → E) (a b v : V) : Prop := ¬IsShared (orthGraph x) v ∧ ¬Te a b v ∧ mm (orthGraph x) v ≤ 4

include S h29

/-- The table for a strong ray. -/
theorem strong_marks {v : V} (hv : Strong x a b v) : ∃ Q : V → Bool, ∀ (R : V → Bool) (ω r : V → V → ℝ), (∀ a b, 0 < ω a b) →
    (∀ u, ω u v / ω v u = lratio .priv (Q u) (R u)) → (∀ u, r v u = lres .priv (Q u) (R u)) →
    ∃ M, GoodM x v M ∧ cost x ω r v M + ∑ u ∈ partners 𝔾 v, lmove 0 .priv (Q u) (R u) ≤ 199220 + 44920 * mm 𝔾 v + 7875 * qq 𝔾 v := by
  obtain ⟨g⟩ := listing (x := x) v
  obtain ⟨b', c, ang, fr, -, hB, hC⟩ := priv_facts (rays' S) (flat' S h29) hv.1 g
  have c0 : cnum (fun _ : Fin (mm 𝔾 v) => Nbr.priv) = 0 := by unfold MarkedComparisons.cnum; simp
  have T := AngleTables.localBounds.priv (mm 𝔾 v) (fun _ => .priv) (by rw [c0]; have := hv.2.2; omega) (by simp)
  rw [c0] at T
  obtain ⟨S0, -, hle⟩ := T _ _ _ fr fun i => ang (g i).1
  let Q : V → Bool := fun u => decide (∃ i, (g i).1 = u ∧ S0 i = true)
  have hS : ∀ i, Q (g i).1 = S0 i := by
    intro i
    have : (∃ j, (g j).1 = (g i).1 ∧ S0 j = true) ↔ S0 i = true := by
      constructor
      · rintro ⟨j, h1, h2⟩; rwa [← g.injective (Subtype.ext h1)]
      · exact fun h => ⟨i, rfl, h⟩
    simp only [Q, this, Bool.decide_eq_true]
  refine ⟨Q, fun R ω r hω hrat hres => ?_⟩
  obtain ⟨M, hM, hle⟩ := hle (fun i => R (g i).1) fun i _ => ⟨rfl, by rw [c0]; exact hv.2.2⟩
  obtain ⟨M', hM', hc⟩ := hC ω r M hM
  refine ⟨M', hM', ?_⟩
  have h1 := mass_mono (hB ω hω)
  have sumg : ∑ u ∈ partners 𝔾 v, lmove 0 .priv (Q u) (R u) = ∑ i, lmove (mm 𝔾 v) .priv (S0 i) (R (g i).1) := by
    rw [← Finset.sum_coe_sort]
    refine ((Equiv.sum_comp g fun u => lmove 0 .priv (Q u.1) (R u.1)).symm).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [hS]; cases S0 i <;> cases R (g i).1 <;> rfl
  simp only [hrat, hres, hS] at h1 hc
  have l1 : ∀ i : Fin (mm 𝔾 v), MarkedComparisons.lmult .priv * jc (F2 (ang (g i).1)) = jc (F2 (ang (g i).1)) := fun i => by simp [MarkedComparisons.lmult]
  simp only [l1] at hle
  have cp : capP (mm 𝔾 v) 0 ≤ 199220 + 44920 * mm 𝔾 v := by
    have := hv.2.2
    generalize mm 𝔾 v = m at this ⊢
    interval_cases m <;> norm_num [MarkedComparisons.capP]
  rw [sumg]
  unfold ReflectedRepairs.mass at h1 hc
  linarith

/-- The directions in which a terminal wins, does not lose, and is not nearer than the other one. -/
noncomputable def far (x : V → E) (ω : V → V → ℝ) (v w : V) : ℝ :=
  mass (Rest (un (x v)) (un (x w)) (Wn (bases (orthGraph x)) x v) (BeatB (orthGraph x) (bases (orthGraph x)) x ω v))

omit S h29 in
lemma far_nonneg (ω : V → V → ℝ) (v w : V) : 0 ≤ far x ω v w := mass_nonneg _

omit S h29 in
lemma goodM_empty (v : V) : GoodM x v ∅ := ⟨⟨by simp, by simp⟩, by simp⟩

/-- A terminal; equal weights, reserves between 0 and 5700. -/
theorem terminal_price {v w : V} (hv : Te a b v) (hc : |⟪un (x v), un (x w)⟫_ℝ| ≤ 1 / 3) {ω r : V → V → ℝ} (hω : ∀ a b, 0 < ω a b)
    (h1 : ∀ u, ω v u = 1 ∧ ω u v = 1) (hr : ∀ a b, 0 ≤ r a b ∧ r a b ≤ 5700) :
    ∃ M, GoodM x v M ∧ cost x ω r v M + far x ω v w ≤ if IsShared 𝔾 v then 587700 + 126885 * (mm 𝔾 v : ℝ) else 445500 + 44920 * (mm 𝔾 v : ℝ) := by
  have hx := rays' S
  have hf := flat' S h29
  have hn : ∀ u, (𝔾).Adj v u → ¬IsShared 𝔾 u := fun u => priv' S hv
  have room := room₂ S v hv
  have cov := cov' S
  have hT : ∀ t ∈ 𝔹, (𝔾).IsNClique 3 t := fun t ht => mem_bases.1 ht
  have beq := beat_lo cov hn h1
  have H : Ev (un (x v)) (Wn 𝔹 x v) (BeatB 𝔾 𝔹 x ω v) := by rw [beq]; exact VirtualContact.ev (posn hx) hT v
  have hy := norm_un (hx.ne_zero w)
  obtain ⟨g⟩ := listing (x := x) v
  have rat : ∀ i, ω (g i).1 v / ω v (g i).1 = 1 := fun i => by rw [(h1 _).1, (h1 _).2, div_one]
  unfold far
  split_ifs with hs
  · obtain ⟨b', c, ang, α, fr, hW, hB, hC⟩ := centre_facts hx hf hs hn g
    have h2 : numBases 𝔾 v = 2 := by rw [numBases_eq hf, ite_eq_left hs]
    refine ⟨∅, goodM_empty v, ?_⟩
    have hL := hB ω hω
    simp only [rat] at hL
    rw [hW] at H ⊢
    have m4 : mm 𝔾 v ≤ 4 := by omega
    have l := lo_centre hx hf hs hn (by omega)
    rw [← beq, ite_eq_right (by omega)] at l
    have t := term_two fr α H m4 (fun i => ang (g i).1) hL l hy hc
    have k := hC ω r fun a b => (hr a b).1
    linarith
  · obtain ⟨b', c, ang, fr, hW, hB, hC⟩ := priv_facts hx hf hs g
    have hL := hB ω hω
    simp only [rat] at hL
    rw [hW] at H ⊢
    have := cov v
    obtain ⟨M, hM, t⟩ := term_one fr H (by omega) (fun i => ang (g i).1) hL hy hc
    obtain ⟨M', hM', k⟩ := hC ω r M hM
    refine ⟨M', hM', ?_⟩
    have q0 : qq 𝔾 v = 0 := by
      unfold qq; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun u hu => hn u (mem_par.1 hu).1
    have e1 : ∑ i, max 0 (18000 * pen (ang (g i).1) - r v (g i).1) + 3000 * ∑ i, jc (F2 (ang (g i).1)) ≤ ∑ i, cc (ang (g i).1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := pen_nonneg (ang (g i).1)
      have := max_le (show (0:ℝ) ≤ 18000 * pen (ang (g i).1) by linarith) (show 18000 * pen (ang (g i).1) - r v (g i).1 ≤ 18000 * pen (ang (g i).1) by linarith [(hr v (g i).1).1])
      unfold cc; linarith
    have e2 : ∑ p ∈ M, max 0 (18000 * rew (ang (g p.1).1) (ang (g p.2).1) - 11400) ≤
        ∑ p ∈ M, max 0 (18000 * rew (ang (g p.1).1) (ang (g p.2).1) - r v (g p.1).1 - r v (g p.2).1) :=
      Finset.sum_le_sum fun p _ => max_le_max le_rfl (by linarith [(hr v (g p.1).1).2, (hr v (g p.2).1).2])
    rw [q0] at k
    push_cast at k
    linarith

/-- The other rays that do not mark by the table. -/
theorem other_price {v : V} (hv : ¬Te a b v) (hs' : ¬Strong x a b v) {ω r : V → V → ℝ} (hω : ∀ a b, 0 < ω a b)
    (h1 : ∀ u, ω v u = 1 ∧ ω u v = 1) (hr : ∀ a b, 0 ≤ r a b ∧ r a b ≤ 5700) :
    ∃ M, GoodM x v M ∧ cost x ω r v M ≤ if IsShared 𝔾 v then 300000 + 126885 * (mm 𝔾 v : ℝ) else 199220 + 44920 * (mm 𝔾 v : ℝ) + 7875 * qq 𝔾 v := by
  have hx := rays' S
  have hf := flat' S h29
  have room := room₁ S v
  have cov := cov' S
  have hT : ∀ t ∈ 𝔹, (𝔾).IsNClique 3 t := fun t ht => mem_bases.1 ht
  obtain ⟨g⟩ := listing (x := x) v
  have rat : ∀ i, ω (g i).1 v / ω v (g i).1 = 1 := fun i => by rw [(h1 _).1, (h1 _).2, div_one]
  split_ifs with hs
  · have hn : ∀ u, (𝔾).Adj v u → ¬IsShared 𝔾 u := fun u => shared_nbr S h29 hs
    have h2 : numBases 𝔾 v = 2 := by rw [numBases_eq hf, ite_eq_left hs]
    obtain ⟨b', c, ang, α, fr, hW, hB, hC⟩ := centre_facts hx hf hs hn g
    refine ⟨∅, goodM_empty v, ?_⟩
    have beq := beat_lo cov hn h1
    have H : Ev (un (x v)) (Wn 𝔹 x v) (BeatB 𝔾 𝔹 x ω v) := by rw [beq]; exact VirtualContact.ev (posn hx) hT v
    have k := hC ω r fun a b => (hr a b).1
    have m5 : mm 𝔾 v ≤ 5 := by omega
    have l := lo_centre hx hf hs hn m5
    rw [← beq] at l
    have l' : mass (BeatB 𝔾 𝔹 x ω v) ≤ 715500 := by
      rw [hW] at H
      exact (mass_mono (show _ ⊆ Low _ _ from fun p hp => ⟨H.sub hp, H.low p hp⟩)).trans (VirtualContact.low_two fr (fr.turn α))
    have p1 : ∑ i, min (pen (ang (g i).1)) (pen (ang (g i).1 - α)) ≤ mm 𝔾 v := by
      refine (Finset.sum_le_sum fun i _ => (min_le_left _ _).trans (pen_le_one _)).trans ?_; simp
    have l2 : mass (BeatB 𝔾 𝔹 x ω v) ≤ 284250 + 93135 * mm 𝔾 v := by
      generalize mm 𝔾 v = m at m5 l ⊢
      interval_cases m <;> norm_num [cap3] at l ⊢ <;> linarith
    linarith
  · obtain ⟨b', c, ang, fr, hW, hB, hC⟩ := priv_facts hx hf hs g
    have h1' : numBases 𝔾 v = 1 := by rw [numBases_eq hf, ite_eq_right hs]
    have hL := mass_mono (hB ω hω)
    simp only [rat] at hL
    obtain ⟨M', hM', k⟩ := hC ω r ∅ (show Pairing ∅ from ⟨by simp, by simp⟩)
    refine ⟨M', hM', ?_⟩
    have m6 : mm 𝔾 v ≤ 6 := by omega
    have m5 : 5 ≤ mm 𝔾 v := by by_contra hn; exact hs' ⟨hs, hv, by omega⟩
    have t := local1 fr m6 fun i => ang (g i).1
    have e1 : ∑ i, max 0 (18000 * pen (ang (g i).1) - r v (g i).1) + 3000 * ∑ i, jc (F2 (ang (g i).1)) ≤ ∑ i, cc (ang (g i).1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := pen_nonneg (ang (g i).1)
      have := max_le (show (0:ℝ) ≤ 18000 * pen (ang (g i).1) by linarith) (show 18000 * pen (ang (g i).1) - r v (g i).1 ≤ 18000 * pen (ang (g i).1) by linarith [(hr v (g i).1).1])
      unfold cc; linarith
    have c1 : cap1 (mm 𝔾 v) ≤ 199220 + 44920 * mm 𝔾 v := by
      generalize mm 𝔾 v = m at m5 m6 ⊢
      interval_cases m <;> norm_num [cap1]
    rw [Finset.sum_empty] at k
    linarith

/-! ### The marks and the sum -/

omit S h29 in
/-- Marks: strong rays by `Q0`, the others copy the mark of the other end. -/
noncomputable def mark (x : V → E) (a b : V) (Q0 : V → V → Bool) (v u : V) : Bool :=
  if Strong x a b v then Q0 v u else if Strong x a b u then Q0 u v else false

omit S h29 in
noncomputable def wgt (Q : V → V → Bool) (v u : V) : ℝ := if Q v u = true ∧ Q u v = false then 39 / 40 else 1
omit S h29 in
noncomputable def rsv (Q : V → V → Bool) (v u : V) : ℝ := if Q v u = true ∧ Q u v = true then 5700 else 0

omit S h29 in
lemma wgt_pos (Q : V → V → Bool) (v u : V) : 0 < wgt Q v u := by unfold wgt; split_ifs <;> norm_num

/-- The price of a ray. -/
noncomputable def price (x : V → E) (a b v : V) : ℝ :=
  199220 + 246280 * (if Te a b v then 1 else 0) + 44920 * mm (orthGraph x) v + 7875 * qq (orthGraph x) v
    + (if IsShared (orthGraph x) v then 142200 + 81965 * (mm (orthGraph x) v : ℝ) else 0)

/-- Two forced rays, with weights. -/
theorem forced (ω : V → V → ℝ) (hω : ∀ v u, 0 < ω v u) : 10 ^ 7 ≤ ∑ v, mass (BeatB 𝔾 𝔹 x ω v) + far x ω a b + far x ω b a := by
  have hx := rays' S
  have hT : ∀ t ∈ 𝔹, (𝔾).IsNClique 3 t := fun t ht => mem_bases.1 ht
  have hF : ThreeForced.ForcedSet 𝔾 𝔹 {a, b} := by
    intro c h1 h2
    have hs : PentagonCut.ColoursList x (Cutting.bases x) c := ⟨fun p hp q hq hne h => h1 p hp q hq ⟨hne, h⟩, by rw [bases_eq]; exact h2⟩
    rintro v (rfl | rfl)
    · exact S.first c hs
    · exact S.second c hs
  have tie : ∀ (r s : V → V → ℝ), (∀ v u, 0 < r v u) → (∀ v u, 0 < s v u) →
      ∀ᵐ p ∂(volume : Measure E), ∀ v u, (𝔾).Adj v u → r v u ^ 2 * share p (x v) ≠ s v u ^ 2 * share p (x u) := by
    intro r s hr hs
    rw [ae_all_iff]; intro v
    rw [ae_all_iff]; intro u
    by_cases hvu : (𝔾).Adj v u
    · have := ties_null_w (hx.ne_zero v) (hx.ne_zero u) hvu.2 (hr v u) (hs v u)
      rw [ae_iff]
      simpa [hvu] using this
    · simp [hvu]
  have h0 : ∀ᵐ p ∂(volume : Measure E), p ∈ (⋃ v ∈ (Finset.univ : Finset V), BeatB 𝔾 𝔹 x ω v) ∪
      Rest (un (x a)) (un (x b)) (Wn 𝔹 x a) (BeatB 𝔾 𝔹 x ω a) ∪ Rest (un (x b)) (un (x a)) (Wn 𝔹 x b) (BeatB 𝔾 𝔹 x ω b) := by
    filter_upwards [tie (fun _ _ => 1) (fun _ _ => 1) (by simp) (by simp), tie ω (fun v u => ω u v) hω fun v u => hω u v] with p hp hp'
    by_cases hl : ∃ v, p ∈ BeatB 𝔾 𝔹 x ω v
    · obtain ⟨v, hv⟩ := hl
      exact Or.inl (Or.inl (by simpa using ⟨v, hv⟩))
    have win : ({a, b} : Set V) ⊆ {z | ∃ t ∈ 𝔹, SharedWinner.Wins x p t z} := by
      have := ThreeForced.selection_point_z (Q := {c | ({a, b} : Set V) ⊆ c}) ThreeForced.isUpper_sub ω (ThreeForced.must_iff.2 hF)
        (fun t ht => ⟨Finset.card_pos.1 (by rw [(hT t ht).card_eq]; norm_num), (hT t ht).isClique⟩) (by simpa using hp) hp'
      exact this.resolve_right hl
    push Not at hl
    have wa : p ∈ Wn 𝔹 x a := by
      obtain ⟨t, ht, h1, h2⟩ := win (Or.inl rfl); exact ⟨t, FlatBudget.mem_through.2 ⟨ht, h1⟩, h2⟩
    have wb : p ∈ Wn 𝔹 x b := by
      obtain ⟨t, ht, h1, h2⟩ := win (Or.inr rfl); exact ⟨t, FlatBudget.mem_through.2 ⟨ht, h1⟩, h2⟩
    rcases le_total (⟪p, un (x a)⟫_ℝ ^ 2) (⟪p, un (x b)⟫_ℝ ^ 2) with h | h
    · exact Or.inl (Or.inr ⟨⟨wa, h⟩, hl a⟩)
    · exact Or.inr ⟨⟨wb, h⟩, hl b⟩
  have h := TakeOver.dir_ac.ae_le h0
  set U := (⋃ v ∈ (Finset.univ : Finset V), BeatB 𝔾 𝔹 x ω v) ∪
      Rest (un (x a)) (un (x b)) (Wn 𝔹 x a) (BeatB 𝔾 𝔹 x ω a) ∪ Rest (un (x b)) (un (x a)) (Wn 𝔹 x b) (BeatB 𝔾 𝔹 x ω b)
  have e : mass U = 10 ^ 7 := by
    unfold ReflectedRepairs.mass; rw [show PatternRule.dir.real U = 1 from (measureReal_congr (Filter.eventuallyEqSet_univ.2 h)).trans probReal_univ, mul_one]
  rw [← e]
  have u : mass (⋃ v ∈ (Finset.univ : Finset V), BeatB 𝔾 𝔹 x ω v) ≤ ∑ v, mass (BeatB 𝔾 𝔹 x ω v) := by
    unfold ReflectedRepairs.mass; rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le _ _) (by norm_num)
  have m1 := mass_union ((⋃ v ∈ (Finset.univ : Finset V), BeatB 𝔾 𝔹 x ω v) ∪ Rest (un (x a)) (un (x b)) (Wn 𝔹 x a) (BeatB 𝔾 𝔹 x ω a))
    (Rest (un (x b)) (un (x a)) (Wn 𝔹 x b) (BeatB 𝔾 𝔹 x ω b))
  have m2 := mass_union (⋃ v ∈ (Finset.univ : Finset V), BeatB 𝔾 𝔹 x ω v) (Rest (un (x a)) (un (x b)) (Wn 𝔹 x a) (BeatB 𝔾 𝔹 x ω a))
  unfold far; linarith

omit S h29 in
/-- An antisymmetric function on the extra pairs has the sum 0. -/
lemma cancel (f : V → V → ℝ) (hf : ∀ v u, f v u = -f u v) : ∑ v, ∑ u ∈ partners 𝔾 v, f v u = 0 := by
  have h : ∑ v, ∑ u ∈ partners 𝔾 v, f v u = ∑ v, ∑ u ∈ partners 𝔾 v, f u v :=
    Finset.sum_comm' (fun v u => by simp only [Finset.mem_univ, true_and, and_true, mem_par]; exact ⟨partner_symm, partner_symm⟩)
  have h2 : ∑ v, ∑ u ∈ partners 𝔾 v, f v u = -∑ v, ∑ u ∈ partners 𝔾 v, f u v := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun u _ => hf v u
  linarith

lemma low' : |⟪un (x a), un (x b)⟫_ℝ| ≤ 1 / 3 ∧ |⟪un (x b), un (x a)⟫_ℝ| ≤ 1 / 3 := by
  have := VirtualContact.cos_un (posn (rays' S)) S.low
  exact ⟨this, by rw [real_inner_comm]; exact this⟩

/-- **The sum of all charges.** -/
theorem total : (10:ℝ) ^ 7 ≤ ∑ v, price x a b v + 15850 * (untouched x 𝔹 : ℝ) + 78750 := by
  have hx := rays' S
  have ch : ∀ v, ∃ Q : V → Bool, Strong x a b v → ∀ (R : V → Bool) (ω r : V → V → ℝ), (∀ a b, 0 < ω a b) →
      (∀ u, ω u v / ω v u = lratio .priv (Q u) (R u)) → (∀ u, r v u = lres .priv (Q u) (R u)) →
      ∃ M, GoodM x v M ∧ cost x ω r v M + ∑ u ∈ partners 𝔾 v, lmove 0 .priv (Q u) (R u) ≤ 199220 + 44920 * mm 𝔾 v + 7875 * qq 𝔾 v := fun v => by
    by_cases h : Strong x a b v
    · obtain ⟨Q, hQ⟩ := strong_marks S h29 h; exact ⟨Q, fun _ => hQ⟩
    · exact ⟨fun _ => false, fun h' => absurd h' h⟩
  choose Q0 hQ0 using ch
  set Q := mark x a b Q0 with hQ
  set ω := wgt Q with hω
  set r := rsv Q with hr
  have wp : ∀ v u, 0 < ω v u := wgt_pos Q
  have same : ∀ v, ¬Strong x a b v → ∀ u, Q v u = Q u v := fun v hv u => by
    simp only [hQ, mark, hv, ite_false]
  have w1 : ∀ v, ¬Strong x a b v → ∀ u, ω v u = 1 ∧ ω u v = 1 := fun v hv u => by
    have := same v hv u
    simp only [hω, wgt, this]
    cases Q u v <;> simp
  have rb : ∀ v u, 0 ≤ r v u ∧ r v u ≤ 5700 := fun v u => by simp only [hr, rsv]; split_ifs <;> norm_num
  let f : V → V → ℝ := fun v u => lmove 0 .priv (Q v u) (Q u v)
  have f0 : ∀ v, ¬Strong x a b v → ∑ u ∈ partners 𝔾 v, f v u = 0 := fun v hv => Finset.sum_eq_zero fun u _ => by
    simp only [f, same v hv u]; cases Q u v <;> rfl
  let e : V → ℝ := fun v => (if v = a then far x ω a b else 0) + (if v = b then far x ω b a else 0)
  have key : ∀ v, ∃ M, GoodM x v M ∧ cost x ω r v M + e v + ∑ u ∈ partners 𝔾 v, f v u ≤ price x a b v := by
    intro v
    by_cases hs : Strong x a b v
    · have qv : ∀ u, Q v u = Q0 v u := fun u => by simp only [hQ, mark, hs, ite_true]
      obtain ⟨M, h1, h2⟩ := hQ0 v hs (fun u => Q u v) ω r wp (fun u => by
        rw [← qv]; simp only [hω, wgt]; cases Q v u <;> cases Q u v <;> norm_num [lratio]) fun u => by
        rw [← qv]; simp only [hr, rsv]; cases Q v u <;> cases Q u v <;> norm_num [lres]
      refine ⟨M, h1, ?_⟩
      have ev : e v = 0 := by
        have := hs.2.1; unfold Te at this; push Not at this; simp only [e]; rw [ite_eq_right this.1, ite_eq_right this.2, add_zero]
      have p : price x a b v = 199220 + 44920 * mm 𝔾 v + 7875 * qq 𝔾 v := by
        unfold price; rw [ite_eq_right hs.2.1, ite_eq_right hs.1]; ring
      simp only [← qv] at h2
      rw [ev, p]; simp only [f]; linarith
    · rw [f0 v hs]
      by_cases ht : Te a b v
      · have q0 : (0:ℝ) ≤ qq 𝔾 v := Nat.cast_nonneg _
        have hh := low' S h29
        have fin : ∀ w, |⟪un (x v), un (x w)⟫_ℝ| ≤ 1 / 3 → e v = far x ω v w → ∃ M, GoodM x v M ∧ cost x ω r v M + e v + 0 ≤ price x a b v := fun w hw hev => by
          obtain ⟨M, h1, h2⟩ := terminal_price S h29 ht hw wp (w1 v hs) rb
          refine ⟨M, h1, ?_⟩
          rw [hev]; unfold price; rw [ite_eq_left ht]
          split_ifs at h2 ⊢ <;> linarith
        rcases ht with h | h
        · subst h; exact fin b hh.1 (by simp [e, S.ne])
        · subst h; exact fin a hh.2 (by simp [e, S.ne.symm])
      · obtain ⟨M, h1, h2⟩ := other_price S h29 ht hs wp (w1 v hs) rb
        refine ⟨M, h1, ?_⟩
        have ev : e v = 0 := by
          have := ht; unfold Te at this; push Not at this; simp only [e]; rw [ite_eq_right this.1, ite_eq_right this.2, add_zero]
        have q0 : (0:ℝ) ≤ qq 𝔾 v := Nat.cast_nonneg _
        rw [ev]; unfold price; rw [ite_eq_right ht]
        split_ifs at h2 ⊢ <;> linarith
  choose M hM hle using key
  have h1 := forced S h29 ω wp
  have h2 := MarkedComparisons.reserve_scaled (K := 18000) (by norm_num) MarkedComparisons.bound_042c (by norm_num) hx bases_ok (Nb x) (fun v y => by
    rw [mem_Nb, mem_Nb]; exact ⟨Blocks.symm, Blocks.symm⟩) r
    (fun v y => by simp only [hr, rsv]; exact if_congr and_comm rfl rfl) M (fun v => (hM v).1) (fun v => (hM v).2)
  have h3 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hle v
  have hc := cancel (x := x) f fun v u => by simp only [f]; cases Q v u <;> cases Q u v <;> norm_num [lmove]
  have he : ∑ v, e v = far x ω a b + far x ω b a := by
    simp only [e]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a, Finset.sum_ite_eq' Finset.univ b]; simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hc, he] at h3
  have ec : ∑ v, cost x ω r v (M v) = ∑ v, mass (BeatB 𝔾 𝔹 x ω v)
      - ∑ v, (∑ p ∈ M v, max 0 (18000 * MarkedComparisons.rw' x p.1 p.2 - r v p.1 - r v p.2)
        - ∑ y ∈ Nb x v, max 0 (18000 * pD x 𝔹 v y - r v y)
        - 18000 * (1 / 6) * (con x 𝔹 v + sh x 𝔹 v)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold MarkedComparisons.cost ReflectedRepairs.mass; ring
  rw [ec] at h3
  rw [ten' S] at h2
  push_cast at h2
  linarith

/-- **No example with at least 29 rays.** -/
theorem impossible (H9 : TwoMoreLines.ContactBound 9 30) (H10 : TwoMoreLines.ContactBound 10 37) : False := by
  have t := total S h29
  have hf := flat' S h29
  have bud := budget S.rays (cov' S) (ten' S)
  have wb := word_big S h29 H9 H10
  have un2 : (2:ℝ) * untouched x 𝔹 ≤ (word x).card := by exact_mod_cast untouched_le (x := x)
  let s : V → ℝ := fun v => if IsShared 𝔾 v then 1 else 0
  have nb : ∀ v, (numBases 𝔾 v : ℝ) = 1 + s v := fun v => by rw [numBases_ite hf]; simp only [s]; split_ifs <;> norm_num
  have sm : ∑ v, (1 + s v) = 30 := by
    rw [← Finset.sum_congr rfl fun v _ => nb v]; exact_mod_cast sum_num S
  have bud' : ∑ v, ((mm 𝔾 v : ℝ) + 2 * s v + 2 * (s v * mm 𝔾 v)) + (word x).card ≤ 90 := by
    have h : ∑ v, ((numBases 𝔾 v : ℝ) * (numBases 𝔾 v - 1) + (2 * numBases 𝔾 v - 1) * mm 𝔾 v) + (word x).card ≤ 90 := by exact_mod_cast bud
    refine le_trans (le_of_eq ?_) h
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [nb]; simp only [s]; split_ifs <;> ring
  have te : ∑ v, (if Te a b v then (1:ℝ) else 0) = 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : Finset.univ.filter (Te a b) = {a, b} := by ext v; simp [Te]
    rw [this, Finset.card_pair S.ne]; rfl
  have qs : ∑ v, (qq 𝔾 v : ℝ) = ∑ v, s v * mm 𝔾 v := by
    have h1 : ∀ v, (qq 𝔾 v : ℝ) = ∑ u ∈ partners 𝔾 v, s u := fun v => by
      simp only [s]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm' (t' := Finset.univ) (s' := fun u => partners 𝔾 u) (fun v u => by
      simp only [Finset.mem_univ, true_and, and_true, mem_par]; exact ⟨partner_symm, partner_symm⟩)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
  have pr : ∑ v, price x a b v = 199220 * (Fintype.card V : ℝ) + 246280 * 2 + 44920 * ∑ v, (mm 𝔾 v : ℝ) + 7875 * ∑ v, (qq 𝔾 v : ℝ)
      + 142200 * ∑ v, s v + 81965 * ∑ v, s v * mm 𝔾 v := by
    rw [← te]
    have c : (Fintype.card V : ℝ) = ∑ _v : V, (1:ℝ) := by simp
    rw [c]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold price; simp only [s]; split_ifs <;> ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at bud'
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at sm
  rw [pr, qs] at t
  by_cases h : ∃ v, IsShared 𝔾 v
  · have w12 : (12:ℝ) ≤ (word x).card := by exact_mod_cast wb.2 h
    obtain ⟨w, hw⟩ := h
    have s1 : ∑ v, s v = 1 := by
      rw [Finset.sum_eq_single w (fun v _ hv => ite_eq_right fun h => hv (unique_shared S h29 h hw)) (by simp)]; exact ite_eq_left hw
    rw [s1] at t bud' sm
    linarith
  · push Not at h
    have w16 : (16:ℝ) ≤ (word x).card := by exact_mod_cast wb.1 h
    have s0 : ∑ v, s v = 0 := Finset.sum_eq_zero fun v _ => ite_eq_right (h v)
    have sx : ∑ v, s v * (mm 𝔾 v : ℝ) = 0 := Finset.sum_eq_zero fun v _ => by simp only [s]; rw [ite_eq_right (h v), zero_mul]
    rw [s0, sx] at t bud'
    rw [s0] at sm
    linarith

end LowOverlap
