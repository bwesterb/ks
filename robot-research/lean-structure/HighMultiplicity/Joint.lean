import HighMultiplicity.Candidates
import HighMultiplicity.Transfer
import SinksCandidates.Sums

/-!
# Inequality (2) of 046f: winners and candidates together, any multiplicities

`shG v p` bounds twice the charge of a shared ray at the direction `p`.  `joint_core` adds the two experiments (weights 17 and 8).  The savings of the
private rays are those of 046b (`SinksCandidates.baseJ`), which do not use that rays lie in at most two bases.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules
open NoFourfold (Covered Shared through)
open TakeOver PatternRule FlatBudget
open TwoAverages (Cand measurable_cand mates)
open Turns (nx nx_norm nx_zero)
open Mates (at')
open ReflectedRepairs (ex)
open SharedOnce (cands mem_cands Pr Al Bo shF prF mPr mAl mBo ind rivals rivals_eq twiceCharge charge_private nonneg_out up basesOf mate_ne
  mean_shared mean_private ends Marked Joined sum_covered)

namespace HighMultiplicity

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

/-- For a high ray: all candidate extra neighbours and shared mates. -/
noncomputable def shH (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (v : V) (p : E) : ℝ :=
  ∑ u ∈ ext G T v, (Pr x v u).indicator 1 p + ∑ A ∈ through T v, ∑ w ∈ mt T A v, (Pr x v w).indicator 1 p

/-- An upper bound for twice the charge of a shared ray at `p`. -/
noncomputable def shG (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (v : V) (p : E) : ℝ :=
  if 3 ≤ mult T v then shH G T x v p else shF G T x v p

lemma charges_two {p : E} {v : V} (hv : v ∈ cands x p) (hs : Shared T v) (hF : (through T v).card ≤ 2) :
    (twiceCharge G T (cands x p) v : ℝ) ≤ shF G T x v p := by
  unfold twiceCharge shF
  rw [ite_eq_left hs]
  push_cast
  rw [rivals_eq hv]
  refine add_le_add le_rfl ?_
  have nn : ∀ A ∈ through T v, 0 ≤ ∑ w ∈ mt T A v, (Al T x v w).indicator (1 : E → ℝ) p := fun A _ =>
    Finset.sum_nonneg fun w _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  split_ifs with h
  swap
  · exact Finset.sum_nonneg nn
  obtain ⟨⟨A, hA, vA, o⟩, B, hB, vB, w, wB, wC, wv, sw⟩ := h
  have AB : A ≠ B := fun e => wv (o w (e ▸ wB) wC)
  refine le_trans ?_ (Finset.single_le_sum nn (mem_through.2 ⟨hB, vB⟩))
  refine le_trans ?_ (Finset.single_le_sum (fun w _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) (mem_mt.2 ⟨wv, wB, sw⟩))
  refine (Set.indicator_of_mem ?_ (1 : E → ℝ)).ge
  refine ⟨⟨mem_cands.1 hv, mem_cands.1 wC⟩, ?_⟩
  rintro ⟨D, hD, vD, wD, z, zD, zv, cz⟩
  have DB : D ≠ B := fun e => wD (e ▸ wB)
  have DA : D ≠ A := fun e => zv (o z (e ▸ zD) (mem_cands.2 cz))
  have := (Finset.card_le_card (show ({A, B, D} : Finset (Finset V)) ⊆ through T v from fun X hX => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl <;> exact mem_through.2 ⟨by assumption, by assumption⟩)).trans hF
  rw [Finset.card_eq_three.2 ⟨A, B, D, AB, DA.symm, DB.symm, rfl⟩] at this
  omega

lemma charges_shared {p : E} {v : V} (hv : v ∈ cands x p) (hs : Shared T v) : (charges G T (cands x p) v : ℝ) ≤ shG G T x v p := by
  unfold charges shG
  by_cases h3 : 3 ≤ mult T v
  swap
  · rw [ite_eq_right h3, ite_eq_right h3]; exact charges_two hv hs (by unfold mult at h3; omega)
  rw [ite_eq_left h3, ite_eq_left h3]
  unfold shH
  push_cast
  rw [rivals_eq hv]
  refine add_le_add le_rfl ?_
  have e : ∀ w, (Pr x v w).indicator (1 : E → ℝ) p = if w ∈ cands x p then 1 else 0 := fun w => by
    rw [Set.indicator_apply]
    simp only [Pr, Set.mem_ofPred_eq, mem_cands.1 hv, true_and, Pi.one_apply, mem_cands]
  simp only [e]
  have sub : (Finset.univ.filter fun w => w ∈ cands x p ∧ w ≠ v ∧ Shared T w ∧ ∃ A ∈ T, v ∈ A ∧ w ∈ A) ⊆
      (through T v).biUnion fun A => (mt T A v).filter (· ∈ cands x p) := fun w hw => by
    obtain ⟨-, c, n, s, A, hA, vA, wA⟩ := Finset.mem_filter.1 hw
    exact Finset.mem_biUnion.2 ⟨A, mem_through.2 ⟨hA, vA⟩, Finset.mem_filter.2 ⟨mem_mt.2 ⟨n, wA, s⟩, c⟩⟩
  have := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  refine (Nat.cast_le (α := ℝ)).2 this |>.trans (le_of_eq ?_)
  push_cast
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.card_filter]; push_cast; rfl

lemma charges_private {p : E} {v : V} (hv : v ∈ cands x p) (hc : Covered T v) (hs : ¬Shared T v) :
    (charges G T (cands x p) v : ℝ) ≤ prF G T x v p := by
  have : ¬3 ≤ mult T v := fun h => hs (shared_iff.2 (by unfold mult at h; omega))
  unfold charges; rw [ite_eq_right this]; exact charge_private hv hc hs

lemma shG_out {p : E} {v : V} (hv : v ∉ cands x p) : 0 ≤ shG G T x v p := by
  unfold shG
  split_ifs
  · exact add_nonneg (Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  · exact (nonneg_out hv).1

section
variable (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t)
include hx hT

omit [Fintype V] in
/-- Two orthogonal rays, one of them in a base without the other, are both candidates with probability `h₀`. -/
lemma pair_mean {v u : V} {B : Finset V} (hB : B ∈ T) (vB : v ∈ B) (uB : u ∉ B) (a : G.Adj v u) : dir.real (Pr x v u) = TwoAverages.h0 := by
  obtain ⟨b, c, eB, bv, cv, bc, fr⟩ := mates (rays_of hx) (basesOf hx hT) hB vB
  obtain ⟨t, -, ht⟩ := TwoAverages.mark_angle fr (nx_norm hx.ne_zero u) (nx_zero (hx.orth _ _ a))
    (mate_ne hx hT hB vB uB a (by rw [eB]; simp) bv) (mate_ne hx hT hB vB uB a (by rw [eB]; simp) cv)
  rw [← TwoAverages.pair_h0 fr t]
  congr 1; ext p
  have : Cand p (nx x u) ↔ Cand p (at' (nx x b) (nx x c) t) := by
    unfold TwoAverages.Cand
    rcases ht with h | h <;> rw [h]
    rw [inner_neg_right, neg_sq]
  simp only [Pr, Set.mem_ofPred_eq, this]

/-- **A shared ray**: its mean candidate cost. -/
lemma mean_shG {v : V} (hL : FlatBudget.Linear T) (hs : Shared T v) : Integrable (shG G T x v) dir ∧
    10 ^ 7 / 2 * ∫ p, shG G T x v p ∂dir ≤ candCost (mult T v) (zz T v) (ex G T v) := by
  have hh := (abs_le.1 TwoAverages.h0_num).2
  have p1 : (0:ℝ) ≤ ex G T v := Nat.cast_nonneg _
  have p2 : (0:ℝ) ≤ zz T v := Nat.cast_nonneg _
  have two : 2 ≤ mult T v := shared_iff.1 hs
  by_cases h3 : 3 ≤ mult T v
  swap
  · have e : shG G T x v = shF G T x v := by funext p; unfold shG; rw [ite_eq_right h3]
    obtain ⟨i, m⟩ := mean_shared hx hT hL hs
    rw [e]
    refine ⟨i, ?_⟩
    rw [← SharedOnce.card_ext] at m
    change _ ≤ (ex G T v : ℝ) * _ + (zz T v : ℝ) * _ at m
    unfold candCost
    rw [ite_eq_left (by omega)]
    have := mul_le_mul_of_nonneg_left hh p1
    norm_num at this m ⊢
    linarith
  have e : shG G T x v = shH G T x v := by funext p; unfold shG; rw [ite_eq_left h3]
  rw [e]
  have i1 := integrable_finsetSum (μ := dir) (ext G T v) fun u _ => ind (mPr (x := x) v u)
  have i2 := fun A => integrable_finsetSum (μ := dir) (mt T A v) fun w _ => ind (mPr (x := x) v w)
  have i3 := integrable_finsetSum (μ := dir) (through T v) fun A _ => i2 A
  refine ⟨i1.add i3, ?_⟩
  have hc : Covered T v := covered_iff.2 (by unfold mult at two; omega)
  have e : ∫ p, shH G T x v p ∂dir = (ex G T v : ℝ) * TwoAverages.h0 + (zz T v : ℝ) * TwoAverages.h0 := by
    unfold shH
    rw [integral_add i1 i3, integral_finsetSum _ fun u _ => ind (mPr v u), integral_finsetSum _ fun A _ => i2 A]
    congr 1
    · rw [Finset.sum_congr rfl fun u hu => (integral_indicator_one (mPr v u)).trans (SharedOnce.pr_mean hx hT hc hu), Finset.sum_const, nsmul_eq_mul]; rfl
    · unfold zz
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun A hA => ?_
      obtain ⟨AT, vA⟩ := mem_through.1 hA
      rw [integral_finsetSum _ fun w _ => ind (mPr v w), Finset.sum_congr rfl fun w hw => (integral_indicator_one (mPr v w)).trans ?_, Finset.sum_const,
        nsmul_eq_mul]
      · rfl
      obtain ⟨wv, wA, -⟩ := mem_mt.1 hw
      obtain ⟨B, hB, BA⟩ := Finset.exists_mem_ne (show 1 < (through T v).card from two) A
      obtain ⟨BT, vB⟩ := mem_through.1 hB
      exact pair_mean hx hT BT vB (fun h => BA (hL.eq BT AT wv h vB wA vA)) ((hT A AT).isClique vA wA wv.symm)
  rw [e]
  unfold candCost
  rw [ite_eq_right (by omega)]
  have a := mul_le_mul_of_nonneg_left hh p1
  have b := mul_le_mul_of_nonneg_left hh p2
  norm_num at a b ⊢
  linarith

/-- The charges at one direction. -/
lemma charge_point (unc : GraphUncolourable G T) {p : E}
    (hp : ∀ u v : {v // v ∈ T.biUnion id}, (orthGraph x).Adj u.1 v.1 → ⟪p, nx x u⟫_ℝ ^ 2 ≠ ⟪p, nx x v⟫_ℝ ^ 2) :
    0 ≤ ∑ v with Shared T v, shG G T x v p + ∑ v with Covered T v ∧ ¬Shared T v, prF G T x v p ∧
    ((∀ R ∈ OddCycles.oddRings T, p ∉ OddCycles.keep x R) →
      2 ≤ ∑ v with Shared T v, shG G T x v p + ∑ v with Covered T v ∧ ¬Shared T v, prF G T x v p) := by
  have hr := rays_of hx
  have hB := basesOf hx hT
  have mem : ∀ {A v}, A ∈ T → v ∈ A → v ∈ T.biUnion id := fun hA hv => Finset.mem_biUnion.2 ⟨_, hA, hv⟩
  have hC : ∀ t ∈ T, (t ∩ cands x p).card = 1 ∨ (t ∩ cands x p).card = 2 := by
    intro A hA
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < A.card by rw [(hT A hA).card_eq]; norm_num)
    obtain ⟨b, c, eA, bv, cv, bc, fr⟩ := mates hr hB hA hv
    have s := SharedWinner.norm_sq' fr p
    have hb : b ∈ A := by rw [eA]; simp
    have hc : c ∈ A := by rw [eA]; simp
    have t1 := hp ⟨v, mem hA hv⟩ ⟨b, mem hA hb⟩ ((hB A hA).isClique hv hb bv.symm)
    have le : (A ∩ cands x p).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans (hT A hA).card_eq.le
    have ne0 : (A ∩ cands x p).card ≠ 0 := by
      intro h
      have h := Finset.eq_empty_iff_forall_notMem.1 (Finset.card_eq_zero.1 h)
      have g : ∀ z ∈ A, 3 * ⟪p, nx x z⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 := fun z hz => not_lt.1 fun k => h z (Finset.mem_inter.2 ⟨hz, mem_cands.2 k⟩)
      have h1 := g v hv; have h2 := g b hb; have h3 := g c hc
      exact t1 (by linarith)
    have ne3 : (A ∩ cands x p).card ≠ 3 := by
      intro h
      have e := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : A ∩ cands x p ⊆ A) (by rw [h, (hT A hA).card_eq])
      have g : ∀ z ∈ A, ‖p‖ ^ 2 < 3 * ⟪p, nx x z⟫_ℝ ^ 2 := fun z hz => mem_cands.1 (Finset.mem_inter.1 (e ▸ hz)).2
      have h1 := g v hv; have h2 := g b hb; have h3 := g c hc
      linarith
    omega
  have le : ((∑ v ∈ cands x p with Covered T v, charges G T (cands x p) v : ℕ) : ℝ) ≤
      ∑ v with Shared T v, shG G T x v p + ∑ v with Covered T v ∧ ¬Shared T v, prF G T x v p := by
    have h := sum_covered (T := T) fun v => if v ∈ cands x p then (charges G T (cands x p) v : ℝ) else 0
    rw [← Finset.sum_filter, Finset.filter_filter] at h
    have e : ((∑ v ∈ cands x p with Covered T v, charges G T (cands x p) v : ℕ) : ℝ) =
        ∑ v with Covered T v ∧ v ∈ cands x p, (charges G T (cands x p) v : ℝ) := by
      push_cast
      exact Finset.sum_congr (by ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto) fun _ _ => rfl
    rw [e, h]
    refine add_le_add (Finset.sum_le_sum fun v hv => ?_) (Finset.sum_le_sum fun v hv => ?_)
    · split_ifs with c
      · exact charges_shared c (Finset.mem_filter.1 hv).2
      · exact shG_out c
    · split_ifs with c
      · exact charges_private c (Finset.mem_filter.1 hv).2.1 (Finset.mem_filter.1 hv).2.2
      · exact (nonneg_out c).2
  refine ⟨(Nat.cast_nonneg _).trans le, fun out => le_trans ?_ le⟩
  have := branching G T (cands x p) (fun t ht => (hT t ht).isClique) (linear_of_embedding hx hT) hC (fun k B v hB => by
    by_contra hc
    push Not at hc
    have : NeZero k := ⟨by have := hB.one_lt; omega⟩
    refine out (Finset.univ.image v) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun u hu => ?_, k, B, v, hB, fun u => by simp [eq_comm]⟩)
      fun u hu => ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
      exact mem (hB.mem i) (hB.left i)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
      exact mem_cands.1 (hc i)) unc
  exact_mod_cast this

/-- The mean of the second experiment. -/
theorem second (unc : GraphUncolourable G T) :
    2 - 2 * 0.014509 * (OddCycles.oddRings T).card ≤
      ∑ v with Shared T v, ∫ p, shG G T x v p ∂dir + ∑ v with Covered T v ∧ ¬Shared T v, ∫ p, prF G T x v p ∂dir := by
  have hr := rays_of hx
  have hB := basesOf hx hT
  have hL := linear_of_embedding hx hT
  have i1 := fun v (hv : v ∈ Finset.univ.filter (Shared T)) => (mean_shG hx hT hL (Finset.mem_filter.1 hv).2).1
  have i2 := fun v (hv : v ∈ Finset.univ.filter fun v => Covered T v ∧ ¬Shared T v) =>
    (mean_private hx hT (Finset.mem_filter.1 hv).2.1 (Finset.mem_filter.1 hv).2.2).1
  rw [← integral_finsetSum _ i1, ← integral_finsetSum _ i2, ← integral_add (integrable_finsetSum _ i1) (integrable_finsetSum _ i2)]
  have c : ∫ p, (2 - ∑ R ∈ OddCycles.oddRings T, 2 * (OddCycles.keep x R).indicator (1 : E → ℝ) p) ∂dir =
      2 - ∑ R ∈ OddCycles.oddRings T, 2 * dir.real (OddCycles.keep x R) := by
    rw [integral_sub (integrable_const _) (integrable_finsetSum _ fun R _ => (ind (OddCycles.measurable_keep R)).const_mul 2),
      integral_finsetSum _ fun R _ => (ind (OddCycles.measurable_keep R)).const_mul 2]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun R _ => ?_
      rw [integral_const_mul, integral_indicator_one (OddCycles.measurable_keep R)]
  have low : 2 - 2 * 0.014509 * ((OddCycles.oddRings T).card : ℝ) ≤ 2 - ∑ R ∈ OddCycles.oddRings T, 2 * dir.real (OddCycles.keep x R) := by
    have := Finset.sum_le_card_nsmul (OddCycles.oddRings T) (fun R => 2 * dir.real (OddCycles.keep x R)) (2 * 0.014509) fun R hR => by
      have := OddCycles.keep_le hr hB hR; have := OddCycles.share_num.1; linarith
    rw [nsmul_eq_mul] at this
    linarith
  refine low.trans ?_
  rw [← c]
  refine integral_mono_ae ((integrable_const _).sub (integrable_finsetSum _ fun R _ => (ind (OddCycles.measurable_keep R)).const_mul 2))
    ((integrable_finsetSum _ i1).add (integrable_finsetSum _ i2)) ?_
  filter_upwards [TwoAverages.no_ties hr] with p hp
  obtain ⟨h1, h2⟩ := charge_point hx hT unc hp
  have pos : ∀ R ∈ OddCycles.oddRings T, 0 ≤ 2 * (OddCycles.keep x R).indicator (1 : E → ℝ) p := fun R _ =>
    mul_nonneg zero_le_two (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  by_cases h : ∀ R ∈ OddCycles.oddRings T, p ∉ OddCycles.keep x R
  · exact (sub_le_self _ (Finset.sum_nonneg pos)).trans (h2 h)
  · push Not at h
    obtain ⟨R, hR, hp⟩ := h
    have := Finset.single_le_sum pos hR
    rw [Set.indicator_of_mem hp] at this
    simp only [Pi.one_apply] at this
    refine le_trans ?_ h1
    linarith

end

/-! ### The two experiments together -/

open SinksCandidates (StarS cc payJ star_sub cover_sink baseJ sum_payJ private_sum)
open ReflectedRepairs (mass mass_mono need priv Star pOne surplus)

section
variable (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (unc : GraphUncolourable G T)
include hx hT unc

/-- `N` is any amount that the shared rays pay for the private ones, `Q` what the private rays pay. -/
theorem joint_core {C : V → ℝ} {N Q : ℝ} (h1 : ∑ v ∈ priv T, (17 * mass (StarS G T x v) + 8 * cc G T x v) ≤ Q + 17 * N)
    (h2 : ∑ v with Shared T v, mass (StarS G T x v) + N ≤ ∑ v with Shared T v, C v) :
    25 * 10 ^ 7 ≤ Q + ∑ v with Shared T v, (17 * C v + 8 * candCost (mult T v) (zz T v) (ex G T v)) + 25 * 46429 * (OddCycles.oddRings T).card := by
  have hP := pos_of hx
  have hL := linear_of_embedding hx hT
  have h := cover_sink hP hT unc
  have h' : (10 : ℝ) ^ 7 ≤ ∑ v with Covered T v, mass (StarS G T x v) := by
    unfold mass; rw [← Finset.mul_sum]; linarith
  rw [ReflectedRepairs.sum_split] at h'
  have d := second hx hT unc
  have ep : (Finset.univ.filter fun v => Covered T v ∧ ¬Shared T v) = priv T := by ext v; simp [priv]
  rw [ep] at d
  have ec : ∑ v ∈ priv T, cc G T x v = 10 ^ 7 / 2 * ∑ v ∈ priv T, ∫ p, prF G T x v p ∂dir := by
    unfold cc; rw [Finset.mul_sum]
  have p4 : 10 ^ 7 / 2 * ∑ v with Shared T v, ∫ p, shG G T x v p ∂dir ≤ ∑ v with Shared T v, candCost (mult T v) (zz T v) (ex G T v) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v hv => (mean_shG hx hT hL (Finset.mem_filter.1 hv).2).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1 ⊢
  have o0 : (0:ℝ) ≤ (OddCycles.oddRings T).card := Nat.cast_nonneg _
  linarith

/-- With the savings of the private rays; `pt v t` is what the shared ray `v` pays in the base `t`. -/
theorem joint_total {C : V → ℝ} {pt : V → Finset V → ℝ} (hp : ∀ t ∈ T, need G T x t ≤ ∑ v ∈ t with Shared T v, pt v t)
    (hC : ∀ v, Shared T v → mass (Star G T x v) + ∑ s ∈ through T v, pt v s ≤ C v) :
    25 * 10 ^ 7 + 63500 * (surplus G T : ℝ) + 17 * 71000 * pOne G T ≤ 25 * 145450 * ∑ v ∈ priv T, (ex G T v : ℝ) +
      ∑ v with Shared T v, (17 * C v + 8 * candCost (mult T v) (zz T v) (ex G T v)) + 25 * 46429 * (OddCycles.oddRings T).card := by
  have hL := linear_of_embedding hx hT
  have h := joint_core hx hT unc (C := C) (Q := ∑ v ∈ priv T, payJ (ex G T v)) (N := ∑ t ∈ T, need G T x t)
    (by
      rw [ReflectedRepairs.sum_priv, ReflectedRepairs.sum_priv, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun t ht => baseJ hx hT ht)
    (by
      have p3 : ∑ t ∈ T, need G T x t ≤ ∑ v with Shared T v, ∑ s ∈ through T v, pt v s := by
        rw [sum_swap (T := T) (Shared T) pt]
        exact Finset.sum_le_sum hp
      refine (add_le_add le_rfl p3).trans ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v hv => ?_
      have : mass (StarS G T x v) ≤ mass (Star G T x v) := mass_mono (star_sub hT hL v)
      linarith [hC v (Finset.mem_filter.1 hv).2])
  rw [sum_payJ, ← private_sum] at h
  linarith

end

omit [Fintype V] in
lemma rings_cast : (25 * 46429 * (OddCycles.oddRings T).card : ℝ) ≤ 25 * 48530 * (OddCycles.oddCycles T).card := by
  have := OddCycles.rings_le_cycles (T := T)
  exact_mod_cast (by omega : 25 * 46429 * (OddCycles.oddRings T).card ≤ 25 * 48530 * (OddCycles.oddCycles T).card)

/-- **(2) of 046f without savings.** -/
theorem joint_raw : JointRaw := by
  intro V _ x G T hx hT unc
  have hP := pos_of hx
  have hL := linear_of_embedding hx hT
  have sub : ∀ v, mass (StarS G T x v) ≤ mass (Lo G T x v) := fun v => mass_mono ((star_sub hT hL v).trans fun _ h => h.1)
  have h := joint_core hx hT unc (N := 0) (C := fun v => cost (mult T v) (zz T v) (most T v) (ex G T v))
    (Q := ∑ v ∈ priv T, (25 * 145450 * (ex G T v : ℝ) - 63500 * ((ex G T v - 2 : ℕ) : ℝ)))
    (by
      rw [mul_zero, add_zero]
      refine Finset.sum_le_sum fun v hv => ?_
      have := SinksCandidates.cost3 hx hT (x := x) (ReflectedRepairs.mem_priv.1 hv)
      change _ ≤ 25 * (145450 * (ex G T v : ℝ) - 2540 * ((ex G T v - 2 : ℕ) : ℝ)) at this
      linarith [sub v])
    (by
      rw [add_zero]
      exact Finset.sum_le_sum fun v hv => (sub v).trans (lo_cost hP hT hL (Finset.mem_filter.1 hv).2))
  have r := rings_cast (T := T)
  have s : (surplus G T : ℝ) = ∑ v ∈ priv T, ((ex G T v - 2 : ℕ) : ℝ) := by unfold ReflectedRepairs.surplus; push_cast; rfl
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← s] at h
  linarith

/-- **(2) of 046f with the saving (3).** -/
theorem joint_paid : JointPaid := by
  intro V _ x G T hx hT unc
  have hP := pos_of hx
  have hL := linear_of_embedding hx hT
  have h := joint_total hx hT unc (C := price G T) (pt := fun _ s => need G T x s / 2) (fun t ht => ReflectedRepairs.need_two hT ht)
    fun v hv => shared_pay hP hT hL
      (fun h => by unfold price; rw [ite_eq_right h]; linarith [lo_cost hP hT hL hv])
      (fun h => by unfold price; rw [ite_eq_left h])
  have r := rings_cast (T := T)
  unfold price at h
  linarith

/-- **(2) of 046f with the better distribution.** -/
theorem joint_sharper : JointSharper := by
  intro V _ x G T hx hT unc hA
  have hP := pos_of hx
  have hL := linear_of_embedding hx hT
  have h := joint_total hx hT unc (pt := part G T x) (C := fun v => if mult T v = 2 then
      (ReflectedRepairs.uu (most T v) (zz T v - most T v) (ex G T v) : ℝ) + tenth (most T v) (zz T v - most T v)
    else cost (mult T v) (zz T v) (most T v) (ex G T v) + 35500 * both T v) (fun t ht => part_sum hT ht) fun v hv => by
      by_cases h : mult T v = 2
      · simp only [h, ite_true]; have := two_pays hP hT hL h (hA.2 v h); exact this
      · simp only [h, ite_false]; linarith [high_pays (G := G) hP hT hL h, lo_cost hP hT hL hv]
  have r := rings_cast (T := T)
  linarith

end HighMultiplicity
