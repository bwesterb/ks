import SharedOnce.Cand
import SharedOnce.Win
import OddCycles.Mean
import OddCycles.Local
import OddCycles.Count

/-! # Winners and candidates together: inequality (3) of 045c -/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules
open NoFourfold (Covered Shared through)
open TakeOver PatternRule FlatBudget
open TwoAverages (Cand Both measurable_cand mates K)
open Turns (nx nx_norm nx_zero)
open Polygon (Frame)
open Mates (at')

namespace SharedOnce

/-! ### One mate of one base and the two mates of the other base -/

/-- Three candidates, `a`, `y` and one of `b`, `c`: at least `4 K(π/8)/π`, that is `2 h(π/4)`. -/
lemma both_low {a b c : E} (h : Frame a b c) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ Real.pi / 2) :
    0.064724 ≤ dir.real (TwoAverages.BothA a b c {t}) := by
  have hπ := Real.pi_pos
  have ne : ({t} : Finset ℝ).Nonempty := ⟨t, by simp⟩
  rw [TwoAverages.both_eq h ne, le_div_iff₀ hπ]
  have := OddCycles.LL_ends ne (t := t) (t' := t) (by simp) (by simp) t0 t1 t0 t1
  have m := TwoAverages.K_mid (x := t / 2) (y := (Real.pi / 2 - t) / 2) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  rw [show (t / 2 + (Real.pi / 2 - t) / 2) / 2 = (120 : ℕ) * (TenRequired.hD / 2) by unfold TenRequired.hD; push_cast; ring] at m
  have k := (abs_le.1 (TwoAverages.K_table (show 120 ≤ 240 by norm_num))).1
  have : TwoAverages.kv 120 = 16181031051 / 10 ^ 12 := by
    unfold TwoAverages.kv; rw [show TwoAverages.kT.getD 120 0 = 16181031051 by decide +kernel]; norm_num
  rw [this, neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ hπ] at k
  push_cast at m
  norm_num at k ⊢
  linarith

/-- **The extra half charge**: `a` and `y` are candidates and `b`, `c` are not. -/
lemma alone_le {a b c y : E} (h : Frame a b c) (ny : ‖y‖ = 1) (ha : ⟪a, y⟫_ℝ = 0) (hb : ⟪b, y⟫_ℝ ≠ 0) (hc : ⟪c, y⟫_ℝ ≠ 0) :
    dir.real {p | (Cand p a ∧ Cand p y) ∧ ¬(Cand p b ∨ Cand p c)} ≤ 0.0245926 := by
  obtain ⟨t, ht, e⟩ := TwoAverages.mark_angle h ny ha hb hc
  have cy : ∀ p, Cand p y ↔ Cand p (at' b c t) := fun p => by
    unfold TwoAverages.Cand
    rcases e with e | e <;> rw [e]
    rw [inner_neg_right, neg_sq]
  have low : 0.064724 ≤ dir.real {p | (Cand p a ∧ Cand p y) ∧ (Cand p b ∨ Cand p c)} := by
    rcases ht with ht | ht
    · refine (both_low h ht.1.le ht.2.le).trans (le_of_eq ?_)
      congr 1; ext p
      simp only [TwoAverages.BothA, Set.mem_ofPred_eq, Finset.mem_singleton, exists_eq_left, cy]; tauto
    · have h' : Frame a c (-b) := ⟨h.na, h.nc, by rw [norm_neg]; exact h.nb, h.ac, by rw [inner_neg_right, h.ab, neg_zero],
        by rw [inner_neg_right, real_inner_comm, h.bc, neg_zero]⟩
      refine (both_low h' (t := t - Real.pi / 2) (by linarith [ht.1]) (by linarith [ht.2])).trans (le_of_eq ?_)
      congr 1; ext p
      have e1 : at' c (-b) (t - Real.pi / 2) = at' b c t := by
        unfold at'; rw [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, smul_neg, neg_smul, neg_neg, add_comm]
      have e2 : Cand p (-b) ↔ Cand p b := by unfold TwoAverages.Cand; rw [inner_neg_right, neg_sq]
      simp only [TwoAverages.BothA, Set.mem_ofPred_eq, Finset.mem_singleton, exists_eq_left, cy, e1, e2]; tauto
  have tot : dir.real {p | Cand p a ∧ Cand p y} = TwoAverages.h0 := by
    rw [← TwoAverages.pair_h0 h t]; congr 1; ext p; simp only [Set.mem_ofPred_eq, cy]
  have m : MeasurableSet {p : E | Cand p b ∨ Cand p c} := (measurable_cand b).union (measurable_cand c)
  have s := measureReal_inter_add_sdiff (μ := dir) (s := {p | Cand p a ∧ Cand p y}) m
  rw [tot] at s
  have e1 : {p | Cand p a ∧ Cand p y} ∩ {p | Cand p b ∨ Cand p c} = {p | (Cand p a ∧ Cand p y) ∧ (Cand p b ∨ Cand p c)} := rfl
  have e2 : {p | Cand p a ∧ Cand p y} \ {p | Cand p b ∨ Cand p c} = {p | (Cand p a ∧ Cand p y) ∧ ¬(Cand p b ∨ Cand p c)} := rfl
  rw [e1, e2] at s
  have := (abs_le.1 TwoAverages.h0_num).2
  generalize dir.real {p | (Cand p a ∧ Cand p y) ∧ ¬(Cand p b ∨ Cand p c)} = Y at s ⊢
  norm_num at this low ⊢
  linarith

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

/-- The candidates for `p`. -/
noncomputable def cands (x : V → E) (p : E) : Finset V := {v | Cand p (nx x v)}

lemma mem_cands {p : E} {v : V} : v ∈ cands x p ↔ Cand p (nx x v) := by unfold cands; rw [Finset.mem_filter]; simp

/-- `v` and `u` are candidates. -/
def Pr (x : V → E) (v u : V) : Set E := {p | Cand p (nx x v) ∧ Cand p (nx x u)}

/-- `v` and `w` are candidates, and no other ray of the bases of `v` that miss `w`. -/
def Al (T : Finset (Finset V)) (x : V → E) (v w : V) : Set E :=
  {p | (Cand p (nx x v) ∧ Cand p (nx x w)) ∧ ¬∃ B ∈ T, v ∈ B ∧ w ∉ B ∧ ∃ z ∈ B, z ≠ v ∧ Cand p (nx x z)}

/-- `v`, a mate and an extra neighbour are candidates. -/
def Bo (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (v : V) : Set E :=
  {p | Cand p (nx x v) ∧ (∃ B ∈ T, v ∈ B ∧ ∃ z ∈ B, z ≠ v ∧ Cand p (nx x z)) ∧ ∃ u ∈ ext G T v, Cand p (nx x u)}

/-- An upper bound for twice the charge of a shared ray at `p`. -/
noncomputable def shF (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (v : V) (p : E) : ℝ :=
  ∑ u ∈ ext G T v, (Pr x v u).indicator 1 p + ∑ A ∈ through T v, ∑ w ∈ mt T A v, (Al T x v w).indicator 1 p

/-- Twice the charge of a private ray at `p`. -/
noncomputable def prF (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (v : V) (p : E) : ℝ :=
  ∑ u ∈ ext G T v, (Pr x v u).indicator 1 p - (Bo G T x v).indicator 1 p

omit [Fintype V] in
lemma mPr (v u : V) : MeasurableSet (Pr x v u) := (measurable_cand _).inter (measurable_cand _)

omit [Fintype V] in
lemma mAl (v w : V) : MeasurableSet (Al T x v w) := by
  have e : Al T x v w = Pr x v w \ ⋃ B ∈ T.filter fun B => v ∈ B ∧ w ∉ B, ⋃ z ∈ B.erase v, {p | Cand p (nx x z)} := by
    ext p
    simp only [Al, Pr, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_erase, exists_prop]
    refine and_congr_right fun _ => not_congr (exists_congr fun B => ?_)
    constructor
    · rintro ⟨a, b, c, z, d, e, f⟩; exact ⟨⟨a, b, c⟩, z, ⟨e, d⟩, f⟩
    · rintro ⟨⟨a, b, c⟩, z, ⟨e, d⟩, f⟩; exact ⟨a, b, c, z, d, e, f⟩
  rw [e]
  exact (mPr v w).diff (Finset.measurableSet_biUnion _ fun B _ => Finset.measurableSet_biUnion _ fun z _ => measurable_cand _)

lemma mBo (v : V) : MeasurableSet (Bo G T x v) := by
  have e : Bo G T x v = {p | Cand p (nx x v)} ∩ ((⋃ B ∈ T.filter fun B => v ∈ B, ⋃ z ∈ B.erase v, {p | Cand p (nx x z)}) ∩
      ⋃ u ∈ ext G T v, {p | Cand p (nx x u)}) := by
    ext p
    simp only [Bo, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_erase, exists_prop]
    refine and_congr_right fun _ => and_congr_left fun _ => exists_congr fun B => ?_
    constructor
    · rintro ⟨a, b, z, d, e, f⟩; exact ⟨⟨a, b⟩, z, ⟨e, d⟩, f⟩
    · rintro ⟨⟨a, b⟩, z, ⟨e, d⟩, f⟩; exact ⟨a, b, z, d, e, f⟩
  rw [e]
  exact (measurable_cand _).inter ((Finset.measurableSet_biUnion _ fun B _ => Finset.measurableSet_biUnion _ fun z _ => measurable_cand _).inter
    (Finset.measurableSet_biUnion _ fun u _ => measurable_cand _))

lemma ind {S : Set E} (hS : MeasurableSet S) : Integrable (S.indicator (1 : E → ℝ)) dir := (integrable_const (1:ℝ)).indicator hS

/-- The number of candidate extra neighbours. -/
lemma rivals_eq {p : E} {v : V} (hv : v ∈ cands x p) :
    (rivals G T (cands x p) v : ℝ) = ∑ u ∈ ext G T v, (Pr x v u).indicator (1 : E → ℝ) p := by
  have : ∀ u, (Pr x v u).indicator (1 : E → ℝ) p = if Cand p (nx x u) then 1 else 0 := fun u => by
    rw [Set.indicator_apply]
    simp only [Pr, Set.mem_ofPred_eq, mem_cands.1 hv, true_and, Pi.one_apply]
  simp only [this]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, rivals]
  congr 2; ext u
  simp only [Finset.mem_filter, mem_cands, ext, Finset.mem_univ, true_and]; tauto

lemma charge_shared {p : E} {v : V} (hv : v ∈ cands x p) (hs : Shared T v) (hF : FlatBudget.Flat T) :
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
    rcases hX with rfl | rfl | rfl <;> exact mem_through.2 ⟨by assumption, by assumption⟩)).trans (hF v)
  rw [Finset.card_eq_three.2 ⟨A, B, D, AB, DA.symm, DB.symm, rfl⟩] at this
  omega

lemma charge_private {p : E} {v : V} (hv : v ∈ cands x p) (hc : Covered T v) (hs : ¬Shared T v) :
    (twiceCharge G T (cands x p) v : ℝ) ≤ prF G T x v p := by
  unfold twiceCharge prF
  rw [ite_eq_right hs]
  obtain ⟨A, hA, vA⟩ := hc
  have only : ∀ B ∈ T, v ∈ B → B = A := fun B hB vB => by by_contra n; exact hs ⟨B, hB, A, hA, n, vB, vA⟩
  split_ifs with h
  · obtain ⟨B, hB, vB, o⟩ := h
    rw [rivals_eq hv, Set.indicator_of_notMem, sub_zero]
    rintro ⟨-, ⟨D, hD, vD, z, zD, zv, cz⟩, -⟩
    exact zv (o z ((only D hD vD).trans (only B hB vB).symm ▸ zD) (mem_cands.2 cz))
  · by_cases l : rivals G T (cands x p) v = 0
    · rw [← rivals_eq hv, l, Set.indicator_of_notMem]
      · simp
      rintro ⟨-, -, u, hu, cu⟩
      refine Finset.notMem_empty u ((Finset.card_eq_zero.1 l) ▸ Finset.mem_filter.2 ⟨mem_cands.2 cu, ?_⟩)
      exact (Finset.mem_filter.1 hu).2
    · rw [← rivals_eq hv, Nat.cast_sub (by omega), Nat.cast_one]
      refine sub_le_sub_left ?_ _
      exact Set.indicator_apply_le' (fun _ => le_rfl) fun _ => zero_le_one

lemma nonneg_out {p : E} {v : V} (hv : v ∉ cands x p) : 0 ≤ shF G T x v p ∧ 0 ≤ prF G T x v p := by
  have h : ¬Cand p (nx x v) := fun h => hv (mem_cands.2 h)
  have a : ∑ u ∈ ext G T v, (Pr x v u).indicator (1 : E → ℝ) p = 0 :=
    Finset.sum_eq_zero fun u _ => Set.indicator_of_notMem (fun hh => h hh.1) _
  constructor
  · unfold shF
    rw [a, zero_add]
    exact Finset.sum_nonneg fun A _ => Finset.sum_nonneg fun w _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · unfold prF
    rw [a, Set.indicator_of_notMem fun hh => h hh.1]; simp

/-! ### The means -/

section
variable (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t)
include hx

omit [Fintype V] in
lemma up {u v : V} (h : G.Adj u v) : (orthGraph x).Adj u v := ⟨h.ne, hx.orth u v h⟩

include hT

omit [Fintype V] in
lemma basesOf : Turns.Bases x T := fun t ht =>
  ⟨fun _ hu _ hv n => up hx ((hT t ht).isClique hu hv n), (hT t ht).card_eq⟩

omit [Fintype V] in
/-- A ray outside a base of `v`, orthogonal to `v`, is orthogonal to no mate. -/
lemma mate_ne {A : Finset V} (hA : A ∈ T) {v y : V} (vA : v ∈ A) (yA : y ∉ A) (h : G.Adj v y) {w : V} (wA : w ∈ A) (wv : w ≠ v) :
    ⟪nx x w, nx x y⟫_ℝ ≠ 0 := by
  have hr := rays_of hx
  refine Turns.nx_ne hx.ne_zero fun e => wv ?_
  refine TwoAverages.separate_of_rays hr (basesOf hx hT) A hA y yA w wA v vA ⟨fun h => yA (h ▸ wA), ?_⟩ (up hx h).symm
  rw [real_inner_comm]; exact e

lemma pr_mean {v u : V} (hc : Covered T v) (hu : u ∈ ext G T v) : dir.real (Pr x v u) = TwoAverages.h0 := by
  obtain ⟨A, hA, vA⟩ := hc
  have hr := rays_of hx
  obtain ⟨⟨a, e⟩, -, -⟩ := mem_ext.1 hu
  obtain ⟨b, c, eA, bv, cv, bc, fr⟩ := mates hr (basesOf hx hT) hA vA
  obtain ⟨t, -, ht⟩ := TwoAverages.mark_angle fr (nx_norm hx.ne_zero u) (nx_zero (hx.orth _ _ a))
    (mate_ne hx hT hA vA (e A hA vA) a (by rw [eA]; simp) bv) (mate_ne hx hT hA vA (e A hA vA) a (by rw [eA]; simp) cv)
  rw [← TwoAverages.pair_h0 fr t]
  congr 1; ext p
  have : Cand p (nx x u) ↔ Cand p (at' (nx x b) (nx x c) t) := by
    unfold TwoAverages.Cand
    rcases ht with h | h <;> rw [h]
    rw [inner_neg_right, neg_sq]
  simp only [Pr, Set.mem_ofPred_eq, this]

omit [Fintype V] in
lemma al_mean {v w : V} {A : Finset V} (hL : FlatBudget.Linear T) (hs : Shared T v) (hA : A ∈ T) (vA : v ∈ A) (wA : w ∈ A) (wv : w ≠ v) :
    dir.real (Al T x v w) ≤ 0.0245926 := by
  have hr := rays_of hx
  obtain ⟨B, hB, vB, BA⟩ : ∃ B ∈ T, v ∈ B ∧ B ≠ A := by
    obtain ⟨s, h1, t, h2, st, vs, vt⟩ := hs
    by_cases e : s = A
    · exact ⟨t, h2, vt, fun e' => st (e.trans e'.symm)⟩
    · exact ⟨s, h1, vs, e⟩
  have wB : w ∉ B := fun h => BA (hL.eq hB hA wv h vB wA vA)
  have adj : G.Adj v w := (hT A hA).isClique vA wA wv.symm
  obtain ⟨b, c, eB, bv, cv, bc, fr⟩ := mates hr (basesOf hx hT) hB vB
  have hb : b ∈ B := by rw [eB]; simp
  have hc : c ∈ B := by rw [eB]; simp
  refine (measureReal_mono ?_).trans (alone_le fr (nx_norm hx.ne_zero w) (nx_zero (hx.orth _ _ adj))
    (mate_ne hx hT hB vB wB adj hb bv) (mate_ne hx hT hB vB wB adj hc cv))
  rintro p ⟨h1, h2⟩
  refine ⟨h1, fun h => h2 ?_⟩
  rcases h with h | h
  · exact ⟨B, hB, vB, wB, b, hb, bv, h⟩
  · exact ⟨B, hB, vB, wB, c, hc, cv, h⟩

/-- **A shared ray.** -/
lemma mean_shared {v : V} (hL : FlatBudget.Linear T) (hs : Shared T v) : Integrable (shF G T x v) dir ∧
    ∫ p, shF G T x v p ∂dir ≤ ends G T v * TwoAverages.h0 + Z T v * 0.0245926 := by
  have i1 := integrable_finsetSum (μ := dir) (ext G T v) fun u _ => ind (mPr (x := x) v u)
  have i2 := fun A => integrable_finsetSum (μ := dir) (mt T A v) fun w _ => ind (mAl (T := T) (x := x) v w)
  have i3 := integrable_finsetSum (μ := dir) (through T v) fun A _ => i2 A
  refine ⟨i1.add i3, ?_⟩
  have hc : Covered T v := covered_iff.2 (by have := shared_iff.1 hs; omega)
  have e : ∫ p, shF G T x v p ∂dir = ∑ u ∈ ext G T v, dir.real (Pr x v u) + ∑ A ∈ through T v, ∑ w ∈ mt T A v, dir.real (Al T x v w) := by
    unfold shF
    rw [integral_add i1 i3, integral_finsetSum _ fun u _ => ind (mPr v u), integral_finsetSum _ fun A _ => i2 A]
    congr 1
    · exact Finset.sum_congr rfl fun u _ => integral_indicator_one (mPr v u)
    · refine Finset.sum_congr rfl fun A _ => ?_
      rw [integral_finsetSum _ fun w _ => ind (mAl v w)]
      exact Finset.sum_congr rfl fun w _ => integral_indicator_one (mAl v w)
  rw [e, Finset.sum_congr rfl fun u hu => pr_mean hx hT hc hu, Finset.sum_const, nsmul_eq_mul, card_ext]
  refine add_le_add le_rfl ?_
  unfold Z
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun A hA => ?_
  obtain ⟨AT, vA⟩ := mem_through.1 hA
  refine (Finset.sum_le_card_nsmul _ _ 0.0245926 fun w hw => ?_).trans_eq (by rw [nsmul_eq_mul])
  obtain ⟨wv, wA, -⟩ := mem_mt.1 hw
  exact al_mean hx hT hL hs AT vA wA wv

/-- **A private ray**: the local bound of 045b. -/
lemma mean_private {v : V} (hc : Covered T v) (hs : ¬Shared T v) : Integrable (prF G T x v) dir ∧
    17 * dir.real (Lo G T x v) + 4 * ∫ p, prF G T x v p ∂dir ≤ OddCycles.al17 (ends G T v) := by
  have i1 := integrable_finsetSum (μ := dir) (ext G T v) fun u _ => ind (mPr (x := x) v u)
  refine ⟨i1.sub (ind (mBo v)), ?_⟩
  have e : ∫ p, prF G T x v p ∂dir = ends G T v * TwoAverages.h0 - dir.real (Bo G T x v) := by
    unfold prF
    rw [integral_sub i1 (ind (mBo v)), integral_finsetSum _ fun u _ => ind (mPr v u), integral_indicator_one (mBo v),
      Finset.sum_congr rfl fun u _ => integral_indicator_one (mPr v u), Finset.sum_congr rfl fun u hu => pr_mean hx hT hc hu,
      Finset.sum_const, nsmul_eq_mul, card_ext]
  rw [e]
  obtain ⟨A, hA, vA⟩ := hc
  have only : ∀ B ∈ T, v ∈ B → B = A := fun B hB vB => by by_contra n; exact hs ⟨B, hB, A, hA, n, vB, vA⟩
  have hr := rays_of hx
  obtain ⟨b, c, eA, bv, cv, bc, fr⟩ := mates hr (basesOf hx hT) hA vA
  have hb : b ∈ A := by rw [eA]; simp
  have hc : c ∈ A := by rw [eA]; simp
  have L := OddCycles.localBound (Y := (ext G T v).image (nx x)) (m := ends G T v) fr
    (by rw [← card_ext]; exact Finset.card_image_le)
    (fun z hz => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨⟨a, e⟩, -, -⟩ := mem_ext.1 hy
      exact ⟨nx_norm hx.ne_zero y, nx_zero (hx.orth _ _ a), mate_ne hx hT hA vA (e A hA vA) a hb bv, mate_ne hx hT hA vA (e A hA vA) a hc cv⟩)
    (fun z hz w hw ne e => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hw
      exact ne (by rw [TwoAverages.nx_inj hr (Or.inr e)]))
  have sh : ∀ p u, share p (x u) = ⟪p, nx x u⟫_ℝ ^ 2 := fun p u => by
    unfold share nx; rw [real_inner_smul_right, mul_pow, inv_pow]; ring
  have s1 : Lo G T x v ⊆ TwoAverages.Beaten (nx x v) (nx x b) (nx x c) ((ext G T v).image (nx x)) := by
    rintro p ⟨t, ht, w, u, hu, l⟩
    obtain ⟨tT, vt⟩ := mem_through.1 ht
    obtain rfl := only t tT vt
    have w1 := w b hb bv
    have w2 := w c hc cv
    have hu := (counts_mem hT (linear_of_embedding hx hT) ht).1 hu
    have e : (through T v).erase t = ∅ := by
      rw [shared_iff] at hs
      exact Finset.card_eq_zero.1 (by rw [Finset.card_erase_of_mem ht]; omega)
    rw [e, blk, Finset.biUnion_empty, Finset.union_empty] at hu
    rw [sh, sh] at w1 w2 l
    exact ⟨w1, w2, _, Finset.mem_image_of_mem _ hu, l⟩
  have s2 : TwoAverages.Both (nx x v) (nx x b) (nx x c) ((ext G T v).image (nx x)) = Bo G T x v := by
    ext p
    simp only [TwoAverages.Both, Bo, Set.mem_ofPred_eq, Finset.exists_mem_image]
    refine and_congr_right fun _ => and_congr_left fun _ => ⟨?_, ?_⟩
    · rintro (h | h)
      · exact ⟨A, hA, vA, b, hb, bv, h⟩
      · exact ⟨A, hA, vA, c, hc, cv, h⟩
    · rintro ⟨B, hB, vB, z, zB, zv, h⟩
      rw [only B hB vB, eA] at zB
      simp only [Finset.mem_insert, Finset.mem_singleton] at zB
      rcases zB with rfl | rfl | rfl
      · exact absurd rfl zv
      · exact Or.inl h
      · exact Or.inr h
  rw [s2] at L
  have := measureReal_mono s1 (μ := dir)
  linarith

/-- The charges at one direction. -/
lemma charge_point (hF : FlatBudget.Flat T) (unc : GraphUncolourable G T) {p : E}
    (hp : ∀ u v : {v // v ∈ T.biUnion id}, (orthGraph x).Adj u.1 v.1 → ⟪p, nx x u⟫_ℝ ^ 2 ≠ ⟪p, nx x v⟫_ℝ ^ 2) :
    0 ≤ ∑ v with Shared T v, shF G T x v p + ∑ v with Covered T v ∧ ¬Shared T v, prF G T x v p ∧
    ((∀ R ∈ OddCycles.oddRings T, p ∉ OddCycles.keep x R) →
      2 ≤ ∑ v with Shared T v, shF G T x v p + ∑ v with Covered T v ∧ ¬Shared T v, prF G T x v p) := by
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
  have le : ((∑ v ∈ cands x p with Covered T v, twiceCharge G T (cands x p) v : ℕ) : ℝ) ≤
      ∑ v with Shared T v, shF G T x v p + ∑ v with Covered T v ∧ ¬Shared T v, prF G T x v p := by
    have h := sum_covered (T := T) fun v => if v ∈ cands x p then (twiceCharge G T (cands x p) v : ℝ) else 0
    rw [← Finset.sum_filter, Finset.filter_filter] at h
    have e : ((∑ v ∈ cands x p with Covered T v, twiceCharge G T (cands x p) v : ℕ) : ℝ) =
        ∑ v with Covered T v ∧ v ∈ cands x p, (twiceCharge G T (cands x p) v : ℝ) := by
      push_cast
      exact Finset.sum_congr (by ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto) fun _ _ => rfl
    rw [e, h]
    refine add_le_add (Finset.sum_le_sum fun v hv => ?_) (Finset.sum_le_sum fun v hv => ?_)
    · split_ifs with c
      · exact charge_shared c (Finset.mem_filter.1 hv).2 hF
      · exact (nonneg_out c).1
    · split_ifs with c
      · exact charge_private c (Finset.mem_filter.1 hv).2.1 (Finset.mem_filter.1 hv).2.2
      · exact (nonneg_out c).2
  refine ⟨(Nat.cast_nonneg _).trans le, fun out => le_trans ?_ le⟩
  have := charge G T (cands x p) (fun t ht => (hT t ht).isClique) (linear_of_embedding hx hT) hF hC (fun k B v hB => by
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
theorem second (hF : FlatBudget.Flat T) (unc : GraphUncolourable G T) :
    2 - 2 * 0.014509 * (OddCycles.oddRings T).card ≤
      ∑ v with Shared T v, ∫ p, shF G T x v p ∂dir + ∑ v with Covered T v ∧ ¬Shared T v, ∫ p, prF G T x v p ∂dir := by
  have hr := rays_of hx
  have hB := basesOf hx hT
  have hL := linear_of_embedding hx hT
  have i1 := fun v (hv : v ∈ Finset.univ.filter (Shared T)) => (mean_shared hx hT hL (Finset.mem_filter.1 hv).2).1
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
  obtain ⟨h1, h2⟩ := charge_point hx hT hF unc hp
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

/-- **Inequality (3)**, with the number that is proved. -/
theorem candidateSharper : CandidateInequalitySharper := by
  intro V _ x G T hx hT hF unc
  have hP := pos_of hx
  have hL := linear_of_embedding hx hT
  have c := cover hP hT unc
  rw [sum_covered] at c
  have d := second hx hT hF unc
  have a := Finset.sum_le_sum fun v (hv : v ∈ Finset.univ.filter (Shared T)) =>
    add_le_add (mul_le_mul_of_nonneg_left (cost_shared' hP hT hL hF (Finset.mem_filter.1 hv).2) (show (0:ℝ) ≤ 17 by norm_num))
      (mul_le_mul_of_nonneg_left (mean_shared hx hT hL (Finset.mem_filter.1 hv).2).2 (show (0:ℝ) ≤ 4 by norm_num))
  have b := Finset.sum_le_sum fun v (hv : v ∈ Finset.univ.filter fun v => Covered T v ∧ ¬Shared T v) =>
    (mean_private hx hT (Finset.mem_filter.1 hv).2.1 (Finset.mem_filter.1 hv).2.2).2
  have al : ∀ m : ℕ, OddCycles.al17 m = 25 * 145450 / 10 ^ 7 * (m : ℝ) - 25 * 2540 / 10 ^ 7 * ((m - 2 : ℕ) : ℝ) := by
    intro m
    unfold OddCycles.al17
    rcases le_total 2 m with h | h
    · rw [min_eq_left h, Nat.cast_sub h]; push_cast; ring
    · rw [min_eq_right h, Nat.sub_eq_zero_of_le h]; push_cast; ring
  simp only [al] at b
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at a b
  have s1 : (∑ v with Shared T v, (Z T v : ℝ)) = 2 * numPairs T := by exact_mod_cast sum_Z (T := T)
  have s2 : (numEnds G T : ℝ) + ∑ v with Covered T v ∧ ¬Shared T v, (ends G T v : ℝ) = 2 * numExtra G T := by exact_mod_cast split_ends
  have s3 : (∑ v with Shared T v, ((min (ends G T v) (2 - most T v) : ℕ) : ℝ)) ≤ (min (numEnds G T) (room T) : ℕ) := by
    exact_mod_cast min_sum
  have s4 : (numEnds G T : ℝ) = ∑ v with Shared T v, (ends G T v : ℝ) := by unfold numEnds; push_cast; rfl
  have s5 : (crowd G T : ℝ) = ∑ v with Covered T v ∧ ¬Shared T v, ((ends G T v - 2 : ℕ) : ℝ) := by unfold crowd; push_cast; rfl
  rw [s1, ← s4] at a
  rw [← s5] at b
  have hh := mul_le_mul_of_nonneg_left (abs_le.1 TwoAverages.h0_num).2 (Nat.cast_nonneg (numEnds G T) : (0:ℝ) ≤ _)
  have w0 : (0:ℝ) ≤ numPairs T := Nat.cast_nonneg _
  have m0 : (0:ℝ) ≤ numEnds G T := Nat.cast_nonneg _
  have t0 : (0:ℝ) ≤ (min (numEnds G T) (room T) : ℕ) := Nat.cast_nonneg _
  have o0 : (0:ℝ) ≤ (OddCycles.oddRings T).card := Nat.cast_nonneg _
  have : (10 ^ 7 + 2540 * crowd G T : ℝ) ≤ 290900 * numExtra G T + 290210 * numPairs T + 103213 * numEnds G T +
      54006 * (min (numEnds G T) (room T) : ℕ) + 46429 * (OddCycles.oddRings T).card := by
    generalize ((min (numEnds G T) (room T) : ℕ) : ℝ) = S at *
    generalize (∑ v with Shared T v, ((min (ends G T v) (2 - most T v) : ℕ) : ℝ)) = S' at *
    norm_num at a b c d hh s2 ⊢
    linarith
  exact_mod_cast this

/-- **Inequality (3).** -/
theorem candidate : CandidateInequality := fun x G T hx hT hF unc => by
  have := candidateSharper x G T hx hT hF unc
  have := OddCycles.rings_le_cycles (T := T)
  omega

end SharedOnce
