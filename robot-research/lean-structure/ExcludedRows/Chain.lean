import ExcludedRows.ChainCharge
import ExcludedRows.Deduct
import TwentyFiveExtra.RingCost

/-!
# Inequality (2) with the chain savings (056t, sections 1 and 2)

`Cut T g x v w`: the event that `v`, `w` are candidates, `v` is the only candidate of its other base, and the leaf `g v w` is no candidate.  `cuts T g x v`: what is saved at the
mark of `v`, as a probability: `g v w` is a candidate too.  `second_chain`: the inequality.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace ExcludedRows

open Classical TriangleRules
open NoFourfold (Covered Shared through)
open TakeOver PatternRule FlatBudget SharedOnce BlockedCandidates
open TwoAverages (Cand measurable_cand)
open Turns (nx nx_norm nx_zero)
open ReflectedRepairs (ex cm OfType)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E} {g : V → V → Option V}

/-- `v` pays for its mark with the mate `w`. -/
def Cut (T : Finset (Finset V)) (g : V → V → Option V) (x : V → E) (v w : V) : Set E := {p | p ∈ Al T x v w ∧ ∀ f, g v w = some f → ¬Cand p (nx x f)}

/-- The probability that the mark at `v` with the mate `w` is saved. -/
noncomputable def cut (T : Finset (Finset V)) (g : V → V → Option V) (x : V → E) (v w : V) : ℝ :=
  match g v w with
  | none => 0
  | some f => dir.real (Al T x v w ∩ {p | Cand p (nx x f)})

noncomputable def cuts (T : Finset (Finset V)) (g : V → V → Option V) (x : V → E) (v : V) : ℝ := ∑ A ∈ through T v, ∑ w ∈ mt T A v, cut T g x v w

/-- Twice the charge of a centre. -/
noncomputable def cF (G : SimpleGraph V) (T : Finset (Finset V)) (g : V → V → Option V) (x : V → E) (v : V) (p : E) : ℝ :=
  (∑ u ∈ ext G T v, (Pr x v u).indicator 1 p + ∑ A ∈ through T v, ∑ w ∈ mt T A v, (Cut T g x v w).indicator 1 p) - offF G T x v p

omit [Fintype V] in
lemma mCut (v w : V) : MeasurableSet (Cut T g x v w) := by
  cases h : g v w with
  | none =>
    have : Cut T g x v w = Al T x v w := by ext p; simp [Cut, h]
    rw [this]; exact mAl v w
  | some f =>
    have : Cut T g x v w = Al T x v w \ {p | Cand p (nx x f)} := by ext p; simp [Cut, h]
    rw [this]; exact (mAl v w).diff (measurable_cand _)

omit [Fintype V] in
lemma real_cut (v w : V) : dir.real (Cut T g x v w) = dir.real (Al T x v w) - cut T g x v w := by
  unfold cut
  cases h : g v w with
  | none =>
    have : Cut T g x v w = Al T x v w := by ext p; simp [Cut, h]
    rw [this]; simp
  | some f =>
    have : Cut T g x v w = Al T x v w \ {p | Cand p (nx x f)} := by ext p; simp [Cut, h]
    rw [this]
    have := measureReal_inter_add_sdiff (μ := dir) (s := Al T x v w) (measurable_cand (nx x f))
    simp only
    linarith

/-- The mark is paid, unless it is chained. -/
lemma mark_cut {p : E} {v : V} (hv : v ∈ cands x p) (hF : Flat T) :
    ((if Marked T (cands x p) v ∧ Joined T (cands x p) v ∧ ¬Chained g (cands x p) v then 1 else 0 : ℕ) : ℝ) ≤
      ∑ A ∈ through T v, ∑ w ∈ mt T A v, (Cut T g x v w).indicator (1 : E → ℝ) p := by
  have nn : ∀ A ∈ through T v, 0 ≤ ∑ w ∈ mt T A v, (Cut T g x v w).indicator (1 : E → ℝ) p := fun A _ =>
    Finset.sum_nonneg fun w _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  split_ifs with h
  swap
  · push_cast; exact Finset.sum_nonneg nn
  obtain ⟨⟨A, hA, vA, o⟩, ⟨B, hB, vB, w, wB, wC, wv, sw⟩, nc⟩ := h
  have AB : A ≠ B := fun e => wv (o w (e ▸ wB) wC)
  push_cast
  refine le_trans ?_ (Finset.single_le_sum nn (mem_through.2 ⟨hB, vB⟩))
  refine le_trans ?_ (Finset.single_le_sum (fun w _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) (mem_mt.2 ⟨wv, wB, sw⟩))
  refine (Set.indicator_of_mem ?_ (1 : E → ℝ)).ge
  refine ⟨⟨⟨mem_cands.1 hv, mem_cands.1 wC⟩, ?_⟩, fun f hf cf => nc ⟨w, f, hf, wC, mem_cands.2 cf⟩⟩
  rintro ⟨D, hD, vD, wD, z, zD, zv, cz⟩
  have DB : D ≠ B := fun e => wD (e ▸ wB)
  have DA : D ≠ A := fun e => zv (o z (e ▸ zD) (mem_cands.2 cz))
  have := (Finset.card_le_card (show ({A, B, D} : Finset (Finset V)) ⊆ through T v from fun X hX => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl <;> exact mem_through.2 ⟨by assumption, by assumption⟩)).trans (hF v)
  rw [Finset.card_eq_three.2 ⟨A, B, D, AB, DA.symm, DB.symm, rfl⟩] at this
  omega

section
variable (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T)
include hx hT hF

/-- **The charge at one direction.** -/
lemma chain_shared {p : E} {v : V} (hv : v ∈ cands x p) (hs : Shared T v) : (chainCharge G T g (cands x p) v : ℝ) ≤ cF G T g x v p := by
  have m := mark_cut (g := g) hv hF
  unfold chainCharge cF
  rw [if_pos hs]
  push_cast at m ⊢
  by_cases o : Out T (cands x p) v
  · have a := off_le hx hT (v := v) p
    rw [if_pos o]; push_cast; linarith
  · have old := drop_shared (G := G) hx hT hF hv hs
    have z : offF G T x v p = 0 := Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun z hz => Set.indicator_of_notMem (fun h => o ?_) _
    · rw [if_neg o, z, rivals_eq hv]; linarith
    · obtain ⟨c, g⟩ := mem_hm hz
      obtain ⟨zv, zA, sz⟩ := mem_mt.1 g
      have A := mem_through.1 (hb_spec c).1
      refine ⟨hv, _, A.1, A.2, z, zA, mem_cands.2 h.1.1.1, zv, ?_⟩
      obtain ⟨B, hB, zB, BA⟩ : ∃ B ∈ T, z ∈ B ∧ B ≠ hb T v := by
        obtain ⟨s, h1, t, h2, st, vs, vt⟩ := sz
        by_cases e : s = hb T v
        · exact ⟨t, h2, vt, fun e' => st (e.trans e'.symm)⟩
        · exact ⟨s, h1, vs, e⟩
      have vB : v ∉ B := fun h => BA ((linear_of_embedding hx hT).eq hB A.1 zv.symm h zB A.2 zA)
      refine ⟨B, hB, zB, fun w wB wC => ?_⟩
      by_contra n
      exact h.1.2 ⟨B, hB, zB, vB, w, wB, n, mem_cands.1 wC⟩

omit hF in
lemma cF_nonneg {p : E} (v : V) (hv : v ∉ cands x p) : 0 ≤ cF G T g x v p := by
  have a := off_le hx hT (v := v) p
  have b : 0 ≤ ∑ A ∈ through T v, ∑ w ∈ mt T A v, (Cut T g x v w).indicator (1 : E → ℝ) p :=
    Finset.sum_nonneg fun A _ => Finset.sum_nonneg fun w _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  unfold cF; linarith

/-- All charges at one direction. -/
lemma chain_point (hg : LeafMap T g) (unc : GraphUncolourable G T) {p : E}
    (hp : ∀ u v : {v // v ∈ T.biUnion id}, (orthGraph x).Adj u.1 v.1 → ⟪p, nx x u⟫_ℝ ^ 2 ≠ ⟪p, nx x v⟫_ℝ ^ 2) :
    0 ≤ ∑ v with Shared T v, cF G T g x v p + ∑ v with Covered T v ∧ ¬Shared T v, prF G T x v p ∧
    ((∀ R ∈ OddCycles.oddRings T, p ∉ OddCycles.keep x R) →
      2 ≤ ∑ v with Shared T v, cF G T g x v p + ∑ v with Covered T v ∧ ¬Shared T v, prF G T x v p) := by
  have hr := rays_of hx
  have hB := basesOf hx hT
  have mem : ∀ {A v}, A ∈ T → v ∈ A → v ∈ T.biUnion id := fun hA hv => Finset.mem_biUnion.2 ⟨_, hA, hv⟩
  have hC : ∀ t ∈ T, (t ∩ cands x p).card = 1 ∨ (t ∩ cands x p).card = 2 := by
    intro A hA
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < A.card by rw [(hT A hA).card_eq]; norm_num)
    obtain ⟨b, c, eA, bv, cv, bc, fr⟩ := TwoAverages.mates hr hB hA hv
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
      have g : ∀ z ∈ A, Cand p (nx x z) := fun z hz => mem_cands.1 (Finset.mem_inter.1 (e ▸ hz)).2
      exact not_three hx hT hA hv hb hc bv.symm cv.symm bc (g v hv) (g b hb) (g c hc)
    omega
  have le : ((∑ v ∈ cands x p with Covered T v, chainCharge G T g (cands x p) v : ℕ) : ℝ) ≤
      ∑ v with Shared T v, cF G T g x v p + ∑ v with Covered T v ∧ ¬Shared T v, prF G T x v p := by
    have h := sum_covered (T := T) fun v => if v ∈ cands x p then (chainCharge G T g (cands x p) v : ℝ) else 0
    rw [← Finset.sum_filter, Finset.filter_filter] at h
    have e : ((∑ v ∈ cands x p with Covered T v, chainCharge G T g (cands x p) v : ℕ) : ℝ) =
        ∑ v with Covered T v ∧ v ∈ cands x p, (chainCharge G T g (cands x p) v : ℝ) := by
      push_cast
      exact Finset.sum_congr (by ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto) fun _ _ => rfl
    rw [e, h]
    refine add_le_add (Finset.sum_le_sum fun v hv => ?_) (Finset.sum_le_sum fun v hv => ?_)
    · split_ifs with c
      · exact chain_shared hx hT hF c (Finset.mem_filter.1 hv).2
      · exact cF_nonneg hx hT v c
    · have hv := (Finset.mem_filter.1 hv).2
      split_ifs with c
      · unfold chainCharge dropCharge; rw [if_neg hv.2, if_neg fun h => hv.2 h.1]; exact charge_private c hv.1 hv.2
      · exact (nonneg_out c).2
  refine ⟨(Nat.cast_nonneg _).trans le, fun out => le_trans ?_ le⟩
  have := charge_chain (g := g) (C := cands x p) hg (fun t ht => (hT t ht).isClique) (linear_of_embedding hx hT) hF hC (fun k B v hB => by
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

omit hF in
/-- The mean of the charge of a centre. -/
lemma cF_mean {v : V} (hs : Shared T v) : Integrable (cF G T g x v) dir ∧ ∫ p, cF G T g x v p ∂dir = ∫ p, dF G T x v p ∂dir - cuts T g x v := by
  have j := fun u z => ind ((mAl (T := T) (x := x) z v).inter (mCd (x := x) u))
  have j1 := fun u => integrable_finsetSum (μ := dir) (hm T v) fun z _ => j u z
  have j2 := integrable_finsetSum (μ := dir) (ext G T v) fun u _ => j1 u
  have i1 := integrable_finsetSum (μ := dir) (ext G T v) fun u _ => ind (mPr (x := x) v u)
  have i2 := fun A => integrable_finsetSum (μ := dir) (mt T A v) fun w _ => ind (mAl (T := T) (x := x) v w)
  have i3 := integrable_finsetSum (μ := dir) (through T v) fun A _ => i2 A
  have k2 := fun A => integrable_finsetSum (μ := dir) (mt T A v) fun w _ => ind (mCut (T := T) (x := x) (g := g) v w)
  have k3 := integrable_finsetSum (μ := dir) (through T v) fun A _ => k2 A
  have s1 : Integrable (fun p => ∑ u ∈ ext G T v, (Pr x v u).indicator (1 : E → ℝ) p + ∑ A ∈ through T v, ∑ w ∈ mt T A v, (Cut T g x v w).indicator (1 : E → ℝ) p) dir := i1.add k3
  have s2 : Integrable (fun p => ∑ u ∈ ext G T v, (Pr x v u).indicator (1 : E → ℝ) p + ∑ A ∈ through T v, ∑ w ∈ mt T A v, (Al T x v w).indicator (1 : E → ℝ) p) dir := i1.add i3
  refine ⟨s1.sub j2, ?_⟩
  unfold cF dF offF shF
  rw [integral_sub s1 j2, integral_sub s2 j2, integral_add i1 k3, integral_add i1 i3]
  have e : ∫ p, ∑ A ∈ through T v, ∑ w ∈ mt T A v, (Cut T g x v w).indicator (1 : E → ℝ) p ∂dir =
      ∫ p, ∑ A ∈ through T v, ∑ w ∈ mt T A v, (Al T x v w).indicator (1 : E → ℝ) p ∂dir - cuts T g x v := by
    unfold cuts
    rw [integral_finsetSum _ fun A _ => k2 A, integral_finsetSum _ fun A _ => i2 A, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [integral_finsetSum _ fun w _ => ind (mCut v w), integral_finsetSum _ fun w _ => ind (mAl v w), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [integral_indicator_one (mCut v w), integral_indicator_one (mAl v w), real_cut]
  rw [e]; ring

lemma cF_int {v : V} (hs : Shared T v) : ∫ p, cF G T g x v p ∂dir = ∫ p, dF G T x v p ∂dir - cuts T g x v := (cF_mean hx hT hs).2

/-- The mean of the second experiment. -/
theorem second_chain_mean (hg : LeafMap T g) (unc : GraphUncolourable G T) : 2 - (2 * 0.00805 * {R ∈ OddCycles.oddRings T | R.card = 5}.card + 2 * 0.014509 * {R ∈ OddCycles.oddRings T | R.card ≠ 5}.card) ≤
    ∑ v with Shared T v, ∫ p, cF G T g x v p ∂dir + ∑ v with Covered T v ∧ ¬Shared T v, ∫ p, prF G T x v p ∂dir := by
  have hr := rays_of hx
  have hB := basesOf hx hT
  have hL := linear_of_embedding hx hT
  have i1 := fun v (hv : v ∈ Finset.univ.filter (Shared T)) => (cF_mean (G := G) (g := g) hx hT (Finset.mem_filter.1 hv).2).1
  have i2 := fun v (hv : v ∈ Finset.univ.filter fun v => Covered T v ∧ ¬Shared T v) =>
    (mean_private (G := G) hx hT (Finset.mem_filter.1 hv).2.1 (Finset.mem_filter.1 hv).2.2).1
  rw [← integral_finsetSum _ i1, ← integral_finsetSum _ i2, ← integral_add (integrable_finsetSum _ i1) (integrable_finsetSum _ i2)]
  have c : ∫ p, (2 - ∑ R ∈ OddCycles.oddRings T, 2 * (OddCycles.keep x R).indicator (1 : E → ℝ) p) ∂dir =
      2 - ∑ R ∈ OddCycles.oddRings T, 2 * dir.real (OddCycles.keep x R) := by
    rw [integral_sub (integrable_const _) (integrable_finsetSum _ fun R _ => (ind (OddCycles.measurable_keep R)).const_mul 2),
      integral_finsetSum _ fun R _ => (ind (OddCycles.measurable_keep R)).const_mul 2]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun R _ => ?_
      rw [integral_const_mul, integral_indicator_one (OddCycles.measurable_keep R)]
  have low : 2 - (2 * 0.00805 * ({R ∈ OddCycles.oddRings T | R.card = 5}.card : ℝ) + 2 * 0.014509 * ({R ∈ OddCycles.oddRings T | R.card ≠ 5}.card : ℝ)) ≤
      2 - ∑ R ∈ OddCycles.oddRings T, 2 * dir.real (OddCycles.keep x R) := by
    have h1 := Finset.sum_le_card_nsmul {R ∈ OddCycles.oddRings T | R.card = 5} (fun R => 2 * dir.real (OddCycles.keep x R)) (2 * 0.00805) fun R hR => by
      have := keep_five hr hB (Finset.mem_filter.1 hR).1 (Finset.mem_filter.1 hR).2; linarith
    have h2 := Finset.sum_le_card_nsmul {R ∈ OddCycles.oddRings T | R.card ≠ 5} (fun R => 2 * dir.real (OddCycles.keep x R)) (2 * 0.014509) fun R hR => by
      have := OddCycles.keep_le hr hB (Finset.mem_filter.1 hR).1; have := OddCycles.share_num.1; linarith
    rw [nsmul_eq_mul] at h1 h2
    rw [← Finset.sum_filter_add_sum_filter_not (OddCycles.oddRings T) fun R => R.card = 5]
    linarith
  refine low.trans ?_
  rw [← c]
  refine integral_mono_ae ((integrable_const _).sub (integrable_finsetSum _ fun R _ => (ind (OddCycles.measurable_keep R)).const_mul 2))
    ((integrable_finsetSum _ i1).add (integrable_finsetSum _ i2)) ?_
  filter_upwards [TwoAverages.no_ties hr] with p hp
  obtain ⟨h1, h2⟩ := chain_point hx hT hF hg unc hp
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

/-- **Inequality (2) with the chain savings and the deductions**: `cuts T g x v` the probabilities that are saved. -/
theorem second_chain (hS : SavingsTable) {B : ℝ} (hB : PairedMarks B) {r : ℕ} (hr : B + 2 * r ≤ 2 * 122963) (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T)
    (unc : GraphUncolourable G T) {a b : V → ℕ} (hab : ∀ v, Shared T v → OfType T v (a v) (b v) ∧ b v ≤ a v) (hm : ∀ v ∈ ReflectedRepairs.priv T, 1 ≤ ex G T v)
    (hm' : ∀ v, Shared T v → a v + b v ≤ 1 → 1 ≤ ex G T v) {D : V → ℝ} (hD : Deduct G T x a b D) (hg : LeafMap T g) :
    25 * 10 ^ 7 + 63500 * (ReflectedRepairs.surplus G T : ℝ) + 17 * ∑ t ∈ T, (saving true G T t : ℝ) + 8 * r * capped G T +
        17 * ∑ v with Shared T v, D v + 4 * 10 ^ 7 * ∑ v with Shared T v, cuts T g x v ≤
      25 * 145450 * ∑ v ∈ ReflectedRepairs.priv T, (ex G T v : ℝ) + 17 * ∑ v with Shared T v, (price (a v) (b v) (ex G T v) : ℝ) +
        8 * ∑ v with Shared T v, (446582 * (ex G T v : ℝ) + 122963 * (a v + b v)) +
        8 * 80500 * ({R ∈ OddCycles.oddRings T | R.card = 5}.card : ℝ) + 25 * 46429 * ({R ∈ OddCycles.oddRings T | R.card ≠ 5}.card : ℝ) := by
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg _
  have h := costs_deduct hS hx hT hF hab hm hm' hD true
  have c := SinksCandidates.cover_sink (pos_of hx) hT unc
  have c1 : (10 : ℝ) ^ 7 ≤ ∑ v with Covered T v, ReflectedRepairs.mass (SinksCandidates.StarS G T x v) := by
    unfold ReflectedRepairs.mass; rw [← Finset.mul_sum]; linarith
  rw [ReflectedRepairs.sum_split] at c1
  have d := second_chain_mean hx hT hF hg unc
  rw [Finset.sum_congr rfl fun v hv => cF_int (g := g) hx hT hF (Finset.mem_filter.1 hv).2, Finset.sum_sub_distrib] at d
  have m := centres_mean (G := G) hx hT hF hB (by rw [div_le_iff₀ (by norm_num)]; norm_num; linarith)
  have ep : (Finset.univ.filter fun v => Covered T v ∧ ¬Shared T v) = ReflectedRepairs.priv T := by ext v; simp [ReflectedRepairs.priv]
  rw [ep] at d
  have ec : ∑ v ∈ ReflectedRepairs.priv T, SinksCandidates.cc G T x v = 10 ^ 7 / 2 * ∑ v ∈ ReflectedRepairs.priv T, ∫ p, prF G T x v p ∂dir := by
    unfold SinksCandidates.cc; rw [Finset.mul_sum]
  have p4 : ∑ v with Shared T v, (ex G T v * TwoAverages.h0 + FlatBudget.Z T v * 0.0245926) ≤
      2 / 10 ^ 7 * ∑ v with Shared T v, (446582 * (ex G T v : ℝ) + 122963 * (a v + b v)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [ReflectedRepairs.Z_eq (hab v (Finset.mem_filter.1 hv).2).1]
    have hh := mul_le_mul_of_nonneg_left (abs_le.1 TwoAverages.h0_num).2 (Nat.cast_nonneg (ex G T v) : (0:ℝ) ≤ _)
    push_cast
    norm_num at hh ⊢
    linarith
  have hc : (0:ℝ) ≤ capped G T := Nat.cast_nonneg _
  have q : (capped G T : ℝ) * (2 * r / 10 ^ 7) ≤ capped G T * (0.0245926 - B / 10 ^ 7) := by
    refine mul_le_mul_of_nonneg_left ?_ hc
    rw [div_le_iff₀ (by norm_num), sub_mul, div_mul_cancel₀ _ (by norm_num)]; norm_num; linarith
  have s1 : 17 * ∑ v ∈ ReflectedRepairs.priv T, pr true (ex G T v) =
      25 * 145450 * ∑ v ∈ ReflectedRepairs.priv T, (ex G T v : ℝ) - 63500 * ReflectedRepairs.surplus G T := by
    unfold ReflectedRepairs.surplus pr; push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [if_true]; ring
  have s2 : 17 * ∑ v ∈ ReflectedRepairs.priv T, BlockedCandidates.cost true G T x v = 17 * ∑ v ∈ ReflectedRepairs.priv T, ReflectedRepairs.mass (SinksCandidates.StarS G T x v) +
      8 * ∑ v ∈ ReflectedRepairs.priv T, SinksCandidates.cc G T x v := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [BlockedCandidates.cost, if_true]; ring
  have o0 : (0:ℝ) ≤ ({R ∈ OddCycles.oddRings T | R.card = 5}.card : ℝ) := Nat.cast_nonneg _
  have o1 : (0:ℝ) ≤ ({R ∈ OddCycles.oddRings T | R.card ≠ 5}.card : ℝ) := Nat.cast_nonneg _
  generalize (capped G T : ℝ) * (0.0245926 - B / 10 ^ 7) = X at *
  have q' : (r : ℝ) * capped G T ≤ 10 ^ 7 / 2 * X := by
      have e : (capped G T : ℝ) * (2 * r / 10 ^ 7) = 2 / 10 ^ 7 * (r * capped G T) := by ring
      rw [e] at q; norm_num at q ⊢; linarith
  norm_num at d m p4 q' ⊢
  nlinarith [h, c1, s1, s2, ec]

end ExcludedRows
