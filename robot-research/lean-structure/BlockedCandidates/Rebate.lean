import BlockedCandidates.Marks
import BlockedCandidates.Drop
import BlockedCandidates.First

/-!
# Unavailable candidates (section 1): the second average with the rebate, and inequality (2)

`Cap T v`: `v` lies in a base with three centres; `hb T v` is one such base.  `dF`: twice the charge of a centre when the extra pairs at a candidate `v` are left out as soon as
a mate in `hb T v` is the only candidate of its other base.  `drop_point`: at one direction; `mean_all`: the averages; `second_of`: inequality (2).
-/

open MeasureTheory
open scoped InnerProductSpace

namespace BlockedCandidates

open Classical TriangleRules
open NoFourfold (Covered Shared through)
open TakeOver PatternRule FlatBudget SharedOnce
open TwoAverages (Cand measurable_cand)
open Turns (nx nx_norm nx_zero)
open ReflectedRepairs (ex cm)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

/-- `v` lies in a base with three centres. -/
def Cap (T : Finset (Finset V)) (v : V) : Prop := ∃ t ∈ through T v, cm T t v = 2

/-- One base of `v` with three centres. -/
noncomputable def hb (T : Finset (Finset V)) (v : V) : Finset V := if h : Cap T v then h.choose else ∅

omit [Fintype V] in
lemma hb_spec {v : V} (h : Cap T v) : hb T v ∈ through T v ∧ cm T (hb T v) v = 2 := by
  unfold hb; rw [dif_pos h]; exact h.choose_spec

/-- The mates of `v` in the chosen base. -/
noncomputable def hm (T : Finset (Finset V)) (v : V) : Finset V := if Cap T v then mt T (hb T v) v else ∅

/-- What is left out. -/
noncomputable def offF (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (v : V) (p : E) : ℝ :=
  ∑ u ∈ ext G T v, ∑ z ∈ hm T v, (Al T x z v ∩ {p | Cand p (nx x u)}).indicator 1 p

noncomputable def dF (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (v : V) (p : E) : ℝ := shF G T x v p - offF G T x v p

omit [Fintype V] in
lemma mem_hm {v z : V} (h : z ∈ hm T v) : Cap T v ∧ z ∈ mt T (hb T v) v := by
  unfold hm at h; split_ifs at h with c
  · exact ⟨c, h⟩
  · simp at h

section
variable (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T)
include hx hT hF

omit [Fintype V] hF in
/-- No three candidates in a base. -/
lemma not_three {A : Finset V} (hA : A ∈ T) {v z w : V} (vA : v ∈ A) (zA : z ∈ A) (wA : w ∈ A) (vz : v ≠ z) (vw : v ≠ w) (zw : z ≠ w) {p : E}
    (h1 : Cand p (nx x v)) (h2 : Cand p (nx x z)) (h3 : Cand p (nx x w)) : False := by
  have cl := (hT A hA).isClique
  have fr := ReflectedRepairs.frame_of (pos_of hx) (cl vA zA vz) (cl vA wA vw) (cl zA wA zw)
  have s := SharedWinner.norm_sq' fr p
  have nu : ∀ u, ReflectedRepairs.uv x u = nx x u := fun _ => rfl
  simp only [nu] at s
  unfold TwoAverages.Cand at h1 h2 h3
  linarith

omit hF in
lemma off_le {v : V} (p : E) : offF G T x v p ≤ ∑ u ∈ ext G T v, (Pr x v u).indicator (1 : E → ℝ) p := by
  refine Finset.sum_le_sum fun u hu => ?_
  by_cases h : ∃ z ∈ hm T v, p ∈ Al T x z v ∩ {p | Cand p (nx x u)}
  · obtain ⟨z, hz, h1, h2⟩ := h
    rw [Finset.sum_eq_single_of_mem z hz, Set.indicator_of_mem (show p ∈ Al T x z v ∩ {p | Cand p (nx x u)} from ⟨h1, h2⟩),
      Set.indicator_of_mem (show p ∈ Pr x v u from ⟨h1.1.2, h2⟩)]
    intro w hw wz
    refine Set.indicator_of_notMem (fun h => ?_) _
    obtain ⟨c, g1⟩ := mem_hm hz
    obtain ⟨-, g2⟩ := mem_hm hw
    obtain ⟨a1, a2, -⟩ := mem_mt.1 g1
    obtain ⟨b1, b2, -⟩ := mem_mt.1 g2
    have A := mem_through.1 (hb_spec c).1
    exact not_three hx hT A.1 A.2 a2 b2 a1.symm b1.symm wz.symm h1.1.2 h1.1.1 h.1.1.1
  · push Not at h
    rw [Finset.sum_eq_zero fun z hz => Set.indicator_of_notMem (h z hz) _]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- **The charge at one direction.** -/
lemma drop_shared {p : E} {v : V} (hv : v ∈ cands x p) (hs : Shared T v) : (dropCharge T (cands x p) G v : ℝ) ≤ dF G T x v p := by
  by_cases o : Out T (cands x p) v
  · have a := off_le hx hT (v := v) p
    have b := charge_shared (G := G) (x := x) hv hs hF
    unfold dropCharge
    rw [if_pos ⟨hs, o⟩]
    unfold twiceCharge at b
    rw [if_pos hs] at b
    push_cast at b ⊢
    unfold dF
    -- the mark alone
    have c : ((if Marked T (cands x p) v ∧ Joined T (cands x p) v then 1 else 0 : ℕ) : ℝ) ≤
        ∑ A ∈ through T v, ∑ w ∈ mt T A v, (Al T x v w).indicator (1 : E → ℝ) p := by
      rw [rivals_eq hv] at b
      unfold shF at b
      push_cast; linarith
    push_cast at c
    unfold shF
    linarith
  · have z : offF G T x v p = 0 := Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun z hz => Set.indicator_of_notMem (fun h => o ?_) _
    · unfold dropCharge dF
      rw [if_neg fun h => o h.2, z, sub_zero]
      exact charge_shared hv hs hF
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
lemma dF_nonneg {p : E} (v : V) (hv : v ∉ cands x p) : 0 ≤ dF G T x v p := by
  have a := off_le hx hT (v := v) p
  have b : 0 ≤ ∑ A ∈ through T v, ∑ w ∈ mt T A v, (Al T x v w).indicator (1 : E → ℝ) p :=
    Finset.sum_nonneg fun A _ => Finset.sum_nonneg fun w _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  unfold dF shF; linarith

/-- All charges at one direction. -/
lemma drop_point (unc : GraphUncolourable G T) {p : E}
    (hp : ∀ u v : {v // v ∈ T.biUnion id}, (orthGraph x).Adj u.1 v.1 → ⟪p, nx x u⟫_ℝ ^ 2 ≠ ⟪p, nx x v⟫_ℝ ^ 2) :
    0 ≤ ∑ v with Shared T v, dF G T x v p + ∑ v with Covered T v ∧ ¬Shared T v, prF G T x v p ∧
    ((∀ R ∈ OddCycles.oddRings T, p ∉ OddCycles.keep x R) →
      2 ≤ ∑ v with Shared T v, dF G T x v p + ∑ v with Covered T v ∧ ¬Shared T v, prF G T x v p) := by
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
  have le : ((∑ v ∈ cands x p with Covered T v, dropCharge T (cands x p) G v : ℕ) : ℝ) ≤
      ∑ v with Shared T v, dF G T x v p + ∑ v with Covered T v ∧ ¬Shared T v, prF G T x v p := by
    have h := sum_covered (T := T) fun v => if v ∈ cands x p then (dropCharge T (cands x p) G v : ℝ) else 0
    rw [← Finset.sum_filter, Finset.filter_filter] at h
    have e : ((∑ v ∈ cands x p with Covered T v, dropCharge T (cands x p) G v : ℕ) : ℝ) =
        ∑ v with Covered T v ∧ v ∈ cands x p, (dropCharge T (cands x p) G v : ℝ) := by
      push_cast
      exact Finset.sum_congr (by ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto) fun _ _ => rfl
    rw [e, h]
    refine add_le_add (Finset.sum_le_sum fun v hv => ?_) (Finset.sum_le_sum fun v hv => ?_)
    · split_ifs with c
      · exact drop_shared hx hT hF c (Finset.mem_filter.1 hv).2
      · exact dF_nonneg hx hT v c
    · have hv := (Finset.mem_filter.1 hv).2
      split_ifs with c
      · unfold dropCharge; rw [if_neg fun h => hv.2 h.1]; exact charge_private c hv.1 hv.2
      · exact (nonneg_out c).2
  refine ⟨(Nat.cast_nonneg _).trans le, fun out => le_trans ?_ le⟩
  have := charge_drop G T (cands x p) (fun t ht => (hT t ht).isClique) (linear_of_embedding hx hT) hF hC (fun k B v hB => by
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

omit [Fintype V] hx hT hF in
lemma mCd (v : V) : MeasurableSet {p : E | Cand p (nx x v)} := measurable_cand _

omit hF in
/-- The mean of the charge of a centre. -/
lemma dF_mean {v : V} (hs : Shared T v) : Integrable (dF G T x v) dir ∧ ∫ p, dF G T x v p ∂dir =
    ex G T v * TwoAverages.h0 + ∑ A ∈ through T v, ∑ w ∈ mt T A v, dir.real (Al T x v w) -
      ∑ u ∈ ext G T v, ∑ z ∈ hm T v, dir.real (Al T x z v ∩ {p | Cand p (nx x u)}) := by
  have hL := linear_of_embedding hx hT
  have i0 := (mean_shared (G := G) hx hT hL hs).1
  have j := fun u z => ind ((mAl (T := T) (x := x) z v).inter (mCd (x := x) u))
  have j1 := fun u => integrable_finsetSum (μ := dir) (hm T v) fun z _ => j u z
  have j2 := integrable_finsetSum (μ := dir) (ext G T v) fun u _ => j1 u
  refine ⟨i0.sub j2, ?_⟩
  have hc : Covered T v := covered_iff.2 (by have := shared_iff.1 hs; omega)
  have i1 := integrable_finsetSum (μ := dir) (ext G T v) fun u _ => ind (mPr (x := x) v u)
  have i2 := fun A => integrable_finsetSum (μ := dir) (mt T A v) fun w _ => ind (mAl (T := T) (x := x) v w)
  have i3 := integrable_finsetSum (μ := dir) (through T v) fun A _ => i2 A
  unfold dF offF
  rw [integral_sub i0 j2]
  congr 1
  · unfold shF
    rw [integral_add i1 i3, integral_finsetSum _ fun u _ => ind (mPr v u), integral_finsetSum _ fun A _ => i2 A]
    congr 1
    · rw [Finset.sum_congr rfl fun u _ => integral_indicator_one (mPr v u), Finset.sum_congr rfl fun u hu => pr_mean hx hT hc hu,
        Finset.sum_const, nsmul_eq_mul]; rfl
    · refine Finset.sum_congr rfl fun A _ => ?_
      rw [integral_finsetSum _ fun w _ => ind (mAl v w)]
      exact Finset.sum_congr rfl fun w _ => integral_indicator_one (mAl v w)
  · rw [integral_finsetSum _ fun u _ => j1 u]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [integral_finsetSum _ fun z _ => j u z]
    exact Finset.sum_congr rfl fun z _ => integral_indicator_one ((mAl z v).inter (mCd u))

omit hx hF in
/-- The marks at the mates in place of the marks at `v`. -/
lemma swap_marks (f : V → V → ℝ) : ∑ v with Shared T v, ∑ A ∈ through T v, ∑ w ∈ mt T A v, f v w =
    ∑ v with Shared T v, ∑ A ∈ through T v, ∑ w ∈ mt T A v, f w v := by
  rw [sum_swap (T := T) (Shared T) fun v A => ∑ w ∈ mt T A v, f v w, sum_swap (T := T) (Shared T) fun v A => ∑ w ∈ mt T A v, f w v]
  refine Finset.sum_congr rfl fun A _ => ?_
  refine Finset.sum_comm' fun v w => ?_
  simp only [Finset.mem_filter, mem_mt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩; exact ⟨⟨h3.symm, h1, h2⟩, h4, h5⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩; exact ⟨⟨h2, h3⟩, h1.symm, h4, h5⟩

/-- **What a centre pays with the marks at its mates**: `B` the bound in (3). -/
lemma centre_marks {B : ℝ} (hB : PairedMarks B) (hB' : 2 * B / 10 ^ 7 ≤ 2 * 0.0245926) {v : V} (hs : Shared T v) :
    ∑ A ∈ through T v, ∑ w ∈ mt T A v, dir.real (Al T x w v) - ∑ u ∈ ext G T v, ∑ z ∈ hm T v, dir.real (Al T x z v ∩ {p | Cand p (nx x u)}) ≤
      FlatBudget.Z T v * 0.0245926 - if Cap T v then (min (ex G T v) 2 : ℕ) * (0.0245926 - B / 10 ^ 7) else 0 := by
  have hL := linear_of_embedding hx hT
  have one : ∀ A ∈ through T v, ∀ w ∈ mt T A v, dir.real (Al T x w v) ≤ 0.0245926 := fun A hA w hw => by
    obtain ⟨h1, h2, h3⟩ := mem_mt.1 hw
    exact al_mean hx hT hL h3 (mem_through.1 hA).1 h2 (mem_through.1 hA).2 h1.symm
  have part : ∀ A ∈ through T v, ∑ w ∈ mt T A v, dir.real (Al T x w v) ≤ (mt T A v).card * 0.0245926 := fun A hA =>
    (Finset.sum_le_card_nsmul _ _ _ (one A hA)).trans_eq (nsmul_eq_mul _ _)
  have zz : (FlatBudget.Z T v : ℝ) * 0.0245926 = ∑ A ∈ through T v, ((mt T A v).card : ℝ) * 0.0245926 := by
    unfold FlatBudget.Z; push_cast; rw [Finset.sum_mul]
  rw [zz]
  by_cases c : Cap T v
  swap
  · have : hm T v = ∅ := by unfold hm; rw [if_neg c]
    rw [this, if_neg c]
    simp only [Finset.sum_empty, Finset.sum_const_zero, sub_zero]
    exact Finset.sum_le_sum part
  obtain ⟨hA, c2⟩ := hb_spec c
  have hm' : hm T v = mt T (hb T v) v := by unfold hm; rw [if_pos c]
  rw [hm', if_pos c, ← Finset.add_sum_erase _ _ hA, ← Finset.add_sum_erase _ _ hA]
  have rest := Finset.sum_le_sum fun A (h : A ∈ (through T v).erase (hb T v)) => part A (Finset.mem_of_mem_erase h)
  change (mt T (hb T v) v).card = 2 at c2
  rw [c2]
  obtain ⟨z, w, zw, e⟩ := Finset.card_eq_two.1 c2
  have hz : z ∈ mt T (hb T v) v := by rw [e]; simp
  have hw : w ∈ mt T (hb T v) v := by rw [e]; simp
  obtain ⟨z1, z2, z3⟩ := mem_mt.1 hz
  obtain ⟨w1, w2, w3⟩ := mem_mt.1 hw
  obtain ⟨AT, vA⟩ := mem_through.1 hA
  have eA : hb T v = {v, z, w} := (Finset.eq_of_subset_of_card_le (by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption) (by rw [(hT _ AT).card_eq, Finset.card_eq_three.2 ⟨v, z, w, z1.symm, w1.symm, zw, rfl⟩])).symm
  have b1 := one _ hA z hz
  have b2 := one _ hA w hw
  have pr := fun y (hy : y ∈ ext G T v) => paired hx hT hF hB AT eA z1.symm w1.symm zw z3 w3 (mem_ext.1 hy).1.1
  rw [e]
  simp only [Finset.sum_pair zw]
  set a := dir.real (Al T x z v)
  set a' := dir.real (Al T x w v)
  set f := fun y => dir.real (Al T x z v ∩ {p | Cand p (nx x y)}) + dir.real (Al T x w v ∩ {p | Cand p (nx x y)}) with hf
  have f0 : ∀ y ∈ ext G T v, 0 ≤ f y := fun y _ => add_nonneg measureReal_nonneg measureReal_nonneg
  have fl : ∀ y ∈ ext G T v, (a + a' - 2 * B / 10 ^ 7) / 2 ≤ f y := fun y hy => by have := pr y hy; simp only [hf]; linarith
  have key : a + a' - ∑ y ∈ ext G T v, f y ≤ 2 * 0.0245926 - (min (ex G T v) 2 : ℕ) * (0.0245926 - B / 10 ^ 7) := by
    have sl := Finset.card_nsmul_le_sum _ _ _ fl
    have s0 := Finset.sum_nonneg f0
    rw [nsmul_eq_mul] at sl
    change (ex G T v : ℝ) * _ ≤ _ at sl
    rcases Nat.lt_or_ge (ex G T v) 2 with h | h
    · rw [min_eq_left h.le]
      have : ex G T v = 0 ∨ ex G T v = 1 := by omega
      rcases this with h | h <;> rw [h] at sl ⊢ <;> push_cast at sl ⊢ <;> linarith
    · rw [min_eq_right h]
      have h : (2:ℝ) ≤ ex G T v := by exact_mod_cast h
      push_cast
      rcases le_total 0 (a + a' - 2 * B / 10 ^ 7) with g | g
      · have := mul_le_mul_of_nonneg_right h (div_nonneg g zero_le_two); linarith
      · linarith
  push_cast at key ⊢
  linarith
end

/-- The number of `min (m, 2)` over the centres in a base with three centres. -/
lemma capped_eq : (capped G T : ℝ) = ∑ v with Shared T v, if Cap T v then ((min (ex G T v) 2 : ℕ) : ℝ) else 0 := by
  unfold capped
  rw [← Finset.sum_filter, Finset.filter_filter]; push_cast
  exact Finset.sum_congr (by ext v; rw [Finset.mem_filter, Finset.mem_filter]; rfl) fun _ _ => rfl

section
variable (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T)
include hx hT hF

/-- The mean of the second experiment. -/
theorem second_drop (unc : GraphUncolourable G T) : 2 - 2 * 0.014509 * (OddCycles.oddRings T).card ≤
    ∑ v with Shared T v, ∫ p, dF G T x v p ∂dir + ∑ v with Covered T v ∧ ¬Shared T v, ∫ p, prF G T x v p ∂dir := by
  have hr := rays_of hx
  have hB := basesOf hx hT
  have hL := linear_of_embedding hx hT
  have i1 := fun v (hv : v ∈ Finset.univ.filter (Shared T)) => (dF_mean (G := G) hx hT (Finset.mem_filter.1 hv).2).1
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
  obtain ⟨h1, h2⟩ := drop_point hx hT hF unc hp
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

/-- The charges of all centres. -/
lemma centres_mean {B : ℝ} (hB : PairedMarks B) (hB' : 2 * B / 10 ^ 7 ≤ 2 * 0.0245926) :
    ∑ v with Shared T v, ∫ p, dF G T x v p ∂dir ≤
      ∑ v with Shared T v, (ex G T v * TwoAverages.h0 + FlatBudget.Z T v * 0.0245926) - capped G T * (0.0245926 - B / 10 ^ 7) := by
  rw [Finset.sum_congr rfl fun v hv => (dF_mean (G := G) hx hT (Finset.mem_filter.1 hv).2).2, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    swap_marks hT, capped_eq, Finset.sum_mul, Finset.sum_add_distrib]
  have := Finset.sum_le_sum fun v (hv : v ∈ Finset.univ.filter (Shared T)) => centre_marks (G := G) hx hT hF hB hB' (Finset.mem_filter.1 hv).2
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at this
  have e : ∑ v with Shared T v, (if Cap T v then ((min (ex G T v) 2 : ℕ) : ℝ) else 0) * (0.0245926 - B / 10 ^ 7) =
      ∑ v with Shared T v, if Cap T v then ((min (ex G T v) 2 : ℕ) : ℝ) * (0.0245926 - B / 10 ^ 7) else 0 :=
    Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
  rw [e]
  linarith
end

/-- **Inequality (2)**: the rebate `r` is any number with `B ≤ 2 (122963 - r)`; for the text's `B = 131713` this allows `57000`. -/
theorem second_of (hS : SavingsTable) {B : ℝ} (hB : PairedMarks B) {r : ℕ} (hr : B + 2 * r ≤ 2 * 122963) : SecondInequality r := by
  intro V _ x G T hx hT hF unc a b hab hm hm'
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg _
  have h := all_costs hS hx hT hF a b hab hm hm' true
  have c := SinksCandidates.cover_sink (pos_of hx) hT unc
  have c1 : (10 : ℝ) ^ 7 ≤ ∑ v with Covered T v, ReflectedRepairs.mass (SinksCandidates.StarS G T x v) := by
    unfold ReflectedRepairs.mass; rw [← Finset.mul_sum]; linarith
  rw [ReflectedRepairs.sum_split] at c1
  have d := second_drop hx hT hF unc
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
  have s2 : 17 * ∑ v ∈ ReflectedRepairs.priv T, cost true G T x v = 17 * ∑ v ∈ ReflectedRepairs.priv T, ReflectedRepairs.mass (SinksCandidates.StarS G T x v) +
      8 * ∑ v ∈ ReflectedRepairs.priv T, SinksCandidates.cc G T x v := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [cost, if_true]; ring
  have o0 : (0:ℝ) ≤ (OddCycles.oddRings T).card := Nat.cast_nonneg _
  have : (25 * 10 ^ 7 + 63500 * ReflectedRepairs.surplus G T + 17 * ∑ t ∈ T, (saving true G T t : ℝ) + 8 * r * capped G T) ≤
      25 * 145450 * ∑ v ∈ ReflectedRepairs.priv T, (ex G T v : ℝ) + 17 * ∑ v with Shared T v, (price (a v) (b v) (ex G T v) : ℝ) +
        8 * ∑ v with Shared T v, (446582 * (ex G T v : ℝ) + 122963 * (a v + b v)) + 25 * 46429 * (OddCycles.oddRings T).card := by
    generalize (capped G T : ℝ) * (0.0245926 - B / 10 ^ 7) = X at *
    have q' : (r : ℝ) * capped G T ≤ 10 ^ 7 / 2 * X := by
      have e : (capped G T : ℝ) * (2 * r / 10 ^ 7) = 2 / 10 ^ 7 * (r * capped G T) := by ring
      rw [e] at q; norm_num at q ⊢; linarith
    norm_num at d m p4 q' ⊢
    nlinarith [h, c1, s1, s2, ec]
  exact_mod_cast this

end BlockedCandidates
