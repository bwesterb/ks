import ManyMates.Split
import MarkedComparisons.Costs

/-!
# The cost of one ray of a system, from the tables of local bounds, with the correction and several centre mates
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace ManyMates

open TurnsHarmonic hiding rat azi cost cost_private cost_centre CentreBound PrivateBound capC capP CentreTable PrivateTable
  LocalEstimates total_raw bound ExtraPairs contacts_at untouched_eq
open MarkedComparisons hiding cost_private cost_centre CentreBound PrivateBound capC CentreTable PrivateTable LocalBounds
  ExtraPairs
open Turns hiding mates
open TakeOver (share Position)
open SharedWinner (basesAt Shared Wins)
open WeightedWinners EndPrices Polygon Mates

variable {V : Type} [Fintype V] {x : V → E}

/-- The cost of 042c with the correction: the deductions `dv` for all extra neighbours. -/
noncomputable def costS (x : V → E) (ω r : V → V → ℝ) (v : V) (M : Finset (V × V)) : ℝ :=
  cost x ω r v M - ∑ u ∈ partners (orthGraph x) v, dv x v u

/-- `v` lies in a base of three centres. -/
def Tri (x : V → E) (v : V) : Prop := ∃ t ∈ bases (orthGraph x), v ∈ t ∧ ∀ u ∈ t, IsShared (orthGraph x) u

theorem F2_quarter (θ : ℝ) (i : ℕ) : F2 (θ + i * (Real.pi / 2)) = F2 θ := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [← ih, F2, F2, show 2 * (θ + ((n + 1 : ℕ) : ℝ) * (Real.pi / 2)) = 2 * (θ + n * (Real.pi / 2)) + Real.pi by
      push_cast; ring, Real.cos_add_pi, neg_sq]

theorem F2_neg (θ : ℝ) : F2 (-θ) = F2 θ := by
  rw [F2, F2, show 2 * -θ = -(2 * θ) by ring, Real.cos_neg]

theorem sum_lt {a : ℕ} (h : a ≤ 2) (c : ℝ) : (if 0 < a then c else 0) + (if 1 < a then c else 0) = a * c := by
  interval_cases a <;> norm_num; ring

variable (hx : BowTies.IsRays x) (hf : Flat (orthGraph x))
include hx hf

/-- **A private ray.** -/
theorem cost_private (hk4 : ∀ u, IsShared (orthGraph x) u → kk (orthGraph x) u ≤ 4) {v : V} (hv : ¬IsShared (orthGraph x) v) {m : ℕ}
    (g : Fin m ≃ {u // u ∈ partners (orthGraph x) v}) {cap : ℝ}
    (h : PrivateBound (fun i => kd x (g i).1) cap) :
    ∃ S : V → Bool, (∀ u, S u = true → Partner (orthGraph x) v u ∧ kd x u = .priv ∧
        3 ≤ m + cnum fun i => kd x (g i).1) ∧
      ∀ (R : V → Bool) (ω r : V → V → ℝ),
        (∀ u, Partner (orthGraph x) v u → R u = true → kd x u = .priv ∧ (m + cnum fun i => kd x (g i).1) ≤ 4) →
        (∀ a b, 0 < ω a b) → (∀ u, Partner (orthGraph x) v u → ω u v / ω v u = lratio (kd x u) (S u) (R u)) →
        (∀ u, Partner (orthGraph x) v u → r v u = lres (kd x u) (S u) (R u)) →
        ∃ M, GoodM x v M ∧ costS x ω r v M + ∑ u ∈ partners (orthGraph x) v, lmove m (kd x u) (S u) (R u) ≤ cap := by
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
  obtain ⟨S0, hS0, hle⟩ := h a b c A.frame fun i => ang (g i).1
  let S : V → Bool := fun u => decide (∃ i, (g i).1 = u ∧ S0 i = true)
  have hS : ∀ i, S (g i).1 = S0 i := by
    intro i
    have : (∃ j, (g j).1 = (g i).1 ∧ S0 j = true) ↔ S0 i = true := by
      constructor
      · rintro ⟨j, h1, h2⟩; rwa [← g.injective (Subtype.ext h1)]
      · exact fun h => ⟨i, rfl, h⟩
    simp only [S, this, Bool.decide_eq_true]
  refine ⟨S, fun u hu => ?_, fun R ω r hR hω hrat hres => ?_⟩
  · obtain ⟨i, rfl, h2⟩ := of_decide_eq_true hu
    exact ⟨hp i, hS0 i h2⟩
  obtain ⟨M, hM, hle⟩ := hle (fun i => R (g i).1) fun i hi => hR _ (hp i) hi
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
        fun i => lratio (kd x (g i).1) (S0 i) (R (g i).1)) := by
    refine measureReal_mono ?_
    convert A.beat_sub h0 bases_ok hω (fun _ : Fin 1 => 0) ?_ (fun i => (g i).1) ?_ using 1
    · congr 1
      funext i
      rw [hrat _ (hp i), hS]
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
      ∑ i, max 0 (18000 * pen (ang (g i).1) - lres (kd x (g i).1) (S0 i) (R (g i).1)) := by
    rw [hNb, sumg]
    refine Finset.sum_le_sum fun i _ => ?_
    have := D_le (x := x) ht hvt (fun h => (partner_iff.1 (hp i)).2 ⟨t, ht, hvt, h⟩) he hev
    rw [A.cosTwoSq_eq h0 (hp i).1.2 oe, ang0, sub_zero] at this
    have := pD_le_pen this
    rw [hres _ (hp i), hS]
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
      ∑ p ∈ M, max 0 (18000 * rew (ang (g p.1).1) (ang (g p.2).1) - lres (kd x (g p.1).1) (S0 p.1) (R (g p.1).1)
        - lres (kd x (g p.2).1) (S0 p.2) (R (g p.2).1)) := by
    rw [hgain]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [rw_eq hx A (hp _).1.2 (hp _).1.2, hres _ (hp _), hres _ (hp _), hS, hS]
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
  rw [h6, h3, h4, sumg fun u => lmove m (kd x u) (S u) (R u)]
  simp only [hS]
  linarith [h1, h2]

/-! ### The centres -/

omit hx hf in
/-- The two mates of `v` in a base, the centres first: `a` of them. -/
theorem split_base {t : Finset V} (ht : t ∈ bases (orthGraph x)) {v : V} (hv : v ∈ t) :
    ∃ (a : ℕ) (e : ℕ → V), a ≤ 2 ∧ e 0 ∈ t ∧ e 1 ∈ t ∧ e 0 ≠ v ∧ e 1 ≠ v ∧ e 0 ≠ e 1 ∧
      (∀ u ∈ t, u ≠ v → u = e 0 ∨ u = e 1) ∧ ∀ i < 2, IsShared (orthGraph x) (e i) ↔ i < a := by
  obtain ⟨p, hp, hpv⟩ := Finset.exists_mem_ne (by rw [(mem_bases.1 ht).card_eq]; norm_num) v
  obtain ⟨d, hd, d0, d1⟩ := list_other (mem_bases.1 ht) hv hp hpv
  have m2 : d 2 ∈ t := (hd.mem _).2 ⟨2, rfl⟩
  have n2 : d 2 ≠ v := by rw [← d0]; exact hd.inj.ne (by decide)
  have n3 : p ≠ d 2 := by rw [← d1]; exact hd.inj.ne (by decide)
  have all : ∀ u ∈ t, u ≠ v → u = p ∨ u = d 2 := by
    intro u hu hne
    obtain ⟨i, rfl⟩ := (hd.mem _).1 hu
    fin_cases i
    · exact absurd d0 hne
    · exact Or.inl d1
    · exact Or.inr rfl
  by_cases s1 : IsShared (orthGraph x) p <;> by_cases s2 : IsShared (orthGraph x) (d 2)
  · refine ⟨2, fun i => if i = 0 then p else d 2, le_rfl, by simpa, by simpa, by simpa, by simpa, by simpa,
      by simpa using all, fun i hi => ?_⟩
    interval_cases i <;> simp [s1, s2]
  · refine ⟨1, fun i => if i = 0 then p else d 2, by norm_num, by simpa, by simpa, by simpa, by simpa, by simpa,
      by simpa using all, fun i hi => ?_⟩
    interval_cases i <;> simp [s1, s2]
  · refine ⟨1, fun i => if i = 0 then d 2 else p, by norm_num, by simpa, by simpa, by simpa, by simpa,
      by simpa using n3.symm, by simpa using fun u hu hne => (all u hu hne).symm, fun i hi => ?_⟩
    interval_cases i <;> simp [s1, s2]
  · refine ⟨0, fun i => if i = 0 then p else d 2, by norm_num, by simpa, by simpa, by simpa, by simpa, by simpa,
      by simpa using all, fun i hi => ?_⟩
    interval_cases i <;> simp [s1, s2]

omit hf [Fintype V] in
/-- The azimuth of the third ray of a base may be taken a quarter turn from the second. -/
theorem azi_update {v : V} {a b c : E} {ang : V → ℝ} (A : Azi x v a b c ang) {B : Finset V}
    (hB : (orthGraph x).IsNClique 3 B) (hv : v ∈ B) {e f : V} (he : e ∈ B) (hf : f ∈ B) (hev : e ≠ v) (hfv : f ≠ v)
    (hef : e ≠ f) : Azi x v a b c (Function.update ang f (ang e + Real.pi / 2)) := by
  refine ⟨A.frame, A.pole, fun u hu p => ?_⟩
  by_cases h : u = f
  · subst h
    rw [Function.update_self]
    exact A.third hx.ne_zero hB hv he hf hev hfv hef p
  · rw [Function.update_of_ne h]; exact A.nbr u hu p

/-- **A centre**, with at most three centre mates: `a` of them in the first base, `b` in the second. -/
theorem cost_centre {v : V} (hv : IsShared (orthGraph x) v) (hz : zz (orthGraph x) v ≤ 3) {m : ℕ}
    (g : Fin m ≃ {u // u ∈ partners (orthGraph x) v}) :
    ∃ a b : ℕ, b ≤ 1 ∧ b ≤ a ∧ a ≤ 2 ∧ a + b = zz (orthGraph x) v ∧ (a = 2 ↔ Tri x v) ∧
      ∀ {ρ cap : ℝ}, CentreBound a b (fun i => decide (IsShared (orthGraph x) (g i).1)) ρ cap →
      ∀ {ω r : V → V → ℝ}, (∀ a b, 0 < ω a b) →
        (∀ u, ω u v / ω v u = if IsShared (orthGraph x) u then 1 else 1 / ρ) → (∀ u, r v u = 0) →
        ∃ M, GoodM x v M ∧ costS x ω r v M ≤ cap := by
  have h0 := hx.ne_zero
  -- the two bases, the one with more centre mates first
  obtain ⟨t, t', a, b, e, f, ht, ht', hvt, hvt', htt, hba, ha2, e0t, e1t, e0v, e1v, e01, eall, esh, f0t, f1t, f0v, f1v,
      f01, fall, fsh⟩ : ∃ (t t' : Finset V) (a b : ℕ) (e f : ℕ → V), t ∈ bases (orthGraph x) ∧ t' ∈ bases (orthGraph x) ∧
      v ∈ t ∧ v ∈ t' ∧ t ≠ t' ∧ b ≤ a ∧ a ≤ 2 ∧
      e 0 ∈ t ∧ e 1 ∈ t ∧ e 0 ≠ v ∧ e 1 ≠ v ∧ e 0 ≠ e 1 ∧ (∀ u ∈ t, u ≠ v → u = e 0 ∨ u = e 1) ∧
      (∀ i < 2, IsShared (orthGraph x) (e i) ↔ i < a) ∧
      f 0 ∈ t' ∧ f 1 ∈ t' ∧ f 0 ≠ v ∧ f 1 ≠ v ∧ f 0 ≠ f 1 ∧ (∀ u ∈ t', u ≠ v → u = f 0 ∨ u = f 1) ∧
      ∀ i < 2, IsShared (orthGraph x) (f i) ↔ i < b := by
    obtain ⟨A, B, hAB, hE⟩ := two_bases hf hv
    have hA : A ∈ basesAt (bases (orthGraph x)) v := by rw [hE]; simp
    have hB : B ∈ basesAt (bases (orthGraph x)) v := by rw [hE]; simp
    obtain ⟨a1, a2⟩ := mem_basesAt.1 hA
    obtain ⟨b1, b2⟩ := mem_basesAt.1 hB
    obtain ⟨a, e, ha, e1, e2, e3, e4, e5, e6, e7⟩ := split_base a1 a2
    obtain ⟨b, f, hb, f1, f2, f3, f4, f5, f6, f7⟩ := split_base b1 b2
    rcases le_total b a with h | h
    · exact ⟨A, B, a, b, e, f, a1, b1, a2, b2, hAB, h, ha, e1, e2, e3, e4, e5, e6, e7, f1, f2, f3, f4, f5, f6, f7⟩
    · exact ⟨B, A, b, a, f, e, b1, a1, b2, a2, hAB.symm, h, hb, f1, f2, f3, f4, f5, f6, f7, e1, e2, e3, e4, e5, e6, e7⟩
  have hc := mem_bases.1 ht
  have hc' := mem_bases.1 ht'
  have two : basesAt (bases (orthGraph x)) v = {t, t'} := by
    have h2 : numBases (orthGraph x) v = 2 := by rw [numBases_eq hf, ite_eq_left hv]
    symm
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair htt]; exact h2.le)
    intro s hs
    rw [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    exacts [mem_basesAt.2 ⟨ht, hvt⟩, mem_basesAt.2 ⟨ht', hvt'⟩]
  have eT : ∀ i < 2, e i ∈ t ∧ e i ≠ v := by intro i hi; interval_cases i; exacts [⟨e0t, e0v⟩, ⟨e1t, e1v⟩]
  have fT : ∀ i < 2, f i ∈ t' ∧ f i ≠ v := by intro i hi; interval_cases i; exacts [⟨f0t, f0v⟩, ⟨f1t, f1v⟩]
  have eN : ∀ i < 2, e i ∉ t' := fun i hi h' =>
    htt (base_unique (noSq hx) ht ht' (eT i hi).2.symm hvt (eT i hi).1 hvt' h')
  have fN : ∀ i < 2, f i ∉ t := fun i hi h' =>
    htt (base_unique (noSq hx) ht ht' (fT i hi).2.symm hvt h' hvt' (fT i hi).1)
  have ef : ∀ i < 2, ∀ j < 2, e i ≠ f j := fun i hi j hj h => eN i hi (h ▸ (fT j hj).1)
  have eI : ∀ i < 2, ∀ j < 2, e i = e j → i = j := by
    intro i hi j hj h
    interval_cases i <;> interval_cases j <;> first | rfl | exact absurd h e01 | exact absurd h.symm e01
  have fI : ∀ i < 2, ∀ j < 2, f i = f j → i = j := by
    intro i hi j hj h
    interval_cases i <;> interval_cases j <;> first | rfl | exact absurd h f01 | exact absurd h.symm f01
  have eA : ∀ i < 2, (orthGraph x).Adj v (e i) := fun i hi => adj_of ht hvt (eT i hi).1 (eT i hi).2.symm
  have fA : ∀ i < 2, (orthGraph x).Adj v (f i) := fun i hi => adj_of ht' hvt' (fT i hi).1 (fT i hi).2.symm
  have hp : ∀ i, Partner (orthGraph x) v (g i).1 := fun i => mem_par.1 (g i).2
  have pe : ∀ k, ∀ i < 2, (g k).1 ≠ e i := fun k i hi h' => (partner_iff.1 (hp k)).2 ⟨t, ht, hvt, h' ▸ (eT i hi).1⟩
  have pf : ∀ k, ∀ i < 2, (g k).1 ≠ f i := fun k i hi h' => (partner_iff.1 (hp k)).2 ⟨t', ht', hvt', h' ▸ (fT i hi).1⟩
  -- the mates
  have hmates : mates (orthGraph x) v = {e 0, e 1, f 0, f 1} := by
    ext u
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hu
      obtain ⟨huv, s, hs, hvs, hus⟩ := mate_base hu
      have hsm : s ∈ basesAt (bases (orthGraph x)) v := mem_basesAt.2 ⟨hs, hvs⟩
      rw [two, Finset.mem_insert, Finset.mem_singleton] at hsm
      rcases hsm with rfl | rfl
      · rcases eall u hus huv with h | h <;> simp [h]
      · rcases fall u hus huv with h | h <;> simp [h]
    · rintro (rfl | rfl | rfl | rfl)
      exacts [mem_mates_of ht hvt e0t e0v, mem_mates_of ht hvt e1t e1v, mem_mates_of ht' hvt' f0t f0v,
        mem_mates_of ht' hvt' f1t f1v]
  have sum4 : ∀ φ : V → ℝ, ∑ u ∈ mates (orthGraph x) v, φ u = φ (e 0) + φ (e 1) + (φ (f 0) + φ (f 1)) := by
    intro φ
    rw [hmates, Finset.sum_insert, Finset.sum_insert, Finset.sum_pair f01]
    · ring
    · simp [ef 1 (by norm_num) 0 (by norm_num), ef 1 (by norm_num) 1 (by norm_num)]
    · simp [e01, ef 0 (by norm_num) 0 (by norm_num), ef 0 (by norm_num) 1 (by norm_num)]
  have hb2 : b ≤ 2 := hba.trans ha2
  have hab : a + b = zz (orthGraph x) v := by
    have h1 : (zz (orthGraph x) v : ℝ) = ∑ u ∈ mates (orthGraph x) v, if IsShared (orthGraph x) u then (1 : ℝ) else 0 := by
      rw [zz, Finset.card_filter]; push_cast; rfl
    rw [sum4, if_congr (esh 0 (by norm_num)) rfl rfl, if_congr (esh 1 (by norm_num)) rfl rfl,
      if_congr (fsh 0 (by norm_num)) rfl rfl, if_congr (fsh 1 (by norm_num)) rfl rfl, sum_lt ha2, sum_lt hb2] at h1
    have h2 : ((a + b : ℕ) : ℝ) = zz (orthGraph x) v := by push_cast; linarith
    exact_mod_cast h2
  refine ⟨a, b, by omega, hba, ha2, hab, ?_, ?_⟩
  · constructor
    · intro h2
      refine ⟨t, ht, hvt, fun u hu => ?_⟩
      by_cases huv : u = v
      · rw [huv]; exact hv
      · rcases eall u hu huv with rfl | rfl
        exacts [(esh 0 (by norm_num)).2 (by omega), (esh 1 (by norm_num)).2 (by omega)]
    · rintro ⟨s, hs, hvs, hall⟩
      have hsm : s ∈ basesAt (bases (orthGraph x)) v := mem_basesAt.2 ⟨hs, hvs⟩
      rw [two, Finset.mem_insert, Finset.mem_singleton] at hsm
      rcases hsm with rfl | rfl
      · have := (esh 1 (by norm_num)).1 (hall _ e1t); omega
      · have := (fsh 1 (by norm_num)).1 (hall _ f1t); omega
  intro ρ cap h ω r hω hrat hres
  -- azimuths
  obtain ⟨u, w1, w2, ang, A, a0, a1, a2⟩ : ∃ u w1 w2 ang, Azi x v u w1 w2 ang ∧ ang (e 0) = 0 ∧
      ang (e 1) = Real.pi / 2 ∧ ang (f 1) = ang (f 0) + Real.pi / 2 := by
    obtain ⟨u, w1, w2, ang, A, ang0⟩ := exists_azi h0 hc hvt e0t e0v
    have A1 := azi_update hx A hc hvt e0t e1t e0v e1v e01
    have A2 := azi_update hx A1 hc' hvt' f0t f1t f0v f1v f01
    refine ⟨u, w1, w2, _, A2, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (ef 0 (by norm_num) 1 (by norm_num)), Function.update_of_ne e01, ang0]
    · rw [Function.update_of_ne (ef 1 (by norm_num) 1 (by norm_num)), Function.update_self, ang0, zero_add]
    · rw [Function.update_self, Function.update_of_ne f01]
  obtain ⟨α, hα⟩ : ∃ α, α = ang (f 0) := ⟨_, rfl⟩
  have ange : ∀ i < 2, ang (e i) = (i : ℝ) * (Real.pi / 2) := by
    intro i hi; interval_cases i
    · simp [a0]
    · simp [a1]
  have angf : ∀ i < 2, ang (f i) = α + (i : ℝ) * (Real.pi / 2) := by
    intro i hi; interval_cases i
    · simp [hα]
    · simp [a2, hα]
  obtain ⟨M, hM, hMa, hle⟩ := h u w1 w2 A.frame α fun i => ang (g i).1
  have oe : ∀ i < 2, ⟪x v, x (e i)⟫_ℝ = 0 := fun i hi => (eA i hi).2
  have of : ∀ i < 2, ⟪x v, x (f i)⟫_ℝ = 0 := fun i hi => (fA i hi).2
  -- the blockers
  let G : Blk a b m → V := Sum.elim (Sum.elim (fun i => e i) fun j => f j) fun i => (g i).1
  have li : ∀ i : Fin a, (i : ℕ) < 2 := fun i => i.2.trans_le ha2
  have lj : ∀ i : Fin b, (i : ℕ) < 2 := fun i => i.2.trans_le hb2
  have hGang : ∀ k, ang (G k) = azi a b α (fun i => ang (g i).1) k := by
    rintro ((i | i) | i)
    exacts [ange i (li i), angf i (lj i), rfl]
  have shE : ∀ i : Fin a, IsShared (orthGraph x) (e i) := fun i => (esh i (li i)).2 i.2
  have shF : ∀ i : Fin b, IsShared (orthGraph x) (f i) := fun i => (fsh i (lj i)).2 i.2
  have hGN : ∀ k, G k ∈ Nb x v := by
    rintro ((i | i) | i) <;> rw [mem_Nb, blocks_iff]
    · exact Or.inr ⟨eA i (li i), hv, shE i⟩
    · exact Or.inr ⟨fA i (lj i), hv, shF i⟩
    · exact Or.inl (hp i)
  have hGinj : Function.Injective G := by
    rintro ((i | i) | i) ((j | j) | j) h'
    · rw [Fin.ext (eI i (li i) j (li j) h')]
    · exact absurd h' (ef i (li i) j (lj j))
    · exact absurd h'.symm (pe j i (li i))
    · exact absurd h'.symm (ef j (li j) i (lj i))
    · rw [Fin.ext (fI i (lj i) j (lj j) h')]
    · exact absurd h'.symm (pf j i (lj i))
    · exact absurd h' (pe i j (li j))
    · exact absurd h' (pf i j (lj j))
    · congr 1; exact g.injective (Subtype.ext h')
  have hGsurj : ∀ u, Blocks (orthGraph x) (bases (orthGraph x)) v u → ∃ k, G k = u := by
    intro u hu
    by_cases hp' : Partner (orthGraph x) v u
    · exact ⟨Sum.inr (g.symm ⟨u, by simpa [partners] using hp'⟩), by simp [G]⟩
    · rcases blocks_iff.1 hu with h1 | ⟨h1, -, h3⟩
      · exact absurd h1 hp'
      · have hum : u ∈ mates (orthGraph x) v := by
          simp only [mates, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h1, hp'⟩
        rw [hmates] at hum
        simp only [Finset.mem_insert, Finset.mem_singleton] at hum
        rcases hum with rfl | rfl | rfl | rfl
        · exact ⟨Sum.inl (Sum.inl ⟨0, (esh 0 (by norm_num)).1 h3⟩), rfl⟩
        · exact ⟨Sum.inl (Sum.inl ⟨1, (esh 1 (by norm_num)).1 h3⟩), rfl⟩
        · exact ⟨Sum.inl (Sum.inr ⟨0, (fsh 0 (by norm_num)).1 h3⟩), rfl⟩
        · exact ⟨Sum.inl (Sum.inr ⟨1, (fsh 1 (by norm_num)).1 h3⟩), rfl⟩
  have hNbsum : ∀ φ : V → ℝ, ∑ y ∈ Nb x v, φ y = (∑ i : Fin a, φ (e i) + ∑ i : Fin b, φ (f i)) + ∑ i, φ (g i).1 := by
    intro φ
    have : Nb x v = Finset.univ.map ⟨G, hGinj⟩ := by
      ext u
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      exact ⟨fun hu => hGsurj u (mem_Nb.1 hu), fun ⟨k, hk⟩ => hk ▸ hGN k⟩
    rw [this, Finset.sum_map, Fintype.sum_sum_type, Fintype.sum_sum_type]
    rfl
  -- the turns
  have horth : ∀ k k', k ≠ k' → (∀ i j, (k, k') ≠ (.inl (.inl i), .inl (.inl j))) →
      (∀ i j, (k, k') ≠ (.inl (.inr i), .inl (.inr j))) → ⟪x (G k), x (G k')⟫_ℝ ≠ 0 := by
    intro k k' hkk h1 h2 h3
    have huw : (orthGraph x).Adj (G k) (G k') := ⟨hGinj.ne hkk, h3⟩
    have cr : ∀ i < 2, ∀ j < 2, ¬(orthGraph x).Adj (e i) (f j) := by
      intro i hi j hj hh
      exact fN j hj (mem_of_two (noSq hx) ht hvt (eT i hi).1 (eT i hi).2.symm (fA j hj).symm hh.symm)
    rcases k with (i | i) | i
    · rcases k' with (j | j) | j
      · exact h1 i j rfl
      · exact cr i (li i) j (lj j) huw
      · exact (hp j).2 ⟨_, eA i (li i), huw.symm⟩
    · rcases k' with (j | j) | j
      · exact cr j (li j) i (lj i) huw.symm
      · exact h2 i j rfl
      · exact (hp j).2 ⟨_, fA i (lj i), huw.symm⟩
    · exact (hp i).2 ⟨_, (mem_Nb.1 (hGN k')).1, huw⟩
  obtain ⟨M', hM', hgain⟩ : ∃ M' : Finset (V × V), GoodM x v M' ∧
      ∀ f : V × V → ℝ, ∑ p ∈ M', f p = ∑ p ∈ M, f (G p.1, G p.2) := by
    have inj : Function.Injective (Prod.map G G) := hGinj.prodMap hGinj
    refine ⟨M.image (Prod.map G G), ⟨⟨?_, ?_⟩, ?_⟩, fun f => ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      exact ⟨blocker_eligible hx hf (hGN _), blocker_eligible hx hf (hGN _), hGinj.ne (hM.1 q hq),
        horth _ _ (hM.1 q hq) (hMa q hq).1 (hMa q hq).2⟩
    · intro p hp p' hp' hpp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp'
      obtain ⟨h1, h2, h3, h4⟩ := hM.2 q hq q' hq' fun e => hpp (by rw [e])
      exact ⟨hGinj.ne h1, hGinj.ne h2, hGinj.ne h3, hGinj.ne h4⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      exact ⟨hGN _, hGN _⟩
    · rw [Finset.sum_image fun _ _ _ _ h => inj h]; rfl
  refine ⟨M', hM', ?_⟩
  have sumg : ∀ f : V → ℝ, ∑ u ∈ partners (orthGraph x) v, f u = ∑ i, f (g i).1 := by
    intro f
    rw [← Finset.sum_coe_sort]
    exact (Equiv.sum_comp g fun u => f u.1).symm
  have Fe : ∀ i < 2, F2 (ang (e i) - ang (f 0)) = F2 α := by
    intro i hi
    rw [ange i hi, ← hα, show (i : ℝ) * (Real.pi / 2) - α = -α + i * (Real.pi / 2) by ring, F2_quarter, F2_neg]
  have Ff : ∀ i < 2, F2 (ang (f i) - ang (e 0)) = F2 α := by
    intro i hi
    rw [angf i hi, a0, sub_zero, F2_quarter]
  -- the event
  have h1 : PatternRule.dir.real (BeatB (orthGraph x) (bases (orthGraph x)) x ω v) ≤
      PatternRule.dir.real (WLoss u w1 w2 ![0, α] (azi a b α fun i => ang (g i).1)
        (rat a b (fun i => decide (IsShared (orthGraph x) (g i).1)) ρ)) := by
    refine measureReal_mono ?_
    convert A.beat_sub h0 bases_ok hω ![0, α] ?_ G hGsurj using 1
    · congr 1
      · funext k; exact (hGang k).symm
      · funext k
        rcases k with (i | i) | i
        · rw [hrat, ite_eq_left (show IsShared (orthGraph x) (G (Sum.inl (Sum.inl i))) from shE i)]; rfl
        · rw [hrat, ite_eq_left (show IsShared (orthGraph x) (G (Sum.inl (Sum.inr i))) from shF i)]; rfl
        · rw [hrat]; simp [rat, G]
    · intro s hs hvs
      have : s ∈ basesAt (bases (orthGraph x)) v := mem_basesAt.2 ⟨hs, hvs⟩
      rw [two, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact ⟨0, e 0, e0t, e0v, a0.symm⟩
      · exact ⟨1, f 0, f0t, f0v, hα⟩
  -- the penalties
  have h2 : ∑ y ∈ Nb x v, pD x (bases (orthGraph x)) v y ≤
      ((a : ℝ) + b) * pen α + ∑ i, min (pen (ang (g i).1)) (pen (ang (g i).1 - α)) := by
    rw [hNbsum]
    have k1 : ∑ i : Fin a, pD x (bases (orthGraph x)) v (e i) ≤ a * pen α := by
      refine (Finset.sum_le_card_nsmul _ _ (pen α) fun i _ => ?_).trans (by simp)
      refine pD_le_pen ?_
      have := D_le (x := x) ht' hvt' (eN i (li i)) f0t f0v
      rwa [A.cosTwoSq_eq h0 (oe i (li i)) (of 0 (by norm_num)), Fe i (li i)] at this
    have k2 : ∑ i : Fin b, pD x (bases (orthGraph x)) v (f i) ≤ b * pen α := by
      refine (Finset.sum_le_card_nsmul _ _ (pen α) fun i _ => ?_).trans (by simp)
      refine pD_le_pen ?_
      have := D_le (x := x) ht hvt (fN i (lj i)) e0t e0v
      rwa [A.cosTwoSq_eq h0 (of i (lj i)) (oe 0 (by norm_num)), Ff i (lj i)] at this
    have k3 : ∑ i, pD x (bases (orthGraph x)) v (g i).1 ≤ ∑ i, min (pen (ang (g i).1)) (pen (ang (g i).1 - α)) := by
      refine Finset.sum_le_sum fun i _ => le_min ?_ ?_
      · refine pD_le_pen ?_
        have := D_le (x := x) ht hvt (fun h => (partner_iff.1 (hp i)).2 ⟨t, ht, hvt, h⟩) e0t e0v
        rwa [A.cosTwoSq_eq h0 (hp i).1.2 (oe 0 (by norm_num)), a0, sub_zero] at this
      · refine pD_le_pen ?_
        have := D_le (x := x) ht' hvt' (fun h => (partner_iff.1 (hp i)).2 ⟨t', ht', hvt', h⟩) f0t f0v
        rwa [A.cosTwoSq_eq h0 (hp i).1.2 (of 0 (by norm_num)), ← hα] at this
    linarith
  -- the values at the ends
  have X1 : ∀ y, ⟪x v, x y⟫_ℝ = 0 → Fend x t v y = F2 (ang y) := fun y hy => by
    rw [Fend_eq h0 hc hvt e0t e0v hy, A.cosTwoSq_eq h0 hy (oe 0 (by norm_num)), a0, sub_zero]
  have X2 : ∀ y, ⟪x v, x y⟫_ℝ = 0 → Fend x t' v y = F2 (ang y - α) := fun y hy => by
    rw [Fend_eq h0 hc' hvt' f0t f0v hy, A.cosTwoSq_eq h0 hy (of 0 (by norm_num)), hα]
  -- the contacts
  have fe : ∀ i < 2, (free x t (e i) : ℝ) = 0 ∧ (free x t' (e i) : ℝ) = if i < a then 1 else 0 := by
    intro i hi
    refine ⟨by rw [free_self (eT i hi).1]; simp, ?_⟩
    have := free_mate hx ht ht' hvt hvt' htt (eT i hi).1 (eT i hi).2
    rw [numBases_eq hf, if_congr (esh i hi) rfl rfl] at this
    split_ifs at this ⊢
    · have : free x t' (e i) = 1 := by omega
      rw [this]; simp
    · have : free x t' (e i) = 0 := by omega
      rw [this]; simp
  have ff : ∀ i < 2, (free x t' (f i) : ℝ) = 0 ∧ (free x t (f i) : ℝ) = if i < b then 1 else 0 := by
    intro i hi
    refine ⟨by rw [free_self (fT i hi).1]; simp, ?_⟩
    have := free_mate hx ht' ht hvt' hvt htt.symm (fT i hi).1 (fT i hi).2
    rw [numBases_eq hf, if_congr (fsh i hi) rfl rfl] at this
    split_ifs at this ⊢
    · have : free x t (f i) = 1 := by omega
      rw [this]; simp
    · have : free x t (f i) = 0 := by omega
      rw [this]; simp
  have h3 : con x (bases (orthGraph x)) v = ((a : ℝ) + b) * jc (F2 α) +
      ∑ i, (if decide (IsShared (orthGraph x) (g i).1) = true then 2 else 1) *
        (jc (F2 (ang (g i).1)) + jc (F2 (ang (g i).1 - α))) := by
    rw [con, conG_eq h0, two, Finset.sum_pair htt, sum_adj, sum_adj, sumg, sumg, sum4, sum4]
    rw [(fe 0 (by norm_num)).1, (fe 1 (by norm_num)).1, (fe 0 (by norm_num)).2, (fe 1 (by norm_num)).2,
      (ff 0 (by norm_num)).1, (ff 1 (by norm_num)).1, (ff 0 (by norm_num)).2, (ff 1 (by norm_num)).2]
    have q1 : ∀ i < 2, Fend x t' v (e i) = F2 α := fun i hi => by
      have := Fe i hi; rw [← hα] at this; rw [X2 _ (oe i hi), this]
    have q2 : ∀ i < 2, Fend x t v (f i) = F2 α := fun i hi => by
      have := Ff i hi; rw [a0, sub_zero] at this; rw [X1 _ (of i hi), this]
    rw [q1 0 (by norm_num), q1 1 (by norm_num), q2 0 (by norm_num), q2 1 (by norm_num)]
    have sa := sum_lt ha2 (jc (F2 α))
    have sb := sum_lt hb2 (jc (F2 α))
    simp only [mul_add, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, zero_add, add_zero, add_mul] at sa sb ⊢
    have e1 : ∀ i, (free x t (g i).1 : ℝ) * jc (Fend x t v (g i).1) =
        if decide (IsShared (orthGraph x) (g i).1) = true then 2 * jc (F2 (ang (g i).1)) else jc (F2 (ang (g i).1)) := by
      intro i
      rw [free_partner hx (hp i) ht hvt, X1 _ (hp i).1.2, numBases_ite hf]
      by_cases hs : IsShared (orthGraph x) (g i).1 <;> simp [hs]
    have e2 : ∀ i, (free x t' (g i).1 : ℝ) * jc (Fend x t' v (g i).1) =
        if decide (IsShared (orthGraph x) (g i).1) = true then 2 * jc (F2 (ang (g i).1 - α))
          else jc (F2 (ang (g i).1 - α)) := by
      intro i
      rw [free_partner hx (hp i) ht' hvt', X2 _ (hp i).1.2, numBases_ite hf]
      by_cases hs : IsShared (orthGraph x) (g i).1 <;> simp [hs]
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_congr rfl fun i _ => e2 i]
    linarith
  have h4 : sh x (bases (orthGraph x)) v = js (F2 α) := by
    have : {B ∈ bases (orthGraph x) | v ∈ B} = {t, t'} := by rw [← two]; rfl
    have h2 : ({t, t'} : Finset (Finset V)).powersetCard 2 = {{t, t'}} := by
      rw [← Finset.card_pair htt, Finset.powersetCard_self]
    rw [sh, this, h2, Finset.sum_singleton, JS_pair htt, Jp_shared h0 hc hc' hvt hvt' e0t f0t e0v f0v,
      A.cosTwoSq_eq h0 (oe 0 (by norm_num)) (of 0 (by norm_num)), Fe 0 (by norm_num)]
  have h5 : ∑ y ∈ Nb x v, max 0 (18000 * pD x (bases (orthGraph x)) v y - r v y) =
      18000 * ∑ y ∈ Nb x v, pD x (bases (orthGraph x)) v y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hres, sub_zero, max_eq_right (mul_nonneg (by norm_num) (pD_nonneg _ _))]
  have h6 : ∑ p ∈ M', max 0 (18000 * rw' x p.1 p.2 - r v p.1 - r v p.2) =
      18000 * ∑ p ∈ M, rew (azi a b α (fun i => ang (g i).1) p.1) (azi a b α (fun i => ang (g i).1) p.2) := by
    rw [hgain, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have orth : ∀ k, ⟪x v, x (G k)⟫_ℝ = 0 := fun k => (mem_Nb.1 (hGN k)).1.2
    rw [hres, hres, sub_zero, sub_zero, rw_eq hx A (orth _) (orth _), hGang, hGang,
      max_eq_right (mul_nonneg (by norm_num) (show (0 : ℝ) ≤ rew _ _ from le_max_left _ _))]
  -- the deductions
  have h7 : ∑ y ∈ partners (orthGraph x) v, dv x v y =
      ∑ i, ded (decide (a + b + m + cnt (fun i => decide (IsShared (orthGraph x) (g i).1)) = 4))
        (decide (IsShared (orthGraph x) (g i).1)) (F2 (ang (g i).1)) (F2 (ang (g i).1 - α)) := by
    have hk : a + b + m + cnt (fun i => decide (IsShared (orthGraph x) (g i).1)) = kk (orthGraph x) v := by
      have h1 : cnt (fun i => decide (IsShared (orthGraph x) (g i).1)) = qq (orthGraph x) v := by
        unfold cnt qq
        refine Finset.card_bij (fun i _ => (g i).1) (fun i hi => Finset.mem_filter.2 ⟨(g i).2, by simpa using hi⟩)
          (fun i _ j _ h => g.injective (Subtype.ext h)) fun u hu => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
        exact ⟨g.symm ⟨u, h1⟩, by simp [h2], by simp⟩
      have h2 : m = mm (orthGraph x) v := by
        have := Fintype.card_congr g
        rwa [Fintype.card_fin, Fintype.card_coe] at this
      rw [h1, h2, hab]; rfl
    rw [sumg, hk]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : sm x v (g i).1 = F2 (ang (g i).1) + F2 (ang (g i).1 - α) := by
      rw [sm, two, Finset.sum_pair htt, X1 _ (hp i).1.2, X2 _ (hp i).1.2]
    have e2 : sd x v (g i).1 = (F2 (ang (g i).1) - F2 (ang (g i).1 - α)) ^ 2 := by
      rw [sd, e1, two, Finset.sum_pair htt, X1 _ (hp i).1.2, X2 _ (hp i).1.2]; ring
    rw [dv, ite_eq_left hv, e1, e2, ded]
    by_cases hs : IsShared (orthGraph x) (g i).1 <;> by_cases hk4 : kk (orthGraph x) v = 4 <;> simp [hs, hk4]
  unfold costS cost
  rw [h5, h6, h3, h4, h7]
  linarith [h1, h2]

end ManyMates
