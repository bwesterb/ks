import TwentySevenExtra.Drop
import TwentySevenExtra.Statement
import BlockedCandidates.Second

/-!
# The marks towards one ray (section 2): the averages

`Saves T c Y`: for `y ∈ Y z` the rays `z, c, y` are a path of candidates whose mark at `z` need not be paid.  `spF`: these marks at one direction.  `second_spare`: the average.
`hub_marks`: at the middle of the tree the four marks towards `c` cost `3 (V - 57000)` less than `4 V`.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace TwentySevenExtra

open Classical TriangleRules
open NoFourfold (Covered Shared through)
open TakeOver PatternRule FlatBudget SharedOnce BlockedCandidates
open TwoAverages (Cand measurable_cand)
open Turns (nx nx_norm nx_zero)
open ReflectedRepairs (ex cm)
open Polygon (Frame)
open Mates (at')

variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E} {c : V} {Y : V → Finset V}

/-- For `y ∈ Y z` the path `z, c, y`: `z` and `c` in a base `A`, `c` and `y` in another base `D`, `y` a leaf. -/
def Saves (T : Finset (Finset V)) (c : V) (Y : V → Finset V) : Prop := ∀ z, ∀ y ∈ Y z, Shared T z ∧ Shared T c ∧
  ∃ A ∈ T, c ∈ A ∧ z ∈ A ∧ z ≠ c ∧ ∃ D ∈ T, D ≠ A ∧ c ∈ D ∧ y ∈ D ∧ y ≠ c ∧ Leaf T D y

/-- The marks at `z` that are saved at `p`. -/
noncomputable def spF (T : Finset (Finset V)) (x : V → E) (c : V) (Y : V → Finset V) (z : V) (p : E) : ℝ :=
  ∑ y ∈ Y z, (Al T x z c ∩ {p | Cand p (nx x y)}).indicator 1 p

lemma sp_zero {z : V} {p : E} (h : ¬Cand p (nx x z)) : spF T x c Y z p = 0 :=
  Finset.sum_eq_zero fun _ _ => Set.indicator_of_notMem (fun k => h k.1.1.1) _

lemma sp_mean (z : V) : Integrable (spF T x c Y z) dir ∧ ∫ p, spF T x c Y z p ∂dir = ∑ y ∈ Y z, dir.real (Al T x z c ∩ {p | Cand p (nx x y)}) := by
  have j := fun y => ind ((mAl (T := T) (x := x) z c).inter (mCd (x := x) y))
  refine ⟨integrable_finsetSum _ fun y _ => j y, ?_⟩
  unfold spF
  rw [integral_finsetSum _ fun y _ => j y]
  exact Finset.sum_congr rfl fun y _ => integral_indicator_one ((mAl z c).inter (mCd y))

variable [Fintype V]

section
variable (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T)
include hx hT hF

/-- A saved mark is a mark, and at most one is counted. -/
lemma sp_le (hY : Saves T c Y) {z : V} {p : E} : spF T x c Y z p ≤ if Spare T (cands x p) z then 1 else 0 := by
  by_cases h : ∃ y ∈ Y z, p ∈ Al T x z c ∩ {p | Cand p (nx x y)}
  · obtain ⟨y, hy, h1, h2⟩ := h
    have hL := linear_of_embedding hx hT
    obtain ⟨sz, -, A, hA, cA, zA, zc, D, hD, DA, cD, yD, yc, F, hF', FD, yF, pr⟩ := hY z y hy
    obtain ⟨B, hB, zB, BA⟩ : ∃ B ∈ T, z ∈ B ∧ B ≠ A := by
      obtain ⟨s, h1, t, h2, st, vs, vt⟩ := sz
      by_cases e : s = A
      · exact ⟨t, h2, vt, fun e' => st (e.trans e'.symm)⟩
      · exact ⟨s, h1, vs, e⟩
    have cB : c ∉ B := fun h => BA (hL.eq hB hA zc zB h zA cA)
    have mk : Marked T (cands x p) z := ⟨B, hB, zB, fun w wB wC => by
      by_contra n
      exact h1.2 ⟨B, hB, zB, cB, w, wB, n, mem_cands.1 wC⟩⟩
    rw [if_pos ⟨mem_cands.2 h1.1.1, mk, A, hA, zA, c, cA, mem_cands.2 h1.1.2, zc.symm, D, hD, DA, cD, y, yD, mem_cands.2 h2, yc, F, hF', FD, yF, pr⟩]
    unfold spF
    rw [Finset.sum_eq_single_of_mem y hy, Set.indicator_of_mem (show p ∈ Al T x z c ∩ {p | Cand p (nx x y)} from ⟨h1, h2⟩)]
    · rfl
    intro y' hy' ne
    refine Set.indicator_of_notMem (fun h => ?_) _
    obtain ⟨-, -, A', hA', cA', zA', -, D', hD', DA', cD', yD', yc', -⟩ := hY z y' hy'
    obtain rfl : A' = A := hL.eq hA' hA zc zA' cA' zA cA
    have : D' = D := by
      by_contra n
      have := (Finset.card_le_card (show ({A', D, D'} : Finset (Finset V)) ⊆ through T c from fun X hX => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl | rfl <;> exact mem_through.2 ⟨by assumption, by assumption⟩)).trans (hF c)
      rw [Finset.card_eq_three.2 ⟨A', D, D', DA.symm, DA'.symm, fun e => n e.symm, rfl⟩] at this
      omega
    subst this
    exact not_three hx hT hD cD yD yD' yc.symm yc'.symm ne.symm h1.1.2 h2 h.2
  · push Not at h
    unfold spF
    rw [Finset.sum_eq_zero fun y hy => Set.indicator_of_notMem (h y hy) _]
    split_ifs <;> norm_num

/-- **The charge at one direction.** -/
lemma spare_shared (hY : Saves T c Y) {p : E} {v : V} (hv : v ∈ cands x p) (hs : Shared T v) :
    ((dropCharge T (cands x p) G v - if Spare T (cands x p) v then 1 else 0 : ℕ) : ℝ) ≤ dF G T x v p - spF T x c Y v p := by
  have a := drop_shared (G := G) hx hT hF hv hs
  have b := sp_le hx hT hF hY (z := v) (p := p)
  by_cases h : Spare T (cands x p) v
  swap
  · rw [if_neg h] at b ⊢; rw [Nat.sub_zero]; linarith
  rw [if_pos h] at b ⊢
  have one : 1 ≤ dropCharge T (cands x p) G v := by
    obtain ⟨vC, mv, A, hA, vA, w, wA, wC, wv, D, hD, DA, wD, -⟩ := h
    have m : Marked T (cands x p) v ∧ Joined T (cands x p) v := ⟨mv, A, hA, vA, w, wA, wC, wv, A, hA, D, hD, DA.symm, wA, wD⟩
    unfold dropCharge twiceCharge
    split_ifs <;> omega
  rw [Nat.cast_sub one]; push_cast; linarith

/-- All charges at one direction. -/
lemma spare_point (hY : Saves T c Y) (unc : GraphUncolourable G T) {p : E}
    (hp : ∀ u v : {v // v ∈ T.biUnion id}, (orthGraph x).Adj u.1 v.1 → ⟪p, nx x u⟫_ℝ ^ 2 ≠ ⟪p, nx x v⟫_ℝ ^ 2) :
    0 ≤ ∑ v with Shared T v, (dF G T x v p - spF T x c Y v p) + ∑ v with Covered T v ∧ ¬Shared T v, prF G T x v p ∧
    ((∀ R ∈ OddCycles.oddRings T, p ∉ OddCycles.keep x R) →
      2 ≤ ∑ v with Shared T v, (dF G T x v p - spF T x c Y v p) + ∑ v with Covered T v ∧ ¬Shared T v, prF G T x v p) := by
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
  have le : ((∑ v ∈ cands x p with Covered T v, (dropCharge T (cands x p) G v - if Spare T (cands x p) v then 1 else 0) : ℕ) : ℝ) ≤
      ∑ v with Shared T v, (dF G T x v p - spF T x c Y v p) + ∑ v with Covered T v ∧ ¬Shared T v, prF G T x v p := by
    have h := sum_covered (T := T) fun v => if v ∈ cands x p then ((dropCharge T (cands x p) G v - if Spare T (cands x p) v then 1 else 0 : ℕ) : ℝ) else 0
    rw [← Finset.sum_filter, Finset.filter_filter] at h
    have e : ((∑ v ∈ cands x p with Covered T v, (dropCharge T (cands x p) G v - if Spare T (cands x p) v then 1 else 0) : ℕ) : ℝ) =
        ∑ v with Covered T v ∧ v ∈ cands x p, ((dropCharge T (cands x p) G v - if Spare T (cands x p) v then 1 else 0 : ℕ) : ℝ) := by
      push_cast
      exact Finset.sum_congr (by ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto) fun _ _ => rfl
    rw [e, h]
    refine add_le_add (Finset.sum_le_sum fun v hv => ?_) (Finset.sum_le_sum fun v hv => ?_)
    · by_cases k : v ∈ cands x p <;> simp only [k, if_true, if_false]
      · exact spare_shared hx hT hF hY k (Finset.mem_filter.1 hv).2
      · rw [sp_zero fun h => k (mem_cands.2 h), sub_zero]; exact dF_nonneg hx hT v k
    · have hv := (Finset.mem_filter.1 hv).2
      by_cases k : v ∈ cands x p <;> simp only [k, if_true, if_false]
      · refine le_trans (Nat.cast_le.2 (Nat.sub_le _ _)) ?_; unfold dropCharge; rw [if_neg fun h => hv.2 h.1]; exact charge_private k hv.1 hv.2
      · exact (nonneg_out k).2
  refine ⟨(Nat.cast_nonneg _).trans le, fun out => le_trans ?_ le⟩
  have := charge_spared G T (cands x p) (fun t ht => (hT t ht).isClique) (linear_of_embedding hx hT) hF hC (fun k B v hB => by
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
theorem second_spare (hY : Saves T c Y) (unc : GraphUncolourable G T) : 2 - 2 * 0.014509 * (OddCycles.oddRings T).card ≤
    ∑ v with Shared T v, ∫ p, (dF G T x v p - spF T x c Y v p) ∂dir + ∑ v with Covered T v ∧ ¬Shared T v, ∫ p, prF G T x v p ∂dir := by
  have hr := rays_of hx
  have hB := basesOf hx hT
  have hL := linear_of_embedding hx hT
  have i1 : ∀ v ∈ Finset.univ.filter (Shared T), Integrable (fun p => dF G T x v p - spF T x c Y v p) dir := fun v hv => ((dF_mean (G := G) hx hT (Finset.mem_filter.1 hv).2).1).sub (sp_mean (T := T) (x := x) (c := c) (Y := Y) v).1
  have i2 := fun v (hv : v ∈ Finset.univ.filter fun v => Covered T v ∧ ¬Shared T v) =>
    (mean_private (G := G) hx hT (Finset.mem_filter.1 hv).2.1 (Finset.mem_filter.1 hv).2.2).1
  rw [← integral_finsetSum _ i1, ← integral_finsetSum _ i2, ← integral_add (integrable_finsetSum _ i1) (integrable_finsetSum _ i2)]
  have cc : ∫ p, (2 - ∑ R ∈ OddCycles.oddRings T, 2 * (OddCycles.keep x R).indicator (1 : E → ℝ) p) ∂dir =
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
  rw [← cc]
  refine integral_mono_ae ((integrable_const _).sub (integrable_finsetSum _ fun R _ => (ind (OddCycles.measurable_keep R)).const_mul 2))
    ((integrable_finsetSum _ i1).add (integrable_finsetSum _ i2)) ?_
  filter_upwards [TwoAverages.no_ties hr] with p hp
  obtain ⟨h1, h2⟩ := spare_point hx hT hF hY unc hp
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


omit [Fintype V] in
/-- **Complementary angles**: the mark at `z` towards `v`, less its parts where a mate of `v` in another base `{v, y, y'}` is a candidate. -/
lemma two_mates {B : ℝ} (hB : PairedMarks B) {A : Finset V} (hA : A ∈ T) {v z y y' : V} (vA : v ∈ A) (zA : z ∈ A) (vz : v ≠ z) (sz : Shared T z)
    (vy : G.Adj v y) (vy' : G.Adj v y') (yy' : G.Adj y y') :
    dir.real (Al T x z v) - dir.real (Al T x z v ∩ {p | Cand p (nx x y)}) - dir.real (Al T x z v ∩ {p | Cand p (nx x y')}) ≤ B / 10 ^ 7 := by
  obtain ⟨u, u', f1, a1, -⟩ := al_eq hx hT hF hA vA zA vz sz
  obtain ⟨w, fr⟩ : ∃ w : E, Frame (nx x v) (nx x z) w := by
    obtain ⟨b, d, e, -, -, -, f⟩ := TwoAverages.mates (rays_of hx) (SharedOnce.basesOf hx hT) hA vA
    rw [e] at zA
    simp only [Finset.mem_insert, Finset.mem_singleton] at zA
    rcases zA with h | rfl | rfl
    exacts [absurd h.symm vz, ⟨_, f⟩, ⟨_, frame_swap f⟩]
  obtain ⟨w1, h1, β, hβ, y1⟩ := quarter fr (nx_norm hx.ne_zero y) (nx_zero (hx.orth _ _ vy))
  obtain ⟨w2, h2, β', hβ', y2⟩ := quarter fr (nx_norm hx.ne_zero y') (nx_zero (hx.orth _ _ vy'))
  have o : ⟪nx x y, nx x y'⟫_ℝ = 0 := nx_zero (hx.orth _ _ yy')
  have c1 : 0 ≤ Real.cos β := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩
  have c2 : 0 ≤ Real.cos β' := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hβ'.1, Real.pi_pos], hβ'.2⟩
  have s1 : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ.1 (by linarith [hβ.2, Real.pi_pos])
  have s2 : 0 ≤ Real.sin β' := Real.sin_nonneg_of_nonneg_of_le_pi hβ'.1 (by linarith [hβ'.2, Real.pi_pos])
  have q0 := fr.bc
  have q0' : ⟪w, nx x z⟫_ℝ = 0 := by rw [real_inner_comm]; exact q0
  have q1 : ⟪nx x z, nx x z⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, fr.nb]; norm_num
  have q2 : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, fr.nc]; norm_num
  have two : Real.cos β * Real.cos β' + Real.sin β * Real.sin β' = 0 ∨ Real.cos β * Real.cos β' - Real.sin β * Real.sin β' = 0 := by
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases y1 with e | e <;> rcases y2 with e' | e' <;> rw [e, e'] at o <;>
      simp only [at', inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right, q0, q0', q1, q2, smul_neg] at o <;>
      first
      | (left; linarith)
      | (right; linarith)
  have sum : Real.cos (β + β') = 0 := by
    rw [Real.cos_add]
    rcases two with h | h
    · have := mul_nonneg c1 c2; have := mul_nonneg s1 s2; linarith
    · exact h
  have bb : β' = Real.pi / 2 - β := by
    have := Real.injOn_cos (show β + β' ∈ Set.Icc 0 Real.pi from ⟨by linarith [hβ.1, hβ'.1], by linarith [hβ.2, hβ'.2]⟩)
      (show Real.pi / 2 ∈ Set.Icc 0 Real.pi from ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩) (by rw [sum, Real.cos_pi_div_two])
    linarith
  obtain ⟨s, k1⟩ := mark_iso fr h1 y1 f1
  obtain ⟨s', k2⟩ := mark_iso fr h2 y2 f1
  have := hB β hβ s s'
  rw [← bb, ← k1, ← k2] at this
  rw [a1, le_div_iff₀ (by norm_num)]
  linarith

/-- The savings in the tree: `d`, `e` at the marks of `a`, `b`, and `a` at the marks of `d`, `e`. -/
noncomputable def hubY (a b d e : V) (z : V) : Finset V := if z = a ∨ z = b then {d, e} else if z = d ∨ z = e then {a} else ∅

omit [Fintype V] in
lemma hub_apart {a b d e : V} (h : Hub T c a b d e) : a ≠ d ∧ a ≠ e ∧ b ≠ d ∧ b ≠ e := by
  have hL := linear_of_embedding hx hT
  have key : ∀ u ∈ ({c, a, b} : Finset V), u ∈ ({c, d, e} : Finset V) → c = u := fun u h1 h2 => by
    by_contra n; exact h.diff (hL.eq h.one h.two n (by simp) h1 (by simp) h2)
  obtain ⟨-, -, ca, cb, cd, ce⟩ := h.ne
  exact ⟨fun h => ca (key a (by simp) (by simp [h])), fun h => ca (key a (by simp) (by simp [h])), fun h => cb (key b (by simp) (by simp [h])),
    fun h => cb (key b (by simp) (by simp [h]))⟩

omit [Fintype V] hx hT hF in
lemma hub_saves {a b d e : V} (h : Hub T c a b d e) : Saves T c (hubY a b d e) := by
  obtain ⟨ab, de, ca, cb, cd, ce⟩ := h.ne
  obtain ⟨sc, sa, sb, sd, se⟩ := h.shared
  obtain ⟨la, ld, le⟩ := h.leaf
  intro z y hy
  unfold hubY at hy
  split_ifs at hy with h1 h2
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    refine ⟨by rcases h1 with rfl | rfl <;> assumption, sc, _, h.one, by simp, by rcases h1 with rfl | rfl <;> simp, by rcases h1 with rfl | rfl <;> exact Ne.symm ‹_›, _, h.two, h.diff.symm,
      by simp, by rcases hy with rfl | rfl <;> simp, by rcases hy with rfl | rfl <;> exact Ne.symm ‹_›, by rcases hy with rfl | rfl <;> assumption⟩
  · obtain rfl := Finset.mem_singleton.1 hy
    exact ⟨by rcases h2 with rfl | rfl <;> assumption, sc, _, h.two, by simp, by rcases h2 with rfl | rfl <;> simp, by rcases h2 with rfl | rfl <;> exact Ne.symm ‹_›, _, h.one, h.diff,
      by simp, by simp, ca.symm, la⟩
  · simp at hy

/-- **The four marks towards the middle ray.** -/
lemma hub_marks {B : ℝ} (hB : PairedMarks B) {a b d e : V} (h : Hub T c a b d e) :
    ∑ A ∈ through T c, ∑ w ∈ mt T A c, dir.real (Al T x w c) - ∑ z with Shared T z, ∑ y ∈ hubY a b d e z, dir.real (Al T x z c ∩ {p | Cand p (nx x y)}) ≤
      FlatBudget.Z T c * 0.0245926 - 3 * (0.0245926 - B / 10 ^ 7) := by
  have hL := linear_of_embedding hx hT
  obtain ⟨ad, ae, bd, be⟩ := hub_apart hx hT hF h
  obtain ⟨ab, de, ca, cb, cd, ce⟩ := h.ne
  obtain ⟨sc, sa, sb, sd, se⟩ := h.shared
  have th : through T c = {{c, a, b}, {c, d, e}} := (Finset.eq_of_subset_of_card_le (fun t ht => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    exacts [mem_through.2 ⟨h.one, by simp⟩, mem_through.2 ⟨h.two, by simp⟩]) (by rw [Finset.card_pair h.diff]; exact hF c)).symm
  have m1 : mt T {c, a, b} c = {a, b} := by
    ext u; rw [mem_mt]; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, -⟩; tauto
    · rintro (rfl | rfl)
      exacts [⟨ca.symm, by simp, sa⟩, ⟨cb.symm, by simp, sb⟩]
  have m2 : mt T {c, d, e} c = {d, e} := by
    ext u; rw [mem_mt]; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, -⟩; tauto
    · rintro (rfl | rfl)
      exacts [⟨cd.symm, by simp, sd⟩, ⟨ce.symm, by simp, se⟩]
  have zz : FlatBudget.Z T c = 4 := by
    unfold FlatBudget.Z; rw [th, Finset.sum_pair h.diff, m1, m2, Finset.card_pair ab, Finset.card_pair de]
  have sv : ∑ z with Shared T z, ∑ y ∈ hubY a b d e z, dir.real (Al T x z c ∩ {p | Cand p (nx x y)}) =
      ∑ z ∈ ({a, b, d, e} : Finset V), ∑ y ∈ hubY a b d e z, dir.real (Al T x z c ∩ {p | Cand p (nx x y)}) := by
    refine (Finset.sum_subset (fun z hz => ?_) fun z _ hz => ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> simpa
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      unfold hubY; rw [if_neg (by tauto), if_neg (by tauto), Finset.sum_empty]
  have Ya : hubY a b d e a = {d, e} := by simp [hubY]
  have Yb : hubY a b d e b = {d, e} := by simp [hubY]
  have Yd : hubY a b d e d = {a} := by simp [hubY, ad.symm, bd.symm]
  have Ye : hubY a b d e e = {a} := by simp [hubY, ae.symm, be.symm]
  rw [sv, zz, th, Finset.sum_pair h.diff, m1, m2, Finset.sum_pair ab, Finset.sum_pair de, Finset.sum_insert (by simp [ab, ad, ae]), Finset.sum_insert (by simp [bd, be]),
    Finset.sum_pair de, Ya, Yb, Yd, Ye]
  simp only [Finset.sum_pair de, Finset.sum_singleton]
  have cl1 := (hT _ h.one).isClique
  have cl2 := (hT _ h.two).isClique
  have acd : G.Adj c d := cl2 (by simp) (by simp) cd
  have ace : G.Adj c e := cl2 (by simp) (by simp) ce
  have ade : G.Adj d e := cl2 (by simp) (by simp) de
  have aca : G.Adj c a := cl1 (by simp) (by simp) ca
  have t1 := two_mates hx hT hF hB h.one (v := c) (z := a) (by simp) (by simp) ca sa acd ace ade
  have t2 := two_mates hx hT hF hB h.one (v := c) (z := b) (by simp) (by simp) cb sb acd ace ade
  have t3 := paired hx hT hF hB h.two rfl cd ce de sd se aca
  have b1 := al_mean hx hT hL sd h.two (v := d) (w := c) (by simp) (by simp) cd
  have b2 := al_mean hx hT hL se h.two (v := e) (w := c) (by simp) (by simp) ce
  push_cast
  have : 2 * B / 10 ^ 7 = 2 * (B / 10 ^ 7) := by ring
  linarith

/-- The charges of all centres. -/
lemma centres_spare {B : ℝ} (hB : PairedMarks B) (hB' : 2 * B / 10 ^ 7 ≤ 2 * 0.0245926) {a b d e : V} (h : Hub T c a b d e) (h0 : ex G T c = 0) :
    ∑ v with Shared T v, ∫ p, (dF G T x v p - spF T x c (hubY a b d e) v p) ∂dir ≤
      ∑ v with Shared T v, (ex G T v * TwoAverages.h0 + FlatBudget.Z T v * 0.0245926) - (capped G T + 3) * (0.0245926 - B / 10 ^ 7) := by
  rw [Finset.sum_congr rfl fun v hv => integral_sub (dF_mean (G := G) hx hT (Finset.mem_filter.1 hv).2).1 (sp_mean (T := T) (x := x) (c := c) (Y := hubY a b d e) v).1,
    Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun v hv => (dF_mean (G := G) hx hT (Finset.mem_filter.1 hv).2).2, Finset.sum_congr rfl fun v _ => (sp_mean (T := T) (x := x) (c := c) (Y := hubY a b d e) v).2,
    Finset.sum_sub_distrib, Finset.sum_add_distrib,
    swap_marks hT, capped_eq, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
  have mc : c ∈ Finset.univ.filter (Shared T) := by simpa using h.shared.1
  have hub := hub_marks hx hT hF hB h
  have rest := Finset.sum_le_sum fun v (hv : v ∈ (Finset.univ.filter (Shared T)).erase c) =>
    centre_marks (G := G) hx hT hF hB hB' (Finset.mem_filter.1 (Finset.mem_of_mem_erase hv)).2
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at rest
  have off : 0 ≤ ∑ u ∈ ext G T c, ∑ z ∈ hm T c, dir.real (Al T x z c ∩ {p | Cand p (nx x u)}) := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have e : ∑ v with Shared T v, (if Cap T v then ((min (ex G T v) 2 : ℕ) : ℝ) else 0) * (0.0245926 - B / 10 ^ 7) =
      ∑ v ∈ (Finset.univ.filter (Shared T)).erase c, if Cap T v then ((min (ex G T v) 2 : ℕ) : ℝ) * (0.0245926 - B / 10 ^ 7) else 0 := by
    rw [← Finset.add_sum_erase _ _ mc, h0]
    simp only [Nat.zero_min, Nat.cast_zero, ite_self, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
  rw [e, ← Finset.add_sum_erase _ (fun v => ∑ A ∈ through T v, ∑ w ∈ mt T A v, dir.real (Al T x w v)) mc,
    ← Finset.add_sum_erase _ (fun v => ∑ u ∈ ext G T v, ∑ z ∈ BlockedCandidates.hm T v, dir.real (Al T x z v ∩ {p | Cand p (nx x u)})) mc,
    ← Finset.add_sum_erase _ (fun v => (FlatBudget.Z T v : ℝ) * 0.0245926) mc]
  linarith
end

end TwentySevenExtra
