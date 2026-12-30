import SinksCandidates.Sink
import SinksCandidates.Angle
import SharedOnce.Mean
import ReflectedRepairs.Main

/-!
# Both estimates with the saving for private rays with one extra neighbour (046b, section 2)

`cc v` is the candidate cost of a private ray, in units of `10⁻⁷`.  `cost3`: (3); `cost4`: (4).  `pairJ`: two private rays of one base are within
their payment `payJ` in the joint estimate.  `joint_real`: (2).
-/

open MeasureTheory
open scoped InnerProductSpace

namespace SinksCandidates

open Classical TriangleRules ReflectedRepairs
open NoFourfold (Covered Shared through Extra)
open FlatBudget TakeOver PatternRule
open SharedOnce (prF shF Pr Bo)
open Turns (nx nx_norm nx_zero)
open TwoAverages (Cand)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

/-- What a private ray pays in (2). -/
noncomputable def payJ (m : ℕ) : ℝ := 25 * (145450 * m - 2540 * (m - 2 : ℕ)) - if m = 1 then 1207000 else 0

/-- The candidate cost of a private ray. -/
noncomputable def cc (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (v : V) : ℝ := 10 ^ 7 / 2 * ∫ p, prF G T x v p ∂dir

omit [Fintype V] in
lemma priv_of {v : V} (pv : (through T v).card = 1) : Covered T v ∧ ¬Shared T v :=
  ⟨covered_iff.2 pv.ge, fun h => by have := shared_iff.1 h; omega⟩

/-- An orthogonal ray `y` of `a`, `a` itself and one of the mates `b`, `c`: at least `2 h(π/4)`. -/
lemma low_pair {a b c y : E} (h : Polygon.Frame a b c) {t : ℝ} (ht : (0 < t ∧ t < Real.pi / 2) ∨ (Real.pi / 2 < t ∧ t < Real.pi))
    (e : y = Mates.at' b c t ∨ y = -Mates.at' b c t) :
    0.064724 ≤ dir.real {p | Cand p a ∧ (Cand p b ∨ Cand p c) ∧ Cand p y} := by
  have cy : ∀ p, Cand p y ↔ Cand p (Mates.at' b c t) := fun p => by
    rcases e with e | e <;> rw [e]
    exact cand_neg _ _
  rcases ht with ht | ht
  · refine (SharedOnce.both_low h ht.1.le ht.2.le).trans (le_of_eq ?_)
    congr 1; ext p
    simp only [TwoAverages.BothA, Set.mem_ofPred_eq, Finset.mem_singleton, exists_eq_left, cy]
  · have h' : Polygon.Frame a c (-b) := ⟨h.na, h.nc, by rw [norm_neg]; exact h.nb, h.ac, by rw [inner_neg_right, h.ab, neg_zero],
      by rw [inner_neg_right, real_inner_comm, h.bc, neg_zero]⟩
    refine (SharedOnce.both_low h' (t := t - Real.pi / 2) (by linarith [ht.1]) (by linarith [ht.2])).trans (le_of_eq ?_)
    congr 1; ext p
    have e1 : Mates.at' c (-b) (t - Real.pi / 2) = Mates.at' b c t := by
      unfold Mates.at'; rw [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, smul_neg, neg_smul, neg_neg, add_comm]
    simp only [TwoAverages.BothA, Set.mem_ofPred_eq, Finset.mem_singleton, exists_eq_left, cy, e1, cand_neg]
    rw [or_comm]

section
variable (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t)
include hx hT

/-- **(3)**, the local bound of 045b. -/
lemma cost3 {v : V} (pv : (through T v).card = 1) :
    17 * mass (Lo G T x v) + 8 * cc G T x v ≤ 25 * (145450 * (ext G T v).card - 2540 * ((ext G T v).card - 2 : ℕ)) := by
  have h := (SharedOnce.mean_private hx hT (priv_of pv).1 (priv_of pv).2).2
  rw [← SharedOnce.card_ext] at h
  generalize (ext G T v).card = m at *
  have al : OddCycles.al17 m = 25 * 145450 / 10 ^ 7 * (m : ℝ) - 25 * 2540 / 10 ^ 7 * ((m - 2 : ℕ) : ℝ) := by
    unfold OddCycles.al17
    rcases le_total 2 m with h | h
    · rw [min_eq_left h, Nat.cast_sub h]; push_cast; ring
    · rw [min_eq_right h, Nat.sub_eq_zero_of_le h]; push_cast; ring
  rw [al] at h
  unfold mass cc
  linarith

lemma cc_eq {v : V} (pv : (through T v).card = 1) :
    cc G T x v = 10 ^ 7 / 2 * ((ext G T v).card * TwoAverages.h0 - dir.real (Bo G T x v)) := by
  have i1 := integrable_finsetSum (μ := dir) (ext G T v) fun u _ => SharedOnce.ind (SharedOnce.mPr (x := x) v u)
  unfold cc prF
  rw [integral_sub i1 (SharedOnce.ind (SharedOnce.mBo v)), integral_finsetSum _ fun u _ => SharedOnce.ind (SharedOnce.mPr v u),
    integral_indicator_one (SharedOnce.mBo v),
    Finset.sum_congr rfl fun u _ => integral_indicator_one (SharedOnce.mPr v u),
    Finset.sum_congr rfl fun u hu => SharedOnce.pr_mean hx hT (priv_of pv).1 hu, Finset.sum_const, nsmul_eq_mul]

lemma cc_of {v : V} (pv : (through T v).card = 1) {q : ℝ} (h : q ≤ dir.real (Bo G T x v)) :
    cc G T x v ≤ 446582 * (ext G T v).card - 10 ^ 7 / 2 * q := by
  have m := mul_le_mul_of_nonneg_left (abs_le.1 TwoAverages.h0_num).2 (Nat.cast_nonneg (ext G T v).card : (0:ℝ) ≤ _)
  have p : (0:ℝ) ≤ (ext G T v).card := Nat.cast_nonneg _
  rw [cc_eq hx hT pv]
  norm_num at m ⊢
  linarith

/-- **(4)**: one extra neighbour is a candidate together with a pair often enough. -/
lemma cost4 {v : V} (pv : (through T v).card = 1) (h1 : 1 ≤ (ext G T v).card) :
    cc G T x v ≤ 446582 * (ext G T v).card - 323600 := by
  obtain ⟨y, hy⟩ := Finset.card_pos.1 h1
  obtain ⟨⟨a, e⟩, -, -⟩ := mem_ext.1 hy
  obtain ⟨A, hA, vA⟩ := (priv_of pv).1
  have hr := FlatBudget.rays_of hx
  obtain ⟨b, c, eA, bv, cv, bc, fr⟩ := TwoAverages.mates hr (SharedOnce.basesOf hx hT) hA vA
  have hb : b ∈ A := by rw [eA]; simp
  have hc : c ∈ A := by rw [eA]; simp
  obtain ⟨t, ht, e'⟩ := TwoAverages.mark_angle fr (nx_norm hx.ne_zero y) (nx_zero (hx.orth _ _ a))
    (SharedOnce.mate_ne hx hT hA vA (e A hA vA) a hb bv) (SharedOnce.mate_ne hx hT hA vA (e A hA vA) a hc cv)
  have low := low_pair fr ht e'
  have := cc_of hx hT pv (low.trans (measureReal_mono (by
    rintro p ⟨h1, h2, h3⟩
    refine ⟨h1, ⟨A, hA, vA, ?_⟩, y, hy, h3⟩
    rcases h2 with h2 | h2
    · exact ⟨b, hb, bv, h2⟩
    · exact ⟨c, hc, cv, h2⟩)))
  linarith

lemma cc_zero {v : V} (pv : (through T v).card = 1) (h : (ext G T v).card = 0) : cc G T x v ≤ 0 := by
  have := cost3 hx hT (x := x) pv
  have p : 0 ≤ mass (Lo G T x v) := mass_nonneg _
  rw [h] at this; norm_num at this; linarith

/-- A private ray `v` with `m = 1` and a private mate `a` with `m ≥ 2`. -/
lemma mixed {a v : V} {t : Finset V} (ha : t ∈ through T a) (hv : t ∈ through T v) (hva : v ≠ a) (pa : (through T a).card = 1)
    (pv : (through T v).card = 1) (h2 : 2 ≤ (ext G T a).card) (h1 : (ext G T v).card = 1) :
    17 * (mass (StarS G T x a) + mass (StarS G T x v)) + 8 * (cc G T x a + cc G T x v) ≤ payJ (ext G T a).card + payJ (ext G T v).card := by
  have hP := pos_of hx
  have hL := linear_of_embedding hx hT
  obtain ⟨z, hz⟩ := Finset.card_eq_one.1 h1
  have sub : ∀ v, mass (StarS G T x v) ≤ mass (Lo G T x v) := fun v => mass_mono ((star_sub hT hL v).trans fun _ h => h.1)
  have sa := sub a; have sv := sub v
  have ca := cost3 hx hT (x := x) pa
  have da := cost4 hx hT pa (by omega)
  have dv := cost4 hx hT pv h1.ge
  have ld : mass (Lo G T x v) = 155524 - dl G T x v := by unfold dl; ring
  have e1 : payJ (ext G T v).card = 2429250 := by rw [h1]; norm_num [payJ]
  have e2 : payJ (ext G T a).card = 25 * (145450 * (ext G T a).card - 2540 * ((ext G T a).card - 2 : ℕ)) := by
    unfold payJ; rw [ite_eq_right (by omega), sub_zero]
  rw [e1, e2]
  rw [h1] at dv
  push_cast at dv
  rcases blocked_part mirror_estimate hP hT hL ha (mem_through.1 hv).2 hva pv hz with ⟨r1, w, wt, wv, r2⟩ | r
  · have tT := (mem_through.1 hv).1
    have := cc_of hx hT pv (r2.trans (measureReal_mono (by
      have nu : ∀ u, uv x u = nx x u := fun _ => rfl
      rintro p ⟨g1, g2, g3⟩
      simp only [nu] at g1 g2 g3
      refine ⟨g1, ⟨t, tT, (mem_through.1 hv).2, ?_⟩, z, by rw [hz]; simp, g3⟩
      rcases g2 with g2 | g2
      · exact ⟨a, (mem_through.1 ha).2, hva.symm, g2⟩
      · exact ⟨w, wt, wv, g2⟩)))
    rw [h1] at this
    push_cast at this
    linarith
  · have s := stepS hP hT ha (mem_through.1 hv).2 pv hz
    rw [on_private ha pa] at s r
    rw [Set.inter_eq_left.2 ((star_sub hT hL a).trans fun _ h => h.1)] at s
    have c : (((ext G T a).card - 2 : ℕ) : ℝ) = (ext G T a).card - 2 := by rw [Nat.cast_sub h2]; norm_num
    have g : (2:ℝ) ≤ (ext G T a).card := by exact_mod_cast h2
    rw [c] at ca ⊢
    linarith

lemma pairJ {a v : V} {t : Finset V} (ha : t ∈ through T a) (hv : t ∈ through T v) (hva : v ≠ a) (pa : (through T a).card = 1)
    (pv : (through T v).card = 1) :
    17 * (mass (StarS G T x a) + mass (StarS G T x v)) + 8 * (cc G T x a + cc G T x v) ≤ payJ (ext G T a).card + payJ (ext G T v).card := by
  have hP := pos_of hx
  have hL := linear_of_embedding hx hT
  have sub : ∀ v, mass (StarS G T x v) ≤ mass (Star G T x v) := fun v => mass_mono (star_sub hT hL v)
  have big : ∀ v, (through T v).card = 1 → (ext G T v).card ≠ 1 → 17 * mass (StarS G T x v) + 8 * cc G T x v ≤ payJ (ext G T v).card :=
    fun v pv h => by
      have := cost3 hx hT (x := x) pv
      have s : mass (StarS G T x v) ≤ mass (Lo G T x v) := mass_mono ((star_sub hT hL v).trans fun _ h => h.1)
      unfold payJ; rw [ite_eq_right h, sub_zero]; linarith
  have small : ∀ v, (through T v).card = 1 → (ext G T v).card ≤ 1 → 17 * ReflectedRepairs.pay (ext G T v).card + 8 * cc G T x v ≤ payJ (ext G T v).card :=
    fun v pv h => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h
      · have := cc_zero hx hT (x := x) pv h
        rw [h]; norm_num [ReflectedRepairs.pay, payJ, vv]; linarith
      · have := cost4 hx hT (x := x) pv h.ge
        rw [h] at this ⊢; norm_num [ReflectedRepairs.pay, payJ, vv] at this ⊢; linarith
  by_cases a1 : (ext G T a).card ≤ 1 <;> by_cases v1 : (ext G T v).card ≤ 1
  · have := pair_pay reflection_estimates hP hT hL ha hv hva pa pv
    linarith [sub a, sub v, small a pa a1, small v pv v1]
  · by_cases a0 : (ext G T a).card = 1
    · have := mixed hx hT hv ha hva.symm pv pa (by omega) a0
      linarith
    · linarith [big a pa a0, big v pv (by omega)]
  · by_cases v0 : (ext G T v).card = 1
    · exact mixed hx hT ha hv hva pa pv (by omega) v0
    · linarith [big a pa (by omega), big v pv v0]
  · linarith [big a pa (by omega), big v pv (by omega)]

/-- **The private rays of one base.** -/
theorem baseJ {t : Finset V} (ht : t ∈ T) :
    ∑ v ∈ t with (through T v).card = 1, (17 * mass (StarS G T x v) + 8 * cc G T x v) ≤
      ∑ v ∈ t with (through T v).card = 1, payJ (ext G T v).card + 17 * need G T x t := by
  have hP := pos_of hx
  have hL := linear_of_embedding hx hT
  set S := t.filter fun v => (through T v).card = 1 with hS
  have mS : ∀ v, v ∈ S ↔ v ∈ t ∧ (through T v).card = 1 := fun v => by rw [hS, Finset.mem_filter]
  have thr : ∀ v ∈ S, t ∈ through T v := fun v hv => mem_through.2 ⟨ht, ((mS v).1 hv).1⟩
  have pair := fun a (ha : a ∈ S) v (hv : v ∈ S) (hva : v ≠ a) =>
    pairJ hx hT (thr a ha) (thr v hv) hva ((mS a).1 ha).2 ((mS v).1 hv).2
  have n0 := need_nonneg (G := G) (T := T) (x := x) t
  have c3 : S.card ≤ 3 := by rw [← (hT t ht).card_eq]; exact Finset.card_filter_le _ _
  have : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases this with h | h | h | h
  · rw [Finset.card_eq_zero.1 h]; simpa using n0
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h
    have vS : v ∈ S := by rw [hv]; simp
    obtain ⟨vt, pv⟩ := (mS v).1 vS
    have b := base_pay reflection_estimates hP hT hL ht (x := x)
    rw [← hS, hv, Finset.sum_singleton, Finset.sum_singleton] at b
    rw [hv, Finset.sum_singleton, Finset.sum_singleton]
    have s : mass (StarS G T x v) ≤ mass (Star G T x v) := mass_mono (star_sub hT hL v)
    have s' : mass (Star G T x v) ≤ mass (Lo G T x v) := mass_star_le v
    by_cases h1 : (ext G T v).card = 1
    · have := cost4 hx hT (x := x) pv h1.ge
      rw [h1] at this b ⊢; norm_num [ReflectedRepairs.pay, payJ, vv] at this b ⊢; linarith
    · have := cost3 hx hT (x := x) pv
      unfold payJ; rw [ite_eq_right h1, sub_zero]; linarith
  · obtain ⟨a, b, hab, e⟩ := Finset.card_eq_two.1 h
    have := pair a (by rw [e]; simp) b (by rw [e]; simp) hab.symm
    rw [e, Finset.sum_pair hab, Finset.sum_pair hab]; linarith
  · obtain ⟨a, b, c, hab, hac, hbc, e⟩ := Finset.card_eq_three.1 h
    have h1 := pair a (by rw [e]; simp) b (by rw [e]; simp) hab.symm
    have h2 := pair a (by rw [e]; simp) c (by rw [e]; simp) hac.symm
    have h3 := pair b (by rw [e]; simp) c (by rw [e]; simp) hbc.symm
    have s : ∀ f : V → ℝ, ∑ v ∈ ({a, b, c} : Finset V), f v = f a + (f b + f c) := fun f => by
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
    rw [e, s, s]; linarith

/-- **(2)** over the reals, with odd rings. -/
theorem joint_real (hF : Flat T) (unc : GraphUncolourable G T) (a b : V → ℕ)
    (hab : ∀ v, Shared T v → OfType T v (a v) (b v) ∧ b v ≤ a v) :
    25 * 10 ^ 7 ≤ ∑ v ∈ priv T, payJ (ex G T v) +
      ∑ v with Shared T v, (17 * (uplus (a v) (b v) (ex G T v) : ℝ) + 8 * (446582 * ex G T v + 122963 * (a v + b v))) +
      25 * 46429 * (OddCycles.oddRings T).card := by
  have hP := pos_of hx
  have hL := linear_of_embedding hx hT
  have h := cover_sink hP hT unc
  have h1 : (10 : ℝ) ^ 7 ≤ ∑ v with Covered T v, mass (StarS G T x v) := by
    unfold mass; rw [← Finset.mul_sum]; linarith
  rw [sum_split] at h1
  have d := SharedOnce.second hx hT hF unc
  have ep : (Finset.univ.filter fun v => Covered T v ∧ ¬Shared T v) = priv T := by ext v; simp [priv]
  rw [ep] at d
  have ec : ∑ v ∈ priv T, cc G T x v = 10 ^ 7 / 2 * ∑ v ∈ priv T, ∫ p, prF G T x v p ∂dir := by
    unfold cc; rw [Finset.mul_sum]
  have p1 : ∑ v ∈ priv T, (17 * mass (StarS G T x v) + 8 * cc G T x v) ≤ ∑ v ∈ priv T, payJ (ex G T v) + 17 * ∑ t ∈ T, need G T x t := by
    rw [sum_priv, sum_priv, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t ht => baseJ hx hT ht
  have p2 : ∑ v with Shared T v, mass (StarS G T x v) + ∑ v with Shared T v, ∑ s ∈ through T v, need G T x s / 2 ≤
      ∑ v with Shared T v, (uplus (a v) (b v) (ex G T v) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    obtain ⟨ty, hle⟩ := hab v (Finset.mem_filter.1 hv).2
    obtain ⟨s, t, hst, e, e1, e2⟩ := of_type ty
    have := centre_pay reflection_estimates hP hT hL hst e (table two_centre_bounds hP hT hL hst e)
    rw [e1, e2] at this
    unfold ups at this
    rw [max_eq_left hle, min_eq_right hle] at this
    rw [e, Finset.sum_pair hst]
    have sb : mass (StarS G T x v) ≤ mass (Star G T x v) := mass_mono (star_sub hT hL v)
    show _ ≤ (uplus (a v) (b v) (ext G T v).card : ℝ)
    linarith
  have p3 : ∑ t ∈ T, need G T x t ≤ ∑ v with Shared T v, ∑ s ∈ through T v, need G T x s / 2 := by
    rw [sum_swap (T := T) (Shared T) fun _ s => need G T x s / 2]
    exact Finset.sum_le_sum fun t ht => need_two hT ht
  have p4 : 10 ^ 7 / 2 * ∑ v with Shared T v, ∫ p, shF G T x v p ∂dir ≤
      ∑ v with Shared T v, (446582 * (ex G T v : ℝ) + 122963 * (a v + b v)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    have hs := (Finset.mem_filter.1 hv).2
    have m := (SharedOnce.mean_shared hx hT hL hs).2
    rw [← SharedOnce.card_ext, Z_eq (hab v hs).1] at m
    have e : ex G T v = (ext G T v).card := rfl
    rw [e]
    have hh := mul_le_mul_of_nonneg_left (abs_le.1 TwoAverages.h0_num).2 (Nat.cast_nonneg (ext G T v).card : (0:ℝ) ≤ _)
    have p : (0:ℝ) ≤ (ext G T v).card := Nat.cast_nonneg _
    push_cast at m
    norm_num at hh m ⊢
    linarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at p1 p4 ⊢
  have o0 : (0:ℝ) ≤ (OddCycles.oddRings T).card := Nat.cast_nonneg _
  linarith

end

end SinksCandidates
