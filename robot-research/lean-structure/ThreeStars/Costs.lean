import ThreeStars.Statement
import MarkedComparisons.Total

/-!
# The costs of 042c for rays in any number of bases

The definitions `cost`, `GoodM`, `Nb` of `MarkedComparisons` and `TurnsHarmonic` do not need that a ray is in at most two bases; their
theorems do.  Here: `cost_private` for a private ray, with extra neighbours in any number of bases and any marks at the neighbours;
`centre_angles` for a ray in three bases, all mates private.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace ThreeStars

open TurnsHarmonic hiding cost cost_private cost_centre CentreBound PrivateBound capC capP LocalEstimates total_raw bound matching_of
  blocker_eligible covered CentreTable PrivateTable
open MarkedComparisons (Nbr lratio lres lmult lmove cnum PrivateBound pen rew cost pD rw' pD_le_pen rw_eq pD_nonneg)
open Turns hiding mates
open SharedWinner (basesAt Shared Wins)
open WeightedWinners EndPrices Polygon Mates

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

/-! ### Any marks at the neighbours -/

theorem pairing_sum {κ : Type} [Fintype κ] {M : Finset (κ × κ)} (hM : Pairing M) {e : κ → ℝ} (he : ∀ i, 0 ≤ e i) :
    ∑ p ∈ M, (e p.1 + e p.2) ≤ ∑ i, e i := by
  have i1 : Set.InjOn Prod.fst (M : Set (κ × κ)) := by
    intro p hp q hq h; by_contra hne; exact (hM.2 p hp q hq hne).1 h
  have i2 : Set.InjOn Prod.snd (M : Set (κ × κ)) := by
    intro p hp q hq h; by_contra hne; exact (hM.2 p hp q hq hne).2.2.2 h
  have hd : Disjoint (M.image Prod.fst) (M.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨q, hq, h⟩ := Finset.mem_image.1 h2
    by_cases hpq : p = q
    · subst hpq; exact hM.1 p hp h.symm
    · exact (hM.2 p hp q hq hpq).2.1 h.symm
  rw [Finset.sum_add_distrib, ← Finset.sum_image (f := e) i1, ← Finset.sum_image (f := e) i2, ← Finset.sum_union hd]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => he _

theorem wloss_mono {ι κ : Type*} {a b c : E} {Φ : ι → ℝ} {Θ : κ → ℝ} {r r' : κ → ℝ} (h0 : ∀ k, 0 ≤ r k) (h : ∀ k, r k ≤ r' k) :
    PatternRule.dir.real (WLoss a b c Φ Θ r) ≤ PatternRule.dir.real (WLoss a b c Φ Θ r') := by
  refine measureReal_mono ?_
  rintro p ⟨h1, k, h2⟩
  exact ⟨h1, k, h2.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 k) (h k) 2) (sq_nonneg _))⟩

/-- **The bound of 042c with any marks at the neighbours.**  042c states the bound for `m + q ≥ 5` without marks at the neighbours;
every such mark costs at most `20644 + 5700`. -/
theorem any_marks {m : ℕ} {k : Fin m → Nbr} {cap : ℝ} (H : PrivateBound k cap) {a b c : E} (hf : Frame a b c) (θ : Fin m → ℝ) :
    ∃ S : Fin m → Bool, (∀ i, S i = true → k i = .priv ∧ 3 ≤ m + cnum k) ∧ ∀ R : Fin m → Bool, (∀ i, R i = true → k i = .priv) →
      ∃ M : Finset (Fin m × Fin m), Pairing M ∧
      10 ^ 7 * PatternRule.dir.real (WLoss a b c (fun _ : Fin 1 => 0) θ fun i => lratio (k i) (S i) (R i))
        + ∑ i, max 0 (18000 * pen (θ i) - lres (k i) (S i) (R i))
        + 3000 * ∑ i, lmult (k i) * jc (F2 (θ i))
        - ∑ p ∈ M, max 0 (18000 * rew (θ p.1) (θ p.2) - lres (k p.1) (S p.1) (R p.1) - lres (k p.2) (S p.2) (R p.2))
        + ∑ i, lmove m (k i) (S i) (R i) ≤
      cap + if m + cnum k ≤ 4 then 0 else 26344 * ((Finset.univ.filter fun i => R i = true).card : ℝ) := by
  obtain ⟨S, hS, h⟩ := H a b c hf θ
  refine ⟨S, hS, fun R hR => ?_⟩
  split_ifs with h4
  · obtain ⟨M, h1, h2⟩ := h R fun i hi => ⟨hR i hi, h4⟩
    exact ⟨M, h1, by linarith⟩
  obtain ⟨M, hM, h2⟩ := h (fun _ => false) (by simp)
  refine ⟨M, hM, ?_⟩
  have r0 : ∀ (n : Nbr) (s r : Bool), 0 ≤ lratio n s r := by
    intro n s r; rcases n <;> rcases s <;> rcases r <;> norm_num [lratio]
  have r1 : ∀ (n : Nbr) (s r : Bool), lratio n s r ≤ lratio n s false := by
    intro n s r; rcases n <;> rcases s <;> rcases r <;> norm_num [lratio]
  have l0 : ∀ (n : Nbr) (s : Bool), lres n s false = 0 := by intro n s; rcases n <;> rcases s <;> rfl
  have l1 : ∀ (n : Nbr) (s r : Bool), 0 ≤ lres n s r := by
    intro n s r; rcases n <;> rcases s <;> rcases r <;> norm_num [lres]
  have m1 : ∀ i, lres (k i) (S i) (R i) + lmove m (k i) (S i) (R i) ≤
      lmove m (k i) (S i) false + 26344 * if R i = true then 1 else 0 := by
    intro i
    rcases hr : R i
    · simp [l0]
    · rw [hR i hr]; rcases S i <;> norm_num [lres, lmove]
  have e1 := wloss_mono (a := a) (b := b) (c := c) (Φ := fun _ : Fin 1 => 0) (Θ := θ) (fun i => r0 (k i) (S i) (R i)) fun i =>
    r1 (k i) (S i) (R i)
  have e2 : ∑ i, max 0 (18000 * pen (θ i) - lres (k i) (S i) (R i)) ≤ ∑ i, max 0 (18000 * pen (θ i) - lres (k i) (S i) false) :=
    Finset.sum_le_sum fun i _ => max_le_max le_rfl (by rw [l0]; linarith [l1 (k i) (S i) (R i)])
  have e3 : ∑ p ∈ M, max 0 (18000 * rew (θ p.1) (θ p.2) - lres (k p.1) (S p.1) false - lres (k p.2) (S p.2) false) ≤
      ∑ p ∈ M, max 0 (18000 * rew (θ p.1) (θ p.2) - lres (k p.1) (S p.1) (R p.1) - lres (k p.2) (S p.2) (R p.2))
        + ∑ i, lres (k i) (S i) (R i) := by
    refine le_trans ?_ (add_le_add le_rfl (pairing_sum hM fun i => l1 (k i) (S i) (R i)))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [l0, l0]
    have := l1 (k p.1) (S p.1) (R p.1); have := l1 (k p.2) (S p.2) (R p.2)
    refine max_le (by positivity) ?_
    linarith [le_max_right 0 (18000 * rew (θ p.1) (θ p.2) - lres (k p.1) (S p.1) (R p.1) - lres (k p.2) (S p.2) (R p.2))]
  have e4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => m1 i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole] at e4
  linarith

/-! ### Rays of a system -/

variable (hx : BowTies.IsRays x) (hc : ∀ v, ∃ t ∈ bases (orthGraph x), v ∈ t)
include hx hc

theorem blocker_eligible {v u : V} (h : u ∈ Nb x v) : Eligible x (bases 𝔾) v u := by
  rw [mem_Nb, blocks_iff] at h
  rcases h with h | ⟨h, -, h2⟩
  · obtain ⟨t, ht, hu⟩ := hc u
    exact ⟨h.1.2, t, ht, hu, fun hv => (partner_iff.1 h).2 ⟨t, ht, hv, hu⟩⟩
  · refine ⟨h.2, ?_⟩
    by_contra hn
    push Not at hn
    obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.1 (h2 : 2 ≤ (basesAt (bases 𝔾) u).card)
    obtain ⟨a1, a2⟩ := mem_basesAt.1 hA
    obtain ⟨b1, b2⟩ := mem_basesAt.1 hB
    exact hAB (base_unique (noSq hx) a1 b1 h.1 (hn A a1 a2) a2 (hn B b1 b2) b2)

/-- A pairing of the blockers, listed by `g`, gives a matching. -/
theorem matching_img {v : V} (hz : IsShared 𝔾 v → zz 𝔾 v ≤ 1)
    {κ : Type} (g : κ → V) (hg : Function.Injective g) (hN : ∀ k, g k ∈ Nb x v)
    {M : Finset (κ × κ)} (hM : Pairing M) :
    ∃ M' : Finset (V × V), GoodM x v M' ∧ ∀ f : V × V → ℝ, ∑ p ∈ M', f p = ∑ p ∈ M, f (g p.1, g p.2) := by
  have inj : Function.Injective (Prod.map g g) := hg.prodMap hg
  refine ⟨M.image (Prod.map g g), ⟨⟨?_, ?_⟩, ?_⟩, fun f => ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    have hne : g q.1 ≠ g q.2 := hg.ne (hM.1 q hq)
    exact ⟨blocker_eligible hx hc (hN _), blocker_eligible hx hc (hN _), hne,
      blockers_not_orth hz (hN _) (hN _) hne⟩
  · intro p hp p' hp' hpp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp'
    obtain ⟨h1, h2, h3, h4⟩ := hM.2 q hq q' hq' fun e => hpp (by rw [e])
    exact ⟨hg.ne h1, hg.ne h2, hg.ne h3, hg.ne h4⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨hN _, hN _⟩
  · rw [Finset.sum_image fun _ _ _ _ h => inj h]; rfl

/-- **A private ray** `v` with `m` extra neighbours, listed by `g`, of the kinds `κ`.  Every base through a neighbour beyond `lmult`
(one for a private ray, two for a centre) costs at most 7875. -/
theorem cost_private {v : V} (h1v : numBases 𝔾 v = 1) {m : ℕ} (g : Fin m ≃ {u // u ∈ partners 𝔾 v}) (κ : V → Nbr)
    (hmul : ∀ u ∈ partners 𝔾 v, lmult (κ u) ≤ numBases 𝔾 u) {cap : ℝ} (h : PrivateBound (fun i => κ (g i).1) cap) :
    ∃ S : V → Bool, (∀ u, S u = true → Partner 𝔾 v u ∧ κ u = .priv ∧ 3 ≤ m + cnum fun i => κ (g i).1) ∧
      ∀ (R : V → Bool) (ω r : V → V → ℝ), (∀ u, Partner 𝔾 v u → R u = true → κ u = .priv) →
        (∀ a b, 0 < ω a b) → (∀ u, Partner 𝔾 v u → ω u v / ω v u = lratio (κ u) (S u) (R u)) →
        (∀ u, Partner 𝔾 v u → r v u = lres (κ u) (S u) (R u)) →
        ∃ M, GoodM x v M ∧ cost x ω r v M + ∑ u ∈ partners 𝔾 v, lmove m (κ u) (S u) (R u) ≤
          cap + 7875 * ∑ u ∈ partners 𝔾 v, ((numBases 𝔾 u : ℝ) - lmult (κ u))
            + if (m + cnum fun i => κ (g i).1) ≤ 4 then 0 else 26344 * (((partners 𝔾 v).filter fun u => R u = true).card : ℝ) := by
  have h0 := hx.ne_zero
  have hv : ¬IsShared 𝔾 v := fun h => by have : 2 ≤ numBases 𝔾 v := h; omega
  obtain ⟨t, ht, hvt⟩ := hc v
  have hcl := mem_bases.1 ht
  obtain ⟨e, he, hev⟩ := Finset.exists_mem_ne (by rw [hcl.card_eq]; norm_num) v
  obtain ⟨a, b, c, ang, A, ang0⟩ := exists_azi h0 hcl hvt he hev
  have one : basesAt (bases 𝔾) v = {t} := by
    obtain ⟨s, hs⟩ := Finset.card_eq_one.1 h1v
    have hm : t ∈ basesAt (bases 𝔾) v := mem_basesAt.2 ⟨ht, hvt⟩
    rw [hs, Finset.mem_singleton] at hm
    rw [hs, hm]
  have oe : ⟪x v, x e⟫_ℝ = 0 := (hcl.1 hvt he hev.symm).2
  have hp : ∀ i, Partner 𝔾 v (g i).1 := fun i => mem_par.1 (g i).2
  have hNb : Nb x v = partners 𝔾 v := by
    ext u; rw [mem_Nb, blocks_iff]
    simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and, hv, false_and, and_false, or_false]
  obtain ⟨S0, hS0, hle⟩ := any_marks h A.frame fun i => ang (g i).1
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
  obtain ⟨M', hM', hgain⟩ := matching_img hx hc (fun h => absurd h hv) (fun i => (g i).1)
    (Subtype.val_injective.comp g.injective) (fun i => by rw [hNb]; exact (g i).2) hM
  refine ⟨M', hM', ?_⟩
  have sumg : ∀ f : V → ℝ, ∑ u ∈ partners 𝔾 v, f u = ∑ i, f (g i).1 := by
    intro f
    rw [← Finset.sum_coe_sort]
    exact (Equiv.sum_comp g fun u => f u.1).symm
  have hcard : (((partners 𝔾 v).filter fun u => R u = true).card : ℝ) =
      ((Finset.univ.filter fun i => R (g i).1 = true).card : ℝ) := by
    rw [Finset.card_filter, Finset.card_filter]; push_cast
    exact sumg fun u => if R u = true then 1 else 0
  -- the event
  have h1 : PatternRule.dir.real (BeatB 𝔾 (bases 𝔾) x ω v) ≤
      PatternRule.dir.real (WLoss a b c (fun _ : Fin 1 => 0) (fun i => ang (g i).1)
        fun i => lratio (κ (g i).1) (S0 i) (R (g i).1)) := by
    refine measureReal_mono ?_
    convert A.beat_sub h0 bases_ok hω (fun _ : Fin 1 => 0) ?_ (fun i => (g i).1) ?_ using 1
    · congr 1
      funext i
      rw [hrat _ (hp i), hS]
    · intro s hs hvs
      have : s ∈ basesAt (bases 𝔾) v := mem_basesAt.2 ⟨hs, hvs⟩
      rw [one, Finset.mem_singleton] at this
      subst this
      exact ⟨0, e, he, hev, ang0.symm⟩
    · intro u hu
      have : u ∈ partners 𝔾 v := by rw [← hNb, mem_Nb]; exact hu
      exact ⟨g.symm ⟨u, this⟩, by simp⟩
  -- the penalties
  have h2 : ∑ y ∈ Nb x v, max 0 (18000 * pD x (bases 𝔾) v y - r v y) ≤
      ∑ i, max 0 (18000 * pen (ang (g i).1) - lres (κ (g i).1) (S0 i) (R (g i).1)) := by
    rw [hNb, sumg]
    refine Finset.sum_le_sum fun i _ => ?_
    have := D_le (x := x) ht hvt (fun h => (partner_iff.1 (hp i)).2 ⟨t, ht, hvt, h⟩) he hev
    rw [A.cosTwoSq_eq h0 (hp i).1.2 oe, ang0, sub_zero] at this
    have := pD_le_pen this
    rw [hres _ (hp i), hS]
    exact max_le_max le_rfl (by linarith)
  -- the contacts
  have h3 : con x (bases 𝔾) v = ∑ i, (numBases 𝔾 (g i).1 : ℝ) * jc (F2 (ang (g i).1)) := by
    rw [con, conG_eq h0, one, Finset.sum_singleton, sum_adj, sumg]
    rw [Finset.sum_eq_zero (s := mates 𝔾 v), add_zero]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [free_partner hx (hp i) ht hvt, Fend_eq h0 hcl hvt he hev (hp i).1.2,
        A.cosTwoSq_eq h0 (hp i).1.2 oe, ang0, sub_zero]
    · intro u hu
      obtain ⟨huv, s, hs, hvs, hus⟩ := mate_base hu
      have : s ∈ basesAt (bases 𝔾) v := mem_basesAt.2 ⟨hs, hvs⟩
      rw [one, Finset.mem_singleton] at this
      subst this
      rw [free_self hus]; simp
  have h3' : ∑ i, (numBases 𝔾 (g i).1 : ℝ) * jc (F2 (ang (g i).1)) ≤
      ∑ i, lmult (κ (g i).1) * jc (F2 (ang (g i).1)) + 21 / 8 * ∑ i, ((numBases 𝔾 (g i).1 : ℝ) - lmult (κ (g i).1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have j1 : jc (F2 (ang (g i).1)) ≤ 21 / 8 := by
      have a0 : 0 ≤ F2 (ang (g i).1) := sq_nonneg _
      have a1 : F2 (ang (g i).1) ≤ 1 := by
        rw [F2, sq_le_one_iff_abs_le_one]; exact Real.abs_cos_le_one _
      unfold jc; nlinarith
    have := mul_le_mul_of_nonneg_left j1 (sub_nonneg.2 (hmul _ (g i).2))
    linarith
  have h4 : sh x (bases 𝔾) v = 0 := by
    have : {B ∈ bases 𝔾 | v ∈ B} = {t} := by rw [← one]; rfl
    rw [sh, this, Finset.powersetCard_eq_empty.2 (by simp)]; simp
  have h6 : ∑ p ∈ M', max 0 (18000 * rw' x p.1 p.2 - r v p.1 - r v p.2) =
      ∑ p ∈ M, max 0 (18000 * rew (ang (g p.1).1) (ang (g p.2).1) - lres (κ (g p.1).1) (S0 p.1) (R (g p.1).1)
        - lres (κ (g p.2).1) (S0 p.2) (R (g p.2).1)) := by
    rw [hgain]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [rw_eq hx A (hp _).1.2 (hp _).1.2, hres _ (hp _), hres _ (hp _), hS, hS]
  rw [hcard, sumg fun u => (numBases 𝔾 u : ℝ) - lmult (κ u), sumg fun u => lmove m (κ u) (S u) (R u)]
  unfold cost
  rw [h6, h3, h4]
  simp only [hS]
  linarith [h1, h2]

/-- **A ray in three bases, all mates private**: its position.  `n i` is the number of bases through the extra neighbour `i`, the
comparison weights are arbitrary, all reserves at `v` are zero. -/
theorem centre_angles {v : V} (hv : numBases 𝔾 v = 3) (hz : ∀ u ∈ mates 𝔾 v, numBases 𝔾 u = 1) {m : ℕ}
    (g : Fin m ≃ {u // u ∈ partners 𝔾 v}) : ∃ (a b c : E) (φ : Fin 3 → ℝ) (θ : Fin m → ℝ), Frame a b c ∧
      ∀ (ω r : V → V → ℝ), (∀ a b, 0 < ω a b) → (∀ u, r v u = 0) → ∀ M, Pairing M → ∃ M', GoodM x v M' ∧
        cost x ω r v M' ≤ 10 ^ 7 * PatternRule.dir.real (WLoss a b c φ θ fun i => ω (g i).1 v / ω v (g i).1)
          + 3000 * (js (F2 (φ 1 - φ 0)) + js (F2 (φ 2 - φ 0)) + js (F2 (φ 2 - φ 1)))
          + ∑ i, (18000 * min (pen (θ i - φ 0)) (min (pen (θ i - φ 1)) (pen (θ i - φ 2)))
            + 3000 * numBases 𝔾 (g i).1 * (jc (F2 (θ i - φ 0)) + jc (F2 (θ i - φ 1)) + jc (F2 (θ i - φ 2))))
          - 18000 * ∑ p ∈ M, rew (θ p.1) (θ p.2) := by
  have h0 := hx.ne_zero
  have hs : IsShared 𝔾 v := by have : 2 ≤ numBases 𝔾 v := by omega
                               exact this
  obtain ⟨B0, B1, B2, n01, n02, n12, hE⟩ := Finset.card_eq_three.1 hv
  let t : Fin 3 → Finset V := ![B0, B1, B2]
  have tin : ∀ i, t i ∈ bases 𝔾 ∧ v ∈ t i := fun i => mem_basesAt.1 (by rw [hE]; fin_cases i <;> simp [t])
  have tall : ∀ s ∈ bases 𝔾, v ∈ s → ∃ i, t i = s := fun s h1 h2 => by
    have : s ∈ basesAt (bases 𝔾) v := mem_basesAt.2 ⟨h1, h2⟩
    rw [hE] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  have ex : ∀ i, ∃ e ∈ t i, e ≠ v := fun i =>
    Finset.exists_mem_ne (by rw [(mem_bases.1 (tin i).1).card_eq]; norm_num) v
  choose e he hev using ex
  obtain ⟨a, b, c, ang, A, -⟩ := exists_azi h0 (mem_bases.1 (tin 0).1) (tin 0).2 (he 0) (hev 0)
  have oe : ∀ i, ⟪x v, x (e i)⟫_ℝ = 0 := fun i => ((mem_bases.1 (tin i).1).1 (tin i).2 (he i) (hev i).symm).2
  have hp : ∀ i, Partner 𝔾 v (g i).1 := fun i => mem_par.1 (g i).2
  have hz0 : zz 𝔾 v = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u hu hs => by
    have : 2 ≤ numBases 𝔾 u := hs
    rw [hz u hu] at this; omega)
  have hNb : Nb x v = partners 𝔾 v := by
    ext u; rw [mem_Nb, blocks_iff, mem_par]
    refine ⟨fun h => ?_, Or.inl⟩
    rcases h with h | ⟨h1, -, h2⟩
    · exact h
    · by_contra hn
      have : u ∈ mates 𝔾 v := by simp only [mates, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h1, hn⟩
      have h2 : 2 ≤ numBases 𝔾 u := h2
      rw [hz u this] at h2; omega
  refine ⟨a, b, c, fun i => ang (e i), fun i => ang (g i).1, A.frame, fun ω r hω hres M hM => ?_⟩
  obtain ⟨M', hM', hgain⟩ := matching_img (v := v) hx hc (fun _ => hz0.le.trans zero_le_one) (fun i => (g i).1)
    (Subtype.val_injective.comp g.injective) (fun i => by rw [hNb]; exact (g i).2) hM
  refine ⟨M', hM', ?_⟩
  have sumg : ∀ f : V → ℝ, ∑ u ∈ partners 𝔾 v, f u = ∑ i, f (g i).1 := by
    intro f
    rw [← Finset.sum_coe_sort]
    exact (Equiv.sum_comp g fun u => f u.1).symm
  have h1 : PatternRule.dir.real (BeatB 𝔾 (bases 𝔾) x ω v) ≤
      PatternRule.dir.real (WLoss a b c (fun i => ang (e i)) (fun i => ang (g i).1) fun i => ω (g i).1 v / ω v (g i).1) := by
    refine measureReal_mono (A.beat_sub h0 bases_ok hω _ ?_ (fun i => (g i).1) ?_)
    · intro s hs hvs
      obtain ⟨i, rfl⟩ := tall s hs hvs
      exact ⟨i, e i, he i, hev i, rfl⟩
    · intro u hu
      have : u ∈ partners 𝔾 v := by rw [← hNb, mem_Nb]; exact hu
      exact ⟨g.symm ⟨u, this⟩, by simp⟩
  have h2 : ∀ i j, pD x (bases 𝔾) v (g i).1 ≤ pen (ang (g i).1 - ang (e j)) := by
    intro i j
    refine pD_le_pen ?_
    have := D_le (x := x) (tin j).1 (tin j).2 (fun h => (partner_iff.1 (hp i)).2 ⟨_, (tin j).1, (tin j).2, h⟩) (he j) (hev j)
    rwa [A.cosTwoSq_eq h0 (hp i).1.2 (oe j)] at this
  have h3 : con x (bases 𝔾) v = ∑ i, (numBases 𝔾 (g i).1 : ℝ) * (jc (F2 (ang (g i).1 - ang (e 0)))
      + jc (F2 (ang (g i).1 - ang (e 1))) + jc (F2 (ang (g i).1 - ang (e 2)))) := by
    have key : ∀ j, ∑ u with (𝔾).Adj v u, (free x (t j) u : ℝ) * jc (Fend x (t j) v u) =
        ∑ i, (numBases 𝔾 (g i).1 : ℝ) * jc (F2 (ang (g i).1 - ang (e j))) := by
      intro j
      rw [sum_adj, sumg, Finset.sum_eq_zero (s := mates 𝔾 v), add_zero]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [free_partner hx (hp i) (tin j).1 (tin j).2, Fend_eq h0 (mem_bases.1 (tin j).1) (tin j).2 (he j) (hev j) (hp i).1.2,
          A.cosTwoSq_eq h0 (hp i).1.2 (oe j)]
      · intro u hu
        obtain ⟨huv, s, hs, hvs, hus⟩ := mate_base hu
        have : free x (t j) u = 0 := by
          by_cases h : s = t j
          · exact free_self (h ▸ hus)
          · have := free_mate hx hs (tin j).1 hvs (tin j).2 h hus huv
            rw [hz u hu] at this; omega
        rw [this]; simp
    rw [con, conG_eq h0, hE, Finset.sum_insert (by simp [n01, n02]), Finset.sum_insert (by simp [n12]), Finset.sum_singleton]
    have k0 := key 0; have k1 := key 1; have k2 := key 2
    simp only [t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at k0 k1 k2
    simp only [mul_add, Finset.sum_add_distrib]
    linarith
  have h4 : sh x (bases 𝔾) v = js (F2 (ang (e 1) - ang (e 0))) + js (F2 (ang (e 2) - ang (e 0)))
      + js (F2 (ang (e 2) - ang (e 1))) := by
    have h5 : {B ∈ bases 𝔾 | v ∈ B} = {B0, B1, B2} := by rw [← hE]; rfl
    have h6 : ({B0, B1, B2} : Finset (Finset V)).powersetCard 2 = {{B0, B1}, {B0, B2}, {B1, B2}} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl <;> refine Finset.mem_powersetCard.2 ⟨?_, ?_⟩
        · intro z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · exact Finset.card_pair n01
        · intro z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · exact Finset.card_pair n02
        · intro z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · exact Finset.card_pair n12
      · have d1 : ({B0, B1} : Finset (Finset V)) ≠ {B0, B2} := fun h => by
          have : B1 ∈ ({B0, B2} : Finset (Finset V)) := h ▸ by simp
          simp [n01.symm, n12] at this
        have d2 : ({B0, B1} : Finset (Finset V)) ≠ {B1, B2} := fun h => by
          have : B0 ∈ ({B1, B2} : Finset (Finset V)) := h ▸ by simp
          simp [n01, n02] at this
        have d3 : ({B0, B2} : Finset (Finset V)) ≠ {B1, B2} := fun h => by
          have : B0 ∈ ({B1, B2} : Finset (Finset V)) := h ▸ by simp
          simp [n01, n02] at this
        have c1 : ({B0, B1, B2} : Finset (Finset V)).card = 3 := Finset.card_eq_three.2 ⟨B0, B1, B2, n01, n02, n12, rfl⟩
        have c2 : ({{B0, B1}, {B0, B2}, {B1, B2}} : Finset (Finset (Finset V))).card = 3 :=
          Finset.card_eq_three.2 ⟨_, _, _, d1, d2, d3, rfl⟩
        rw [Finset.card_powersetCard, c1, c2]; decide
    have h7 : ∀ i j, Jp x (t i) (t j) = js (F2 (ang (e j) - ang (e i))) := by
      intro i j
      rw [Jp_shared h0 (mem_bases.1 (tin i).1) (mem_bases.1 (tin j).1) (tin i).2 (tin j).2 (he i) (he j) (hev i) (hev j),
        A.cosTwoSq_eq h0 (oe i) (oe j), F2, F2, show 2 * (ang (e i) - ang (e j)) = -(2 * (ang (e j) - ang (e i))) by ring,
        Real.cos_neg]
    have a1 := h7 0 1; have a2 := h7 0 2; have a3 := h7 1 2
    simp only [t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at a1 a2 a3
    rw [sh, h5, h6, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, JS_pair n01, JS_pair n02, JS_pair n12, a1, a2, a3]
    · ring
    · intro h; have h := Finset.mem_singleton.1 h; have : B0 ∈ ({B1, B2} : Finset (Finset V)) := h ▸ by simp
      simp [n01, n02] at this
    · intro h
      rcases Finset.mem_insert.1 h with h | h
      · have : B1 ∈ ({B0, B2} : Finset (Finset V)) := h ▸ by simp
        simp [n01.symm, n12] at this
      · have h := Finset.mem_singleton.1 h; have : B0 ∈ ({B1, B2} : Finset (Finset V)) := h ▸ by simp
        simp [n01, n02] at this
  have h5 : ∑ y ∈ Nb x v, max 0 (18000 * pD x (bases 𝔾) v y - r v y) ≤
      ∑ i, 18000 * min (pen (ang (g i).1 - ang (e 0))) (min (pen (ang (g i).1 - ang (e 1))) (pen (ang (g i).1 - ang (e 2)))) := by
    rw [hNb, sumg]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hres, sub_zero, max_eq_right (mul_nonneg (by norm_num) (pD_nonneg _ _))]
    exact mul_le_mul_of_nonneg_left (le_min (h2 i 0) (le_min (h2 i 1) (h2 i 2))) (by norm_num)
  have h6 : ∑ p ∈ M', max 0 (18000 * rw' x p.1 p.2 - r v p.1 - r v p.2) =
      18000 * ∑ p ∈ M, rew (ang (g p.1).1) (ang (g p.2).1) := by
    rw [hgain, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hres, hres, sub_zero, sub_zero, rw_eq hx A (hp _).1.2 (hp _).1.2,
      max_eq_right (mul_nonneg (by norm_num) (show (0 : ℝ) ≤ rew _ _ from le_max_left _ _))]
  have h8 : ∑ i, (3000 * (numBases 𝔾 (g i).1 : ℝ)) * (jc (F2 (ang (g i).1 - ang (e 0)))
      + jc (F2 (ang (g i).1 - ang (e 1))) + jc (F2 (ang (g i).1 - ang (e 2)))) = 3000 * con x (bases 𝔾) v := by
    rw [h3, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_add_distrib, h8]
  unfold cost
  rw [h6, h4]
  linarith [h1, h5]

end ThreeStars
