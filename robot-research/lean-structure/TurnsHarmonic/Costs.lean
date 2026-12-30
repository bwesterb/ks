import TurnsHarmonic.Angles

/-!
# The cost of one ray of a system, from the tables of local bounds
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace TurnsHarmonic

open Turns hiding mates
open TakeOver (share Position)
open SharedWinner (basesAt Shared Wins)
open WeightedWinners EndPrices Polygon Mates

variable {V : Type} [Fintype V] {x : V → E}

theorem mem_par {v u : V} : u ∈ partners (orthGraph x) v ↔ Partner (orthGraph x) v u := by simp [partners]

/-- The factor of a centre. -/
noncomputable def fc (x : V → E) (v : V) : Fin 3 :=
  fac (zz (orthGraph x) v) (mm (orthGraph x) v) (qq (orthGraph x) v)

theorem ratio_pos (i : Fin 3) : 0 < ratio i := by fin_cases i <;> simp [ratio]

/-- The weights: a centre has its factor on an extra pair with a private ray; otherwise 1. -/
noncomputable def om (x : V → E) (v u : V) : ℝ :=
  if IsShared (orthGraph x) v ∧ ¬IsShared (orthGraph x) u then ratio (fc x v) else 1

theorem om_pos (v u : V) : 0 < om x v u := by unfold om; split_ifs; exacts [ratio_pos _, one_pos]

/-- The blockers of `v`. -/
noncomputable def Nb (x : V → E) (v : V) : Finset V :=
  Finset.univ.filter (Blocks (orthGraph x) (bases (orthGraph x)) v)

theorem mem_Nb {v u : V} : u ∈ Nb x v ↔ Blocks (orthGraph x) (bases (orthGraph x)) v u := by simp [Nb]

theorem blocks_iff {v u : V} : Blocks (orthGraph x) (bases (orthGraph x)) v u ↔
    Partner (orthGraph x) v u ∨ ((orthGraph x).Adj v u ∧ IsShared (orthGraph x) v ∧ IsShared (orthGraph x) u) := by
  unfold Blocks
  rw [partner_iff]
  constructor
  · rintro ⟨h, h1 | h1⟩
    exacts [Or.inl ⟨h, h1⟩, Or.inr ⟨h, h1⟩]
  · rintro (⟨h, h1⟩ | ⟨h, h1⟩)
    exacts [⟨h, Or.inl h1⟩, ⟨h, Or.inr h1⟩]

/-- `10⁷ P + 15675 ∑ D + 1200 L - 30000 M` for the ray `v` and a matching `M` of its blockers. -/
noncomputable def cost (x : V → E) (v : V) (M : Finset (V × V)) : ℝ :=
  10 ^ 7 * PatternRule.dir.real (BeatB (orthGraph x) (bases (orthGraph x)) x (om x) v)
    + 15675 * ∑ y ∈ Nb x v, D x (bases (orthGraph x)) v y
    + 1200 * (con x (bases (orthGraph x)) v + sh x (bases (orthGraph x)) v)
    - 30000 * ∑ p ∈ M, max 0 (1 / 3 - 2 * cosSq x p.1 p.2)

/-- A matching of blockers. -/
def GoodM (x : V → E) (v : V) (M : Finset (V × V)) : Prop :=
  IsMatching x (bases (orthGraph x)) v M ∧ ∀ p ∈ M, p.1 ∈ Nb x v ∧ p.2 ∈ Nb x v

variable (hx : BowTies.IsRays x) (hf : Flat (orthGraph x))
include hx hf

omit hx in
theorem covered (v : V) : ∃ t ∈ bases (orthGraph x), v ∈ t := by
  have : 0 < numBases (orthGraph x) v := by rcases hf v with h | h <;> omega
  obtain ⟨t, ht⟩ := Finset.card_pos.1 this
  exact ⟨t, (mem_basesAt.1 ht).1, (mem_basesAt.1 ht).2⟩

/-- A blocker of `v` lies in a base without `v`. -/
theorem blocker_eligible {v u : V} (h : u ∈ Nb x v) : Eligible x (bases (orthGraph x)) v u := by
  rw [mem_Nb, blocks_iff] at h
  rcases h with h | ⟨h, -, h2⟩
  · obtain ⟨t, ht, hu⟩ := covered hf u
    exact ⟨h.1.2, t, ht, hu, fun hv => (partner_iff.1 h).2 ⟨t, ht, hv, hu⟩⟩
  · refine ⟨h.2, ?_⟩
    by_contra hn
    push Not at hn
    obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.1 (h2 : 2 ≤ (basesAt (bases (orthGraph x)) u).card)
    obtain ⟨a1, a2⟩ := mem_basesAt.1 hA
    obtain ⟨b1, b2⟩ := mem_basesAt.1 hB
    exact hAB (base_unique (noSq hx) a1 b1 h.1 (hn A a1 a2) a2 (hn B b1 b2) b2)

omit hx hf in
/-- Two different neighbours of `v`, one of them a blocker, are not orthogonal unless they are mates. -/
theorem blockers_not_orth {v u w : V} (hz : IsShared (orthGraph x) v → zz (orthGraph x) v ≤ 1)
    (hu : u ∈ Nb x v) (hw : w ∈ Nb x v) (hne : u ≠ w) : ⟪x u, x w⟫_ℝ ≠ 0 := by
  intro h
  have huw : (orthGraph x).Adj u w := ⟨hne, h⟩
  rw [mem_Nb, blocks_iff] at hu hw
  rcases hu with hu | ⟨hu, sv, su⟩
  · refine hu.2 ⟨w, ?_, huw⟩
    rcases hw with hw | hw
    exacts [hw.1, hw.1]
  · rcases hw with hw | ⟨hw, -, sw⟩
    · exact hw.2 ⟨u, hu, huw.symm⟩
    · have := hz sv
      refine hne (Finset.card_le_one.1 this u ?_ w ?_)
      · simp only [mates, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hu, fun h' => h'.2 ⟨w, hw, huw⟩⟩, su⟩
      · simp only [mates, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hw, fun h' => h'.2 ⟨u, hu, huw.symm⟩⟩, sw⟩

/-- A pairing of the blockers, listed by `g`, gives a matching with the same gain. -/
theorem matching_of {v : V} (hz : IsShared (orthGraph x) v → zz (orthGraph x) v ≤ 1) {a b c : E} {ang : V → ℝ}
    (A : Azi x v a b c ang) {κ : Type} (g : κ → V) (hg : Function.Injective g) (hN : ∀ k, g k ∈ Nb x v)
    {M : Finset (κ × κ)} (hM : Pairing M) :
    ∃ M' : Finset (V × V), GoodM x v M' ∧ ∑ p ∈ M', max 0 (1 / 3 - 2 * cosSq x p.1 p.2) =
      ∑ p ∈ M, turn (ang (g p.1)) (ang (g p.2)) := by
  have inj : Function.Injective (Prod.map g g) := hg.prodMap hg
  have orth : ∀ k, ⟪x v, x (g k)⟫_ℝ = 0 := fun k => (mem_Nb.1 (hN k)).1.2
  refine ⟨M.image (Prod.map g g), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    have hne : g q.1 ≠ g q.2 := hg.ne (hM.1 q hq)
    exact ⟨blocker_eligible hx hf (hN _), blocker_eligible hx hf (hN _), hne,
      blockers_not_orth hz (hN _) (hN _) hne⟩
  · intro p hp p' hp' hpp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp'
    obtain ⟨h1, h2, h3, h4⟩ := hM.2 q hq q' hq' fun e => hpp (by rw [e])
    exact ⟨hg.ne h1, hg.ne h2, hg.ne h3, hg.ne h4⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨hN _, hN _⟩
  · rw [Finset.sum_image fun _ _ _ _ h => inj h]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [turn, Prod.map_fst, Prod.map_snd, A.cosSq_eq hx.ne_zero (orth _) (orth _)]

omit hx hf in
theorem D_le {V : Type} {x : V → E} {T : Finset (Finset V)} {B : Finset V} {v y e : V} (hB : B ∈ T) (hv : v ∈ B) (hy : y ∉ B) (he : e ∈ B)
    (hev : e ≠ v) : D x T v y ≤ cosTwoSq x y e :=
  csInf_le ⟨0, by rintro r ⟨B, -, -, -, u, -, -, rfl⟩; exact cosTwoSq_nonneg _ _⟩ ⟨B, hB, hv, hy, e, he, hev, rfl⟩

omit hx hf in
theorem sum_adj (v : V) (f : V → ℝ) :
    ∑ u with (orthGraph x).Adj v u, f u = ∑ u ∈ partners (orthGraph x) v, f u + ∑ u ∈ mates (orthGraph x) v, f u := by
  rw [← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u
    simp only [partners, mates, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro h; by_cases h' : Partner (orthGraph x) v u
      exacts [Or.inl h', Or.inr ⟨h, h'⟩]
    · rintro (h | h)
      exacts [h.1, h.1]
  · rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [partners, mates, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2.2 h1

omit hx hf in
theorem mate_base {v u : V} (h : u ∈ mates (orthGraph x) v) : u ≠ v ∧ ∃ t ∈ bases (orthGraph x), v ∈ t ∧ u ∈ t := by
  simp only [mates, Finset.mem_filter, Finset.mem_univ, true_and] at h
  refine ⟨h.1.ne', ?_⟩
  by_contra hn
  exact h.2 (partner_iff.2 ⟨h.1, hn⟩)

omit hx in
theorem numBases_ite (u : V) : (numBases (orthGraph x) u : ℝ) = if IsShared (orthGraph x) u then 2 else 1 := by
  rw [numBases_eq hf]; split_ifs <;> norm_num

/-- **A private ray.** -/
theorem cost_private {v : V} (hv : ¬IsShared (orthGraph x) v) {m : ℕ}
    (g : Fin m ≃ {u // u ∈ partners (orthGraph x) v}) {cap : ℝ}
    (h : PrivateBound (fun i => if IsShared (orthGraph x) (g i).1 then some (fc x (g i).1) else none) cap) :
    ∃ M, GoodM x v M ∧ cost x v M ≤
      cap + 1200 * jc 0 * ∑ u ∈ partners (orthGraph x) v, (numBases (orthGraph x) u : ℝ) := by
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
  obtain ⟨M, hM, hle⟩ := h a b c A.frame fun i => ang (g i).1
  obtain ⟨M', hM', hgain⟩ := matching_of hx hf (fun h => absurd h hv) A (fun i => (g i).1)
    (Subtype.val_injective.comp g.injective) (fun i => by rw [hNb]; exact (g i).2) hM
  refine ⟨M', hM', ?_⟩
  have sumg : ∀ f : V → ℝ, ∑ u ∈ partners (orthGraph x) v, f u = ∑ i, f (g i).1 := by
    intro f
    rw [← Finset.sum_coe_sort]
    exact (Equiv.sum_comp g fun u => f u.1).symm
  -- the event
  have h1 : PatternRule.dir.real (BeatB (orthGraph x) (bases (orthGraph x)) x (om x) v) ≤
      PatternRule.dir.real (WLoss a b c (fun _ : Fin 1 => 0) (fun i => ang (g i).1)
        fun i => bRatio (if IsShared (orthGraph x) (g i).1 then some (fc x (g i).1) else none)) := by
    refine measureReal_mono ?_
    convert A.beat_sub h0 bases_ok (om_pos (x := x)) (fun _ : Fin 1 => 0) ?_ (fun i => (g i).1) ?_ using 1
    · congr 1
      funext i
      unfold om
      rw [ite_eq_right (fun h : IsShared (orthGraph x) v ∧ _ => hv h.1), div_one]
      by_cases hs : IsShared (orthGraph x) (g i).1
      · rw [ite_eq_left hs, ite_eq_left ⟨hs, hv⟩]; rfl
      · rw [ite_eq_right hs, ite_eq_right fun h => hs h.1]; rfl
    · intro s hs hvs
      have : s ∈ basesAt (bases (orthGraph x)) v := mem_basesAt.2 ⟨hs, hvs⟩
      rw [one, Finset.mem_singleton] at this
      subst this
      exact ⟨0, e, he, hev, ang0.symm⟩
    · intro u hu
      have : u ∈ partners (orthGraph x) v := by rw [← hNb, mem_Nb]; exact hu
      exact ⟨g.symm ⟨u, this⟩, by simp⟩
  -- the penalties
  have h2 : ∑ y ∈ Nb x v, D x (bases (orthGraph x)) v y ≤ ∑ i, F2 (ang (g i).1) := by
    rw [hNb, sumg]
    refine Finset.sum_le_sum fun i _ => ?_
    have := D_le (x := x) ht hvt (fun h => (partner_iff.1 (hp i)).2 ⟨t, ht, hvt, h⟩) he hev
    rwa [A.cosTwoSq_eq h0 (hp i).1.2 oe, ang0, sub_zero] at this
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
  have h5 : ∀ i, bMult (if IsShared (orthGraph x) (g i).1 then some (fc x (g i).1) else none) =
      (numBases (orthGraph x) (g i).1 : ℝ) := by
    intro i; rw [numBases_ite hf]; split_ifs <;> rfl
  simp only [h5, mul_sub, Finset.sum_sub_distrib] at hle
  rw [← Finset.sum_mul] at hle
  unfold cost
  rw [hgain, h3, h4, sumg]
  nlinarith [h1, h2]

/-- **A centre.** -/
theorem cost_centre {v : V} (hv : IsShared (orthGraph x) v) (hz : zz (orthGraph x) v ≤ 1) {m : ℕ}
    (g : Fin m ≃ {u // u ∈ partners (orthGraph x) v}) {cap : ℝ}
    (h : CentreBound (zz (orthGraph x) v) (fun i => decide (IsShared (orthGraph x) (g i).1)) (ratio (fc x v)) cap) :
    ∃ M, GoodM x v M ∧ cost x v M ≤ cap := by
  have h0 := hx.ne_zero
  -- the two bases; `t` contains the shared mate `e`, if there is one
  obtain ⟨t, t', e, ht, ht', hvt, hvt', htt, he, hev, hsh⟩ : ∃ t t' e, t ∈ bases (orthGraph x) ∧
      t' ∈ bases (orthGraph x) ∧ v ∈ t ∧ v ∈ t' ∧ t ≠ t' ∧ e ∈ t ∧ e ≠ v ∧
      ∀ u, u ∈ mates (orthGraph x) v → (IsShared (orthGraph x) u ↔ zz (orthGraph x) v = 1 ∧ u = e) := by
    have h2 : numBases (orthGraph x) v = 2 := by rw [numBases_eq hf, ite_eq_left hv]
    obtain ⟨A, B, hAB, hE⟩ := Finset.card_eq_two.1 h2
    have hA : A ∈ basesAt (bases (orthGraph x)) v := by rw [hE]; simp
    have hB : B ∈ basesAt (bases (orthGraph x)) v := by rw [hE]; simp
    obtain ⟨a1, a2⟩ := mem_basesAt.1 hA
    obtain ⟨b1, b2⟩ := mem_basesAt.1 hB
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hz with hz0 | hz1
    · obtain ⟨e, he, hev⟩ := Finset.exists_mem_ne (by rw [(mem_bases.1 a1).card_eq]; norm_num) v
      refine ⟨A, B, e, a1, b1, a2, b2, hAB, he, hev, fun u hu => ⟨fun hs => ?_, fun h' => by omega⟩⟩
      exact absurd hz0 (Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨hu, hs⟩⟩).ne'
    · obtain ⟨e, hee⟩ := Finset.card_eq_one.1 hz1
      have hem : e ∈ ({u ∈ mates (orthGraph x) v | IsShared (orthGraph x) u} : Finset V) := by rw [hee]; simp
      obtain ⟨m1, m2⟩ := Finset.mem_filter.1 hem
      obtain ⟨hev, s, hs, hvs, hes⟩ := mate_base m1
      have hiff : ∀ u, u ∈ mates (orthGraph x) v → (IsShared (orthGraph x) u ↔ zz (orthGraph x) v = 1 ∧ u = e) := by
        intro u hu
        constructor
        · intro hs
          have : u ∈ ({u ∈ mates (orthGraph x) v | IsShared (orthGraph x) u} : Finset V) :=
            Finset.mem_filter.2 ⟨hu, hs⟩
          rw [hee] at this
          exact ⟨hz1, by simpa using this⟩
        · rintro ⟨-, rfl⟩; exact m2
      have hsm : s ∈ basesAt (bases (orthGraph x)) v := mem_basesAt.2 ⟨hs, hvs⟩
      rw [hE, Finset.mem_insert, Finset.mem_singleton] at hsm
      rcases hsm with rfl | rfl
      · exact ⟨s, B, e, a1, b1, a2, b2, hAB, hes, hev, hiff⟩
      · exact ⟨s, A, e, b1, a1, b2, a2, hAB.symm, hes, hev, hiff⟩
  have two : basesAt (bases (orthGraph x)) v = {t, t'} := by
    have h2 : numBases (orthGraph x) v = 2 := by rw [numBases_eq hf, ite_eq_left hv]
    symm
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair htt]; exact h2.le)
    intro s hs
    rw [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    exacts [mem_basesAt.2 ⟨ht, hvt⟩, mem_basesAt.2 ⟨ht', hvt'⟩]
  have hc := mem_bases.1 ht
  have hc' := mem_bases.1 ht'
  obtain ⟨e', he', hev'⟩ := Finset.exists_mem_ne (by rw [hc'.card_eq]; norm_num) v
  obtain ⟨a, b, c, ang, A, ang0⟩ := exists_azi h0 hc hvt he hev
  have oe : ⟪x v, x e⟫_ℝ = 0 := (hc.1 hvt he hev.symm).2
  have oe' : ⟪x v, x e'⟫_ℝ = 0 := (hc'.1 hvt' he' hev'.symm).2
  have het' : e ∉ t' := fun h' => htt (base_unique (noSq hx) ht ht' hev.symm hvt he hvt' h')
  have hem : e ∈ mates (orthGraph x) v := by
    simp only [mates, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨hev.symm, oe⟩, fun h' => (partner_iff.1 h').2 ⟨t, ht, hvt, he⟩⟩
  have hp : ∀ i, Partner (orthGraph x) v (g i).1 := fun i => mem_par.1 (g i).2
  set z := zz (orthGraph x) v with hzd
  obtain ⟨M, hM, hle⟩ := h a b c A.frame (ang e') fun i => ang (g i).1
  -- the blockers
  let G : Fin z ⊕ Fin m → V := Sum.elim (fun _ => e) fun i => (g i).1
  have hGang : ∀ k, ang (G k) = azi z (fun i => ang (g i).1) k := by
    rintro (i | i)
    exacts [ang0, rfl]
  have shE : 0 < z → IsShared (orthGraph x) e := fun hz0 => (hsh e hem).2 ⟨by omega, rfl⟩
  have hGN : ∀ k, G k ∈ Nb x v := by
    rintro (i | i)
    · rw [mem_Nb, blocks_iff]
      exact Or.inr ⟨⟨hev.symm, oe⟩, hv, shE i.pos⟩
    · rw [mem_Nb, blocks_iff]; exact Or.inl (hp i)
  have hGinj : Function.Injective G := by
    have ne : ∀ i, (g i).1 ≠ e := fun i h' => (partner_iff.1 (hp i)).2 ⟨t, ht, hvt, by rw [h']; exact he⟩
    rintro (i | i) (j | j) h'
    · congr 1; ext; have := i.2; have := j.2; omega
    · exact absurd h'.symm (ne j)
    · exact absurd h' (ne i)
    · congr 1; exact g.injective (Subtype.ext h')
  have hGsurj : ∀ u, Blocks (orthGraph x) (bases (orthGraph x)) v u → ∃ k, G k = u := by
    intro u hu
    by_cases hp' : Partner (orthGraph x) v u
    · exact ⟨Sum.inr (g.symm ⟨u, by simpa [partners] using hp'⟩), by simp [G]⟩
    · rcases blocks_iff.1 hu with h1 | ⟨h1, -, h3⟩
      · exact absurd h1 hp'
      · have hum : u ∈ mates (orthGraph x) v := by
          simp only [mates, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h1, hp'⟩
        obtain ⟨z1, rfl⟩ := (hsh u hum).1 h3
        exact ⟨Sum.inl ⟨0, by omega⟩, rfl⟩
  have hNbsum : ∀ f : V → ℝ, ∑ y ∈ Nb x v, f y = z * f e + ∑ i, f (g i).1 := by
    intro f
    have : Nb x v = Finset.univ.map ⟨G, hGinj⟩ := by
      ext u
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      exact ⟨fun hu => hGsurj u (mem_Nb.1 hu), fun ⟨k, hk⟩ => hk ▸ hGN k⟩
    rw [this, Finset.sum_map, Fintype.sum_sum_type]
    simp [G]
  obtain ⟨M', hM', hgain⟩ := matching_of hx hf (fun _ => hz) A G hGinj hGN hM
  refine ⟨M', hM', ?_⟩
  have sumg : ∀ f : V → ℝ, ∑ u ∈ partners (orthGraph x) v, f u = ∑ i, f (g i).1 := by
    intro f
    rw [← Finset.sum_coe_sort]
    exact (Equiv.sum_comp g fun u => f u.1).symm
  have Fneg : ∀ θ, F2 (0 - θ) = F2 θ := by
    intro θ; rw [F2, F2, show 2 * (0 - θ) = -(2 * θ) by ring, Real.cos_neg]
  -- the event
  have h1 : PatternRule.dir.real (BeatB (orthGraph x) (bases (orthGraph x)) x (om x) v) ≤
      PatternRule.dir.real (WLoss a b c ![0, ang e'] (azi z fun i => ang (g i).1)
        (rat z (fun i => decide (IsShared (orthGraph x) (g i).1)) (ratio (fc x v)))) := by
    refine measureReal_mono ?_
    convert A.beat_sub h0 bases_ok (om_pos (x := x)) ![0, ang e'] ?_ G hGsurj using 1
    · congr 1
      · funext k; exact (hGang k).symm
      · funext k
        rcases k with i | i
        · have se := shE i.pos
          simp only [rat, Sum.elim_inl, G, om, se, hv, not_true, and_false, ite_false, div_one]
        · by_cases hs : IsShared (orthGraph x) (g i).1
          · simp [rat, G, om, hs, hv]
          · simp [rat, G, om, hs, hv]
    · intro s hs hvs
      have : s ∈ basesAt (bases (orthGraph x)) v := mem_basesAt.2 ⟨hs, hvs⟩
      rw [two, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact ⟨0, e, he, hev, ang0.symm⟩
      · exact ⟨1, e', he', hev', rfl⟩
  -- the penalties
  have h2 : ∑ y ∈ Nb x v, D x (bases (orthGraph x)) v y ≤
      z * F2 (ang e') + ∑ i, min (F2 (ang (g i).1)) (F2 (ang (g i).1 - ang e')) := by
    rw [hNbsum]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (Finset.sum_le_sum fun i _ => le_min ?_ ?_)
    · have := D_le (x := x) ht' hvt' het' he' hev'
      rwa [A.cosTwoSq_eq h0 oe oe', ang0, Fneg] at this
    · have := D_le (x := x) ht hvt (fun h => (partner_iff.1 (hp i)).2 ⟨t, ht, hvt, h⟩) he hev
      rwa [A.cosTwoSq_eq h0 (hp i).1.2 oe, ang0, sub_zero] at this
    · have := D_le (x := x) ht' hvt' (fun h => (partner_iff.1 (hp i)).2 ⟨t', ht', hvt', h⟩) he' hev'
      rwa [A.cosTwoSq_eq h0 (hp i).1.2 oe'] at this
  -- the contacts
  have fm : ∀ u ∈ mates (orthGraph x) v, (free x t u : ℝ) = 0 ∧
      (free x t' u : ℝ) = if u = e then (z : ℝ) else 0 := by
    intro u hu
    obtain ⟨huv, s, hs, hvs, hus⟩ := mate_base hu
    have hsm : s ∈ basesAt (bases (orthGraph x)) v := mem_basesAt.2 ⟨hs, hvs⟩
    have hnb := numBases_eq hf u
    have hsu := hsh u hu
    rw [two, Finset.mem_insert, Finset.mem_singleton] at hsm
    rcases hsm with rfl | rfl
    · refine ⟨by rw [free_self hus]; simp, ?_⟩
      have := free_mate hx hs ht' hvs hvt' htt hus huv
      by_cases hue : u = e
      · rw [ite_eq_left hue]
        by_cases hz1 : z = 1
        · rw [ite_eq_left (hsu.2 ⟨hz1, hue⟩)] at hnb
          rw [hz1]; congr 1; omega
        · rw [ite_eq_right fun h' => hz1 (hsu.1 h').1] at hnb
          have : z = 0 := by omega
          rw [this]; congr 1; omega
      · rw [ite_eq_right hue]
        rw [ite_eq_right fun h' => hue (hsu.1 h').2] at hnb
        have : free x t' u = 0 := by omega
        rw [this]; simp
    · have hue : u ≠ e := fun h' => het' (h' ▸ hus)
      rw [ite_eq_right fun h' => hue (hsu.1 h').2] at hnb
      have := free_mate hx hs ht hvs hvt htt.symm hus huv
      refine ⟨?_, by rw [free_self hus, ite_eq_right hue]; simp⟩
      have : free x t u = 0 := by omega
      rw [this]; simp
  have h3 : con x (bases (orthGraph x)) v = z * jc (F2 (ang e')) +
      ∑ i, (if decide (IsShared (orthGraph x) (g i).1) = true then 2 else 1) *
        (jc (F2 (ang (g i).1)) + jc (F2 (ang (g i).1 - ang e'))) := by
    rw [con, conG_eq h0, two, Finset.sum_pair htt, sum_adj, sum_adj, sumg, sumg]
    have z1 : ∑ u ∈ mates (orthGraph x) v, (free x t u : ℝ) * jc (Fend x t v u) = 0 :=
      Finset.sum_eq_zero fun u hu => by rw [(fm u hu).1, zero_mul]
    have z2 : ∑ u ∈ mates (orthGraph x) v, (free x t' u : ℝ) * jc (Fend x t' v u) = z * jc (F2 (ang e')) := by
      rw [Finset.sum_eq_single e]
      · rw [(fm e hem).2, ite_eq_left rfl, Fend_eq h0 hc' hvt' he' hev' oe, A.cosTwoSq_eq h0 oe oe', ang0, Fneg]
      · intro u hu hne; rw [(fm u hu).2, ite_eq_right hne, zero_mul]
      · exact fun hn => absurd hem hn
    rw [z1, z2]
    simp only [mul_add, Finset.sum_add_distrib]
    have e1 : ∀ i, (free x t (g i).1 : ℝ) * jc (Fend x t v (g i).1) =
        (if decide (IsShared (orthGraph x) (g i).1) = true then 2 else 1) * jc (F2 (ang (g i).1)) := by
      intro i
      rw [free_partner hx (hp i) ht hvt, Fend_eq h0 hc hvt he hev (hp i).1.2,
        A.cosTwoSq_eq h0 (hp i).1.2 oe, ang0, sub_zero, numBases_ite hf]
      simp
    have e2 : ∀ i, (free x t' (g i).1 : ℝ) * jc (Fend x t' v (g i).1) =
        (if decide (IsShared (orthGraph x) (g i).1) = true then 2 else 1) * jc (F2 (ang (g i).1 - ang e')) := by
      intro i
      rw [free_partner hx (hp i) ht' hvt', Fend_eq h0 hc' hvt' he' hev' (hp i).1.2,
        A.cosTwoSq_eq h0 (hp i).1.2 oe', numBases_ite hf]
      simp
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_congr rfl fun i _ => e2 i]
    ring
  have h4 : sh x (bases (orthGraph x)) v = js (F2 (ang e')) := by
    have : {B ∈ bases (orthGraph x) | v ∈ B} = {t, t'} := by rw [← two]; rfl
    have h2 : ({t, t'} : Finset (Finset V)).powersetCard 2 = {{t, t'}} := by
      rw [← Finset.card_pair htt, Finset.powersetCard_self]
    rw [sh, this, h2, Finset.sum_singleton, JS_pair htt, Jp_shared h0 hc hc' hvt hvt' he he' hev hev',
      A.cosTwoSq_eq h0 oe oe', ang0, Fneg]
  unfold cost
  rw [hgain, h3, h4]
  simp only [hGang]
  nlinarith [h1, h2]

end TurnsHarmonic
