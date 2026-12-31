import FourTiesColour.Statement
import PromotedCentres.Select
import MarkedComparisons.Costs
import WeightedWinners.Sums

/-!
# The cost of one ray of the system, from the local bounds  (section 2)

`Sys (orthGraph x) x`: four bow-ties and three loose bases on 29 rays, without a colouring.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace FourTiesColour

open TurnsHarmonic (jc js F2 Pairing Azi exists_azi Nb mem_Nb blocks_iff GoodM mem_par sum_adj free free_partner free_self
  free_mate conG_eq D_le covered noSq Fend_eq numBases_ite Jp_shared bases_ok Blocks con sh list_other mate_base JS_pair)
open MarkedComparisons (pen rew pD rw' matching_img rw_eq pD_le_pen)
open PromotedCentres (Loss Charged Rival WinsW)
open Turns hiding mates
open TakeOver (share Position)
open SharedWinner (basesAt Shared Wins)
open WeightedWinners EndPrices Polygon Mates

variable {V : Type} [Fintype V] {x : V → E}

/-- The weights that select the winners: `1000/953` for a centre. -/
noncomputable def prom (x : V → E) (v : V) : ℝ := if IsShared (orthGraph x) v then 1000 / 953 else 1
/-- The weights that decide who is charged: `1.1` for a centre. -/
noncomputable def cw (x : V → E) (v : V) : ℝ := if IsShared (orthGraph x) v then 11 / 10 else 1

theorem prom_pos (v : V) : 0 < prom x v := by unfold prom; split_ifs <;> norm_num
theorem cw_pos (v : V) : 0 < cw x v := by unfold cw; split_ifs <;> norm_num

/-- `C(v)` for a matching `M` of the blockers. -/
noncomputable def cost (x : V → E) (v : V) (M : Finset (V × V)) : ℝ :=
  10 ^ 7 * PatternRule.dir.real (Charged (orthGraph x) (bases (orthGraph x)) x (prom x) (fun v _ => cw x v) v)
    + 12096 * ∑ y ∈ Nb x v, pD x (bases (orthGraph x)) v y
    + 2016 * (con x (bases (orthGraph x)) v + sh x (bases (orthGraph x)) v)
    - 12096 * ∑ p ∈ M, rw' x p.1 p.2

omit [Fintype V] in
/-- The event of `v` in angles. -/
theorem charged_sub {v : V} {a b c : E} {ang : V → ℝ} (A : Azi x v a b c ang) (h0 : ∀ v, x v ≠ 0)
    {T : Finset (Finset V)} (hT : Bases x T) {ρ : V → ℝ} {ω : V → V → ℝ} (hρ : ∀ v, 0 < ρ v) (hω : ∀ v u, 0 < ω v u)
    {ι κ : Type*} (φ : ι → ℝ) {r s : ℝ}
    (hφ : ∀ t ∈ T, v ∈ t → ∃ i, ∃ e ∈ t, e ≠ v ∧ φ i = ang e ∧ ρ e = r * ρ v ∧ ∀ f ∈ t, f ≠ v → e ≠ f → ρ f = s * ρ v)
    (g : κ → V) (hg : ∀ u, Rival (orthGraph x) T v u → ∃ k, g k = u) :
    Charged (orthGraph x) T x ρ ω v ⊆ Loss a b c r s φ (fun k => ang (g k)) fun k => ω (g k) v / ω v (g k) := by
  rintro p ⟨⟨t, ht, hw⟩, u, hu, hlt⟩
  obtain ⟨i, e, he, hev, hi, re, rf⟩ := hφ t ht hw.1
  obtain ⟨k, rfl⟩ := hg u hu
  obtain ⟨d, hd, d0, d1⟩ := list_other (hT t ht) hw.1 he hev
  have m2 : d 2 ∈ t := (hd.mem _).2 ⟨2, rfl⟩
  have n2 : d 2 ≠ v := by rw [← d0]; exact hd.inj.ne (by decide)
  have n3 : e ≠ d 2 := by rw [← d1]; exact hd.inj.ne (by decide)
  have pv := pow_pos (hρ v) 2
  refine ⟨⟨i, ?_, ?_⟩, k, ?_⟩
  · have := hw.2 e he hev
    rw [A.pole, A.nbr e ((hT t ht).1 hw.1 he hev.symm).2, ← hi, re] at this
    refine lt_of_mul_lt_mul_left (lt_of_le_of_lt (le_of_eq ?_) this) pv.le
    ring
  · have := hw.2 _ m2 n2
    rw [A.pole, A.third h0 (hT t ht) hw.1 he m2 hev n2 n3, ← hi, rf _ m2 n2 n3] at this
    refine lt_of_mul_lt_mul_left (lt_of_le_of_lt (le_of_eq ?_) this) pv.le
    ring
  · rw [A.pole, A.nbr _ hu.1.2] at hlt
    rw [div_pow, div_mul_eq_mul_div, lt_div_iff₀ (pow_pos (hω _ _) 2)]; linarith

section
variable (S : Sys (orthGraph x) x)
include S

omit [Fintype V] S in
theorem emb_rays [Fintype V] (S : Sys (orthGraph x) x) : BowTies.IsRays x := ⟨S.emb.ne_zero, S.emb.not_parallel⟩

theorem rival {v u : V} (h : Rival (orthGraph x) (bases (orthGraph x)) v u) : Partner (orthGraph x) v u := by
  refine partner_iff.2 ⟨h.1, fun ⟨t, ht, a, b⟩ => h.1.ne ?_⟩
  obtain ⟨h1, h2⟩ := h.2 t ht a b
  exact WeightedWinners.Bows.shared_eq S ht a b h1 h2

/-- A blocker is an extra neighbour: no base contains two centres. -/
theorem Nb_eq (v : V) : Nb x v = partners (orthGraph x) v := by
  ext u
  rw [mem_Nb, blocks_iff]
  simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h => h.elim id fun ⟨h1, h2, h3⟩ => ?_, Or.inl⟩
  refine partner_iff.2 ⟨h1, fun ⟨t, ht, a, b⟩ => h1.ne ?_⟩
  exact WeightedWinners.Bows.shared_eq S ht a b h2 h3

/-- The base of a private ray: a mate `e` that is the centre, if there is one, and a private mate. -/
theorem home {v : V} (hv : ¬IsShared (orthGraph x) v) : ∃ t ∈ bases (orthGraph x), v ∈ t ∧ ∃ e ∈ t, e ≠ v ∧
    (IsShared (orthGraph x) e ↔ zz (orthGraph x) v = 1) ∧ ∀ f ∈ t, f ≠ v → e ≠ f → ¬IsShared (orthGraph x) f := by
  obtain ⟨t, ht, hvt⟩ := WeightedWinners.Bows.cov S v
  have z1 := WeightedWinners.Bows.zz_private S hv
  have mt : ∀ w, IsShared (orthGraph x) w → w ∈ t → w ≠ v → zz (orthGraph x) v = 1 := fun w hw hwt hne =>
    le_antisymm z1 (Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨WeightedWinners.mem_mates.2
      ⟨WeightedWinners.tri_adj ht hvt hwt hne.symm, _, ht, hvt, hwt⟩, hw⟩⟩)
  by_cases h : ∃ e ∈ t, IsShared (orthGraph x) e
  · obtain ⟨e, he, hs⟩ := h
    have hev : e ≠ v := fun h => hv (h ▸ hs)
    exact ⟨t, ht, hvt, e, he, hev, ⟨fun _ => mt e hs he hev, fun _ => hs⟩,
      fun f hf _ hef hfs => hef (WeightedWinners.Bows.shared_eq S ht he hf hs hfs)⟩
  · push Not at h
    obtain ⟨e, he, hev⟩ := Finset.exists_mem_ne (by rw [(mem_bases.1 ht).card_eq]; norm_num) v
    refine ⟨t, ht, hvt, e, he, hev, ⟨fun hs => absurd hs (h e he), fun hz => ?_⟩, fun f hf _ _ => h f hf⟩
    obtain ⟨w, hw⟩ := Finset.card_pos.1
      (by rw [show ({u ∈ mates (orthGraph x) v | IsShared (orthGraph x) u}).card = 1 from hz]; norm_num)
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hw
    obtain ⟨a1, r, hr, c, d⟩ := WeightedWinners.mem_mates.1 a
    obtain rfl := SharedWinner.eq_of_not_shared hv hr ht c hvt
    exact absurd b (h w d)

omit S in
theorem mult_eq (hf : Flat (orthGraph x)) (u : V) :
    mult (decide (IsShared (orthGraph x) u)) = (numBases (orthGraph x) u : ℝ) := by
  rw [numBases_ite hf]; unfold mult; by_cases h : IsShared (orthGraph x) u <;> simp [h]

/-- **A private ray.** -/
theorem cost_private {v : V} (hv : ¬IsShared (orthGraph x) v) {m : ℕ}
    (g : Fin m ≃ {u // u ∈ partners (orthGraph x) v}) {cap ρ : ℝ} (hρ : ρ = if zz (orthGraph x) v = 1 then 1000 / 953 else 1)
    (h : PrivateBound ρ (fun i => decide (IsShared (orthGraph x) (g i).1)) cap) : ∃ M, GoodM x v M ∧ cost x v M ≤ cap := by
  have hx := emb_rays S
  have hf := S.flat
  have h0 := hx.ne_zero
  obtain ⟨t, ht, hvt, e, he, hev, hz, hp'⟩ := home S hv
  have hc := mem_bases.1 ht
  obtain ⟨a, b, c, ang, A, ang0⟩ := exists_azi h0 hc hvt he hev
  have one : basesAt (bases (orthGraph x)) v = {t} := by
    have : numBases (orthGraph x) v = 1 := by rw [numBases_eq hf, ite_eq_right hv]
    obtain ⟨s, hs⟩ := Finset.card_eq_one.1 this
    have hm : t ∈ basesAt (bases (orthGraph x)) v := EndPrices.mem_basesAt.2 ⟨ht, hvt⟩
    rw [hs, Finset.mem_singleton] at hm
    rw [hs, hm]
  have oe : ⟪x v, x e⟫_ℝ = 0 := (hc.1 hvt he hev.symm).2
  have hp : ∀ i, Partner (orthGraph x) v (g i).1 := fun i => mem_par.1 (g i).2
  have hNb := Nb_eq S v
  obtain ⟨M, hM, hle⟩ := h a b c A.frame fun i => ang (g i).1
  obtain ⟨M', hM', hgain⟩ := matching_img hx hf (fun h => absurd h hv) (fun i => (g i).1)
    (Subtype.val_injective.comp g.injective) (fun i => by rw [hNb]; exact (g i).2) hM
  refine ⟨M', hM', ?_⟩
  have sumg : ∀ f : V → ℝ, ∑ u ∈ partners (orthGraph x) v, f u = ∑ i, f (g i).1 := by
    intro f
    rw [← Finset.sum_coe_sort]
    exact (Equiv.sum_comp g fun u => f u.1).symm
  -- the event
  have pv : prom x v = 1 := ite_eq_right hv
  have h1 : PatternRule.dir.real (Charged (orthGraph x) (bases (orthGraph x)) x (prom x) (fun v _ => cw x v) v) ≤
      PatternRule.dir.real (Loss a b c ρ 1 (fun _ : Fin 1 => 0) (fun i => ang (g i).1)
        fun i => if decide (IsShared (orthGraph x) (g i).1) = true then 11 / 10 else 1) := by
    refine measureReal_mono ?_
    convert charged_sub A h0 bases_ok (prom_pos (x := x)) (ω := fun v _ => cw x v) (fun v _ => cw_pos v)
      (fun _ : Fin 1 => 0) (r := ρ) (s := 1) ?_ (fun i => (g i).1) ?_ using 1
    · congr 1
      funext i
      have : cw x v = 1 := ite_eq_right hv
      rw [this, div_one]; unfold cw; simp
    · intro s hs hvs
      have : s ∈ basesAt (bases (orthGraph x)) v := EndPrices.mem_basesAt.2 ⟨hs, hvs⟩
      rw [one, Finset.mem_singleton] at this
      subst this
      refine ⟨0, e, he, hev, ang0.symm, ?_, fun f hf hfv hef => ?_⟩
      · rw [pv, mul_one, hρ]; unfold prom; exact if_congr hz rfl rfl
      · rw [pv, mul_one]; exact ite_eq_right (hp' f hf hfv hef)
    · intro u hu
      exact ⟨g.symm ⟨u, mem_par.2 (rival S hu)⟩, by simp⟩
  -- the penalties
  have h2 : ∑ y ∈ Nb x v, pD x (bases (orthGraph x)) v y ≤ ∑ i, pen (ang (g i).1) := by
    rw [hNb, sumg]
    refine Finset.sum_le_sum fun i _ => ?_
    have := D_le (x := x) ht hvt (fun h => (partner_iff.1 (hp i)).2 ⟨t, ht, hvt, h⟩) he hev
    rw [A.cosTwoSq_eq h0 (hp i).1.2 oe, ang0, sub_zero] at this
    exact pD_le_pen this
  -- the contacts
  have h3 : con x (bases (orthGraph x)) v = ∑ i, (numBases (orthGraph x) (g i).1 : ℝ) * jc (F2 (ang (g i).1)) := by
    rw [con, conG_eq h0, one, Finset.sum_singleton, sum_adj, sumg]
    rw [Finset.sum_eq_zero (s := mates (orthGraph x) v), add_zero]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [free_partner hx (hp i) ht hvt, Fend_eq h0 hc hvt he hev (hp i).1.2,
        A.cosTwoSq_eq h0 (hp i).1.2 oe, ang0, sub_zero]
    · intro u hu
      obtain ⟨huv, s, hs, hvs, hus⟩ := mate_base hu
      have : s ∈ basesAt (bases (orthGraph x)) v := EndPrices.mem_basesAt.2 ⟨hs, hvs⟩
      rw [one, Finset.mem_singleton] at this
      subst this
      rw [free_self hus]; simp
  have h4 : sh x (bases (orthGraph x)) v = 0 := by
    have : {B ∈ bases (orthGraph x) | v ∈ B} = {t} := by rw [← one]; rfl
    rw [sh, this, Finset.powersetCard_eq_empty.2 (by simp)]; simp
  have h6 : ∑ p ∈ M', rw' x p.1 p.2 = ∑ p ∈ M, rew (ang (g p.1).1) (ang (g p.2).1) := by
    rw [hgain]
    exact Finset.sum_congr rfl fun p _ => rw_eq hx A (hp _).1.2 (hp _).1.2
  simp only [mult_eq hf] at hle
  unfold cost
  rw [h6, h3, h4]
  linarith [h1, h2]

/-- **A centre.** -/
theorem cost_centre {v : V} (hv : IsShared (orthGraph x) v) {m : ℕ}
    (g : Fin m ≃ {u // u ∈ partners (orthGraph x) v}) {cap : ℝ}
    (h : CentreBound (fun i => decide (IsShared (orthGraph x) (g i).1)) cap) : ∃ M, GoodM x v M ∧ cost x v M ≤ cap := by
  have hx := emb_rays S
  have hf := S.flat
  have h0 := hx.ne_zero
  have h2 : numBases (orthGraph x) v = 2 := by rw [numBases_eq hf, ite_eq_left hv]
  obtain ⟨t, t', htt, two⟩ := Finset.card_eq_two.1 h2
  obtain ⟨ht, hvt⟩ := EndPrices.mem_basesAt.1 (show t ∈ basesAt (bases (orthGraph x)) v by rw [two]; simp)
  obtain ⟨ht', hvt'⟩ := EndPrices.mem_basesAt.1 (show t' ∈ basesAt (bases (orthGraph x)) v by rw [two]; simp)
  have hc := mem_bases.1 ht
  have hc' := mem_bases.1 ht'
  obtain ⟨e, he, hev⟩ := Finset.exists_mem_ne (by rw [hc.card_eq]; norm_num) v
  obtain ⟨e', he', hev'⟩ := Finset.exists_mem_ne (by rw [hc'.card_eq]; norm_num) v
  obtain ⟨a, b, c, ang, A, ang0⟩ := exists_azi h0 hc hvt he hev
  have oe : ⟪x v, x e⟫_ℝ = 0 := (hc.1 hvt he hev.symm).2
  have oe' : ⟪x v, x e'⟫_ℝ = 0 := (hc'.1 hvt' he' hev'.symm).2
  have hp : ∀ i, Partner (orthGraph x) v (g i).1 := fun i => mem_par.1 (g i).2
  have hNb := Nb_eq S v
  have priv : ∀ s ∈ bases (orthGraph x), v ∈ s → ∀ f ∈ s, f ≠ v → ¬IsShared (orthGraph x) f := fun s hs hvs f hf hne hsf =>
    hne (WeightedWinners.Bows.shared_eq S hs hf hvs hsf hv)
  obtain ⟨M, hM, hle⟩ := h a b c A.frame (ang e') fun i => ang (g i).1
  have hz : zz (orthGraph x) v ≤ 1 := by
    refine le_trans (le_of_eq (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u hu hs => ?_))) zero_le_one
    obtain ⟨huv, s, hs', hvs, hus⟩ := mate_base hu
    exact priv s hs' hvs u hus huv hs
  obtain ⟨M', hM', hgain⟩ := matching_img hx hf (fun _ => hz) (fun i => (g i).1)
    (Subtype.val_injective.comp g.injective) (fun i => by rw [hNb]; exact (g i).2) hM
  refine ⟨M', hM', ?_⟩
  have sumg : ∀ f : V → ℝ, ∑ u ∈ partners (orthGraph x) v, f u = ∑ i, f (g i).1 := by
    intro f
    rw [← Finset.sum_coe_sort]
    exact (Equiv.sum_comp g fun u => f u.1).symm
  have Fneg : ∀ θ, F2 (0 - θ) = F2 θ := by
    intro θ; rw [F2, F2, show 2 * (0 - θ) = -(2 * θ) by ring, Real.cos_neg]
  -- the event
  have pv : prom x v = 1000 / 953 := ite_eq_left hv
  have h1 : PatternRule.dir.real (Charged (orthGraph x) (bases (orthGraph x)) x (prom x) (fun v _ => cw x v) v) ≤
      PatternRule.dir.real (Loss a b c (953 / 1000) (953 / 1000) ![0, ang e'] (fun i => ang (g i).1)
        fun i => if decide (IsShared (orthGraph x) (g i).1) = true then 1 else 10 / 11) := by
    refine measureReal_mono ?_
    convert charged_sub A h0 bases_ok (prom_pos (x := x)) (ω := fun v _ => cw x v) (fun v _ => cw_pos v)
      ![0, ang e'] (r := 953 / 1000) (s := 953 / 1000) ?_ (fun i => (g i).1) ?_ using 1
    · congr 1
      funext i
      have : cw x v = 11 / 10 := ite_eq_left hv
      rw [this]; unfold cw
      by_cases hs : IsShared (orthGraph x) (g i).1 <;> simp [hs]
    · intro s hs hvs
      have hs1 : s ∈ basesAt (bases (orthGraph x)) v := EndPrices.mem_basesAt.2 ⟨hs, hvs⟩
      have hq : ∀ f ∈ s, f ≠ v → prom x f = 953 / 1000 * prom x v := fun f hf hne => by
        rw [pv]; unfold prom; rw [ite_eq_right (priv s hs hvs f hf hne)]; norm_num
      rw [two, Finset.mem_insert, Finset.mem_singleton] at hs1
      rcases hs1 with rfl | rfl
      · exact ⟨0, e, he, hev, ang0.symm, hq e he hev, fun f hf hfv _ => hq f hf hfv⟩
      · exact ⟨1, e', he', hev', rfl, hq e' he' hev', fun f hf hfv _ => hq f hf hfv⟩
    · intro u hu
      exact ⟨g.symm ⟨u, mem_par.2 (rival S hu)⟩, by simp⟩
  -- the penalties
  have h2 : ∑ y ∈ Nb x v, pD x (bases (orthGraph x)) v y ≤
      ∑ i, min (pen (ang (g i).1)) (pen (ang (g i).1 - ang e')) := by
    rw [hNb, sumg]
    refine Finset.sum_le_sum fun i _ => le_min ?_ ?_
    · refine pD_le_pen ?_
      have := D_le (x := x) ht hvt (fun h => (partner_iff.1 (hp i)).2 ⟨t, ht, hvt, h⟩) he hev
      rwa [A.cosTwoSq_eq h0 (hp i).1.2 oe, ang0, sub_zero] at this
    · refine pD_le_pen ?_
      have := D_le (x := x) ht' hvt' (fun h => (partner_iff.1 (hp i)).2 ⟨t', ht', hvt', h⟩) he' hev'
      rwa [A.cosTwoSq_eq h0 (hp i).1.2 oe'] at this
  -- the contacts
  have fm : ∀ s ∈ bases (orthGraph x), v ∈ s → ∀ u ∈ mates (orthGraph x) v, (free x s u : ℝ) = 0 := by
    intro s hs hvs u hu
    obtain ⟨huv, r, hr, hvr, hur⟩ := mate_base hu
    by_cases h : r = s
    · subst h; rw [free_self hur]; simp
    · have := free_mate hx hr hs hvr hvs h hur huv
      rw [numBases_eq hf, ite_eq_right (priv r hr hvr u hur huv)] at this
      have : free x s u = 0 := by omega
      rw [this]; simp
  have h3 : con x (bases (orthGraph x)) v = ∑ i, mult (decide (IsShared (orthGraph x) (g i).1)) *
        (jc (F2 (ang (g i).1)) + jc (F2 (ang (g i).1 - ang e'))) := by
    rw [con, conG_eq h0, two, Finset.sum_pair htt, sum_adj, sum_adj, sumg, sumg]
    rw [Finset.sum_eq_zero (s := mates (orthGraph x) v) fun u hu => by rw [fm t ht hvt u hu, zero_mul],
      Finset.sum_eq_zero (s := mates (orthGraph x) v) fun u hu => by rw [fm t' ht' hvt' u hu, zero_mul],
      add_zero, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [free_partner hx (hp i) ht hvt, Fend_eq h0 hc hvt he hev (hp i).1.2, A.cosTwoSq_eq h0 (hp i).1.2 oe, ang0, sub_zero,
      free_partner hx (hp i) ht' hvt', Fend_eq h0 hc' hvt' he' hev' (hp i).1.2, A.cosTwoSq_eq h0 (hp i).1.2 oe',
      mult_eq hf]
    ring
  have h4 : sh x (bases (orthGraph x)) v = js (F2 (ang e')) := by
    have : {B ∈ bases (orthGraph x) | v ∈ B} = {t, t'} := by rw [← two]; rfl
    have h2 : ({t, t'} : Finset (Finset V)).powersetCard 2 = {{t, t'}} := by
      rw [← Finset.card_pair htt, Finset.powersetCard_self]
    rw [sh, this, h2, Finset.sum_singleton, JS_pair htt, Jp_shared h0 hc hc' hvt hvt' he he' hev hev',
      A.cosTwoSq_eq h0 oe oe', ang0, Fneg]
  have h6 : ∑ p ∈ M', rw' x p.1 p.2 = ∑ p ∈ M, rew (ang (g p.1).1) (ang (g p.2).1) := by
    rw [hgain]
    exact Finset.sum_congr rfl fun p _ => rw_eq hx A (hp _).1.2 (hp _).1.2
  unfold cost
  rw [h6, h3, h4]
  linarith [h1, h2]

end

end FourTiesColour
