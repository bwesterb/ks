import LowOverlap.Price
import VirtualContact.Terminal
import MarkedComparisons.Costs

/-!
# From a ray of a system to angles

`priv_facts`, `centre_facts`: the events and the additions at a ray in one base and in two bases, in angles.
-/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical TriangleRules

namespace LowOverlap

open TurnsHarmonic hiding cost cost_private cost_centre CentreBound PrivateBound capC capP LocalEstimates total_raw bound
open Turns hiding mates
open MarkedComparisons (pen rew cost pD pD_nonneg pD_le_pen rw' rw_eq matching_img)
open TakeOver (share Position Counts)
open SharedWinner (basesAt Wins)
open WeightedWinners EndPrices Polygon Mates
open StarBases (un norm_un inner_un)
open ReflectedRepairs (mass mass_mono mass_union mass_nonneg)
open VirtualContact (Wn Ev Rest Low)
open NoFourfold (through Win)

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x
local notation "𝔹" => bases (orthGraph x)

omit [Fintype V] in
/-- `exists_azi`, with the axis. -/
theorem exists_azi' (h0 : ∀ v, x v ≠ 0) {B : Finset V} (hB : (orthGraph x).IsNClique 3 B) {v e : V} (hv : v ∈ B)
    (he : e ∈ B) (hev : e ≠ v) : ∃ b c ang, Azi x v (un (x v)) b c ang ∧ ang e = 0 := by
  obtain ⟨d, hd, d0, d1⟩ := list_other hB hv he hev
  have o1 := hd.orth 0 1 (by decide)
  have o2 := hd.orth 0 2 (by decide)
  have o3 := hd.orth 1 2 (by decide)
  rw [d0] at o1 o2
  rw [d1] at o1 o3
  have fr : Frame (un (x v)) (un (x e)) (un (x (d 2))) :=
    ⟨norm_un (h0 _), norm_un (h0 _), norm_un (h0 _), inner_un o1, inner_un o2, inner_un o3⟩
  have ex : ∀ u, ∃ θ : ℝ, (u = e → θ = 0) ∧ (⟪x v, x u⟫_ℝ = 0 → ∀ p,
      share p (x u) = ⟪p, at' (un (x e)) (un (x (d 2))) θ⟫_ℝ ^ 2) := by
    intro u
    by_cases hue : u = e
    · subst hue
      refine ⟨0, fun _ => rfl, fun _ p => ?_⟩
      rw [Polygon.share_un, at', Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
    · by_cases h : ⟪x v, x u⟫_ℝ = 0
      · obtain ⟨θ, hθ⟩ := SharedWinner.azimuth fr (h0 u) (by rw [un, real_inner_smul_left, h, mul_zero])
        exact ⟨θ, fun h' => absurd h' hue, fun _ => hθ⟩
      · exact ⟨0, fun h' => absurd h' hue, fun h' => absurd h' h⟩
  choose ang h1 h2 using ex
  exact ⟨_, _, ang, ⟨fr, fun p => Polygon.share_un, h2⟩, h1 e rfl⟩

omit [Fintype V] in
/-- Winning a base, in angles. -/
theorem wins_iff (h0 : ∀ v, x v ≠ 0) {v e : V} {a b c : E} {ang : V → ℝ} (A : Azi x v a b c ang) {t : Finset V} (ht : (orthGraph x).IsNClique 3 t)
    (hv : v ∈ t) (he : e ∈ t) (hev : e ≠ v) (p : E) :
    FlatBudget.WinsAt x p t v ↔ p ∈ Win a (at' b c (ang e)) (at' b c (ang e + Real.pi / 2)) := by
  obtain ⟨d, hd, d0, d1⟩ := list_other ht hv he hev
  have m2 : d 2 ∈ t := (hd.mem _).2 ⟨2, rfl⟩
  have n2 : d 2 ≠ v := by rw [← d0]; exact hd.inj.ne (by decide)
  have n3 : e ≠ d 2 := by rw [← d1]; exact hd.inj.ne (by decide)
  have e1 := A.nbr e (ht.1 hv he hev.symm).2 p
  have e2 := A.third h0 ht hv he m2 hev n2 n3 p
  have e0 := A.pole p
  constructor
  · intro h
    have h1 := h e he hev
    have h2 := h _ m2 n2
    rw [e0, e1] at h1; rw [e0, e2] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ w hw hwv
    obtain ⟨i, rfl⟩ := (hd.mem _).1 hw
    fin_cases i
    · exact absurd d0 hwv
    · have : share p (x (d 1)) < share p (x v) := by rw [d1, e0, e1]; exact h1
      exact this
    · have : share p (x (d 2)) < share p (x v) := by rw [e0, e2]; exact h2
      exact this

lemma jc_max {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : jc t ≤ 21 / 8 := by unfold jc; nlinarith
lemma F2_01 (θ : ℝ) : 0 ≤ F2 θ ∧ F2 θ ≤ 1 := ⟨sq_nonneg _, Real.cos_sq_le_one _⟩
lemma jc_F2 (θ : ℝ) : jc (F2 θ) ≤ 21 / 8 := jc_max (F2_01 θ).1 (F2_01 θ).2

variable (hx : BowTies.IsRays x) (hf : Flat (orthGraph x))
include hx hf

omit hx hf in
lemma blocks_partner {v u : V} (h : Blocks 𝔾 𝔹 v u) (hp : ∀ u, (𝔾).Adj v u → ¬(IsShared 𝔾 v ∧ IsShared 𝔾 u)) : Partner 𝔾 v u := by
  rcases blocks_iff.1 h with h | ⟨h1, h2⟩
  · exact h
  · exact absurd h2 (hp u h1)

/-- **A ray in one base, in angles.** -/
theorem priv_facts {v : V} (hv : ¬IsShared 𝔾 v) {m : ℕ} (g : Fin m ≃ {u // u ∈ partners 𝔾 v}) :
    ∃ (b c : E) (ang : V → ℝ), Frame (un (x v)) b c ∧ Wn 𝔹 x v = Win (un (x v)) b c ∧
      (∀ ω : V → V → ℝ, (∀ a b, 0 < ω a b) → BeatB 𝔾 𝔹 x ω v ⊆ WLoss (un (x v)) b c (fun _ : Fin 1 => 0) (fun i => ang (g i).1)
        fun i => ω (g i).1 v / ω v (g i).1) ∧
      ∀ (ω r : V → V → ℝ) (M : Finset (Fin m × Fin m)), Pairing M → ∃ M', GoodM x v M' ∧ cost x ω r v M' ≤ mass (BeatB 𝔾 𝔹 x ω v)
        + ∑ i, max 0 (18000 * pen (ang (g i).1) - r v (g i).1) + 3000 * ∑ i, jc (F2 (ang (g i).1)) + 7875 * qq 𝔾 v
        - ∑ p ∈ M, max 0 (18000 * rew (ang (g p.1).1) (ang (g p.2).1) - r v (g p.1).1 - r v (g p.2).1) := by
  have h0 := hx.ne_zero
  obtain ⟨t, ht, hvt⟩ := covered hf v
  have hc := mem_bases.1 ht
  obtain ⟨e, he, hev⟩ := Finset.exists_mem_ne (by rw [hc.card_eq]; norm_num) v
  obtain ⟨b, c, ang, A, ang0⟩ := exists_azi' h0 hc hvt he hev
  have one : basesAt 𝔹 v = {t} := by
    have : numBases 𝔾 v = 1 := by rw [numBases_eq hf, ite_eq_right hv]
    obtain ⟨s, hs⟩ := Finset.card_eq_one.1 this
    have hm : t ∈ basesAt 𝔹 v := mem_basesAt.2 ⟨ht, hvt⟩
    rw [hs, Finset.mem_singleton] at hm
    rw [hs, hm]
  have oe : ⟪x v, x e⟫_ℝ = 0 := (hc.1 hvt he hev.symm).2
  have hp : ∀ i, Partner 𝔾 v (g i).1 := fun i => mem_par.1 (g i).2
  have hNb : Nb x v = partners 𝔾 v := by
    ext u; rw [mem_Nb, blocks_iff]
    simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and, hv, false_and, and_false, or_false]
  have sumg : ∀ f : V → ℝ, ∑ u ∈ partners 𝔾 v, f u = ∑ i, f (g i).1 := by
    intro f
    rw [← Finset.sum_coe_sort]
    exact (Equiv.sum_comp g fun u => f u.1).symm
  refine ⟨b, c, ang, A.frame, ?_, fun ω hω => ?_, fun ω r M hM => ?_⟩
  · ext p
    have hth : through 𝔹 v = {t} := one
    unfold VirtualContact.Wn; rw [hth]
    simp only [Finset.mem_singleton, exists_eq_left]
    show FlatBudget.WinsAt x p t v ↔ _
    rw [wins_iff h0 A hc hvt he hev, ang0, at_zero, zero_add, at_half]
  · refine A.beat_sub h0 bases_ok hω (fun _ : Fin 1 => 0) ?_ (fun i => (g i).1) ?_
    · intro s hs hvs
      have : s ∈ basesAt 𝔹 v := mem_basesAt.2 ⟨hs, hvs⟩
      rw [one, Finset.mem_singleton] at this
      subst this
      exact ⟨0, e, he, hev, ang0.symm⟩
    · intro u hu
      have : u ∈ partners 𝔾 v := by rw [← hNb, mem_Nb]; exact hu
      exact ⟨g.symm ⟨u, this⟩, by simp⟩
  obtain ⟨M', hM', hgain⟩ := matching_img hx hf (fun h => absurd h hv) (fun i => (g i).1)
    (Subtype.val_injective.comp g.injective) (fun i => by rw [hNb]; exact (g i).2) hM
  refine ⟨M', hM', ?_⟩
  have h2 : ∑ y ∈ Nb x v, max 0 (18000 * pD x 𝔹 v y - r v y) ≤ ∑ i, max 0 (18000 * pen (ang (g i).1) - r v (g i).1) := by
    rw [hNb, sumg]
    refine Finset.sum_le_sum fun i _ => ?_
    have := D_le (x := x) ht hvt (fun h => (partner_iff.1 (hp i)).2 ⟨t, ht, hvt, h⟩) he hev
    rw [A.cosTwoSq_eq h0 (hp i).1.2 oe, ang0, sub_zero] at this
    have := pD_le_pen this
    exact max_le_max le_rfl (by linarith)
  have h3 : con x 𝔹 v = ∑ i, (numBases 𝔾 (g i).1 : ℝ) * jc (F2 (ang (g i).1)) := by
    rw [con, conG_eq h0, one, Finset.sum_singleton, sum_adj, sumg]
    rw [Finset.sum_eq_zero (s := mates 𝔾 v), add_zero]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [free_partner hx (hp i) ht hvt, Fend_eq h0 hc hvt he hev (hp i).1.2,
        A.cosTwoSq_eq h0 (hp i).1.2 oe, ang0, sub_zero]
    · intro u hu
      obtain ⟨huv, s, hs, hvs, hus⟩ := mate_base hu
      have : s ∈ basesAt 𝔹 v := mem_basesAt.2 ⟨hs, hvs⟩
      rw [one, Finset.mem_singleton] at this
      subst this
      rw [free_self hus]; simp
  have h4 : sh x 𝔹 v = 0 := by
    have : {B ∈ 𝔹 | v ∈ B} = {t} := by rw [← one]; rfl
    rw [sh, this, Finset.powersetCard_eq_empty.2 (by simp)]; simp
  have h5 : ∑ i, (numBases 𝔾 (g i).1 : ℝ) * jc (F2 (ang (g i).1)) ≤ ∑ i, jc (F2 (ang (g i).1)) + 21 / 8 * qq 𝔾 v := by
    have q : (qq 𝔾 v : ℝ) = ∑ i, if IsShared 𝔾 (g i).1 then (1:ℝ) else 0 := by
      rw [← sumg fun u => if IsShared 𝔾 u then (1:ℝ) else 0, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    rw [q, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [numBases_ite hf]
    have := jc_F2 (ang (g i).1)
    split_ifs <;> linarith
  have h6 : ∑ p ∈ M', max 0 (18000 * rw' x p.1 p.2 - r v p.1 - r v p.2) =
      ∑ p ∈ M, max 0 (18000 * rew (ang (g p.1).1) (ang (g p.2).1) - r v (g p.1).1 - r v (g p.2).1) := by
    rw [hgain]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [rw_eq hx A (hp _).1.2 (hp _).1.2]
  unfold MarkedComparisons.cost
  rw [h6, h3, h4]
  unfold ReflectedRepairs.mass
  linarith [h2, h5]

/-- **A ray in two bases without shared neighbours, in angles.** -/
theorem centre_facts {v : V} (hv : IsShared 𝔾 v) (hn : ∀ u, (𝔾).Adj v u → ¬IsShared 𝔾 u) {m : ℕ} (g : Fin m ≃ {u // u ∈ partners 𝔾 v}) :
    ∃ (b c : E) (ang : V → ℝ) (α : ℝ), Frame (un (x v)) b c ∧ Wn 𝔹 x v = Win (un (x v)) b c ∪ Win (un (x v)) (at' b c α) (at' b c (α + Real.pi / 2)) ∧
      (∀ ω : V → V → ℝ, (∀ a b, 0 < ω a b) → BeatB 𝔾 𝔹 x ω v ⊆ WLoss (un (x v)) b c ![0, α] (fun i => ang (g i).1)
        fun i => ω (g i).1 v / ω v (g i).1) ∧
      ∀ (ω r : V → V → ℝ), (∀ a b, 0 ≤ r a b) → cost x ω r v ∅ ≤ mass (BeatB 𝔾 𝔹 x ω v)
        + 18000 * ∑ i, min (pen (ang (g i).1)) (pen (ang (g i).1 - α)) + 15750 + 15750 * m := by
  have h0 := hx.ne_zero
  have h2 : numBases 𝔾 v = 2 := by rw [numBases_eq hf, ite_eq_left hv]
  obtain ⟨t, t', htt, two⟩ := Finset.card_eq_two.1 h2
  obtain ⟨ht, hvt⟩ := mem_basesAt.1 (show t ∈ basesAt 𝔹 v by rw [two]; simp)
  obtain ⟨ht', hvt'⟩ := mem_basesAt.1 (show t' ∈ basesAt 𝔹 v by rw [two]; simp)
  have hc := mem_bases.1 ht
  have hc' := mem_bases.1 ht'
  obtain ⟨e, he, hev⟩ := Finset.exists_mem_ne (by rw [hc.card_eq]; norm_num) v
  obtain ⟨e', he', hev'⟩ := Finset.exists_mem_ne (by rw [hc'.card_eq]; norm_num) v
  obtain ⟨b, c, ang, A, ang0⟩ := exists_azi' h0 hc hvt he hev
  have oe : ⟪x v, x e⟫_ℝ = 0 := (hc.1 hvt he hev.symm).2
  have oe' : ⟪x v, x e'⟫_ℝ = 0 := (hc'.1 hvt' he' hev'.symm).2
  have hp : ∀ i, Partner 𝔾 v (g i).1 := fun i => mem_par.1 (g i).2
  have hNb : Nb x v = partners 𝔾 v := by
    ext u; rw [mem_Nb, mem_par]
    exact ⟨fun h => blocks_partner h fun u hu k => hn u hu k.2, fun h => blocks_iff.2 (Or.inl h)⟩
  have sumg : ∀ f : V → ℝ, ∑ u ∈ partners 𝔾 v, f u = ∑ i, f (g i).1 := by
    intro f
    rw [← Finset.sum_coe_sort]
    exact (Equiv.sum_comp g fun u => f u.1).symm
  have Fneg : ∀ θ, F2 (0 - θ) = F2 θ := by
    intro θ; rw [F2, F2, show 2 * (0 - θ) = -(2 * θ) by ring, Real.cos_neg]
  refine ⟨b, c, ang, ang e', A.frame, ?_, fun ω hω => ?_, fun ω r hr => ?_⟩
  · ext p
    have hth : through 𝔹 v = {t, t'} := two
    unfold VirtualContact.Wn; rw [hth]
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
    show (FlatBudget.WinsAt x p t v ∨ FlatBudget.WinsAt x p t' v) ↔ _
    rw [wins_iff h0 A hc hvt he hev, wins_iff h0 A hc' hvt' he' hev', ang0, at_zero, zero_add, at_half]; rfl
  · refine A.beat_sub h0 bases_ok hω ![0, ang e'] ?_ (fun i => (g i).1) ?_
    · intro s hs hvs
      have : s ∈ basesAt 𝔹 v := mem_basesAt.2 ⟨hs, hvs⟩
      rw [two, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact ⟨0, e, he, hev, ang0.symm⟩
      · exact ⟨1, e', he', hev', rfl⟩
    · intro u hu
      have : u ∈ partners 𝔾 v := by rw [← hNb, mem_Nb]; exact hu
      exact ⟨g.symm ⟨u, this⟩, by simp⟩
  have h2 : ∑ y ∈ Nb x v, max 0 (18000 * pD x 𝔹 v y - r v y) ≤ 18000 * ∑ i, min (pen (ang (g i).1)) (pen (ang (g i).1 - ang e')) := by
    rw [hNb, sumg, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have k0 := pD_nonneg (x := x) (T := 𝔹) v (g i).1
    have k : pD x 𝔹 v (g i).1 ≤ min (pen (ang (g i).1)) (pen (ang (g i).1 - ang e')) := by
      refine le_min (pD_le_pen ?_) (pD_le_pen ?_)
      · have := D_le (x := x) ht hvt (fun h => (partner_iff.1 (hp i)).2 ⟨t, ht, hvt, h⟩) he hev
        rwa [A.cosTwoSq_eq h0 (hp i).1.2 oe, ang0, sub_zero] at this
      · have := D_le (x := x) ht' hvt' (fun h => (partner_iff.1 (hp i)).2 ⟨t', ht', hvt', h⟩) he' hev'
        rwa [A.cosTwoSq_eq h0 (hp i).1.2 oe'] at this
    exact max_le (by linarith) (by linarith [hr v (g i).1])
  have fm : ∀ B ∈ 𝔹, v ∈ B → ∀ u ∈ mates 𝔾 v, (free x B u : ℝ) = 0 := by
    intro B hB hvB u hu
    obtain ⟨huv, s, hs, hvs, hus⟩ := mate_base hu
    by_cases hBs : B = s
    · rw [hBs, free_self hus]; simp
    · have := free_mate hx hs hB hvs hvB (Ne.symm hBs) hus huv
      have hnu : ¬IsShared 𝔾 u := hn u (adj_of hs hvs hus huv.symm)
      rw [numBases_eq hf, ite_eq_right hnu] at this
      have : free x B u = 0 := by omega
      rw [this]; simp
  have par : ∀ B ∈ 𝔹, v ∈ B → ∀ d ∈ B, d ≠ v → ∑ u with (𝔾).Adj v u, (free x B u : ℝ) * jc (Fend x B v u) ≤ 21 / 8 * m := by
    intro B hB hvB d hd hdv
    have hBc := mem_bases.1 hB
    rw [sum_adj, sumg, Finset.sum_eq_zero (s := mates 𝔾 v) fun u hu => by rw [fm B hB hvB u hu, zero_mul], add_zero]
    refine (Finset.sum_le_sum (g := fun _ => (21 / 8 : ℝ)) fun i _ => ?_).trans (le_of_eq (by simp; ring))
    rw [free_partner hx (hp i) hB hvB, Fend_eq h0 hBc hvB hd hdv (hp i).1.2, A.cosTwoSq_eq h0 (hp i).1.2 (hBc.1 hvB hd hdv.symm).2, numBases_ite hf,
      ite_eq_right (hn _ (hp i).1), one_mul]
    exact jc_F2 _
  have h3 : con x 𝔹 v ≤ 21 / 4 * m := by
    rw [con, conG_eq h0, two, Finset.sum_pair htt]
    linarith [par t ht hvt e he hev, par t' ht' hvt' e' he' hev']
  have h4 : sh x 𝔹 v ≤ 21 / 4 := by
    have : {B ∈ 𝔹 | v ∈ B} = {t, t'} := by rw [← two]; rfl
    have h2 : ({t, t'} : Finset (Finset V)).powersetCard 2 = {{t, t'}} := by
      rw [← Finset.card_pair htt, Finset.powersetCard_self]
    rw [sh, this, h2, Finset.sum_singleton, JS_pair htt, Jp_shared h0 hc hc' hvt hvt' he he' hev hev',
      A.cosTwoSq_eq h0 oe oe', ang0, Fneg]
    have := (F2_01 (ang e')).2
    unfold js; linarith
  unfold MarkedComparisons.cost
  rw [Finset.sum_empty]
  unfold ReflectedRepairs.mass
  linarith [h2, h3, h4]

end LowOverlap
