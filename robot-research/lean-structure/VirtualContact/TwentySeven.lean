import VirtualContact.Total
import VirtualContact.Far

/-!
# 27 rays: the two types of three centres (057d, section 4, end)

`Pair.reduce` leaves 24 private rays and three centres, one of which has two centre mates.  The three centres are in one base, or they form a path.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace VirtualContact

open EndPrices
open ManyMates hiding capV capV_eq contacts_at untouched_eq
open EndpointCaps (Sh mem_Sh)
open ThreeForced (cmates card_cmates cmates_adj cmates_symm capV load)
open PentagonCut (ForcedAt ColoursList)
open HighMultiplicity (mult)

variable {V : Type} [Fintype V] {x : V → E} {a b : V}

local notation "𝔾" => orthGraph x

/-- The cost of a centre after the transfers, less the contacts it uses. -/
noncomputable def sv27 (x : V → E) (v : V) : ℝ := capV x v + mm (orthGraph x) v * fee x v - 50640 * load x v

section
variable {N : ℕ} (S : Ten x N) {v : V} (hv : IsShared (orthGraph x) v)
include S hv

theorem sv27_one (h : zz 𝔾 v = 1) : sv27 x v ≤ 177520 := by
  have hk := S.kk_centre hv
  have hq := S.q_centre hv
  have ht : ¬Tri x v := fun h' => by have := h'.two_le; omega
  unfold sv27 capV ManyMates.capV ThreeForced.load fee
  rw [ite_eq_right (by omega), ite_eq_right ht, ite_eq_right (by omega), h]
  unfold kk at *
  rw [h, hq] at *
  generalize mm 𝔾 v = m at *
  have : m ≤ 3 := by omega
  interval_cases m <;> norm_num [capC, MarkedComparisons.capC]

theorem sv27_two (h : zz 𝔾 v = 2) : sv27 x v ≤ 275200 ∧ (Tri x v → sv27 x v ≤ 215550) := by
  have hk := S.kk_centre hv
  have hq := S.q_centre hv
  by_cases ht : Tri x v
  · refine (fun h => ⟨h.trans (by norm_num), fun _ => h⟩) ?_
    unfold sv27 capV ManyMates.capV ThreeForced.load fee
    rw [ite_eq_right (by omega), ite_eq_left ht, h]
    unfold kk at *
    rw [h, hq] at *
    generalize mm 𝔾 v = m at *
    have : m ≤ 2 := by omega
    interval_cases m <;> norm_num [capC, MarkedComparisons.capC]
  · refine ⟨?_, fun h => absurd h ht⟩
    unfold sv27 capV ManyMates.capV ThreeForced.load fee
    rw [ite_eq_right (by omega), ite_eq_right ht, ite_eq_left h, h]
    unfold kk at *
    rw [h, hq] at *
    generalize mm 𝔾 v = m at *
    have : m ≤ 2 := by omega
    interval_cases m <;> norm_num [capC, MarkedComparisons.capC]

end

/-- **Three centres, one with two centre mates, are too cheap.** -/
theorem centres27 {N : ℕ} (S : Ten x N) (hw : (Sh 𝔾).card = 3) {v : V} (hv : v ∈ Sh 𝔾) (hz : zz 𝔾 v = 2) : ∑ v ∈ Sh 𝔾, sv27 x v ≤ 646650 := by
  have hvs := mem_Sh.1 hv
  have hc : (cmates 𝔾 v) = (Sh 𝔾).erase v := by
    refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) (by rw [Finset.card_erase_of_mem hv, hw, card_cmates, hz])
    obtain ⟨a, b⟩ := cmates_adj hu
    exact Finset.mem_erase.2 ⟨a.ne', mem_Sh.2 b⟩
  have back : ∀ a ∈ (Sh 𝔾).erase v, v ∈ cmates 𝔾 a := fun a ha => cmates_symm hvs (by rw [hc]; exact ha)
  by_cases ht : Tri x v
  · -- the star
    have each : ∀ a ∈ Sh 𝔾, sv27 x a ≤ 215550 := by
      intro a ha
      have has := mem_Sh.1 ha
      by_cases hav : a = v
      · rw [hav]; exact (sv27_two S hvs hz).2 ht
      have h1 : 0 < zz 𝔾 a := Finset.card_pos.2 ⟨v, back a (Finset.mem_erase.2 ⟨hav, ha⟩)⟩
      have hle : zz 𝔾 a ≤ 2 := by
        have : cmates 𝔾 a ⊆ (Sh 𝔾).erase a := fun u hu => by
          obtain ⟨a, b⟩ := cmates_adj hu
          exact Finset.mem_erase.2 ⟨a.ne', mem_Sh.2 b⟩
        have := Finset.card_le_card this
        rwa [Finset.card_erase_of_mem ha, hw, card_cmates] at this
      have h : zz 𝔾 a = 1 ∨ zz 𝔾 a = 2 := by omega
      rcases h with h | h
      · exact (sv27_one S has h).trans (by norm_num)
      · refine (sv27_two S has h).2 ?_
        obtain ⟨t, t1, t2, t3⟩ := ht
        have e : t = Sh 𝔾 := Finset.eq_of_subset_of_card_le (fun u hu => mem_Sh.2 (t3 u hu)) (by rw [hw, (mem_bases.1 t1).card_eq])
        exact ⟨t, t1, by rw [e]; exact ha, t3⟩
    have := Finset.sum_le_sum each
    rw [Finset.sum_const, hw] at this
    norm_num at this; exact this
  · -- the path
    have hother : ∀ a ∈ (Sh 𝔾).erase v, sv27 x a ≤ 177520 := by
      intro a ha
      have has := mem_Sh.1 (Finset.mem_erase.1 ha).2
      have hav : a ∈ cmates 𝔾 v := by rw [hc]; exact ha
      have hz1 : zz 𝔾 a = 1 := by
        have h1 : 0 < zz 𝔾 a := Finset.card_pos.2 ⟨v, back a ha⟩
        by_contra hne
        obtain ⟨b, hb, hbv⟩ := Finset.exists_mem_ne (s := cmates 𝔾 a) (by rw [card_cmates]; omega) v
        obtain ⟨b1, b2⟩ := cmates_adj hb
        have hb' : b ∈ cmates 𝔾 v := by rw [hc]; exact Finset.mem_erase.2 ⟨hbv, mem_Sh.2 b2⟩
        refine ht ⟨{v, a, b}, base_of (cmates_adj hav).1 (cmates_adj hb').1 b1, by simp, ?_⟩
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      exact sv27_one S has hz1
    have h4 := (sv27_two S hvs hz).1
    have h5 := Finset.sum_le_sum hother
    rw [Finset.sum_const, Finset.card_erase_of_mem hv, hw] at h5
    norm_num at h5
    rw [← Finset.add_sum_erase _ _ hv]
    linarith

/-- **No pair on 27 rays**, if the ten listed bases are all bases. -/
theorem Pair.none_27 (P : Pair x (bases 𝔾) a b) (fa : ForcedAt x (bases 𝔾) a) (fb : ForcedAt x (bases 𝔾) b) (hV : Fintype.card V ≤ 27) : False := by
  obtain ⟨h27, h3, h2, ma, mb, v, sv, zv⟩ := P.reduce hV
  have hx := P.rays
  have nb : ∀ v, numBases 𝔾 v = mult (bases 𝔾) v := fun v => by
    unfold numBases HighMultiplicity.mult NoFourfold.through SharedWinner.basesAt; congr
  have hs : ∀ v, IsShared 𝔾 v ↔ NoFourfold.Shared (bases 𝔾) v := fun v => by
    rw [NoFourfold.shared_iff]
    have := nb v
    unfold HighMultiplicity.mult numBases at this
    unfold IsShared SharedWinner.Shared
    rw [this]
  have sv := (hs v).2 sv
  have hf : Flat 𝔾 := fun v => by have := P.one_le v; have := h2 v; rw [nb]; omega
  have priv : ∀ v, mult (bases 𝔾) v = 1 → ¬IsShared 𝔾 v := fun v h h' => by
    have := NoFourfold.shared_iff.1 ((hs v).1 h'); unfold HighMultiplicity.mult at h; omega
  have hr : BowTies.IsRays x := ⟨hx.ne_zero, hx.not_parallel⟩
  have sq := TurnsHarmonic.noSq (x := x) hr
  -- `k`
  have hk : ∀ v, numBases 𝔾 v + kk 𝔾 v ≤ 6 := fun v => by
    rw [← touched_flat hf sq v]
    have f4 := far_four hx P.base P.ne fa fb v
    have d : Disjoint (touched 𝔾 v) (farB x (bases 𝔾) v) := Finset.disjoint_left.2 fun t h1 h2 => by
      obtain ⟨-, u, hu, h3⟩ := Finset.mem_filter.1 h1
      exact (mem_farB.1 h2).2.2 u hu h3.2
    have := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (fun t ht => (mem_farB.1 ht).1) : touched 𝔾 v ∪ farB x (bases 𝔾) v ⊆ bases 𝔾)
    rw [Finset.card_union_of_disjoint d, P.ten] at this
    omega
  have hw : (Sh 𝔾).card = 3 := by
    rw [← h3]; unfold Pair.h EndpointCaps.Sh; congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hs v
  have vS : v ∈ Sh 𝔾 := mem_Sh.2 sv
  -- the centre with two centre mates
  have hz : zz 𝔾 v = 2 := by
    rw [← zv, ← HighMultiplicity.card_mates P.lin, ← card_cmates]
    congr 1; ext u
    rw [HighMultiplicity.mem_mates]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
      simp only [EndPrices.mates, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      have h4 := h1.2
      rw [partner_iff] at h4
      push Not at h4
      obtain ⟨t, t1, t2, t3⟩ := h4 h1.1
      exact ⟨t, t1, t2, t3, h1.1.ne', (hs u).1 h2⟩
    · rintro ⟨t, t1, t2, t3, t4, t5⟩
      refine Finset.mem_filter.2 ⟨?_, (hs u).2 t5⟩
      simp only [EndPrices.mates, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(mem_bases.1 t1).isClique t2 t3 t4.symm, fun hp => (partner_iff.1 hp).2 ⟨t, t1, t2, t3⟩⟩
  have hc : (cmates 𝔾 v) = (Sh 𝔾).erase v := by
    refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) (by rw [Finset.card_erase_of_mem vS, hw, card_cmates, hz])
    obtain ⟨a, b⟩ := cmates_adj hu
    exact Finset.mem_erase.2 ⟨a.ne', mem_Sh.2 b⟩
  have near : ∀ c, IsShared 𝔾 c → c ≠ v → (𝔾).Adj v c ∧ ∃ t ∈ bases 𝔾, v ∈ t ∧ c ∈ t := fun c hc' hne => by
    have h : c ∈ cmates 𝔾 v := by rw [hc]; exact Finset.mem_erase.2 ⟨hne, mem_Sh.2 hc'⟩
    obtain ⟨h1, -⟩ := Finset.mem_filter.1 h
    simp only [EndPrices.mates, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    have h4 := h1.2
    rw [partner_iff] at h4
    push Not at h4
    exact ⟨h1.1, h4 h1.1⟩
  have q_c : ∀ {c d : V}, IsShared 𝔾 c → IsShared 𝔾 d → ¬Partner 𝔾 c d := fun {c d} kc hd hp => by
    have hp' := partner_iff.1 hp
    by_cases h1 : c = v
    · subst h1; exact hp'.2 (near d hd hp'.1.ne').2
    by_cases h2 : d = v
    · subst h2; obtain ⟨t, t1, t2, t3⟩ := (near c kc h1).2; exact hp'.2 ⟨t, t1, t3, t2⟩
    exact hp'.2 ⟨{v, c, d}, base_of (near c kc h1).1 (near d hd h2).1 hp'.1, by simp, by simp⟩
  have q0 : ∀ {c : V}, (∀ u, Partner 𝔾 c u → ¬IsShared 𝔾 u) → qq 𝔾 c = 0 := fun {c} h =>
    Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun u hu => h u (TurnsHarmonic.mem_par.1 (Finset.mem_filter.1 hu).1) (Finset.mem_filter.1 hu).2)
  have S : Ten x 10 := by
    refine ⟨hr, hf, P.ten, fun {c} hc => ?_, fun {c} hc => ?_, fun {c} hc => q0 fun u hu hs => q_c hc hs hu, fun {u} hu => ?_⟩
    · have := hk c; rw [numBases_eq hf, ite_eq_left hc] at this; omega
    · have := hk c; rw [numBases_eq hf, ite_eq_right hc] at this; omega
    · refine Finset.card_le_one.2 fun c hc d hd => ?_
      by_contra hne
      obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hc
      obtain ⟨d1, d2⟩ := Finset.mem_filter.1 hd
      have c1 := partner_iff.1 (TurnsHarmonic.mem_par.1 c1)
      have d1 := partner_iff.1 (TurnsHarmonic.mem_par.1 d1)
      have vu : v ≠ u := fun h => hu (h ▸ sv)
      by_cases h1 : c = v
      · subst h1
        obtain ⟨t, t1, t2, t3⟩ := (near d d2 (Ne.symm hne)).2
        exact c1.2 ⟨t, t1, mem_of_two sq t1 t2 t3 hne c1.1 d1.1, t2⟩
      by_cases h2 : d = v
      · subst h2
        obtain ⟨t, t1, t2, t3⟩ := (near c c2 h1).2
        exact c1.2 ⟨t, t1, mem_of_two sq t1 t2 t3 (Ne.symm hne) d1.1 c1.1, t3⟩
      exact (sq v u c d vu hne (near c c2 h1).1 (near d d2 h2).1 c1.1 d1.1).elim
  have qa : qq 𝔾 a = 0 := q0 fun u hu => priv u (P.priv u (Or.inl hu.1))
  have qb : qq 𝔾 b = 0 := q0 fun u hu => priv u (P.priv u (Or.inr hu.1))
  have t := total27 S P.ne (priv a ma) (priv b mb) qa qb P.low P.symm.low P.forced
  have c := contacts_private S
  have hn := (counts hf).1
  have hs' : numShared 𝔾 = 3 := hw
  rw [hs', h27] at hn
  have e : numPrivate 𝔾 = 24 := by omega
  have m := centres27 S hw vS hz
  have e2 : ∑ v ∈ Sh 𝔾, sv27 x v = ∑ v ∈ Sh 𝔾, (capV x v + mm 𝔾 v * fee x v) - 50640 * ∑ v ∈ Sh 𝔾, (load x v : ℝ) := by
    unfold sv27; rw [Finset.sum_sub_distrib, Finset.mul_sum]
  have h0 : (0 : ℝ) ≤ (Turns.untouched x (bases 𝔾) : ℝ) := Nat.cast_nonneg _
  rw [hw, show ((10 : ℕ).choose 2 : ℝ) = 45 by norm_num [Nat.choose]] at c
  rw [c, e] at t
  rw [e2] at m
  push_cast at t
  linarith

/-- **057d, second assertion, with a colouring**: if the ten bases are all bases, they contain at least 28 rays. -/
theorem all_28 (hx : Cutting.IsRays x) (h10 : (Cutting.bases x).card = 10) (hcol : ∃ s, ColoursList x (Cutting.bases x) s) (hab : a ≠ b)
    (fa : ForcedAt x (Cutting.bases x) a) (fb : ForcedAt x (Cutting.bases x) b) (h : TwoTerminals.absCos (x a) (x b) ≤ 1 / 3) :
    28 ≤ (used (Cutting.bases x)).ncard := by
  by_contra hn
  obtain ⟨W, _, y, L, a', b', P, hW, ga, gb, -, full⟩ := exists_pair hx (fun _ ht => PentagonCut.mem_bases.1 ht) h10 hcol hab fa fb h
  have e : L = bases (orthGraph y) := by
    ext t
    exact ⟨fun ht => mem_bases.2 (P.base t ht), fun ht => full (fun t ht => PentagonCut.mem_bases.2 ht) t (mem_bases.1 ht)⟩
  subst e
  exact P.none_27 ga gb (by omega)

end VirtualContact
