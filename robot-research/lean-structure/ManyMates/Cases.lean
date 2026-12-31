import ManyMates.Count

/-!
# The six patterns: the end of section 3
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace ManyMates

open TurnsHarmonic hiding rat azi cost cost_private cost_centre CentreBound PrivateBound capC capP CentreTable PrivateTable
  LocalEstimates total_raw bound ExtraPairs contacts_at untouched_eq capP_le total_count gain gainN gainN_le
open MarkedComparisons hiding cost_private cost_centre CentreBound PrivateBound capC CentreTable PrivateTable LocalBounds
  ExtraPairs total_raw exists_marks total_count mid_le
open TurnsHarmonic.Eleven (Target qq_pos qq_lt not_com)
open SharedWinner (basesAt Shared)
open EndPrices
open EndpointCaps (numWith Sh mem_Sh)
open ThreeLoose (numExtra)

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

theorem zz_lt (v : V) (hv : IsShared 𝔾 v) : zz 𝔾 v + 1 ≤ (Sh 𝔾).card := by
  have h : {u ∈ mates 𝔾 v | IsShared 𝔾 u} ⊆ (Sh 𝔾).erase v := fun u hu => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    exact Finset.mem_erase.2 ⟨((Finset.mem_filter.1 h1).2.1).ne', mem_Sh.2 h2⟩
  have := Finset.card_le_card h
  rw [Finset.card_erase_of_mem (mem_Sh.2 hv)] at this
  have h1 := Finset.card_pos.2 ⟨v, mem_Sh.2 hv⟩
  unfold zz; omega

/-- A base of three centres. -/
theorem three_base (h : numWith 𝔾 3 = 1) : ∃ t ∈ bases 𝔾, (∀ u ∈ t, IsShared 𝔾 u) ∧ t.card = 3 ∧ ∀ v, Tri x v → v ∈ t := by
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 h
  have hm : t ∈ ({t ∈ bases 𝔾 | ({u ∈ t | IsShared 𝔾 u} : Finset V).card = 3} : Finset (Finset V)) := by rw [ht]; simp
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hm
  have hc := (mem_bases.1 h1).card_eq
  refine ⟨t, h1, Finset.filter_card_eq (h2.trans hc.symm), hc, ?_⟩
  rintro v ⟨s, hs, hv, hall⟩
  have : s ∈ ({t ∈ bases 𝔾 | ({u ∈ t | IsShared 𝔾 u} : Finset V).card = 3} : Finset (Finset V)) :=
    Finset.mem_filter.2 ⟨hs, by rw [Finset.filter_true_of_mem hall]; exact (mem_bases.1 hs).card_eq⟩
  rw [ht, Finset.mem_singleton] at this
  exact this ▸ hv

theorem no_tri (h : numWith 𝔾 3 = 0) (v : V) : ¬Tri x v := by
  rintro ⟨s, hs, -, hall⟩
  have := Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 h) hs
  exact this (by rw [Finset.filter_true_of_mem hall]; exact (mem_bases.1 hs).card_eq)

/-- Two centre mates, listed. -/
theorem two_mates {v : V} (h : zz 𝔾 v = 2) (hv : IsShared 𝔾 v) : ∃ a b, a ≠ b ∧ a ≠ v ∧ b ≠ v ∧ IsShared 𝔾 a ∧ IsShared 𝔾 b ∧
    (𝔾).Adj v a ∧ (𝔾).Adj v b ∧ ¬Partner 𝔾 v a ∧ ¬Partner 𝔾 v b ∧ 1 ≤ zz 𝔾 a ∧ 1 ≤ zz 𝔾 b := by
  obtain ⟨a, b, hab, hE⟩ := Finset.card_eq_two.1 h
  have key : ∀ c, c = a ∨ c = b → c ≠ v ∧ IsShared 𝔾 c ∧ (𝔾).Adj v c ∧ ¬Partner 𝔾 v c ∧ 1 ≤ zz 𝔾 c := by
    intro c hc
    have : c ∈ ({u ∈ mates 𝔾 v | IsShared 𝔾 u} : Finset V) := by rw [hE]; simpa using hc
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 this
    obtain ⟨h3, t, ht, vt, ct⟩ := mate_base h1
    have h4 := (Finset.mem_filter.1 h1).2
    exact ⟨h3, h2, h4.1, h4.2, zz_pos hv (mem_mates_of ht ct vt h3.symm)⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := key a (Or.inl rfl)
  obtain ⟨b1, b2, b3, b4, b5⟩ := key b (Or.inr rfl)
  exact ⟨a, b, hab, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5⟩

/-- A centre with `q > 0` has a centre as an extra neighbour. -/
theorem centre_partner {v : V} (h : 0 < qq 𝔾 v) : ∃ c, IsShared 𝔾 c ∧ Partner 𝔾 v c := by
  obtain ⟨c, hc⟩ := Finset.card_pos.1 h
  obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hc
  exact ⟨c, c2, mem_par.1 c1⟩

section
variable (S : Flat11 x)
include S

/-! ### Line 1: a triangle with a leaf -/

theorem line_one (hw : (Sh 𝔾).card = 4) (h3 : numWith 𝔾 3 = 1) (h2 : numWith 𝔾 2 = 1) :
    ∑ v ∈ Sh 𝔾, rr x v ≤ 1922560 := by
  have hs := EndpointCaps.sum_zz S.sq S.flat
  have hc := EndpointCaps.centre_pairs S.sq hw
  rw [Finset.sum_add_distrib, hs, h3, h2] at hc
  have hq : ∑ v ∈ Sh 𝔾, qq 𝔾 v = 0 := by omega
  obtain ⟨t, ht, -, t3, htri⟩ := three_base h3
  have h1 : ∀ v ∈ Sh 𝔾, rr x v ≤ 358860 + 56690 * (zz 𝔾 v : ℝ) + if Tri x v then 11200 else 0 := by
    intro v hv
    have q0 := Finset.sum_eq_zero_iff.1 hq v hv
    have hv' := mem_Sh.1 hv
    have z1 := EndpointCaps.zz_pos S.sq S.flat hw h3 h2 hv'
    have z3 := zz_lt v hv'
    rw [hw] at z3
    obtain h | h | h : zz 𝔾 v = 1 ∨ zz 𝔾 v = 2 ∨ zz 𝔾 v = 3 := by omega
    · have := (rr_one S hv' h).2 q0
      have : (0 : ℝ) ≤ if Tri x v then 11200 else 0 := by split_ifs <;> norm_num
      rw [h]; push_cast; linarith
    · by_cases ht : Tri x v
      · have := (rr_tri S hv' h ht).1
        rw [h, ite_eq_left ht]; push_cast; linarith
      · have := (rr_two S hv' h ht).2 q0
        rw [h, ite_eq_right ht]; push_cast; linarith
    · have := rr_three S hv' h
      rw [h, ite_eq_left (tri_of_three S hv' h)]; push_cast; linarith
  have h4 := Finset.sum_le_sum h1
  have hsR : ∑ v ∈ Sh 𝔾, (zz 𝔾 v : ℝ) = 8 := by
    rw [h3, h2] at hs; exact_mod_cast hs
  have h5 : ∑ v ∈ Sh 𝔾, (if Tri x v then (11200 : ℝ) else 0) ≤ 3 * 11200 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : ({v ∈ Sh 𝔾 | Tri x v} : Finset V).card ≤ 3 := by
      rw [← t3]; exact Finset.card_le_card fun v hv => htri v (Finset.mem_filter.1 hv).2
    have : (({v ∈ Sh 𝔾 | Tri x v} : Finset V).card : ℝ) ≤ 3 := by exact_mod_cast this
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsR, Finset.sum_const, hw, nsmul_eq_mul] at h4
  push_cast at h4
  linarith

/-! ### Line 3: a path on four centres -/

/-- The text has 1764100; the bound here does not use that the graph is a path, and suffices. -/
theorem line_three (hw : (Sh 𝔾).card = 4) (h3 : numWith 𝔾 3 = 0) (h2 : numWith 𝔾 2 = 3) :
    ∑ v ∈ Sh 𝔾, rr x v ≤ 1792000 := by
  have hs := EndpointCaps.sum_zz S.sq S.flat
  have hc := EndpointCaps.centre_pairs S.sq hw
  rw [Finset.sum_add_distrib, hs, h3, h2] at hc
  have hq : ∑ v ∈ Sh 𝔾, qq 𝔾 v = 0 := by omega
  have h1 : ∀ v ∈ Sh 𝔾, rr x v ≤ 384520 + 42320 * (zz 𝔾 v : ℝ) := by
    intro v hv
    have q0 := Finset.sum_eq_zero_iff.1 hq v hv
    have hv' := mem_Sh.1 hv
    have z3 := zz_lt v hv'
    rw [hw] at z3
    have ht := no_tri h3 v
    obtain h | h | h | h : zz 𝔾 v = 0 ∨ zz 𝔾 v = 1 ∨ zz 𝔾 v = 2 ∨ zz 𝔾 v = 3 := by omega
    · have := (rr_zero S hv' h).2.1 q0
      rw [h]; push_cast; linarith
    · have := (rr_one S hv' h).2 q0
      rw [h]; push_cast; linarith
    · have := (rr_two S hv' h ht).2 q0
      rw [h]; push_cast; linarith
    · exact absurd (tri_of_three S hv' h) ht
  have h4 := Finset.sum_le_sum h1
  have hsR : ∑ v ∈ Sh 𝔾, (zz 𝔾 v : ℝ) = 6 := by
    rw [h3, h2] at hs; exact_mod_cast hs
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsR, Finset.sum_const, hw, nsmul_eq_mul] at h4
  push_cast at h4
  linarith

/-! ### Line 4: a path on three centres and an isolated centre -/

theorem line_four (hw : (Sh 𝔾).card = 4) (h3 : numWith 𝔾 3 = 0) (h2 : numWith 𝔾 2 = 2) {v : V}
    (hv : IsShared 𝔾 v) (hz : zz 𝔾 v = 2) : ∑ v ∈ Sh 𝔾, rr x v ≤ 1704855 := by
  have hs := EndpointCaps.sum_zz S.sq S.flat
  have hc := EndpointCaps.centre_pairs S.sq hw
  rw [Finset.sum_add_distrib, hs, h3, h2] at hc
  rw [h3, h2] at hs
  obtain ⟨a, b, hab, hav, hbv, sa, sb, va, vb, -, -, za, zb⟩ := two_mates hz hv
  have mv := mem_Sh.2 hv
  have ma : a ∈ (Sh 𝔾).erase v := Finset.mem_erase.2 ⟨hav, mem_Sh.2 sa⟩
  have mb : b ∈ ((Sh 𝔾).erase v).erase a := Finset.mem_erase.2 ⟨hab.symm, Finset.mem_erase.2 ⟨hbv, mem_Sh.2 sb⟩⟩
  obtain ⟨d, hd⟩ := Finset.card_eq_one.1 (show ((((Sh 𝔾).erase v).erase a).erase b).card = 1 by
    rw [Finset.card_erase_of_mem mb, Finset.card_erase_of_mem ma, Finset.card_erase_of_mem mv, hw])
  have sum : ∀ {M : Type} [AddCommMonoid M] (f : V → M), ∑ u ∈ Sh 𝔾, f u = f v + (f a + (f b + f d)) := by
    intro M _ f
    rw [← Finset.add_sum_erase _ _ mv, ← Finset.add_sum_erase _ _ ma, ← Finset.add_sum_erase _ _ mb, hd,
      Finset.sum_singleton]
  have sd : IsShared 𝔾 d := by
    have : d ∈ (((Sh 𝔾).erase v).erase a).erase b := by rw [hd]; simp
    exact mem_Sh.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase this)))
  rw [sum] at hs hc
  have hq : qq 𝔾 a = 0 ∨ qq 𝔾 b = 0 := by
    by_contra hn
    push Not at hn
    obtain ⟨c, sc, hp⟩ := centre_partner (Nat.pos_of_ne_zero hn.1)
    have qc := qq_pos (partner_symm hp) sa
    have : c = v ∨ c = a ∨ c = b ∨ c = d := by
      by_contra hc'
      push Not at hc'
      have : c ∈ (((Sh 𝔾).erase v).erase a).erase b := Finset.mem_erase.2 ⟨hc'.2.2.1, Finset.mem_erase.2 ⟨hc'.2.1,
        Finset.mem_erase.2 ⟨hc'.1, mem_Sh.2 sc⟩⟩⟩
      rw [hd] at this
      exact hc'.2.2.2 (by simpa using this)
    have hcb : c = b := by
      rcases this with rfl | rfl | rfl | rfl
      · omega
      · exact absurd rfl hp.1.ne
      · rfl
      · omega
    subst hcb
    exact hp.2 ⟨v, va.symm, vb.symm⟩
  rw [sum]
  have r1 := (rr_two S hv hz (no_tri h3 v)).1
  have r2 := rr_one S sa (by omega)
  have r3 := rr_one S sb (by omega)
  have r4 := (rr_zero S sd (by omega)).1
  rcases hq with h | h
  · linarith [r2.2 h, r3.1]
  · linarith [r3.2 h, r2.1]

/-! ### 30 rays -/

theorem thirty_triangle (hw : (Sh 𝔾).card = 3) (h3 : numWith 𝔾 3 = 1) : ∑ v ∈ Sh 𝔾, rr x v ≤ 1441320 := by
  obtain ⟨t, ht, hall, t3, -⟩ := three_base h3
  have e : t = Sh 𝔾 := Finset.eq_of_subset_of_card_le (fun u hu => mem_Sh.2 (hall u hu)) (by rw [hw, t3])
  have h1 := Finset.sum_le_card_nsmul (Sh 𝔾) (rr x) 480440 fun v hv => by
    have hT : Tri x v := ⟨t, ht, e ▸ hv, hall⟩
    have := zz_lt v (mem_Sh.1 hv)
    have := hT.two_le
    exact (rr_tri S (mem_Sh.1 hv) (by omega) hT).1
  rw [hw, nsmul_eq_mul] at h1
  push_cast at h1; linarith

theorem thirty_path (hw : (Sh 𝔾).card = 3) (h3 : numWith 𝔾 3 = 0) (h2 : numWith 𝔾 2 = 2) :
    ∑ v ∈ Sh 𝔾, rr x v ≤ 1300260 := by
  have hs := EndpointCaps.sum_zz S.sq S.flat
  rw [h3, h2] at hs
  obtain ⟨v, mv, hv2⟩ : ∃ v ∈ Sh 𝔾, 2 ≤ zz 𝔾 v := by
    by_contra hn
    push Not at hn
    have := Finset.sum_le_card_nsmul (Sh 𝔾) (zz 𝔾) 1 fun v hv => by have := hn v hv; omega
    rw [hw, hs] at this; norm_num at this
  have hv := mem_Sh.1 mv
  have hz : zz 𝔾 v = 2 := by have := zz_lt v hv; omega
  obtain ⟨a, b, hab, hav, hbv, sa, sb, va, vb, pa, pb, za, zb⟩ := two_mates hz hv
  have e : Sh 𝔾 = {v, a, b} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ (by
      rw [hw, Finset.card_eq_three.2 ⟨v, a, b, hav.symm, hbv.symm, hab, rfl⟩])
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> exact mem_Sh.2 (by assumption)
  have sum : ∀ {M : Type} [AddCommMonoid M] (f : V → M), ∑ u ∈ Sh 𝔾, f u = f v + (f a + f b) := by
    intro M _ f
    rw [e, Finset.sum_insert (by simp [hav.symm, hbv.symm]), Finset.sum_pair hab]
  rw [sum] at hs
  have pab : ¬Partner 𝔾 a b := fun hp => hp.2 ⟨v, va.symm, vb.symm⟩
  have q0 : ∀ u, IsShared 𝔾 u → qq 𝔾 u = 0 := by
    intro u hu
    by_contra hn
    obtain ⟨c, sc, hp⟩ := centre_partner (Nat.pos_of_ne_zero hn)
    have m1 := mem_Sh.2 hu
    have m2 := mem_Sh.2 sc
    rw [e] at m1 m2
    simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
    rcases m1 with rfl | rfl | rfl <;> rcases m2 with rfl | rfl | rfl
    exacts [hp.1.ne rfl, pa hp, pb hp, pa (partner_symm hp), hp.1.ne rfl, pab hp, pb (partner_symm hp),
      pab (partner_symm hp), hp.1.ne rfl]
  rw [sum]
  linarith [(rr_two S hv hz (no_tri h3 v)).2 (q0 v hv), (rr_one S sa (by omega)).2 (q0 a sa),
    (rr_one S sb (by omega)).2 (q0 b sb)]

/-! ### Line 2: a triangle and an isolated centre -/

/-- Three full centres in one base: some private ray has at most one extra neighbour.  Otherwise their six extra neighbours lie
in six different bases without a centre, and there are only five. -/
theorem full_three {t : Finset V} (ht : t ∈ bases 𝔾) (hall : ∀ u ∈ t, IsShared 𝔾 u) (h0 : numWith 𝔾 0 ≤ 5)
    (hk : ∀ v ∈ t, kk 𝔾 v = 4) (hm : ∀ v ∈ t, mm 𝔾 v = 2) (hq : ∀ v ∈ t, qq 𝔾 v = 0) : 1 ≤ lack 𝔾 := by
  by_contra hl
  have two : ∀ u, ¬IsShared 𝔾 u → 2 ≤ mm 𝔾 u := fun u hu => by
    by_contra h; exact hl (lack_one hu (by omega))
  have priv : ∀ v ∈ t, ∀ u, Partner 𝔾 v u → ¬IsShared 𝔾 u ∧ zz 𝔾 u = 0 := by
    intro v hv u hp
    have su : ¬IsShared 𝔾 u := fun su => by have := qq_pos hp su; have := hq v hv; omega
    have h1 := S.pair hp
    have h2 := qq_pos (partner_symm hp) (hall v hv)
    have h3 := two u su
    have h4 := hk v hv
    have h5 : kk 𝔾 u = zz 𝔾 u + mm 𝔾 u + qq 𝔾 u := rfl
    exact ⟨su, by omega⟩
  -- the extra neighbours of the three centres
  have hdis : (t : Set V).PairwiseDisjoint (partners 𝔾) := by
    intro v hv v' hv' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u h1 h2
    exact (mem_par.1 h1).2 ⟨v', adj_of ht hv hv' hne, (mem_par.1 h2).1.symm⟩
  have hc : (t.biUnion (partners 𝔾)).card = 6 := by
    rw [Finset.card_biUnion hdis]
    change ∑ v ∈ t, mm 𝔾 v = 6
    rw [Finset.sum_congr rfl hm, Finset.sum_const, (mem_bases.1 ht).card_eq]; rfl
  choose β b1 b2 using covered S.flat
  have := Finset.card_le_card_of_injOn (s := t.biUnion (partners 𝔾))
    (t := {s ∈ bases 𝔾 | ({u ∈ s | IsShared 𝔾 u} : Finset V).card = 0}) β (by
      intro u hu
      obtain ⟨v, hv, hu⟩ := Finset.mem_biUnion.1 hu
      obtain ⟨p1, p2⟩ := priv v hv u (mem_par.1 hu)
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨b1 u, Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c hc sc => ?_)⟩)
      have := zz_pos sc (mem_mates_of (b1 u) (b2 u) hc (by rintro rfl; exact p1 sc))
      omega) (by
      intro u hu u' hu' he
      by_contra hne
      obtain ⟨v, hv, hu⟩ := Finset.mem_biUnion.1 hu
      obtain ⟨v', hv', hu'⟩ := Finset.mem_biUnion.1 hu'
      have hu := mem_par.1 hu
      have hu' := mem_par.1 hu'
      have ad : (𝔾).Adj u u' := adj_of (b1 u) (b2 u) (he ▸ b2 u') hne
      by_cases hvv : v = v'
      · subst hvv; exact hu.2 ⟨u', hu'.1, ad⟩
      · exact S.sq u v' v u' (by rintro rfl; exact (priv v hv _ hu).1 (hall _ hv'))
          (by rintro rfl; exact (priv v' hv' _ hu').1 (hall _ hv)) hu.1.symm ad (adj_of ht hv' hv (Ne.symm hvv)) hu'.1)
  rw [hc] at this
  unfold numWith at h0
  omega

theorem line_two (hw : (Sh 𝔾).card = 4) (h3 : numWith 𝔾 3 = 1) (h2 : numWith 𝔾 2 = 0) :
    ∑ v ∈ Sh 𝔾, rr x v - 88940 * (lack 𝔾 : ℝ) ≤ 1730350 := by
  have hs := EndpointCaps.sum_zz S.sq S.flat
  rw [h3, h2] at hs
  obtain ⟨p1, p2⟩ := EndpointCaps.profile_counts S.flat
  rw [S.eleven] at p1
  rw [← EndpointCaps.numShared_eq, hw] at p2
  obtain ⟨t, ht, hall, t3, -⟩ := three_base h3
  have hsub : t ⊆ Sh 𝔾 := fun u hu => mem_Sh.2 (hall u hu)
  obtain ⟨d, hd⟩ := Finset.card_eq_one.1 (show (Sh 𝔾 \ t).card = 1 by rw [Finset.card_sdiff_of_subset hsub, hw, t3])
  have hdm : d ∈ Sh 𝔾 \ t := by rw [hd]; simp
  obtain ⟨d1, d2⟩ := Finset.mem_sdiff.1 hdm
  have sd := mem_Sh.1 d1
  have sum : ∀ {M : Type} [AddCommMonoid M] (f : V → M), ∑ u ∈ Sh 𝔾, f u = f d + ∑ u ∈ t, f u := by
    intro M _ f
    rw [← Finset.sum_sdiff hsub, hd, Finset.sum_singleton]
  have hT : ∀ v ∈ t, Tri x v := fun v hv => ⟨t, ht, hv, hall⟩
  rw [sum] at hs
  have zt : ∑ v ∈ t, zz 𝔾 v = ∑ v ∈ t, 2 ∧ zz 𝔾 d = 0 := by
    have := Finset.sum_le_sum fun v hv => (hT v hv).two_le
    rw [Finset.sum_const, t3] at this ⊢
    simp only [smul_eq_mul] at this ⊢; omega
  have z2 : ∀ v ∈ t, zz 𝔾 v = 2 := fun v hv =>
    ((Finset.sum_eq_sum_iff_of_le fun v hv => (hT v hv).two_le).1 zt.1.symm v hv).symm
  have zd := zt.2
  have all : ∀ c, IsShared 𝔾 c → c = d ∨ c ∈ t := by
    intro c hc
    by_cases h : c ∈ t
    · exact Or.inr h
    · have : c ∈ Sh 𝔾 \ t := Finset.mem_sdiff.2 ⟨mem_Sh.2 hc, h⟩
      rw [hd] at this; exact Or.inl (by simpa using this)
  -- the full centres
  obtain ⟨P, hP⟩ : ∃ P : Finset V, P = {v ∈ t | mm 𝔾 v = 2 ∧ qq 𝔾 v = 0} := ⟨_, rfl⟩
  have memP : ∀ v, v ∈ P ↔ v ∈ t ∧ mm 𝔾 v = 2 ∧ qq 𝔾 v = 0 := by intro v; rw [hP, Finset.mem_filter]
  have hk4 : ∀ v ∈ P, kk 𝔾 v = 4 := by
    intro v hv
    obtain ⟨h1, h2, h3⟩ := (memP v).1 hv
    have := z2 v h1
    unfold kk; omega
  have h1 : ∑ v ∈ t, rr x v ≤ 3 * 407980 + 72460 * (P.card : ℝ) := by
    have : ∀ v ∈ t, rr x v ≤ 407980 + if mm 𝔾 v = 2 ∧ qq 𝔾 v = 0 then 72460 else 0 := by
      intro v hv
      have := rr_tri S (hall v hv) (z2 v hv) (hT v hv)
      split_ifs with h
      · linarith [this.1]
      · linarith [this.2 h]
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← hP, Finset.sum_const, Finset.sum_const, t3, nsmul_eq_mul,
      nsmul_eq_mul]
    push_cast; ring
  have hP3 : P.card ≤ 3 := by rw [← t3, hP]; exact Finset.card_filter_le _ _
  have l0 : (0 : ℝ) ≤ lack 𝔾 := Nat.cast_nonneg _
  have rd := rr_zero S sd zd
  rw [sum]
  by_cases hkd : kk 𝔾 d ≤ 3
  · have := rd.2.2 hkd
    by_cases h2 : P.card ≤ 2
    · have : (P.card : ℝ) ≤ 2 := by exact_mod_cast h2
      linarith
    · have hPt : P = t := Finset.eq_of_subset_of_card_le (fun v hv => ((memP v).1 hv).1) (by omega)
      have hl := full_three S ht hall (by omega) (fun v hv => hk4 v (hPt ▸ hv))
        (fun v hv => ((memP v).1 (hPt ▸ hv)).2.1) fun v hv => ((memP v).1 (hPt ▸ hv)).2.2
      have hl' : (1 : ℝ) ≤ lack 𝔾 := by exact_mod_cast hl
      have : (P.card : ℝ) ≤ 3 := by exact_mod_cast hP3
      linarith
  · have hkd : kk 𝔾 d = 4 := by have := S.kk_centre sd; omega
    -- the isolated centre has no extra pair with a centre
    have qd : qq 𝔾 d = 0 := by
      by_contra hn
      obtain ⟨c, sc, hp⟩ := centre_partner (Nat.pos_of_ne_zero hn)
      have hct : c ∈ t := (all c sc).resolve_left hp.1.ne'
      have h4 := S.pair hp
      have h5 := qq_pos (partner_symm hp) sd
      have h6 := qq_le (G := 𝔾) c
      have h7 := z2 c hct
      unfold kk at h4 hkd; omega
    -- each full centre has a target
    have tar : ∀ v ∈ P, ∃ u, Target x d v u := by
      intro v hv
      have hvt := ((memP v).1 hv).1
      have hdv : d ≠ v := fun h => d2 (h ▸ hvt)
      have hn := not_com zd (hall v hvt) hdv
      refine S.part_one sd (hall v hvt) hdv hn ?_ hkd (hk4 v hv) (fun u hu _ _ hp => ?_)
        fun u hu hne hc => absurd hc (not_com zd hu hne.symm)
      · rintro c ⟨A, hA, dA, cA⟩ ⟨B, hB, vB, cB⟩
        have hcd : c ≠ d := by rintro rfl; exact hn ⟨B, hB, cB, vB⟩
        have : IsShared 𝔾 c := shared_of_two hA hB (by rintro rfl; exact hn ⟨A, hA, dA, vB⟩) cA cB
        exact not_com zd this hcd.symm ⟨A, hA, dA, cA⟩
      · have := qq_pos hp hu; omega
    choose! f hf using tar
    have inj : Set.InjOn f P := by
      intro v hv v' hv' he
      have h1 := hf v hv
      have h2 := hf v' hv'
      rw [← he] at h2
      have hvt := ((memP v').1 hv').1
      exact ((h1.2.2.2.2 v' (hall v' hvt) h2.2.2.2.1).resolve_left fun h => d2 (h ▸ hvt)).symm
    have hl : P.card ≤ lack 𝔾 := by
      rw [← Finset.card_image_of_injOn inj, Finset.card_eq_sum_ones]
      refine (Finset.sum_le_sum (g := fun u => 2 - mm 𝔾 u) fun u hu => ?_).trans
        (Finset.sum_le_sum_of_subset fun u hu => ?_)
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
        have := (hf v hv).2.1; omega
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hf v hv).1⟩
    have hl' : (P.card : ℝ) ≤ lack 𝔾 := by exact_mod_cast hl
    have := rd.2.1 qd
    have p0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    linarith

end

/-! ### The theorem -/

/-- **The theorem of 040d, from the local bounds of section 2.** -/
theorem extraPairs (H : LocalBounds) : ExtraPairs := by
  intro V _ x S
  obtain ⟨n1, n2⟩ := counts S.flat
  rw [S.eleven] at n2
  have hsh : numShared (orthGraph x) = (Sh (orthGraph x)).card := rfl
  have hs := EndpointCaps.sum_zz S.sq S.flat
  have key : ∀ {r w : ℕ}, numPrivate (orthGraph x) = r → (Sh (orthGraph x)).card = w → w ≤ 4 → ∀ {n s : ℕ}
      (_ : numExtra (orthGraph x) ≤ n) (_ : 2 * numWith (orthGraph x) 2 + 6 * numWith (orthGraph x) 3 = 2 * s) {D : ℝ},
      ∑ v ∈ Sh (orthGraph x), rr x v - 88940 * (lack (orthGraph x) : ℝ) ≤ D →
      (10 : ℝ) ^ 7 ≤ r * 289060 + 44920 * (2 * (n : ℝ) - 2 * r) + 15850 * (55 - w - s - n) + 86625 + D := by
    intro r w hr hw hw4 n s hn hs' D hD
    have h := count_main S H (fun v hv => by have := zz_lt v hv; omega) hr hw hw4
    have hsR : ∑ v ∈ Sh (orthGraph x), (zz (orthGraph x) v : ℝ) = 2 * s := by rw [hs'] at hs; exact_mod_cast hs
    rw [hsR] at h
    have hn' : (numExtra (orthGraph x) : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have l0 : (0 : ℝ) ≤ lack (orthGraph x) := Nat.cast_nonneg _
  refine ⟨fun hV => ?_, fun hV => ?_⟩
  · have hr : numPrivate (orthGraph x) = 25 := by omega
    have hw : (Sh (orthGraph x)).card = 4 := by omega
    refine ⟨fun h3 h2 => ?_, fun h3 h2 => ?_, fun h3 h2 => ?_, fun h3 h2 ⟨v, hv, hz⟩ => ?_⟩ <;> by_contra hn
    · have := key hr hw le_rfl (n := 30) (s := 4) (by omega) (by omega) (D := 1922560) (by linarith [line_one S hw h3 h2])
      norm_num at this
    · have := key hr hw le_rfl (n := 33) (s := 3) (by omega) (by omega) (line_two S hw h3 h2)
      norm_num at this
    · have := key hr hw le_rfl (n := 32) (s := 3) (by omega) (by omega) (D := 1792000) (by linarith [line_three S hw h3 h2])
      norm_num at this
    · have := key hr hw le_rfl (n := 33) (s := 2) (by omega) (by omega) (D := 1704855)
        (by linarith [line_four S hw h3 h2 hv hz])
      norm_num at this
  · have hr : numPrivate (orthGraph x) = 27 := by omega
    have hw : (Sh (orthGraph x)).card = 3 := by omega
    refine ⟨fun h3 => ?_, fun h3 h2 => ?_⟩ <;> by_contra hn
    · have p := EndpointCaps.profile_counts S.flat
      have h2 : numWith (orthGraph x) 2 = 0 := by
        have h4 : ∑ v ∈ Sh (orthGraph x), zz (orthGraph x) v ≤ (Sh (orthGraph x)).card * 2 :=
          Finset.sum_le_card_nsmul _ _ _ fun v hv => by have := zz_lt v (mem_Sh.1 hv); omega
        rw [hs, h3, hw] at h4; omega
      have := key hr hw (by norm_num) (n := 31) (s := 3) (by omega) (by omega) (D := 1441320)
        (by linarith [thirty_triangle S hw h3])
      norm_num at this
    · have := key hr hw (by norm_num) (n := 33) (s := 2) (by omega) (by omega) (D := 1300260)
        (by linarith [thirty_path S hw h3 h2])
      norm_num at this

end ManyMates
