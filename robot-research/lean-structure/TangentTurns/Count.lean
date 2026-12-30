import TangentTurns.Total

/-!
# Counting: section 4

As `TurnsHarmonic.Count` (040b) with the new tables; the two rules for saturated centres (`free_pair`, `cross`,
`lack_or_loser`) are taken from there.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace TangentTurns

open TurnsHarmonic hiding om om_pos cost CentreBound PrivateBound capC capP bound cost_le total_raw LocalEstimates
  gainN gainN_le capP_le gain total_count extraPairs ExtraPairs
open SharedWinner (basesAt Shared)
open EndPrices
open EndpointCaps (numWith Sh mem_Sh)
open ThreeLoose (numExtra)

variable {V : Type} [Fintype V] {x : V → E} {s : ℕ}

local notation "𝔾" => orthGraph x

/-- `Δ`: the change of a centre from its baseline `B(z) = 344600 + 54600 z`. -/
noncomputable def gainN (z m q : ℕ) : ℝ :=
  capC z m q + ((m : ℝ) - q) * (if z + m + q ≤ 3 then 43400 else 0) - 66400 * m - 8000 * q - (344600 + 54600 * z)

/-- The last column of the table of section 3. -/
theorem gainN_le : ∀ z m q : ℕ, z ≤ 1 → q ≤ m → z + m + q ≤ 4 →
    (z = 0 → gainN z m q ≤ 29800) ∧ (z = 1 → gainN z m q ≤ 25500) ∧
    (z + m + q ≤ 3 → gainN z m q ≤ 0) ∧ (z + m + q ≤ 2 ∨ z + m + q ≤ 3 ∧ 0 < q → gainN z m q ≤ -36000) ∧
    (z = 1 → (z + m + q ≤ 2 ∨ z + m + q ≤ 3 ∧ 0 < q) → gainN z m q ≤ -77600) := by
  intro z m q hz hq h
  have : m ≤ 4 := by omega
  have : q ≤ 4 := by omega
  interval_cases z <;> interval_cases m <;> interval_cases q <;> first
    | omega
    | (norm_num [gainN, capC])

/-- (3) for the bounds of the private rays. -/
theorem capP_le {m : ℕ} (h : m ≤ 5) :
    capP m ≤ 289300 + 50400 * ((m : ℝ) - 2) - 86800 * ((2 - m : ℕ) : ℝ) := by
  interval_cases m <;> norm_num [capP]

variable (x) in
/-- The change at the centre `v`. -/
noncomputable def gain (v : V) : ℝ := gainN (zz 𝔾 v) (mm 𝔾 v) (qq 𝔾 v)

/-- **Inequality (2), counted**: `r` private rays, `w` centres, `E` extra pairs. -/
theorem total_count (B : MatrixBound) (S : Eleven x s) (H : LocalEstimates) {r w : ℕ} (hr : numPrivate 𝔾 = r)
    (hw : (Sh 𝔾).card = w) :
    (10 : ℝ) ^ 7 ≤ r * 289300 + 50400 * (2 * (numExtra 𝔾 : ℝ) - 2 * r) + 16000 * (55 - w - numExtra 𝔾) + 86625
      + ∑ v ∈ Sh 𝔾, gain x v + ∑ v ∈ Sh 𝔾, (344600 + 46600 * (zz 𝔾 v : ℝ)) - 86800 * lack 𝔾 := by
  have h := total_raw B S H
  have hE : ∑ v, (mm 𝔾 v : ℝ) = 2 * numExtra 𝔾 := by exact_mod_cast sum_mm (G := 𝔾)
  have hQ : ∑ v, (qq 𝔾 v : ℝ) = ∑ v ∈ Sh 𝔾, (mm 𝔾 v : ℝ) := by
    have e1 : ∀ v, (qq 𝔾 v : ℝ) = ∑ u ∈ Sh 𝔾, if Partner 𝔾 v u then 1 else 0 := by
      intro v
      rw [Finset.sum_boole]
      congr 1; unfold qq; congr 1; ext u; simp only [Finset.mem_filter, mem_par, mem_Sh]; tauto
    have e2 : ∀ u, (mm 𝔾 u : ℝ) = ∑ v, if Partner 𝔾 v u then 1 else 0 := by
      intro u
      rw [Finset.sum_boole]
      congr 1; unfold mm; congr 1; ext v; simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨partner_symm, partner_symm⟩
    rw [Finset.sum_congr rfl fun v _ => e1 v, Finset.sum_comm, Finset.sum_congr rfl fun u _ => (e2 u).symm]
  have hmq : ∀ v, mq x v = mm 𝔾 v + qq 𝔾 v := mq_eq S.flat
  -- the private rays
  have hp : ∑ v with ¬IsShared 𝔾 v, bound x v ≤ r * 289300 + 50400 * (∑ v with ¬IsShared 𝔾 v, (mm 𝔾 v : ℝ) - 2 * r)
      - 86800 * lack 𝔾 + ∑ u ∈ Sh 𝔾, ((mm 𝔾 u : ℝ) - qq 𝔾 u) * pay x u := by
    have h1 : ∀ v ∈ Finset.univ.filter (fun v => ¬IsShared 𝔾 v), bound x v ≤
        289300 + 50400 * ((mm 𝔾 v : ℝ) - 2) - 86800 * ((2 - mm 𝔾 v : ℕ) : ℝ)
          + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then pay x u else 0) := by
      intro v hv
      have hv := (Finset.mem_filter.1 hv).2
      have hk := S.kk_private hv
      have := capP_le (m := mm 𝔾 v) (by unfold kk at hk; omega)
      rw [bound, ite_eq_right hv]
      linarith
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    have hc : ((Finset.univ.filter fun v => ¬IsShared 𝔾 v).card : ℝ) = r := by rw [← hr]; rfl
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, swap_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, hc, lack]
    push_cast; ring
  -- the centres
  have hc : ∑ v ∈ Sh 𝔾, bound x v = ∑ v ∈ Sh 𝔾, capC (zz 𝔾 v) (mm 𝔾 v) (qq 𝔾 v) :=
    Finset.sum_congr rfl fun v hv => by rw [bound, ite_eq_left (mem_Sh.1 hv)]
  have hg : ∑ v ∈ Sh 𝔾, gain x v = ∑ v ∈ Sh 𝔾, capC (zz 𝔾 v) (mm 𝔾 v) (qq 𝔾 v)
      + ∑ u ∈ Sh 𝔾, ((mm 𝔾 u : ℝ) - qq 𝔾 u) * pay x u - 66400 * ∑ v ∈ Sh 𝔾, (mm 𝔾 v : ℝ)
      - 8000 * ∑ v ∈ Sh 𝔾, (qq 𝔾 v : ℝ) - ∑ v ∈ Sh 𝔾, (344600 + 54600 * (zz 𝔾 v : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold gain gainN pay kk; ring
  -- the pairs of bases
  have hU := untouched_eq S
  have hcon : ∑ v, conG x (bases 𝔾) (fun _ _ _ => 1) v =
      2 * ∑ v ∈ Sh 𝔾, mq x v + ∑ v ∈ Sh 𝔾, (zz 𝔾 v : ℝ) + ∑ v with ¬IsShared 𝔾 v, mq x v := by
    rw [split_sh (x := x), Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun v hv => by rw [contacts_at S, ite_eq_left (mem_Sh.1 hv)]
    · exact Finset.sum_congr rfl fun v hv => by rw [contacts_at S, ite_eq_right (Finset.mem_filter.1 hv).2]
  have m1 : ∑ v ∈ Sh 𝔾, mq x v = ∑ v ∈ Sh 𝔾, (mm 𝔾 v : ℝ) + ∑ v ∈ Sh 𝔾, (qq 𝔾 v : ℝ) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => hmq v
  have m2 : ∑ v with ¬IsShared 𝔾 v, mq x v =
      ∑ v with ¬IsShared 𝔾 v, (mm 𝔾 v : ℝ) + ∑ v with ¬IsShared 𝔾 v, (qq 𝔾 v : ℝ) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => hmq v
  rw [split_sh (x := x)] at hE hQ
  rw [split_sh (x := x), hc] at h
  rw [hcon, m1] at hU
  rw [hw] at hU
  have b1 : ∑ v ∈ Sh 𝔾, (344600 + 54600 * (zz 𝔾 v : ℝ)) = w * 344600 + 54600 * ∑ v ∈ Sh 𝔾, (zz 𝔾 v : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hw, Finset.mul_sum]
  have b2 : ∑ v ∈ Sh 𝔾, (344600 + 46600 * (zz 𝔾 v : ℝ)) = w * 344600 + 46600 * ∑ v ∈ Sh 𝔾, (zz 𝔾 v : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hw, Finset.mul_sum]
  rw [b1] at hg
  rw [b2, hg]
  linarith

/-! ### The changes at the centres -/

section Changes
variable (S : Eleven x s)
include S

theorem gain_all {v : V} (hv : IsShared 𝔾 v) :
    (zz 𝔾 v = 0 → gain x v ≤ 29800) ∧ (zz 𝔾 v = 1 → gain x v ≤ 25500) ∧ (kk 𝔾 v ≤ 3 → gain x v ≤ 0) ∧
    (kk 𝔾 v ≤ 2 ∨ kk 𝔾 v ≤ 3 ∧ 0 < qq 𝔾 v → gain x v ≤ -36000) ∧
    (zz 𝔾 v = 1 → (kk 𝔾 v ≤ 2 ∨ kk 𝔾 v ≤ 3 ∧ 0 < qq 𝔾 v) → gain x v ≤ -77600) :=
  gainN_le _ _ _ (S.mate v hv) (qq_le v) (S.kk_centre hv)

/-- No base with two centres. -/
theorem change_zero (hs : s = 0) {w : ℕ} (hw : (Sh 𝔾).card ≤ w) {D : ℝ} (hD : 29800 ≤ D) (hD' : 29800 * w - 86800 ≤ D) :
    ∑ v ∈ Sh 𝔾, gain x v - 86800 * (lack 𝔾 : ℝ) ≤ D := by
  set A : Finset V := {v ∈ Sh 𝔾 | kk 𝔾 v = 4}
  have h1 : ∑ v ∈ Sh 𝔾, gain x v ≤ 29800 * A.card := by
    have : ∀ v ∈ Sh 𝔾, gain x v ≤ if kk 𝔾 v = 4 then 29800 else 0 := by
      intro v hv
      have hv := mem_Sh.1 hv
      have g := gain_all S hv
      split_ifs with h
      · exact g.1 (S.zz_all_zero hs hv)
      · exact g.2.2.1 (by have := S.kk_centre hv; omega)
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h2 : A.card ≤ w := (Finset.card_filter_le _ _).trans hw
  have h2' : (A.card : ℝ) ≤ w := by exact_mod_cast h2
  by_cases h3 : A.card ≤ 1
  · have h3' : (A.card : ℝ) ≤ 1 := by exact_mod_cast h3
    have := Nat.cast_nonneg (α := ℝ) (lack 𝔾)
    linarith
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (not_le.1 h3)
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
    obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
    have a1 := mem_Sh.1 a1
    have b1 := mem_Sh.1 b1
    obtain ⟨u, hu⟩ := S.free_pair a1 b1 hab (S.zz_all_zero hs a1) (S.zz_all_zero hs b1) a2 b2
    have : (1 : ℝ) ≤ lack 𝔾 := by exact_mod_cast hu.lack
    linarith

/-- Three centres, one base with two. -/
theorem change_three (hs : s = 1) (hw : (Sh 𝔾).card = 3) :
    ∑ v ∈ Sh 𝔾, gain x v - 86800 * (lack 𝔾 : ℝ) ≤ 55300 := by
  obtain ⟨c, e, hce, sc, se, zc, ze, hz, mc, me⟩ := S.the_pair hs
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (show (((Sh 𝔾).erase c).erase e).card = 1 by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hce.symm, mem_Sh.2 se⟩), Finset.card_erase_of_mem (mem_Sh.2 sc), hw])
  have ham : a ∈ ((Sh 𝔾).erase c).erase e := by rw [ha]; simp
  obtain ⟨hae, ham⟩ := Finset.mem_erase.1 ham
  obtain ⟨hac, ham⟩ := Finset.mem_erase.1 ham
  have sa := mem_Sh.1 ham
  have za := hz a sa hac hae
  rw [← Finset.add_sum_erase _ _ (mem_Sh.2 sc),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hce.symm, mem_Sh.2 se⟩), ha, Finset.sum_singleton]
  have ga := gain_all S sa
  have gc := gain_all S sc
  have ge := gain_all S se
  have a1 := ga.1 za
  have c1 := gc.2.1 zc
  have e1 := ge.2.1 ze
  have l0 := Nat.cast_nonneg (α := ℝ) (lack 𝔾)
  have ka := S.kk_centre sa
  have kc := S.kk_centre sc
  have ke := S.kk_centre se
  by_cases h1 : kk 𝔾 a = 4
  · by_cases h2 : kk 𝔾 c = 4
    · rcases S.cross sa sc hac za h1 h2 mc with ⟨u, hu⟩ | h
      · have : (1 : ℝ) ≤ lack 𝔾 := by exact_mod_cast hu.lack
        linarith
      · linarith [ge.2.2.2.2 ze (Or.inr h)]
    · have c2 := gc.2.2.1 (by omega)
      by_cases h3 : kk 𝔾 e = 4
      · rcases S.cross sa se hae za h1 h3 me with ⟨u, hu⟩ | h
        · have : (1 : ℝ) ≤ lack 𝔾 := by exact_mod_cast hu.lack
          linarith
        · linarith [gc.2.2.2.2 zc (Or.inr h)]
      · linarith [ge.2.2.1 (by omega)]
  · linarith [ga.2.2.1 (by omega)]

/-- Four centres, two bases with two. -/
theorem change_two (hs : s = 2) (hw : (Sh 𝔾).card = 4) :
    ∑ v ∈ Sh 𝔾, gain x v - 86800 * (lack 𝔾 : ℝ) ≤ 15200 := by
  have one : ∀ v ∈ Sh 𝔾, zz 𝔾 v = 1 := by
    have h := S.sum_zz
    have h2 : ∑ v ∈ Sh 𝔾, zz 𝔾 v = ∑ v ∈ Sh 𝔾, 1 := by rw [h, hs, Finset.sum_const, hw]; rfl
    exact (Finset.sum_eq_sum_iff_of_le fun v hv => S.mate v (mem_Sh.1 hv)).1 h2
  have l0 := Nat.cast_nonneg (α := ℝ) (lack 𝔾)
  by_cases hk : ∃ v, IsShared 𝔾 v ∧ kk 𝔾 v = 4
  · obtain ⟨v, hv, hk⟩ := hk
    rcases S.lack_or_loser hw hv hk with h | ⟨l, hl, h⟩
    · have : (1 : ℝ) ≤ lack 𝔾 := by exact_mod_cast h
      have h2 := Finset.sum_le_card_nsmul (Sh 𝔾) (gain x) 25500 fun u hu =>
        (gain_all S (mem_Sh.1 hu)).2.1 (one u hu)
      rw [hw] at h2; norm_num at h2; linarith
    · rw [← Finset.add_sum_erase _ _ (mem_Sh.2 hl)]
      have h2 := Finset.sum_le_card_nsmul ((Sh 𝔾).erase l) (gain x) 25500 fun u hu =>
        (gain_all S (mem_Sh.1 (Finset.mem_of_mem_erase hu))).2.1 (one u (Finset.mem_of_mem_erase hu))
      rw [Finset.card_erase_of_mem (mem_Sh.2 hl), hw] at h2
      have := (gain_all S hl).2.2.2.2 (one l (mem_Sh.2 hl)) h
      norm_num at h2; linarith
  · have h2 : ∑ v ∈ Sh 𝔾, gain x v ≤ 0 := Finset.sum_nonpos fun v hv => by
      have hv := mem_Sh.1 hv
      refine (gain_all S hv).2.2.1 ?_
      have := S.kk_centre hv
      by_contra h
      exact hk ⟨v, hv, by omega⟩
    linarith

/-- Four centres, one base with two. -/
theorem change_one (hs : s = 1) (hw : (Sh 𝔾).card = 4) :
    ∑ v ∈ Sh 𝔾, gain x v - 86800 * (lack 𝔾 : ℝ) ≤ 29800 := by
  obtain ⟨c, e, hce, sc, se, zc, ze, hz, mc, me⟩ := S.the_pair hs
  obtain ⟨a, b, hab, hE⟩ := Finset.card_eq_two.1 (show (((Sh 𝔾).erase c).erase e).card = 2 by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hce.symm, mem_Sh.2 se⟩), Finset.card_erase_of_mem (mem_Sh.2 sc), hw])
  have mem : ∀ v, v = a ∨ v = b → IsShared 𝔾 v ∧ v ≠ c ∧ v ≠ e := by
    intro v hv
    have : v ∈ ((Sh 𝔾).erase c).erase e := by rw [hE]; simpa using hv
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 this
    obtain ⟨h3, h4⟩ := Finset.mem_erase.1 h2
    exact ⟨mem_Sh.1 h4, h3, h1⟩
  obtain ⟨sa, hac, hae⟩ := mem a (Or.inl rfl)
  obtain ⟨sb, hbc, hbe⟩ := mem b (Or.inr rfl)
  have za := hz a sa hac hae
  have zb := hz b sb hbc hbe
  have all : ∀ l, IsShared 𝔾 l → l = a ∨ l = b ∨ l = c ∨ l = e := by
    intro l hl
    by_cases h1 : l = c
    · exact Or.inr (Or.inr (Or.inl h1))
    by_cases h2 : l = e
    · exact Or.inr (Or.inr (Or.inr h2))
    have : l ∈ ((Sh 𝔾).erase c).erase e := Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, mem_Sh.2 hl⟩⟩
    rw [hE] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.elim Or.inl fun h => Or.inr (Or.inl h)
  rw [← Finset.add_sum_erase _ _ (mem_Sh.2 sc),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hce.symm, mem_Sh.2 se⟩), hE, Finset.sum_pair hab]
  have ga := gain_all S sa
  have gb := gain_all S sb
  have gc := gain_all S sc
  have ge := gain_all S se
  have a1 := ga.1 za
  have b1 := gb.1 zb
  have c1 := gc.2.1 zc
  have e1 := ge.2.1 ze
  have ka := S.kk_centre sa
  have kb := S.kk_centre sb
  have kc := S.kk_centre sc
  have ke := S.kk_centre se
  have l0 := Nat.cast_nonneg (α := ℝ) (lack 𝔾)
  have a0 : kk 𝔾 a ≠ 4 → gain x a ≤ 0 := fun h => ga.2.2.1 (by omega)
  have b0 : kk 𝔾 b ≠ 4 → gain x b ≤ 0 := fun h => gb.2.2.1 (by omega)
  have c0 : kk 𝔾 c ≠ 4 → gain x c ≤ 0 := fun h => gc.2.2.1 (by omega)
  have e0 : kk 𝔾 e ≠ 4 → gain x e ≤ 0 := fun h => ge.2.2.1 (by omega)
  by_cases h4 : kk 𝔾 a = 4 ∧ kk 𝔾 b = 4 ∧ kk 𝔾 c = 4 ∧ kk 𝔾 e = 4
  · obtain ⟨h1, h2, h3, h5⟩ := h4
    obtain ⟨u, hu⟩ := S.free_pair sa sb hab za zb h1 h2
    rcases S.cross sa sc hac za h1 h3 mc with ⟨u', hu'⟩ | h
    · have hne : u ≠ u' := by
        rintro rfl
        exact (hu.2.2.2.2 c sc hu'.2.2.2.1).elim (fun h => hac h.symm) fun h => hbc h.symm
      have : (2 : ℝ) ≤ lack 𝔾 := by exact_mod_cast lack_two hu.1 hu.2.1.le hu'.1 hu'.2.1.le hne
      linarith
    · omega
  by_cases hl : 1 ≤ lack 𝔾
  · have hl' : (1 : ℝ) ≤ lack 𝔾 := by exact_mod_cast hl
    by_cases h1 : kk 𝔾 a = 4
    · by_cases h2 : kk 𝔾 b = 4
      · by_cases h3 : kk 𝔾 c = 4
        · have := e0 fun h => h4 ⟨h1, h2, h3, h⟩
          linarith
        · linarith [c0 h3]
      · linarith [b0 h2]
    · linarith [a0 h1]
  -- `d = 0`
  have nt : ∀ v w u, ¬Eleven.Target x v w u := fun v w u h => hl h.lack
  -- a gain requires a loss
  have loss : ∀ v, IsShared 𝔾 v → kk 𝔾 v = 4 → gain x a ≤ -36000 ∨ gain x b ≤ -36000 ∨ gain x c ≤ -36000 ∨
      gain x e ≤ -36000 := by
    intro v hv hk
    rcases S.lack_or_loser hw hv hk with h | ⟨l, hl', h⟩
    · exact absurd h hl
    · have := (gain_all S hl').2.2.2.1 h
      rcases all l hl' with h | h | h | h <;> rw [h] at this
      exacts [Or.inl this, Or.inr (Or.inl this), Or.inr (Or.inr (Or.inl this)), Or.inr (Or.inr (Or.inr this))]
  have cr : ∀ v, IsShared 𝔾 v → zz 𝔾 v = 0 → v ≠ c → v ≠ e → kk 𝔾 v = 4 →
      (kk 𝔾 c = 4 → gain x e ≤ -77600) ∧ (kk 𝔾 e = 4 → gain x c ≤ -77600) := by
    intro v hv zv h1 h2 hk
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases S.cross hv sc h1 zv hk h mc with ⟨u, hu⟩ | h'
      exacts [absurd hu (nt _ _ _), ge.2.2.2.2 ze (Or.inr h')]
    · rcases S.cross hv se h2 zv hk h me with ⟨u, hu⟩ | h'
      exacts [absurd hu (nt _ _ _), gc.2.2.2.2 zc (Or.inr h')]
  have one : ∀ p q : ℝ, p ≤ 29800 → q ≤ 0 → (kk 𝔾 c = 4 → gain x e ≤ -77600) → (kk 𝔾 e = 4 → gain x c ≤ -77600) →
      (p ≤ -36000 ∨ q ≤ -36000 ∨ gain x c ≤ -36000 ∨ gain x e ≤ -36000) →
      gain x c + (gain x e + (p + q)) - 86800 * (lack 𝔾 : ℝ) ≤ 29800 := by
    intro p q hp hq h1 h2 h3
    by_cases h5 : kk 𝔾 c = 4
    · linarith [h1 h5]
    · by_cases h6 : kk 𝔾 e = 4
      · linarith [h2 h6]
      · have := c0 h5
        have := e0 h6
        rcases h3 with h | h | h | h <;> linarith
  by_cases h1 : kk 𝔾 a = 4
  · by_cases h2 : kk 𝔾 b = 4
    · obtain ⟨u, hu⟩ := S.free_pair sa sb hab za zb h1 h2
      exact absurd hu (nt _ _ _)
    · obtain ⟨r1, r2⟩ := cr a sa za hac hae h1
      exact one _ _ a1 (b0 h2) r1 r2 (loss a sa h1)
  · by_cases h2 : kk 𝔾 b = 4
    · obtain ⟨r1, r2⟩ := cr b sb zb hbc hbe h2
      rw [add_comm (gain x a)]
      exact one _ _ b1 (a0 h1) r1 r2 (or_left_comm.1 (loss b sb h2))
    · have a2 := a0 h1
      have b2 := b0 h2
      by_cases h3 : kk 𝔾 c = 4 ∨ kk 𝔾 e = 4
      · have h5 : gain x a ≤ -36000 ∨ gain x b ≤ -36000 ∨ gain x c ≤ -36000 ∨ gain x e ≤ -36000 :=
          h3.elim (loss c sc) (loss e se)
        rcases h5 with h | h | h | h <;> linarith
      · push Not at h3
        linarith [c0 h3.1, e0 h3.2]

end Changes

/-- **The theorem of 040c, from the matrix bound and the tables of section 3.** -/
theorem extraPairs_of (B : MatrixBound) (H : LocalEstimates) : ExtraPairs := by
  intro V _ x s S
  obtain ⟨n1, n2⟩ := counts S.flat
  rw [S.eleven] at n2
  have hz : ∑ v ∈ Sh (orthGraph x), (zz (orthGraph x) v : ℝ) = 2 * s := by exact_mod_cast S.sum_zz
  have key : ∀ {r w : ℕ}, numPrivate (orthGraph x) = r → (Sh (orthGraph x)).card = w → ∀ {n : ℕ}
      (_ : numExtra (orthGraph x) ≤ n) (D : ℝ),
      ∑ v ∈ Sh (orthGraph x), gain x v - 86800 * (lack (orthGraph x) : ℝ) ≤ D →
      (10 : ℝ) ^ 7 ≤ r * 289300 + 50400 * (2 * (n : ℝ) - 2 * r)
        + 16000 * (55 - w - n) + 86625 + D + (344600 * w + 46600 * (2 * s)) := by
    intro r w hr hw n hn D hD
    have h := total_count B S H hr hw
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hz, Finset.sum_const, nsmul_eq_mul, hw] at h
    have hn' : (numExtra (orthGraph x) : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsh : numShared (orthGraph x) = (Sh (orthGraph x)).card := rfl
  refine ⟨fun hV => ?_, fun hV => ?_⟩
  · have hr : numPrivate (orthGraph x) = 25 := by omega
    have hw : (Sh (orthGraph x)).card = 4 := by omega
    refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩ <;> by_contra hn
    · have := key hr hw (n := 35) (by omega) 32400 (change_zero S hs hw.le (by norm_num) (by norm_num))
      subst hs; norm_num at this
    · have := key hr hw (n := 34) (by omega) _ (change_one S hs hw)
      subst hs; norm_num at this
    · have := key hr hw (n := 33) (by omega) _ (change_two S hs hw)
      subst hs; norm_num at this
  · have hr : numPrivate (orthGraph x) = 27 := by omega
    have hw : (Sh (orthGraph x)).card = 3 := by omega
    refine ⟨fun hs => ?_, fun hs => ?_⟩ <;> by_contra hn
    · have := key hr hw (n := 34) (by omega) 29800 (change_zero S hs hw.le (by norm_num) (by norm_num))
      subst hs; norm_num at this
    · have := key hr hw (n := 33) (by omega) _ (change_three S hs hw)
      subst hs; norm_num at this

end TangentTurns
