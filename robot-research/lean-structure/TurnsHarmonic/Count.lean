import TurnsHarmonic.Rules

/-!
# Counting: section 5
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace TurnsHarmonic

open SharedWinner (basesAt Shared)
open EndPrices
open EndpointCaps (numWith Sh mem_Sh)
open ThreeLoose (numExtra)

variable {V : Type} [Fintype V] {x : V → E} {s : ℕ}

local notation "𝔾" => orthGraph x

/-- The change of a centre from its baseline `389680 + 41440 z`. -/
noncomputable def gainN (z m q : ℕ) : ℝ :=
  capC z m q + ((m : ℝ) - q) * sur (fac z m q) - 55040 * m - 9225 / 4 * q - (389680 + 41440 * z)

/-- The table of the changes. -/
theorem gainN_le : ∀ z m q : ℕ, z ≤ 1 → q ≤ m → z + m + q ≤ 4 →
    (z = 0 → gainN z m q ≤ 38160) ∧ (z = 1 → gainN z m q ≤ 21760) ∧
    (z + m + q ≤ 3 → gainN z m q ≤ 0) ∧ (z + m + q ≤ 2 ∨ z + m + q ≤ 3 ∧ 0 < q → gainN z m q ≤ -40666) ∧
    (z = 1 → (z + m + q ≤ 2 ∨ z + m + q ≤ 3 ∧ 0 < q) → gainN z m q ≤ -81060) := by
  intro z m q hz hq h
  have : m ≤ 4 := by omega
  have : q ≤ 4 := by omega
  interval_cases z <;> interval_cases m <;> interval_cases q <;> first
    | omega
    | (norm_num [gainN, capC, fac, sur])

/-- The bound for the cost of a private ray, by the number of its extra neighbours. -/
theorem capP_le {m : ℕ} (h : m ≤ 5) :
    capP m ≤ 301068 + 47540 * ((m : ℝ) - 2) - 97984 * ((2 - m : ℕ) : ℝ) := by
  interval_cases m <;> norm_num [capP]

variable (x) in
/-- The change at the centre `v`. -/
noncomputable def gain (v : V) : ℝ := gainN (zz 𝔾 v) (mm 𝔾 v) (qq 𝔾 v)

theorem swap_sum (f : V → ℝ) : ∑ v with ¬IsShared 𝔾 v, ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then f u else 0) =
    ∑ u ∈ Sh 𝔾, ((mm 𝔾 u : ℝ) - qq 𝔾 u) * f u := by
  have h1 : ∀ v, ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then f u else 0) =
      ∑ u ∈ Sh 𝔾, if Partner 𝔾 v u then f u else 0 := by
    intro v
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u; simp only [Finset.mem_filter, mem_par, mem_Sh]; tauto
  rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have h2 := card_not (partners 𝔾 u) (IsShared 𝔾)
  have h3 : (({v ∈ Finset.univ.filter fun v => ¬IsShared 𝔾 v | Partner 𝔾 v u} : Finset V)) =
      {v ∈ partners 𝔾 u | ¬IsShared 𝔾 v} := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_par]
    exact ⟨fun h => ⟨partner_symm h.2, h.1⟩, fun h => ⟨h.2, partner_symm h.1⟩⟩
  rw [h3]
  unfold mm qq
  rw [← h2]; push_cast; ring

theorem split_sh (f : V → ℝ) : ∑ v, f v = ∑ v ∈ Sh 𝔾, f v + ∑ v with ¬IsShared 𝔾 v, f v :=
  (Finset.sum_filter_add_sum_filter_not _ _ _).symm

/-- **(3), counted**: `r` private rays, `w` centres, `E` extra pairs. -/
theorem total_count (S : Eleven x s) (H : LocalEstimates) {r w : ℕ} (hr : numPrivate 𝔾 = r) (hw : (Sh 𝔾).card = w) :
    (10 : ℝ) ^ 7 ≤ r * 301068 + 47540 * (2 * (numExtra 𝔾 : ℝ) - 2 * r) - 5775 / 4 * (2 * numExtra 𝔾)
      + 7500 * (55 - w - numExtra 𝔾) + 34650 + ∑ v ∈ Sh 𝔾, gain x v + ∑ v ∈ Sh 𝔾, (389680 + 37690 * (zz 𝔾 v : ℝ))
      - 97984 * lack 𝔾 := by
  have h := total_raw S H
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
  have hp : ∑ v with ¬IsShared 𝔾 v, bound x v ≤ r * 301068 + 47540 * (∑ v with ¬IsShared 𝔾 v, (mm 𝔾 v : ℝ) - 2 * r)
      - 97984 * lack 𝔾 + ∑ u ∈ Sh 𝔾, ((mm 𝔾 u : ℝ) - qq 𝔾 u) * sur (fc x u)
      - 5775 / 4 * ∑ v with ¬IsShared 𝔾 v, mq x v := by
    have h1 : ∀ v ∈ Finset.univ.filter (fun v => ¬IsShared 𝔾 v), bound x v ≤
        301068 + 47540 * ((mm 𝔾 v : ℝ) - 2) - 97984 * ((2 - mm 𝔾 v : ℕ) : ℝ)
          + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then sur (fc x u) else 0) - 5775 / 4 * mq x v := by
      intro v hv
      have hv := (Finset.mem_filter.1 hv).2
      have hk := S.kk_private hv
      have := capP_le (m := mm 𝔾 v) (by unfold kk at hk; omega)
      have hj : (1200 : ℝ) * jc 0 = -(5775 / 4) := by norm_num [jc]
      rw [bound, ite_eq_right hv, hj]
      unfold mq; linarith
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    have hc : ((Finset.univ.filter fun v => ¬IsShared 𝔾 v).card : ℝ) = r := by rw [← hr]; rfl
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, swap_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, hc, lack]
    push_cast; ring
  -- the centres
  have hc : ∑ v ∈ Sh 𝔾, bound x v = ∑ v ∈ Sh 𝔾, capC (zz 𝔾 v) (mm 𝔾 v) (qq 𝔾 v) :=
    Finset.sum_congr rfl fun v hv => by rw [bound, ite_eq_left (mem_Sh.1 hv)]
  have hg : ∑ v ∈ Sh 𝔾, gain x v = ∑ v ∈ Sh 𝔾, capC (zz 𝔾 v) (mm 𝔾 v) (qq 𝔾 v)
      + ∑ u ∈ Sh 𝔾, ((mm 𝔾 u : ℝ) - qq 𝔾 u) * sur (fc x u) - 55040 * ∑ v ∈ Sh 𝔾, (mm 𝔾 v : ℝ)
      - 9225 / 4 * ∑ v ∈ Sh 𝔾, (qq 𝔾 v : ℝ) - ∑ v ∈ Sh 𝔾, (389680 + 41440 * (zz 𝔾 v : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    rfl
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
  have b1 : ∑ v ∈ Sh 𝔾, (389680 + 41440 * (zz 𝔾 v : ℝ)) = w * 389680 + 41440 * ∑ v ∈ Sh 𝔾, (zz 𝔾 v : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hw, Finset.mul_sum]
  have b2 : ∑ v ∈ Sh 𝔾, (389680 + 37690 * (zz 𝔾 v : ℝ)) = w * 389680 + 37690 * ∑ v ∈ Sh 𝔾, (zz 𝔾 v : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hw, Finset.mul_sum]
  rw [b1] at hg
  rw [b2, hg]
  linarith

/-! ### The changes at the centres -/

namespace Eleven
variable (S : Eleven x s)
include S

theorem gain_all {v : V} (hv : IsShared 𝔾 v) :
    (zz 𝔾 v = 0 → gain x v ≤ 38160) ∧ (zz 𝔾 v = 1 → gain x v ≤ 21760) ∧ (kk 𝔾 v ≤ 3 → gain x v ≤ 0) ∧
    (kk 𝔾 v ≤ 2 ∨ kk 𝔾 v ≤ 3 ∧ 0 < qq 𝔾 v → gain x v ≤ -40666) ∧
    (zz 𝔾 v = 1 → (kk 𝔾 v ≤ 2 ∨ kk 𝔾 v ≤ 3 ∧ 0 < qq 𝔾 v) → gain x v ≤ -81060) :=
  gainN_le _ _ _ (S.mate v hv) (qq_le v) (S.kk_centre hv)

/-- The shared mates count the bases with two centres. -/
theorem sum_zz : ∑ v ∈ Sh 𝔾, zz 𝔾 v = 2 * s := by
  rw [EndpointCaps.sum_zz S.sq S.flat, S.two]
  suffices h : numWith 𝔾 3 = 0 by omega
  refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t ht h3 => ?_)
  have hc := (mem_bases.1 ht).card_eq
  have hall : ∀ v ∈ t, IsShared 𝔾 v := Finset.filter_card_eq (h3.trans hc.symm)
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hc
  exact hbc (zz_unique (S.mate a (hall a (by simp))) (hall b (by simp)) (hall c (by simp))
    (mem_mates_of ht (by simp) (by simp) hab.symm) (mem_mates_of ht (by simp) (by simp) hac.symm))

/-- An extra pair between two centres costs something at one of them. -/
theorem loser {a b : V} (ha : IsShared 𝔾 a) (hb : IsShared 𝔾 b) (h : Partner 𝔾 a b) :
    ∃ l, IsShared 𝔾 l ∧ (kk 𝔾 l ≤ 2 ∨ kk 𝔾 l ≤ 3 ∧ 0 < qq 𝔾 l) := by
  have h1 := S.pair h
  by_cases hk : kk 𝔾 a ≤ 3
  · exact ⟨a, ha, Or.inr ⟨hk, qq_pos h hb⟩⟩
  · exact ⟨b, hb, Or.inr ⟨by omega, qq_pos (partner_symm h) ha⟩⟩

/-- With four centres, one of them saturated: `d ≥ 1` or a centre with a loss. -/
theorem lack_or_loser (h4 : (Sh 𝔾).card = 4) {v : V} (hv : IsShared 𝔾 v) (hk : kk 𝔾 v = 4) :
    1 ≤ lack 𝔾 ∨ ∃ l, IsShared 𝔾 l ∧ (kk 𝔾 l ≤ 2 ∨ kk 𝔾 l ≤ 3 ∧ 0 < qq 𝔾 l) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  refine absurd (S.part_two h4 (fun u hu => ?_) (fun u hu => ?_) hv hk) (by omega)
  · by_contra hq
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hq)
    obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hc
    obtain ⟨l, l1, l2⟩ := S.loser hu c2 (mem_par.1 c1)
    rcases l2 with l2 | l2
    · have := (h2 l l1).1; omega
    · have := (h2 l l1).2 l2.1; omega
  · have := (h2 u hu).1; omega

omit S in
theorem not_com {v w : V} (hv : zz 𝔾 v = 0) (hw : IsShared 𝔾 w) (hvw : v ≠ w) : ¬Com 𝔾 v w := by
  rintro ⟨t, ht, vt, wt⟩
  have := zz_pos hw (mem_mates_of ht vt wt hvw.symm)
  omega

/-- Two saturated centres without centre mates. -/
theorem free_pair {a b : V} (ha : IsShared 𝔾 a) (hb : IsShared 𝔾 b) (hab : a ≠ b) (za : zz 𝔾 a = 0) (zb : zz 𝔾 b = 0)
    (ka : kk 𝔾 a = 4) (kb : kk 𝔾 b = 4) : ∃ u, Target x a b u :=
  S.part_one ha hb hab (not_com za hb hab) ka kb (fun _ hu hne hc => absurd hc (not_com zb hu hne.symm))
    fun _ hu hne hc => absurd hc (not_com za hu hne.symm)

/-- Two saturated centres, one with a centre mate `e`: a target, or `a` and `e` form an extra pair, with a loss at `e`. -/
theorem cross {a c e : V} (ha : IsShared 𝔾 a) (hc : IsShared 𝔾 c) (hac : a ≠ c) (za : zz 𝔾 a = 0)
    (ka : kk 𝔾 a = 4) (kc : kk 𝔾 c = 4) (he : ∀ u, IsShared 𝔾 u → u ≠ c → Com 𝔾 c u → u = e) :
    (∃ u, Target x a c u) ∨ kk 𝔾 e ≤ 3 ∧ 0 < qq 𝔾 e := by
  by_cases h : Partner 𝔾 a e
  · have := S.pair h
    exact Or.inr ⟨by omega, qq_pos (partner_symm h) ha⟩
  · exact Or.inl (S.part_one ha hc hac (not_com za hc hac) ka kc
      (fun u hu hne hcu => he u hu hne hcu ▸ h) fun _ hu hne hcu => absurd hcu (not_com za hu hne.symm))

omit S in
theorem Target.lack {v w u : V} (h : Target x v w u) : 1 ≤ lack 𝔾 := lack_one h.1 h.2.1.le

/-! ### The five cases -/

theorem zz_all_zero (hs : s = 0) {v : V} (hv : IsShared 𝔾 v) : zz 𝔾 v = 0 := by
  have h := S.sum_zz
  rw [hs, mul_zero, Finset.sum_eq_zero_iff] at h
  exact h v (mem_Sh.2 hv)

/-- No base with two centres. -/
theorem change_zero (hs : s = 0) {w : ℕ} (hw : (Sh 𝔾).card ≤ w) {D : ℝ} (hD : 38160 ≤ D) (hD' : 38160 * w - 97984 ≤ D) :
    ∑ v ∈ Sh 𝔾, gain x v - 97984 * (lack 𝔾 : ℝ) ≤ D := by
  set A : Finset V := {v ∈ Sh 𝔾 | kk 𝔾 v = 4}
  have h1 : ∑ v ∈ Sh 𝔾, gain x v ≤ 38160 * A.card := by
    have : ∀ v ∈ Sh 𝔾, gain x v ≤ if kk 𝔾 v = 4 then 38160 else 0 := by
      intro v hv
      have hv := mem_Sh.1 hv
      have g := S.gain_all hv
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

/-- The two centres of the base with two centres. -/
theorem the_pair (hs : s = 1) : ∃ c e, c ≠ e ∧ IsShared 𝔾 c ∧ IsShared 𝔾 e ∧ zz 𝔾 c = 1 ∧ zz 𝔾 e = 1 ∧
    (∀ v, IsShared 𝔾 v → v ≠ c → v ≠ e → zz 𝔾 v = 0) ∧
    (∀ u, IsShared 𝔾 u → u ≠ c → Com 𝔾 c u → u = e) ∧ ∀ u, IsShared 𝔾 u → u ≠ e → Com 𝔾 e u → u = c := by
  have h : ({v ∈ Sh 𝔾 | zz 𝔾 v = 1} : Finset V).card = 2 := by
    rw [Finset.card_filter, ← show 2 * s = 2 by omega, ← S.sum_zz]
    refine Finset.sum_congr rfl fun v hv => ?_
    have := S.mate v (mem_Sh.1 hv)
    split_ifs <;> omega
  obtain ⟨c, e, hce, hE⟩ := Finset.card_eq_two.1 h
  have mem : ∀ v, (IsShared 𝔾 v ∧ zz 𝔾 v = 1) ↔ v = c ∨ v = e := by
    intro v
    have : v ∈ ({v ∈ Sh 𝔾 | zz 𝔾 v = 1} : Finset V) ↔ v = c ∨ v = e := by rw [hE]; simp
    rw [← this, Finset.mem_filter, mem_Sh]
  obtain ⟨c1, c2⟩ := (mem c).2 (Or.inl rfl)
  obtain ⟨e1, e2⟩ := (mem e).2 (Or.inr rfl)
  have key : ∀ v u, IsShared 𝔾 v → IsShared 𝔾 u → u ≠ v → Com 𝔾 v u → u = c ∨ u = e := by
    intro v u hv hu hne ⟨t, ht, vt, ut⟩
    have := zz_pos hv (mem_mates_of ht ut vt hne.symm)
    have := S.mate u hu
    exact (mem u).1 ⟨hu, by omega⟩
  refine ⟨c, e, hce, c1, e1, c2, e2, fun v hv h1 h2 => ?_, fun u hu hne hc => (key c u c1 hu hne hc).resolve_left hne,
    fun u hu hne hc => (key e u e1 hu hne hc).resolve_right hne⟩
  have := S.mate v hv
  by_contra h0
  exact ((mem v).1 ⟨hv, by omega⟩).elim h1 h2

/-- Three centres, one base with two. -/
theorem change_three (hs : s = 1) (hw : (Sh 𝔾).card = 3) :
    ∑ v ∈ Sh 𝔾, gain x v - 97984 * (lack 𝔾 : ℝ) ≤ 43520 := by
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
  have ga := S.gain_all sa
  have gc := S.gain_all sc
  have ge := S.gain_all se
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
    ∑ v ∈ Sh 𝔾, gain x v - 97984 * (lack 𝔾 : ℝ) ≤ 0 := by
  have one : ∀ v ∈ Sh 𝔾, zz 𝔾 v = 1 := by
    have h := S.sum_zz
    have h2 : ∑ v ∈ Sh 𝔾, zz 𝔾 v = ∑ v ∈ Sh 𝔾, 1 := by rw [h, hs, Finset.sum_const, hw]; rfl
    exact (Finset.sum_eq_sum_iff_of_le fun v hv => S.mate v (mem_Sh.1 hv)).1 h2
  have l0 := Nat.cast_nonneg (α := ℝ) (lack 𝔾)
  by_cases hk : ∃ v, IsShared 𝔾 v ∧ kk 𝔾 v = 4
  · obtain ⟨v, hv, hk⟩ := hk
    rcases S.lack_or_loser hw hv hk with h | ⟨l, hl, h⟩
    · have : (1 : ℝ) ≤ lack 𝔾 := by exact_mod_cast h
      have h2 := Finset.sum_le_card_nsmul (Sh 𝔾) (gain x) 21760 fun u hu =>
        (S.gain_all (mem_Sh.1 hu)).2.1 (one u hu)
      rw [hw] at h2; norm_num at h2; linarith
    · rw [← Finset.add_sum_erase _ _ (mem_Sh.2 hl)]
      have h2 := Finset.sum_le_card_nsmul ((Sh 𝔾).erase l) (gain x) 21760 fun u hu =>
        (S.gain_all (mem_Sh.1 (Finset.mem_of_mem_erase hu))).2.1 (one u (Finset.mem_of_mem_erase hu))
      rw [Finset.card_erase_of_mem (mem_Sh.2 hl), hw] at h2
      have := (S.gain_all hl).2.2.2.2 (one l (mem_Sh.2 hl)) h
      norm_num at h2; linarith
  · have h2 : ∑ v ∈ Sh 𝔾, gain x v ≤ 0 := Finset.sum_nonpos fun v hv => by
      have hv := mem_Sh.1 hv
      refine (S.gain_all hv).2.2.1 ?_
      have := S.kk_centre hv
      by_contra h
      exact hk ⟨v, hv, by omega⟩
    linarith

/-- Four centres, one base with two. -/
theorem change_one (hs : s = 1) (hw : (Sh 𝔾).card = 4) :
    ∑ v ∈ Sh 𝔾, gain x v - 97984 * (lack 𝔾 : ℝ) ≤ 2854 := by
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
  have ga := S.gain_all sa
  have gb := S.gain_all sb
  have gc := S.gain_all sc
  have ge := S.gain_all se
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
  have nt : ∀ v w u, ¬Target x v w u := fun v w u h => hl h.lack
  -- a gain requires a loss
  have loss : ∀ v, IsShared 𝔾 v → kk 𝔾 v = 4 → gain x a ≤ -40666 ∨ gain x b ≤ -40666 ∨ gain x c ≤ -40666 ∨
      gain x e ≤ -40666 := by
    intro v hv hk
    rcases S.lack_or_loser hw hv hk with h | ⟨l, hl', h⟩
    · exact absurd h hl
    · have := (S.gain_all hl').2.2.2.1 h
      rcases all l hl' with h | h | h | h <;> rw [h] at this
      exacts [Or.inl this, Or.inr (Or.inl this), Or.inr (Or.inr (Or.inl this)), Or.inr (Or.inr (Or.inr this))]
  have cr : ∀ v, IsShared 𝔾 v → zz 𝔾 v = 0 → v ≠ c → v ≠ e → kk 𝔾 v = 4 →
      (kk 𝔾 c = 4 → gain x e ≤ -81060) ∧ (kk 𝔾 e = 4 → gain x c ≤ -81060) := by
    intro v hv zv h1 h2 hk
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases S.cross hv sc h1 zv hk h mc with ⟨u, hu⟩ | h'
      exacts [absurd hu (nt _ _ _), ge.2.2.2.2 ze (Or.inr h')]
    · rcases S.cross hv se h2 zv hk h me with ⟨u, hu⟩ | h'
      exacts [absurd hu (nt _ _ _), gc.2.2.2.2 zc (Or.inr h')]
  have one : ∀ p q : ℝ, p ≤ 38160 → q ≤ 0 → (kk 𝔾 c = 4 → gain x e ≤ -81060) → (kk 𝔾 e = 4 → gain x c ≤ -81060) →
      (p ≤ -40666 ∨ q ≤ -40666 ∨ gain x c ≤ -40666 ∨ gain x e ≤ -40666) →
      gain x c + (gain x e + (p + q)) - 97984 * (lack 𝔾 : ℝ) ≤ 2854 := by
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
      · have h5 : gain x a ≤ -40666 ∨ gain x b ≤ -40666 ∨ gain x c ≤ -40666 ∨ gain x e ≤ -40666 :=
          h3.elim (loss c sc) (loss e se)
        rcases h5 with h | h | h | h <;> linarith
      · push Not at h3
        linarith [c0 h3.1, e0 h3.2]

end Eleven

/-- **The theorem of 040b, from the tables of section 4.** -/
theorem extraPairs (H : LocalEstimates) : ExtraPairs := by
  intro V _ x s S
  obtain ⟨n1, n2⟩ := counts S.flat
  rw [S.eleven] at n2
  have hz : ∑ v ∈ Sh (orthGraph x), (zz (orthGraph x) v : ℝ) = 2 * s := by exact_mod_cast S.sum_zz
  have key : ∀ {r w : ℕ}, numPrivate (orthGraph x) = r → (Sh (orthGraph x)).card = w → ∀ {n : ℕ}
      (_ : numExtra (orthGraph x) ≤ n) (D : ℝ),
      ∑ v ∈ Sh (orthGraph x), gain x v - 97984 * (lack (orthGraph x) : ℝ) ≤ D →
      (10 : ℝ) ^ 7 ≤ r * 301068 + 47540 * (2 * (n : ℝ) - 2 * r) - 5775 / 4 * (2 * n)
        + 7500 * (55 - w - n) + 34650 + D + (389680 * w + 37690 * (2 * s)) := by
    intro r w hr hw n hn D hD
    have h := total_count S H hr hw
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hz, Finset.sum_const, nsmul_eq_mul, hw] at h
    have hn' : (numExtra (orthGraph x) : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsh : numShared (orthGraph x) = (Sh (orthGraph x)).card := rfl
  refine ⟨fun hV => ?_, fun hV => ?_⟩
  · have hr : numPrivate (orthGraph x) = 25 := by omega
    have hw : (Sh (orthGraph x)).card = 4 := by omega
    refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩ <;> by_contra hn
    · have := key hr hw (n := 33) (by omega) 54656 (S.change_zero hs hw.le (by norm_num) (by norm_num))
      subst hs; norm_num at this
    · have := key hr hw (n := 33) (by omega) _ (S.change_one hs hw)
      subst hs; norm_num at this
    · have := key hr hw (n := 32) (by omega) _ (S.change_two hs hw)
      subst hs; norm_num at this
  · have hr : numPrivate (orthGraph x) = 27 := by omega
    have hw : (Sh (orthGraph x)).card = 3 := by omega
    refine ⟨fun hs => ?_, fun hs => ?_⟩ <;> by_contra hn
    · have := key hr hw (n := 33) (by omega) 38160 (S.change_zero hs hw.le (by norm_num) (by norm_num))
      subst hs; norm_num at this
    · have := key hr hw (n := 32) (by omega) _ (S.change_three hs hw)
      subst hs; norm_num at this

end TurnsHarmonic
