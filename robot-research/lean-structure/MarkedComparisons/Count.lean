import MarkedComparisons.Total

/-!
# Counting: sections 3 and 4
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace MarkedComparisons

open TurnsHarmonic hiding cost cost_private cost_centre CentreBound PrivateBound capC capP CentreTable PrivateTable
  LocalEstimates total_raw bound capP_le total_count gain gainN gainN_le ExtraPairs extraPairs
open SharedWinner (basesAt Shared)
open EndPrices
open EndpointCaps (numWith Sh mem_Sh)
open ThreeLoose (numExtra)

variable {V : Type} [Fintype V] {x : V → E} {s : ℕ}

local notation "𝔾" => orthGraph x

/-- The change of a centre from its baseline `361490 + 48520 z`. -/
noncomputable def gainN (z m q : ℕ) : ℝ :=
  capC z m q + ((m : ℝ) - q) * pay (z + m + q) - 60770 * m - 7925 * q - (361490 + 48520 * z)

/-- The table of the changes. -/
theorem gainN_le : ∀ z m q : ℕ, z ≤ 1 → q ≤ m → z + m + q ≤ 4 →
    (z = 0 → gainN z m q ≤ 23575) ∧ (z = 1 → gainN z m q ≤ 22925) ∧
    (z = 0 → q = 0 → gainN z m q ≤ 23030) ∧ (z = 1 → q = 0 → gainN z m q ≤ 12380) ∧
    (z + m + q ≤ 3 → gainN z m q ≤ 0) ∧ (z + m + q ≤ 2 → gainN z m q ≤ -45230) ∧
    (z + m + q ≤ 2 ∨ z + m + q ≤ 3 ∧ 0 < q → gainN z m q ≤ -41555) ∧
    (z = 1 → (z + m + q ≤ 2 ∨ z + m + q ≤ 3 ∧ 0 < q) → gainN z m q ≤ -82705) := by
  intro z m q hz hq h
  have : m ≤ 4 := by omega
  have : q ≤ 4 := by omega
  interval_cases z <;> interval_cases m <;> interval_cases q <;> first
    | omega
    | (norm_num [gainN, capC, pay])

/-- The bound for the cost of a private ray. -/
theorem capP_le {m q : ℕ} (hq : q ≤ m) (h : m + q ≤ 5) :
    capP m q ≤ 289060 + 44920 * ((m : ℝ) - 2) - 92040 * ((2 - m : ℕ) : ℝ) + (if m = 3 ∧ q = 2 then 5720 else 0) := by
  have : m ≤ 5 := by omega
  have : q ≤ 5 := by omega
  interval_cases m <;> interval_cases q <;> first | omega | norm_num [capP]

variable (x) in
/-- The change at the centre `v`. -/
noncomputable def gain (v : V) : ℝ := gainN (zz 𝔾 v) (mm 𝔾 v) (qq 𝔾 v)

/-- The private rays with three extra neighbours, two of them centres. -/
noncomputable def mid (G : SimpleGraph V) : Finset V := {v | ¬IsShared G v ∧ mm G v = 3 ∧ qq G v = 2}

/-- The centres with `k ≤ 2`. -/
noncomputable def weak (G : SimpleGraph V) : Finset V := {v ∈ Sh G | kk G v ≤ 2}

/-- **(3), counted**: `r` private rays, `w` centres, `E` extra pairs. -/
theorem total_count (S : Eleven x s) (H : LocalBounds) {r w : ℕ} (hr : numPrivate 𝔾 = r) (hw : (Sh 𝔾).card = w) :
    (10 : ℝ) ^ 7 ≤ r * 289060 + 44920 * (2 * (numExtra 𝔾 : ℝ) - 2 * r) + 15850 * (55 - w - numExtra 𝔾) + 86625
      + ∑ v ∈ Sh 𝔾, gain x v + 5720 * ((mid 𝔾).card : ℝ) + ∑ v ∈ Sh 𝔾, (361490 + 40595 * (zz 𝔾 v : ℝ))
      - 88940 * lack 𝔾 := by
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
  have hp : ∑ v with ¬IsShared 𝔾 v, (capP (mm 𝔾 v) (qq 𝔾 v)
          + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then pay (kk 𝔾 u) else 0) + 3100 * ((2 - mm 𝔾 v : ℕ) : ℝ)) ≤
      r * 289060 + 44920 * (∑ v with ¬IsShared 𝔾 v, (mm 𝔾 v : ℝ) - 2 * r) - 88940 * lack 𝔾 + 5720 * (mid 𝔾).card
      + ∑ u ∈ Sh 𝔾, ((mm 𝔾 u : ℝ) - qq 𝔾 u) * pay (kk 𝔾 u) := by
    have h1 : ∀ v ∈ Finset.univ.filter (fun v => ¬IsShared 𝔾 v), (capP (mm 𝔾 v) (qq 𝔾 v)
          + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then pay (kk 𝔾 u) else 0) + 3100 * ((2 - mm 𝔾 v : ℕ) : ℝ)) ≤
        289060 + 44920 * ((mm 𝔾 v : ℝ) - 2) - 88940 * ((2 - mm 𝔾 v : ℕ) : ℝ)
          + (if mm 𝔾 v = 3 ∧ qq 𝔾 v = 2 then 5720 else 0)
          + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then pay (kk 𝔾 u) else 0) := by
      intro v hv
      have hv := (Finset.mem_filter.1 hv).2
      have hk := S.kk_private hv
      have := capP_le (qq_le (G := 𝔾) v) (by unfold kk at hk; omega)
      linarith
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    have hc : ((Finset.univ.filter fun v => ¬IsShared 𝔾 v).card : ℝ) = r := by rw [← hr]; rfl
    have hm : ∑ v with ¬IsShared 𝔾 v, (if mm 𝔾 v = 3 ∧ qq 𝔾 v = 2 then (5720 : ℝ) else 0) = 5720 * (mid 𝔾).card := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.filter_filter]; rfl
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, hm,
      swap_sum fun u => pay (kk 𝔾 u),
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, hc, lack]
    push_cast; ring
  -- the centres
  have hg : ∑ v ∈ Sh 𝔾, gain x v = ∑ v ∈ Sh 𝔾, capC (zz 𝔾 v) (mm 𝔾 v) (qq 𝔾 v)
      + ∑ u ∈ Sh 𝔾, ((mm 𝔾 u : ℝ) - qq 𝔾 u) * pay (kk 𝔾 u) - 60770 * ∑ v ∈ Sh 𝔾, (mm 𝔾 v : ℝ)
      - 7925 * ∑ v ∈ Sh 𝔾, (qq 𝔾 v : ℝ) - ∑ v ∈ Sh 𝔾, (361490 + 48520 * (zz 𝔾 v : ℝ)) := by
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
  rw [hcon, m1, m2] at hU
  rw [hw] at hU
  have b1 : ∑ v ∈ Sh 𝔾, (361490 + 48520 * (zz 𝔾 v : ℝ)) = w * 361490 + 48520 * ∑ v ∈ Sh 𝔾, (zz 𝔾 v : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hw, Finset.mul_sum]
  have b2 : ∑ v ∈ Sh 𝔾, (361490 + 40595 * (zz 𝔾 v : ℝ)) = w * 361490 + 40595 * ∑ v ∈ Sh 𝔾, (zz 𝔾 v : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hw, Finset.mul_sum]
  rw [b1] at hg
  rw [b2, hg]
  linarith

/-! ### The changes at the centres -/

/-- Each ray of `mid` belongs to a pair of centres with `k ≤ 2`, and to no other pair: a common perpendicular is unique. -/
theorem mid_le (S : Eleven x s) : (mid 𝔾).card ≤ (weak 𝔾).card.choose 2 := by
  rw [← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn (fun v => {u ∈ partners 𝔾 v | IsShared 𝔾 u}) ?_ ?_
  · intro v hv
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hv
    refine Finset.mem_coe.2 (Finset.mem_powersetCard.2 ⟨fun u hu => ?_, h3⟩)
    obtain ⟨u1, u2⟩ := Finset.mem_filter.1 hu
    have := S.pair (mem_par.1 u1)
    refine Finset.mem_filter.2 ⟨mem_Sh.2 u2, ?_⟩
    have h5 : kk 𝔾 v = zz 𝔾 v + mm 𝔾 v + qq 𝔾 v := rfl
    omega
  · intro v hv w hw h
    by_contra hne
    obtain ⟨-, -, -, h3⟩ := Finset.mem_filter.1 hv
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 h3
    have h' : ({u ∈ partners 𝔾 w | IsShared 𝔾 u} : Finset V) = {a, b} := by rw [← he]; exact h.symm
    have m1 : ∀ c, c = a ∨ c = b → (𝔾).Adj v c ∧ (𝔾).Adj w c := by
      intro c hc
      have hc' : c ∈ ({a, b} : Finset V) := by simpa using hc
      exact ⟨(mem_par.1 (Finset.mem_filter.1 (he ▸ hc')).1).1, (mem_par.1 (Finset.mem_filter.1 (h' ▸ hc')).1).1⟩
    exact (S.sq v w a b hne hab (m1 a (Or.inl rfl)).1 (m1 b (Or.inr rfl)).1 (m1 a (Or.inl rfl)).2
      (m1 b (Or.inr rfl)).2).elim

section
variable (S : Eleven x s)
include S

theorem gain_all {v : V} (hv : IsShared 𝔾 v) :
    (zz 𝔾 v = 0 → gain x v ≤ 23575) ∧ (zz 𝔾 v = 1 → gain x v ≤ 22925) ∧
    (zz 𝔾 v = 0 → qq 𝔾 v = 0 → gain x v ≤ 23030) ∧ (zz 𝔾 v = 1 → qq 𝔾 v = 0 → gain x v ≤ 12380) ∧
    (kk 𝔾 v ≤ 3 → gain x v ≤ 0) ∧ (kk 𝔾 v ≤ 2 → gain x v ≤ -45230) ∧
    (kk 𝔾 v ≤ 2 ∨ kk 𝔾 v ≤ 3 ∧ 0 < qq 𝔾 v → gain x v ≤ -41555) ∧
    (zz 𝔾 v = 1 → (kk 𝔾 v ≤ 2 ∨ kk 𝔾 v ≤ 3 ∧ 0 < qq 𝔾 v) → gain x v ≤ -82705) :=
  gainN_le _ _ _ (S.mate v hv) (qq_le v) (S.kk_centre hv)

theorem gain_top {v : V} (hv : IsShared 𝔾 v) : gain x v ≤ 23575 := by
  have g := gain_all S hv
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (S.mate v hv) with h | h
  exacts [g.1 h, (g.2.1 h).trans (by norm_num)]

/-- If all centres are saturated, no two of them form an extra pair. -/
theorem saturated_q (h : ∀ v, IsShared 𝔾 v → kk 𝔾 v = 4) {v : V} (hv : IsShared 𝔾 v) : qq 𝔾 v = 0 := by
  by_contra hq
  obtain ⟨c, hc⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hq)
  obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hc
  have := S.pair (mem_par.1 c1)
  have := h v hv
  have := h c c2
  omega

/-- The whole change. -/
theorem change {w : ℕ} (hw : (Sh 𝔾).card = w) (hw4 : w ≤ 4) {D : ℝ} (hD0 : 0 ≤ D)
    (h1 : lack 𝔾 = 0 → ∑ v ∈ Sh 𝔾, gain x v ≤ D)
    (h2 : (∀ v, IsShared 𝔾 v → kk 𝔾 v = 4) → 1 ≤ lack 𝔾 → w = 4 → ∑ v ∈ Sh 𝔾, gain x v - 88940 ≤ D) :
    ∑ v ∈ Sh 𝔾, gain x v + 5720 * ((mid 𝔾).card : ℝ) - 88940 * (lack 𝔾 : ℝ) ≤ D := by
  have l0 := Nat.cast_nonneg (α := ℝ) (lack 𝔾)
  have hm := mid_le S
  have hw' : (weak 𝔾).card ≤ w := hw ▸ Finset.card_filter_le _ _
  -- the sum, with a bound for the weak centres
  have hs : ∑ v ∈ Sh 𝔾, gain x v ≤ 23575 * w - 68805 * (weak 𝔾).card := by
    have : ∀ v ∈ Sh 𝔾, gain x v ≤ 23575 - (if kk 𝔾 v ≤ 2 then 68805 else 0) := by
      intro v hv
      have hv := mem_Sh.1 hv
      split_ifs with h
      · linarith [(gain_all S hv).2.2.2.2.2.1 h]
      · linarith [gain_top S hv]
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hw,
      weak]; ring
  have hw4' : (w : ℝ) ≤ 4 := by exact_mod_cast hw4
  by_cases hl : 2 ≤ (weak 𝔾).card
  · have h3 : (weak 𝔾).card ≤ 4 := hw'.trans hw4
    obtain ⟨n, hn⟩ : ∃ n, n = (weak 𝔾).card := ⟨_, rfl⟩
    rw [← hn] at hm hs hl h3
    have hc : 2 * n.choose 2 ≤ 3 * n := by interval_cases n <;> decide
    have hm' : 2 * ((mid 𝔾).card : ℝ) ≤ 3 * n := by exact_mod_cast (by omega : 2 * (mid 𝔾).card ≤ 3 * n)
    have hl' : (2 : ℝ) ≤ n := by exact_mod_cast hl
    linarith
  have h0 : (mid 𝔾).card = 0 := by
    have : (weak 𝔾).card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    omega
  rw [h0]
  by_cases hd : lack 𝔾 = 0
  · have := h1 hd; rw [hd]; push_cast; linarith
  have hd' : (1 : ℝ) ≤ lack 𝔾 := by exact_mod_cast Nat.pos_of_ne_zero hd
  by_cases ha : ∀ v, IsShared 𝔾 v → kk 𝔾 v = 4
  · by_cases h4 : w = 4
    · have := h2 ha (Nat.pos_of_ne_zero hd) h4; push_cast; linarith
    · have : (w : ℝ) ≤ 3 := by exact_mod_cast (by omega : w ≤ 3)
      have := Nat.cast_nonneg (α := ℝ) (weak 𝔾).card
      push_cast; linarith
  · push Not at ha
    obtain ⟨v, hv, hk⟩ := ha
    have h3 := Finset.sum_le_card_nsmul ((Sh 𝔾).erase v) (gain x) 23575 fun u hu =>
      gain_top S (mem_Sh.1 (Finset.mem_of_mem_erase hu))
    rw [Finset.card_erase_of_mem (mem_Sh.2 hv), hw, nsmul_eq_mul] at h3
    have h4 := (gain_all S hv).2.2.2.2.1 (by have := S.kk_centre hv; omega)
    rw [← Finset.add_sum_erase _ _ (mem_Sh.2 hv)]
    have : ((w - 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : w - 1 ≤ 3)
    push_cast at h3 ⊢; linarith

omit S in
theorem no_target (hd : lack 𝔾 = 0) (v w u : V) : ¬Eleven.Target x v w u := fun h => by have := h.lack; omega

/-- With four centres and `d = 0`, a saturated centre requires a loss. -/
theorem loss (hd : lack 𝔾 = 0) (hw : (Sh 𝔾).card = 4) {v : V} (hv : IsShared 𝔾 v) (hk : kk 𝔾 v = 4) :
    ∃ l, IsShared 𝔾 l ∧ (kk 𝔾 l ≤ 2 ∨ kk 𝔾 l ≤ 3 ∧ 0 < qq 𝔾 l) :=
  (S.lack_or_loser hw hv hk).resolve_left (by omega)

/-- No base with two centres, `d = 0`: at most one centre is saturated. -/
theorem zero_zero (hs : s = 0) (hd : lack 𝔾 = 0) : ∑ v ∈ Sh 𝔾, gain x v ≤ 23575 := by
  by_cases h : ∃ a, IsShared 𝔾 a ∧ kk 𝔾 a = 4
  · obtain ⟨a, ha, ka⟩ := h
    rw [← Finset.add_sum_erase _ _ (mem_Sh.2 ha)]
    have : ∑ v ∈ (Sh 𝔾).erase a, gain x v ≤ 0 := Finset.sum_nonpos fun v hv => by
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hv
      have h2 := mem_Sh.1 h2
      refine (gain_all S h2).2.2.2.2.1 ?_
      by_contra h3
      obtain ⟨u, hu⟩ := S.free_pair ha h2 h1.symm (S.zz_all_zero hs ha) (S.zz_all_zero hs h2) ka
        (by have := S.kk_centre h2; omega)
      exact no_target hd _ _ _ hu
    linarith [gain_top S ha]
  · push Not at h
    have : ∑ v ∈ Sh 𝔾, gain x v ≤ 0 := Finset.sum_nonpos fun v hv => by
      have hv := mem_Sh.1 hv
      refine (gain_all S hv).2.2.2.2.1 ?_
      have := S.kk_centre hv; have := h v hv; omega
    linarith

theorem one_all (hs : s = 2) (hw : (Sh 𝔾).card = 4) : ∀ v, IsShared 𝔾 v → zz 𝔾 v = 1 := by
  have h := S.sum_zz
  have h2 : ∑ v ∈ Sh 𝔾, zz 𝔾 v = ∑ v ∈ Sh 𝔾, 1 := by rw [h, hs, Finset.sum_const, hw]; rfl
  exact fun v hv => (Finset.sum_eq_sum_iff_of_le fun v hv => S.mate v (mem_Sh.1 hv)).1 h2 v (mem_Sh.2 hv)

/-- Four centres, two bases with two, `d = 0`. -/
theorem two_zero (hs : s = 2) (hw : (Sh 𝔾).card = 4) (hd : lack 𝔾 = 0) : ∑ v ∈ Sh 𝔾, gain x v ≤ 0 := by
  have one := one_all S hs hw
  by_cases hk : ∃ v, IsShared 𝔾 v ∧ kk 𝔾 v = 4
  · obtain ⟨v, hv, hk⟩ := hk
    obtain ⟨l, hl, h⟩ := loss S hd hw hv hk
    rw [← Finset.add_sum_erase _ _ (mem_Sh.2 hl)]
    have h2 := Finset.sum_le_card_nsmul ((Sh 𝔾).erase l) (gain x) 22925 fun u hu =>
      (gain_all S (mem_Sh.1 (Finset.mem_of_mem_erase hu))).2.1 (one u (mem_Sh.1 (Finset.mem_of_mem_erase hu)))
    rw [Finset.card_erase_of_mem (mem_Sh.2 hl), hw] at h2
    have := (gain_all S hl).2.2.2.2.2.2.2 (one l hl) h
    norm_num at h2; linarith
  · refine Finset.sum_nonpos fun v hv => ?_
    have hv := mem_Sh.1 hv
    refine (gain_all S hv).2.2.2.2.1 ?_
    have := S.kk_centre hv
    by_contra h
    exact hk ⟨v, hv, by omega⟩

/-- No base with two centres, four centres, `d = 0`. -/
theorem zero_four (hs : s = 0) (hw : (Sh 𝔾).card = 4) (hd : lack 𝔾 = 0) : ∑ v ∈ Sh 𝔾, gain x v ≤ 0 := by
  by_cases h : ∃ a, IsShared 𝔾 a ∧ kk 𝔾 a = 4
  · obtain ⟨a, ha, ka⟩ := h
    obtain ⟨l, hl, h⟩ := loss S hd hw ha ka
    have hla : l ≠ a := by rintro rfl; omega
    rw [← Finset.add_sum_erase _ _ (mem_Sh.2 ha), ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hla, mem_Sh.2 hl⟩)]
    have : ∑ v ∈ ((Sh 𝔾).erase a).erase l, gain x v ≤ 0 := Finset.sum_nonpos fun v hv => by
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 (Finset.mem_of_mem_erase hv)
      have h2 := mem_Sh.1 h2
      refine (gain_all S h2).2.2.2.2.1 ?_
      by_contra h3
      obtain ⟨u, hu⟩ := S.free_pair ha h2 h1.symm (S.zz_all_zero hs ha) (S.zz_all_zero hs h2) ka
        (by have := S.kk_centre h2; omega)
      exact no_target hd _ _ _ hu
    linarith [gain_top S ha, (gain_all S hl).2.2.2.2.2.2.1 h]
  · push Not at h
    refine Finset.sum_nonpos fun v hv => ?_
    have hv := mem_Sh.1 hv
    refine (gain_all S hv).2.2.2.2.1 ?_
    have := S.kk_centre hv; have := h v hv; omega

/-- Three centres, one base with two. -/
theorem three_zero (hs : s = 1) (hw : (Sh 𝔾).card = 3) (hd : lack 𝔾 = 0) : ∑ v ∈ Sh 𝔾, gain x v ≤ 24760 := by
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
  have ka := S.kk_centre sa
  have kc := S.kk_centre sc
  have ke := S.kk_centre se
  have cr : kk 𝔾 a = 4 → (kk 𝔾 c = 4 → gain x e ≤ -82705) ∧ (kk 𝔾 e = 4 → gain x c ≤ -82705) := by
    refine fun hk => ⟨fun h => ?_, fun h => ?_⟩
    · rcases S.cross sa sc hac za hk h mc with ⟨u, hu⟩ | h'
      exacts [absurd hu (no_target hd _ _ _), ge.2.2.2.2.2.2.2 ze (Or.inr h')]
    · rcases S.cross sa se hae za hk h me with ⟨u, hu⟩ | h'
      exacts [absurd hu (no_target hd _ _ _), gc.2.2.2.2.2.2.2 zc (Or.inr h')]
  have a0 : kk 𝔾 a ≠ 4 → gain x a ≤ 0 := fun h => ga.2.2.2.2.1 (by omega)
  have c0 : kk 𝔾 c ≠ 4 → gain x c ≤ 0 := fun h => gc.2.2.2.2.1 (by omega)
  have e0 : kk 𝔾 e ≠ 4 → gain x e ≤ 0 := fun h => ge.2.2.2.2.1 (by omega)
  by_cases h1 : kk 𝔾 a = 4
  · obtain ⟨r1, r2⟩ := cr h1
    by_cases h2 : kk 𝔾 c = 4
    · linarith [r1 h2]
    · by_cases h3 : kk 𝔾 e = 4
      · linarith [r2 h3]
      · linarith [c0 h2, e0 h3]
  · have a2 := a0 h1
    by_cases h2 : kk 𝔾 c = 4
    · by_cases h3 : kk 𝔾 e = 4
      · -- both saturated: `q = 0` at both, or `a` has a loss
        have hq : ∀ v, IsShared 𝔾 v → v = c ∨ v = e → qq 𝔾 v = 0 ∨ gain x a ≤ -41555 := by
          intro v sv hv
          by_contra hcon
          push Not at hcon
          obtain ⟨h4, h5⟩ := hcon
          obtain ⟨u, hu⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h4)
          obtain ⟨u1, u2⟩ := Finset.mem_filter.1 hu
          have hp := mem_par.1 u1
          have hk := S.pair hp
          have hkv : kk 𝔾 v = 4 := by rcases hv with rfl | rfl <;> assumption
          have hu' : u = a := by
            have h6 : u ≠ c := by rintro rfl; omega
            have h7 : u ≠ e := by rintro rfl; omega
            have : u ∈ ((Sh 𝔾).erase c).erase e := Finset.mem_erase.2 ⟨h7, Finset.mem_erase.2 ⟨h6, mem_Sh.2 u2⟩⟩
            rw [ha] at this; simpa using this
          subst hu'
          exact absurd (ga.2.2.2.2.2.2.1 (Or.inr ⟨by omega, Eleven.qq_pos (partner_symm hp) sv⟩)) (not_le.2 h5)
        rcases hq c sc (Or.inl rfl) with q1 | q1
        · rcases hq e se (Or.inr rfl) with q2 | q2
          · linarith [gc.2.2.2.1 zc q1, ge.2.2.2.1 ze q2]
          · linarith
        · linarith
      · linarith [e0 h3]
    · linarith [c0 h2]

/-- Four centres, one base with two. -/
theorem one_zero (hs : s = 1) (hw : (Sh 𝔾).card = 4) (hd : lack 𝔾 = 0) : ∑ v ∈ Sh 𝔾, gain x v ≤ 4295 := by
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
  have a0 : kk 𝔾 a ≠ 4 → gain x a ≤ 0 := fun h => ga.2.2.2.2.1 (by omega)
  have b0 : kk 𝔾 b ≠ 4 → gain x b ≤ 0 := fun h => gb.2.2.2.2.1 (by omega)
  have c0 : kk 𝔾 c ≠ 4 → gain x c ≤ 0 := fun h => gc.2.2.2.2.1 (by omega)
  have e0 : kk 𝔾 e ≠ 4 → gain x e ≤ 0 := fun h => ge.2.2.2.2.1 (by omega)
  have nt := no_target (x := x) hd
  -- a gain requires a loss
  have loss : ∀ v, IsShared 𝔾 v → kk 𝔾 v = 4 → gain x a ≤ -41555 ∨ gain x b ≤ -41555 ∨ gain x c ≤ -41555 ∨
      gain x e ≤ -41555 := by
    intro v hv hk
    · obtain ⟨l, hl', h⟩ := MarkedComparisons.loss S hd hw hv hk
      have := (gain_all S hl').2.2.2.2.2.2.1 h
      rcases all l hl' with h | h | h | h <;> rw [h] at this
      exacts [Or.inl this, Or.inr (Or.inl this), Or.inr (Or.inr (Or.inl this)), Or.inr (Or.inr (Or.inr this))]
  have cr : ∀ v, IsShared 𝔾 v → zz 𝔾 v = 0 → v ≠ c → v ≠ e → kk 𝔾 v = 4 →
      (kk 𝔾 c = 4 → gain x e ≤ -82705) ∧ (kk 𝔾 e = 4 → gain x c ≤ -82705) := by
    intro v hv zv h1 h2 hk
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases S.cross hv sc h1 zv hk h mc with ⟨u, hu⟩ | h'
      exacts [absurd hu (nt _ _ _), ge.2.2.2.2.2.2.2 ze (Or.inr h')]
    · rcases S.cross hv se h2 zv hk h me with ⟨u, hu⟩ | h'
      exacts [absurd hu (nt _ _ _), gc.2.2.2.2.2.2.2 zc (Or.inr h')]
  have one : ∀ p q : ℝ, p ≤ 23575 → q ≤ 0 → (kk 𝔾 c = 4 → gain x e ≤ -82705) → (kk 𝔾 e = 4 → gain x c ≤ -82705) →
      (p ≤ -41555 ∨ q ≤ -41555 ∨ gain x c ≤ -41555 ∨ gain x e ≤ -41555) →
      gain x c + (gain x e + (p + q)) ≤ 4295 := by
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
      · have h5 : gain x a ≤ -41555 ∨ gain x b ≤ -41555 ∨ gain x c ≤ -41555 ∨ gain x e ≤ -41555 :=
          h3.elim (loss c sc) (loss e se)
        rcases h5 with h | h | h | h <;> linarith
      · push Not at h3
        linarith [c0 h3.1, e0 h3.2]

end

/-- **The theorem of 042c, from the local bounds of section 2.** -/
theorem extraPairs (H : LocalBounds) : ExtraPairs := by
  intro V _ x s S
  obtain ⟨n1, n2⟩ := counts S.flat
  rw [S.eleven] at n2
  have hz : ∑ v ∈ Sh (orthGraph x), (zz (orthGraph x) v : ℝ) = 2 * s := by exact_mod_cast S.sum_zz
  have key : ∀ {r w : ℕ}, numPrivate (orthGraph x) = r → (Sh (orthGraph x)).card = w → ∀ {n : ℕ}
      (_ : numExtra (orthGraph x) ≤ n) (D : ℝ),
      ∑ v ∈ Sh (orthGraph x), gain x v + 5720 * ((mid (orthGraph x)).card : ℝ) - 88940 * (lack (orthGraph x) : ℝ) ≤ D →
      (10 : ℝ) ^ 7 ≤ r * 289060 + 44920 * (2 * (n : ℝ) - 2 * r)
        + 15850 * (55 - w - n) + 86625 + D + (361490 * w + 40595 * (2 * s)) := by
    intro r w hr hw n hn D hD
    have h := total_count S H hr hw
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hz, Finset.sum_const, nsmul_eq_mul, hw] at h
    have hn' : (numExtra (orthGraph x) : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsh : numShared (orthGraph x) = (Sh (orthGraph x)).card := rfl
  refine ⟨fun hV => ?_, fun hV => ?_⟩
  · have hr : numPrivate (orthGraph x) = 25 := by omega
    have hw : (Sh (orthGraph x)).card = 4 := by omega
    have four : ∀ {B : ℝ}, (∀ v ∈ Sh (orthGraph x), gain x v ≤ B) → ∑ v ∈ Sh (orthGraph x), gain x v ≤ 4 * B := by
      intro B h
      have := Finset.sum_le_card_nsmul _ _ _ h
      rwa [hw, nsmul_eq_mul, Nat.cast_ofNat] at this
    have top : (∀ v, IsShared (orthGraph x) v → kk (orthGraph x) v = 4) →
        ∑ v ∈ Sh (orthGraph x), gain x v ≤ 4 * 23030 := fun h => four fun v hv => by
      have hv := mem_Sh.1 hv
      have g := gain_all S hv
      have q := saturated_q S h hv
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (S.mate v hv) with h | h
      exacts [g.2.2.1 h q, (g.2.2.2.1 h q).trans (by norm_num)]
    refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩ <;> by_contra hn
    · have := key hr hw (n := 36) (by omega) 14000 (change S hw le_rfl (by norm_num) (fun hd => (zero_four S hs hw hd).trans (by norm_num))
        fun h _ _ => by linarith [top h])
      subst hs; norm_num at this
    · have := key hr hw (n := 35) (by omega) 4295 (change S hw le_rfl (by norm_num) (one_zero S hs hw)
        fun h _ _ => by linarith [top h])
      subst hs; norm_num at this
    · have := key hr hw (n := 34) (by omega) 0 (change S hw le_rfl le_rfl (two_zero S hs hw)
        fun h _ _ => by
          have := four (B := 12380) fun v hv => (gain_all S (mem_Sh.1 hv)).2.2.2.1 (one_all S hs hw v (mem_Sh.1 hv))
            (saturated_q S h (mem_Sh.1 hv))
          linarith)
      subst hs; norm_num at this
  · have hr : numPrivate (orthGraph x) = 27 := by omega
    have hw : (Sh (orthGraph x)).card = 3 := by omega
    refine ⟨fun hs => ?_, fun hs => ?_⟩ <;> by_contra hn
    · have := key hr hw (n := 35) (by omega) 23575 (change S hw (by norm_num) (by norm_num) (zero_zero S hs)
        fun _ _ h => by omega)
      subst hs; norm_num at this
    · have := key hr hw (n := 34) (by omega) 24760 (change S hw (by norm_num) (by norm_num) (three_zero S hs hw)
        fun _ _ h => by omega)
      subst hs; norm_num at this

end MarkedComparisons
