import CentreDegrees.Slack

/-!
# The count with treated wings, all centres with `k ≥ 3`  (math-model 026e, "Using the wing angles")

As in 026d (library `WeightedWinners`): a *high* wing has three extra neighbours, two of them in one quarter are
omitted, and the wing is treated if both have two extra neighbours.
-/

open Classical TriangleRules

namespace CentreDegrees

open EndPrices WeightedWinners
open ThreeLoose (numExtra)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E}

/-- All centres have `k ≥ 3`, and a private ray with fewer than two extra neighbours has one, a centre. -/
structure Cond (G : SimpleGraph V) : Prop where
  low : ∀ v, IsShared G v → 3 ≤ kk G v
  dfc : ∀ v, ¬IsShared G v → mm G v < 2 → mm G v = 1 ∧ qq G v = 1

section
variable (S : Sys G x)
include S

/-- **A pair of centres**, joined or not. -/
lemma pair_key {Om : V → V → Prop} (hO : ∀ v z, Om v z → ¬IsShared G z) {L : ℝ} (L0 : 177 ≤ L) (L1 : L ≤ 333)
    {X Y : V} (hX : IsShared G X) (hY : IsShared G Y) (hne : X ≠ Y) :
    L * ((RR G X Y).card - 2 + 2 * ((if G.Adj X Y then 1 else 0 : ℕ) : ℝ)) +
      333 * ((Arr G X Y).card + (Arr G Y X).card) - 176 * ((om G Om X Y : ℝ) + om G Om Y X) ≤
      1000 * (TT G x Om X Y + TT G x Om Y X) := by
  obtain ⟨w, u, H⟩ := WeightedWinners.Sys.two S hX hY hne
  have t0 : 0 ≤ TT G x Om X Y + TT G x Om Y X := add_nonneg (TT_nonneg _ _) (TT_nonneg _ _)
  split_ifs with h
  · have r0 : (RR G X Y).card = 0 := by
      refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun z hz => ?_)
      obtain ⟨h1, h2, h3⟩ := mem_RR.1 (show (z.1, z.2) ∈ RR G X Y from hz)
      obtain ⟨i, j, e1⟩ := (H.bX.mem _).1 h1
      obtain ⟨k, l, e2⟩ := (H.bY.mem _).1 h2
      rw [e1, e2] at h3
      exact H.joined' h h3.1
    have r1 : (Arr G X Y).card = 0 := by
      refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun z hz => ?_)
      obtain ⟨h1, h3⟩ := Finset.mem_filter.1 hz
      obtain ⟨i, j, rfl⟩ := (H.bX.mem _).1 h1
      exact H.swap.joined h.symm h3.1.symm
    have r2 : (Arr G Y X).card = 0 := by
      refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun z hz => ?_)
      obtain ⟨h1, h3⟩ := Finset.mem_filter.1 hz
      obtain ⟨i, j, rfl⟩ := (H.bY.mem _).1 h1
      exact H.joined h h3.1.symm
    rw [r0, r1, r2]
    have o1 : (0:ℝ) ≤ om G Om X Y := Nat.cast_nonneg _
    have o2 : (0:ℝ) ≤ om G Om Y X := Nat.cast_nonneg _
    push_cast; linarith
  · have := pair_gain S.emb H hO hX hY L0 L1
    push_cast at this ⊢; linarith

variable (C : Cond G)
include C

/-- A wing has at most three extra neighbours; with three they are all private. -/
lemma wing_deg {v : V} (hv : Wing G v) : mm G v ≤ 2 ∨ (mm G v = 3 ∧ qq G v = 0) := by
  have hz := hv.2
  have big : 3 ≤ mm G v → qq G v = 0 := fun h => by
    by_contra q
    obtain ⟨u, hu⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero q)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    have := WeightedWinners.Bows.pair S (mem_partners.1 h1)
    have := C.low u h2
    unfold kk at *; omega
  rcases Nat.lt_or_ge (mm G v) 3 with h | h
  · left; omega
  rcases Nat.lt_or_ge (mm G v) 4 with h' | h'
  · exact Or.inr ⟨by omega, big h⟩
  exfalso
  have q := big h
  have := WeightedWinners.Bows.loose_le S v
  rw [Finset.filter_true_of_mem] at this
  · unfold mm at h'; omega
  · intro u hu
    have hs : ¬IsShared G u := fun hs => by
      have := Finset.card_eq_zero.1 q
      exact absurd (Finset.mem_filter.2 ⟨hu, hs⟩) (by rw [this]; simp)
    have := WeightedWinners.Bows.pair S (mem_partners.1 hu)
    have d := C.dfc u hs
    refine ⟨hs, ?_⟩
    unfold kk at *; omega

/-- The extra neighbours of a high wing: private, two or three extra neighbours, two if they are wings. -/
lemma high_partner {v u : V} (hv : Wing G v) (h3 : mm G v = 3) (h : Partner G v u) :
    ¬IsShared G u ∧ 2 ≤ mm G u ∧ mm G u ≤ 3 ∧ (Wing G u → mm G u = 2) := by
  have q : qq G v = 0 := by
    rcases wing_deg S C hv with h | h
    · omega
    · exact h.2
  have hs : ¬IsShared G u := fun hs => by
    exact absurd (Finset.mem_filter.2 ⟨mem_partners.2 h, hs⟩) (by rw [Finset.card_eq_zero.1 q]; simp)
  have k := WeightedWinners.Bows.pair S h
  have hz := hv.2
  have l : 2 ≤ mm G u := by
    by_contra hn
    obtain ⟨d1, d2⟩ := C.dfc u hs (by omega)
    obtain ⟨z, hz⟩ := Finset.card_pos.1 (show 0 < qq G u by omega)
    obtain ⟨z1, z2⟩ := Finset.mem_filter.1 hz
    have := Bows.uniq_partner S d1 (partner_symm h) (mem_partners.1 z1)
    subst this
    exact hv.1 z2
  refine ⟨hs, l, by unfold kk at k; omega, fun hu => ?_⟩
  have := hu.2
  unfold kk at k; omega

variable {Om Tr : V → V → Prop} (P : Plan G x Om Tr)
include P

lemma om_partner {v z : V} (h : Om v z) : Wing G v ∧ mm G v = 3 ∧ Partner G v z := by
  obtain ⟨h1, h2⟩ := P.only v z h
  obtain ⟨u₁, u₂, u₃, ⟨hp, -⟩, ho, -⟩ := P.high v h1 h2
  refine ⟨h1, h2, mem_partners.1 ?_⟩
  rw [hp]; rcases (ho z).1 h with rfl | rfl <;> simp

lemma om_private {v z : V} (h : Om v z) : ¬IsShared G z := by
  obtain ⟨a, b, c⟩ := om_partner S C P h
  exact (high_partner S C a b c).1

lemma isTreat : IsTreat G x Tr := by
  intro v w h
  obtain ⟨h1, h2⟩ := P.only v w (P.sub v w h)
  obtain ⟨u₁, u₂, u₃, htr, ho, ht⟩ := P.high v h1 h2
  have q : qq G v = 0 := by
    rcases wing_deg S C h1 with h | h
    · omega
    · exact h.2
  obtain ⟨-, m1, m2⟩ := (ht w).1 h
  exact ⟨h1.1, q, u₁, u₂, u₃, htr, fun z => by rw [ht z, ho z]; simp [m1, m2], m1, m2⟩

/-- **The cost of a wing**, with its gains. -/
lemma cost_wing {X v : V} (hX : IsShared G X) (hv : v ∈ mates G X) :
    cost G x Tr v ≤ bnd G Tr v - 58800 * ∑ u ∈ partners G v, gain x Om X v u := by
  have hT := isTreat S C P
  have hW := WeightedWinners.Sys.wing_of S hX hv
  rcases wing_deg S C hW with m2 | ⟨m3, q0⟩
  · exact cost_low S hT hX hv m2 fun u hu => by have := (P.only v u hu).2; omega
  obtain ⟨had, t, ht, hXt, hvt⟩ := mem_mates.1 hv
  obtain ⟨u₁, u₂, u₃, htr, ho, htt⟩ := P.high v hW m3
  have jq := Bows.j_le S v
  have c0 : chosenBy G Tr v = 0 := by
    refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun u hu => ?_)
    have := hT.two (Finset.mem_filter.1 hu).2; omega
  have e : ∑ u ∈ partners G v, gain x Om X v u = Fd (x u₃) (x X) := by
    obtain ⟨hp, n1, n2, n3, -⟩ := htr
    rw [hp, Finset.sum_insert (by simp [n1, n2]), Finset.sum_pair n3]
    unfold gain
    rw [if_pos ((ho u₁).2 (Or.inl rfl)), if_pos ((ho u₂).2 (Or.inr rfl)), if_neg fun h => ?_]
    · ring
    · rcases (ho u₃).1 h with h | h
      · exact n2 h.symm
      · exact n3 h.symm
  unfold bnd
  rw [e, m3, c0, show j7 G v = 0 by omega, show j4 G v = 0 by omega]
  by_cases h : mm G u₁ = 2 ∧ mm G u₂ = 2
  · have hd : ∀ z, Tr v z ↔ z = u₁ ∨ z = u₂ := fun z => by rw [htt z, ho z]; simp [h.1, h.2]
    have c := Bows.cost_treated S hT hW.1 ht hvt hXt had.ne htr q0 hd
    rw [if_pos ⟨u₁, (hd u₁).2 (Or.inl rfl)⟩]
    norm_num; linarith
  · have nt : ¬Treated Tr v := fun ⟨z, hz⟩ => h ((htt z).1 hz).2
    have c := Bows.cost_three S hT hW.1 ht hvt hXt had.ne htr m3 q0 nt
    rw [if_neg nt]
    norm_num; linarith

lemma chosen_total : ∑ v with ¬IsShared G v, chosenBy G Tr v = 2 * ({v ∈ Wn G | Treated Tr v}).card := by
  have hT := isTreat S C P
  have e1 : ∑ v with ¬IsShared G v, chosenBy G Tr v = ∑ v, ∑ u, if Tr u v then 1 else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.card_filter]
    by_cases h : IsShared G v
    · rw [if_neg (by simpa using h)]
      symm; rw [Finset.card_eq_zero]
      exact Finset.eq_empty_of_forall_notMem fun u hu => (hT.not_shared (Finset.mem_filter.1 hu).2).2 h
    · rw [if_pos h]
      unfold chosenBy; congr 1; ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_partners]
      exact ⟨fun h => h.2, fun h => ⟨partner_symm (hT.partner h), h⟩⟩
  rw [e1, Finset.sum_comm, Finset.card_filter, Finset.mul_sum]
  unfold Wn
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.card_filter]
  split_ifs with hw ht
  · obtain ⟨z, hz⟩ := ht
    obtain ⟨-, -, a, b, c, h1, h2, -⟩ := hT v z hz
    have : (Finset.univ.filter fun u => Tr v u) = {a, b} := by ext u; simp [h2]
    rw [this, Finset.card_pair h1.2.1, mul_one]
  · rw [mul_zero, Finset.card_eq_zero]
    exact Finset.eq_empty_of_forall_notMem fun u hu => ht ⟨u, (Finset.mem_filter.1 hu).2⟩
  · rw [Finset.card_eq_zero]
    exact Finset.eq_empty_of_forall_notMem fun u hu => hw (P.only v u (P.sub v u (Finset.mem_filter.1 hu).2)).1

/-- **The gains and `0.1957` for each treated wing are paid by the slack.** -/
theorem slack_plan : 2 * 10 ^ 7 + 117600 * ∑ p ∈ (Cn G).offDiag, TT G x Om p.1 p.2 +
    23013 * (({v ∈ Wn G | Treated Tr v}).card : ℝ) ≤ (rhs G : ℝ) := by
  have h := slack S (isTreat S C P) (Om := Om) fun X v hX hv => cost_wing S C P hX hv
  have e : ({v | ¬IsShared G v ∧ Treated Tr v} : Finset V) = {v ∈ Wn G | Treated Tr v} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Wn]
    refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    obtain ⟨z, hz⟩ := h.2
    exact (P.only v z (P.sub v z hz)).1
  rw [chosen_total S C P, e] at h
  push_cast at h
  linarith

/-- Omitted ends of WW: one at each high wing, two if it is treated. -/
lemma om_count : ∑ p ∈ (Cn G).offDiag, om G Om p.1 p.2 ≤
    ({v ∈ Wn G | mm G v = 3}).card + ({v ∈ Wn G | Treated Tr v}).card := by
  refine (WeightedWinners.Sys.om_le S Om).trans ?_
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v hv => ?_
  by_cases h3 : mm G v = 3
  · obtain ⟨u₁, u₂, u₃, htr, ho, htt⟩ := P.high v (mem_Wn.1 hv) h3
    rw [if_pos h3]
    have s2 : (Finset.univ.filter fun u => Wing G u ∧ Om v u) ⊆ ({u₁, u₂} : Finset V) := fun u hu => by
      have := (ho u).1 (Finset.mem_filter.1 hu).2.2
      simpa using this
    have w2 : ∀ u, Wing G u → Om v u → mm G u = 2 := fun u h1 h2 =>
      (high_partner S C (mem_Wn.1 hv) h3 (om_partner S C P h2).2.2).2.2.2 h1
    by_cases hT : Treated Tr v
    · rw [if_pos hT]; exact (Finset.card_le_card s2).trans Finset.card_le_two
    · rw [if_neg hT]
      by_contra hn
      push Not at hn
      have e := Finset.eq_of_subset_of_card_le s2 (Finset.card_le_two.trans hn)
      have o1 := (ho u₁).2 (Or.inl rfl)
      have o2 := (ho u₂).2 (Or.inr rfl)
      have z1 : u₁ ∈ (Finset.univ.filter fun u => Wing G u ∧ Om v u) := by rw [e]; simp
      have z2 : u₂ ∈ (Finset.univ.filter fun u => Wing G u ∧ Om v u) := by rw [e]; simp
      exact hT ⟨u₁, (htt u₁).2 ⟨o1, w2 _ (Finset.mem_filter.1 z1).2.1 o1, w2 _ (Finset.mem_filter.1 z2).2.1 o2⟩⟩
  · have : (Finset.univ.filter fun u => Wing G u ∧ Om v u) = ∅ := Finset.eq_empty_of_forall_notMem fun u hu =>
      h3 (P.only v u (Finset.mem_filter.1 hu).2.2).2
    rw [this]; exact Nat.zero_le _

/-- Without a treated wing each high wing has a loose extra neighbour with three extra neighbours. -/
lemma untreated (h0 : ({v ∈ Wn G | Treated Tr v}).card = 0) :
    ({v ∈ Wn G | mm G v = 3}).card ≤ 3 * ({u ∈ Ln G | mm G u = 3}).card := by
  have key : ∀ v ∈ ({v ∈ Wn G | mm G v = 3}), ∃ u ∈ ({u ∈ Ln G | mm G u = 3}), v ∈ partners G u := fun v hv => by
    obtain ⟨hv, h3⟩ := Finset.mem_filter.1 hv
    have hW := mem_Wn.1 hv
    obtain ⟨u₁, u₂, u₃, htr, ho, htt⟩ := P.high v hW h3
    have o1 := (ho u₁).2 (Or.inl rfl)
    have o2 := (ho u₂).2 (Or.inr rfl)
    have : ∃ u, Om v u ∧ mm G u ≠ 2 := by
      by_contra hn
      push Not at hn
      have : v ∈ ({v ∈ Wn G | Treated Tr v} : Finset V) :=
        Finset.mem_filter.2 ⟨hv, u₁, (htt u₁).2 ⟨o1, hn _ o1, hn _ o2⟩⟩
      rw [Finset.card_eq_zero.1 h0] at this; simp at this
    obtain ⟨u, hu, m2⟩ := this
    have p := (om_partner S C P hu).2.2
    obtain ⟨a, b, c, d⟩ := high_partner S C hW h3 p
    have z := WeightedWinners.Bows.zz_private S a
    refine ⟨u, Finset.mem_filter.2 ⟨mem_Ln.2 ⟨a, ?_⟩, by omega⟩, mem_partners.2 (partner_symm p)⟩
    by_contra hz
    exact m2 (d ⟨a, by omega⟩)
  refine (Finset.card_le_card fun v hv => ?_).trans ((Finset.card_biUnion_le (s := {u ∈ Ln G | mm G u = 3})
    (t := partners G)).trans ?_)
  · obtain ⟨u, h1, h2⟩ := key v hv
    exact Finset.mem_biUnion.2 ⟨u, h1, h2⟩
  · refine (Finset.sum_le_card_nsmul _ _ 3 fun u hu => le_of_eq (Finset.mem_filter.1 hu).2).trans (le_of_eq ?_)
    rw [smul_eq_mul, mul_comm]

omit P in
/-- **The equations of the ends**: `WC, WW, WL, CL` ends, `l` pairs of loose rays, `p` high wings, `y` loose rays with
three extra neighbours, `f`, `g` the deficiency of the wings and of the loose rays. -/
lemma ends : ∃ WC WW WL CL l f g p y : ℕ, p = ({v ∈ Wn G | mm G v = 3}).card ∧ y = ({u ∈ Ln G | mm G u = 3}).card ∧
    WC = ∑ v ∈ Wn G, qq G v ∧ WC = ∑ v ∈ Cn G, nb G (Wing G) v ∧ WW = ∑ v ∈ Wn G, nb G (Wing G) v ∧
    f = ∑ v ∈ Wn G, (2 - mm G v) ∧ f + g = lack G ∧
    WC + WW + WL + f = 32 + p ∧ 18 + y ≤ CL + WL + 2 * l + g ∧ ∑ v ∈ Cn G, mm G v = twoCC G + WC + CL ∧
    WL + 2 * CL ≤ 24 ∧ (WC + WW + WL) + (CL + WL + 2 * l) + ∑ v ∈ Cn G, mm G v = 2 * numExtra G := by
  obtain ⟨l, hl⟩ := even_ends (G := G) (Lo G)
  have three := WeightedWinners.Sys.mm_three S
  have sW : ∑ v ∈ Wn G, mm G v = ∑ v ∈ Wn G, qq G v + ∑ v ∈ Wn G, nb G (Wing G) v + ∑ v ∈ Wn G, nb G (Lo G) v := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => three v
  have sL : ∑ v ∈ Ln G, mm G v = ∑ v ∈ Ln G, qq G v + ∑ v ∈ Ln G, nb G (Wing G) v + ∑ v ∈ Ln G, nb G (Lo G) v := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => three v
  have sC : ∑ v ∈ Cn G, mm G v = ∑ v ∈ Cn G, qq G v + ∑ v ∈ Cn G, nb G (Wing G) v + ∑ v ∈ Cn G, nb G (Lo G) v := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => three v
  have y1 : ∑ v ∈ Ln G, qq G v = ∑ v ∈ Cn G, nb G (Lo G) v := sum_ends (G := G) (Lo G) (IsShared G)
  have y2 : ∑ v ∈ Wn G, qq G v = ∑ v ∈ Cn G, nb G (Wing G) v := sum_ends (G := G) (Wing G) (IsShared G)
  have y3 : ∑ v ∈ Ln G, nb G (Wing G) v = ∑ v ∈ Wn G, nb G (Lo G) v := sum_ends (G := G) (Lo G) (Wing G)
  have y4 : ∑ v ∈ Ln G, nb G (Lo G) v = 2 * l := hl
  have y5 : ∑ v ∈ Cn G, qq G v = twoCC G := rfl
  have lt := WeightedWinners.Sys.loose_total S
  have fg : lack G = ∑ v ∈ Wn G, (2 - mm G v) + ∑ v ∈ Ln G, (2 - mm G v) := WeightedWinners.Sys.sum_private S _
  have tot := WeightedWinners.Bows.sum_mm_split S
  rw [WeightedWinners.Sys.sum_private S] at tot
  have tot : ∑ v ∈ Cn G, mm G v + (∑ v ∈ Wn G, mm G v + ∑ v ∈ Ln G, mm G v) = 2 * numExtra G := tot
  have mW : ∑ v ∈ Wn G, mm G v + ∑ v ∈ Wn G, (2 - mm G v) = 32 + ({v ∈ Wn G | mm G v = 3}).card := by
    rw [Finset.card_filter, show 32 = ∑ v ∈ Wn G, 2 by rw [Finset.sum_const, WeightedWinners.Sys.card_W S]; rfl,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    rcases wing_deg S C (mem_Wn.1 hv) with h | h
    · rw [if_neg (by omega)]; omega
    · rw [h.1]; rfl
  have mL : 18 + ({u ∈ Ln G | mm G u = 3}).card ≤ ∑ v ∈ Ln G, mm G v + ∑ v ∈ Ln G, (2 - mm G v) := by
    rw [Finset.card_filter, show 18 = ∑ v ∈ Ln G, 2 by rw [Finset.sum_const, WeightedWinners.Sys.card_L S]; rfl,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    split_ifs <;> omega
  exact ⟨_, _, ∑ v ∈ Wn G, nb G (Lo G) v, ∑ v ∈ Cn G, nb G (Lo G) v, l, _, ∑ v ∈ Ln G, (2 - mm G v), _, _, rfl, rfl,
    rfl, y2, rfl, rfl, fg.symm, by omega, by omega, by omega, by omega, by omega⟩

end

end CentreDegrees
