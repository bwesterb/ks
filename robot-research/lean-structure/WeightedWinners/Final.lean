import WeightedWinners.Sums

/-!
# There are not exactly 33 extra right angles  (math-model 026d)

`E = 33`.  A *high* wing has three extra neighbours, the other wings have two.  At a high wing two extra
neighbours in one quarter are *omitted*; the wing is *treated* if both have only two extra neighbours.
-/

open Classical TriangleRules

namespace WeightedWinners

open EndPrices
open ThreeLoose (numExtra)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E}

/-- What the count of 026 leaves at 33. -/
structure Tight (G : SimpleGraph V) (b : ℕ) : Prop where
  priv : ∀ v, ¬IsShared G v → 2 ≤ mm G v
  low : ∀ v, IsShared G v → 3 ≤ kk G v
  deg : ∑ v with IsShared G v, mm G v = 12 - b
  q : ∑ v ∈ Cn G, qq G v = 2 * b
  cases : (b = 0 ∧ nS G (Prot G) = 4 ∧ nS G (fun v => mm G v = 2) = 0 ∧ nS G (fun v => mm G v = 3 ∧ ¬Prot G v) = 0) ∨
    (b = 1 ∧ nS G (Prot G) = 2 ∧ nS G (fun v => mm G v = 2) = 1 ∧ nS G (fun v => mm G v = 3 ∧ ¬Prot G v) = 1)
  one : nS G (fun v => mm G v = 1) = 0
  four : nS G (fun v => mm G v = 4) = 0

/-- The choices at the high wings. -/
structure Plan (G : SimpleGraph V) (x : V → E) (Om Tr : V → V → Prop) : Prop where
  high : ∀ v, Wing G v → mm G v = 3 → ∃ u₁ u₂ u₃, Trip G x v u₁ u₂ u₃ ∧ (∀ z, Om v z ↔ z = u₁ ∨ z = u₂) ∧
    ∀ z, Tr v z ↔ Om v z ∧ mm G u₁ = 2 ∧ mm G u₂ = 2
  only : ∀ v z, Om v z → Wing G v ∧ mm G v = 3
  sub : ∀ v z, Tr v z → Om v z

namespace Sys
variable (S : Sys G x)
include S

lemma exists_plan : ∃ Om Tr, Plan G x Om Tr := by
  choose! a b c h using fun v (h : Wing G v ∧ mm G v = 3) => S.exists_trip h.2
  refine ⟨fun v z => (Wing G v ∧ mm G v = 3) ∧ (z = a v ∨ z = b v),
    fun v z => ((Wing G v ∧ mm G v = 3) ∧ (z = a v ∨ z = b v)) ∧ mm G (a v) = 2 ∧ mm G (b v) = 2, ?_, ?_, ?_⟩
  · intro v h1 h2
    exact ⟨a v, b v, c v, h v ⟨h1, h2⟩, fun z => by simp [h1, h2], fun z => Iff.rfl⟩
  · exact fun v z h => h.1
  · exact fun v z h => h.1

lemma tight (h33 : numExtra G = 33) : ∃ b, Tight G b := by
  obtain ⟨-, h⟩ := S.thirtyThree
  obtain ⟨hp, h⟩ := h h33
  obtain ⟨a1, a2, -, -⟩ := S.shared_counts
  have sq : ∀ v, IsShared G v → qq G v = 0 ∨ ¬Prot G v := fun v _ => by
    by_cases h : Prot G v
    · exact Or.inl h.2.2
    · exact Or.inr h
  have none : ∀ {P : V → Prop}, nS G P = 0 → ∀ v, IsShared G v → ¬P v := fun {P} h v hv hP => by
    rw [nS_card] at h
    have m : v ∈ Finset.univ.filter fun v => IsShared G v ∧ P v := Finset.mem_filter.2 ⟨Finset.mem_univ v, hv, hP⟩
    rw [Finset.card_eq_zero.1 h] at m
    simp at m
  have k4 := fun v (hv : IsShared G v) => S.kk_shared hv
  rcases h with h | ⟨h1, h2, h3⟩
  · have n0 : nS G (fun v => mm G v = 0) = 0 := by omega
    have n1 : nS G (fun v => mm G v = 1) = 0 := by omega
    have n2 : nS G (fun v => mm G v = 2) = 0 := by omega
    have n3 : nS G (fun v => mm G v = 3 ∧ ¬Prot G v) = 0 := by omega
    have n4 : nS G (fun v => mm G v = 4) = 0 := by omega
    have pr : ∀ v, IsShared G v → Prot G v := fun v hv => by
      have := none n0 v hv; have := none n1 v hv; have := none n2 v hv; have := none n4 v hv
      have h3 := none n3 v hv
      have := k4 v hv
      by_contra hn
      exact h3 ⟨by unfold kk at *; omega, hn⟩
    refine ⟨0, hp, fun v hv => ?_, by rw [a2]; omega, ?_, Or.inl ⟨rfl, h, n2, n3⟩, n1, n4⟩
    · have := (pr v hv).2.1; unfold kk; omega
    · exact Finset.sum_eq_zero fun v hv => (pr v (mem_Cn.1 hv)).2.2
  · have n0 : nS G (fun v => mm G v = 0) = 0 := by omega
    have n1 : nS G (fun v => mm G v = 1) = 0 := by omega
    have n4 : nS G (fun v => mm G v = 4) = 0 := by omega
    rw [nS_card] at h2 h3
    obtain ⟨u, hu⟩ := Finset.card_pos.1 (by rw [h2]; norm_num)
    obtain ⟨-, su, m3, pu⟩ := Finset.mem_filter.1 hu
    obtain ⟨w, sw, huw, mw, qw⟩ := S.three_unprotected su m3 pu
    have m2 : mm G w = 2 := by have := none n0 w sw; have := none n1 w sw; omega
    have q1 : ∀ v, IsShared G v → qq G v = if Prot G v then 0 else 1 := fun v hv => by
      have := none n0 v hv; have := none n1 v hv; have := none n4 v hv
      have := k4 v hv
      split_ifs with hP
      · exact hP.2.2
      by_cases m : mm G v = 2
      · have : v = w := Finset.card_le_one.1 h3.le v (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv, m⟩) w
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, sw, m2⟩)
        rw [this]; exact qw
      · have m3 : mm G v = 3 := by unfold kk at *; omega
        have : qq G v ≠ 0 := fun e => hP ⟨hv, m3, e⟩
        unfold kk at *; omega
    rw [← nS_card] at h2 h3
    refine ⟨1, hp, fun v hv => ?_, by rw [a2]; omega, ?_, Or.inr ⟨rfl, h1, h3, h2⟩, n1, n4⟩
    · have := none n0 v hv; have := none n1 v hv
      have q := q1 v hv
      split_ifs at q with hP
      · have := hP.2.1; unfold kk; omega
      · unfold kk; omega
    · rw [Finset.sum_congr rfl fun v hv => q1 v (mem_Cn.1 hv)]
      have e : ∑ v ∈ Cn G, (if Prot G v then 0 else 1) + nS G (Prot G) = 4 := by
        rw [nS_eq, ← S.card_C, Finset.card_eq_sum_ones]
        unfold Cn
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => by split_ifs <;> rfl
      omega

section
variable {b : ℕ} (T : Tight G b)
include T

/-- Wings have two or three extra neighbours; with three they are all private. -/
lemma wing_deg {v : V} (hv : Wing G v) : mm G v = 2 ∨ (mm G v = 3 ∧ qq G v = 0) := by
  have m2 := T.priv v hv.1
  have hz := hv.2
  have big : 3 ≤ mm G v → qq G v = 0 := fun h => by
    by_contra q
    obtain ⟨u, hu⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero q)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    have := S.pair (mem_partners.1 h1)
    have := T.low u h2
    unfold kk at *; omega
  rcases Nat.lt_or_ge (mm G v) 3 with h | h
  · left; omega
  rcases Nat.lt_or_ge (mm G v) 4 with h' | h'
  · exact Or.inr ⟨by omega, big h⟩
  exfalso
  have q := big h
  have := S.loose_le v
  rw [Finset.filter_true_of_mem] at this
  · unfold mm at h'; omega
  · intro u hu
    have hs : ¬IsShared G u := fun hs => by
      have := Finset.card_eq_zero.1 q
      exact absurd (Finset.mem_filter.2 ⟨hu, hs⟩) (by rw [this]; simp)
    have := S.pair (mem_partners.1 hu)
    have := T.priv u hs
    refine ⟨hs, ?_⟩
    unfold kk at *; omega

/-- Extra neighbours of a high wing that are wings have two extra neighbours. -/
lemma high_wing {v u : V} (hv : Wing G v) (h3 : mm G v = 3) (h : Partner G v u) (hu : Wing G u) : mm G u = 2 := by
  have := S.pair h
  have := T.priv u hu.1
  have := hv.2; have := hu.2
  unfold kk at *; omega

variable {Om Tr : V → V → Prop} (P : Plan G x Om Tr)
include P

lemma om_private {v z : V} (h : Om v z) : Partner G v z ∧ ¬IsShared G z := by
  obtain ⟨h1, h2⟩ := P.only v z h
  obtain ⟨u₁, u₂, u₃, ⟨hp, -⟩, ho, -⟩ := P.high v h1 h2
  have m : z ∈ partners G v := by
    rw [hp]; rcases (ho z).1 h with rfl | rfl <;> simp
  refine ⟨mem_partners.1 m, fun hs => ?_⟩
  have q : qq G v = 0 := by
    rcases S.wing_deg T h1 with h | h
    · omega
    · exact h.2
  exact absurd (Finset.mem_filter.2 ⟨m, hs⟩) (by rw [Finset.card_eq_zero.1 q]; simp)

lemma isTreat : IsTreat G x Tr := by
  intro v w h
  obtain ⟨h1, h2⟩ := P.only v w (P.sub v w h)
  obtain ⟨u₁, u₂, u₃, htr, ho, ht⟩ := P.high v h1 h2
  have q : qq G v = 0 := by
    rcases S.wing_deg T h1 with h | h
    · omega
    · exact h.2
  obtain ⟨-, m1, m2⟩ := (ht w).1 h
  exact ⟨h1.1, q, u₁, u₂, u₃, htr, fun z => by rw [ht z, ho z]; simp [m1, m2], m1, m2⟩

/-- **The cost of a wing**, with its gains. -/
lemma cost_wing {X v : V} (hX : IsShared G X) (hv : v ∈ mates G X) :
    cost G x Tr v ≤ 311050 + ((mm G v : ℝ) - 2) * 26507 + 34075 * jj G v - 21825 * chosenBy G Tr v +
      31875 * (if Treated Tr v then 1 else 0) - 58800 * ∑ u ∈ partners G v, gain x Om X v u := by
  have hT := S.isTreat T P
  have hW := S.wing_of hX hv
  obtain ⟨had, t, ht, hXt, hvt⟩ := mem_mates.1 hv
  rcases S.wing_deg T hW with m2 | ⟨m3, q0⟩
  · have nt : ¬Treated Tr v := fun ⟨u, hu⟩ => by have := hT.three hu; omega
    have no : ∀ u, ¬Om v u := fun u hu => by have := (P.only v u hu).2; omega
    have c := S.cost_sum hT hW.1 ht hvt hXt had.ne nt
    rw [Finset.sum_sub_distrib, S.sum_pr hT, ← Finset.mul_sum] at c
    have e : ∑ u ∈ partners G v, gain x Om X v u = ∑ u ∈ partners G v, Fd (x u) (x X) :=
      Finset.sum_congr rfl fun u _ => by unfold gain; rw [if_neg (no u)]
    rw [e, if_neg nt]
    rw [m2] at c ⊢
    push_cast at c ⊢; linarith
  · obtain ⟨u₁, u₂, u₃, htr, ho, htt⟩ := P.high v hW m3
    have j0 : jj G v = 0 := by have := S.jj_le v; omega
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
    rw [e, m3, j0, c0]
    by_cases h : mm G u₁ = 2 ∧ mm G u₂ = 2
    · have hd : ∀ z, Tr v z ↔ z = u₁ ∨ z = u₂ := fun z => by rw [htt z, ho z]; simp [h.1, h.2]
      have c := S.cost_treated hT hW.1 ht hvt hXt had.ne htr q0 hd
      rw [if_pos ⟨u₁, (hd u₁).2 (Or.inl rfl)⟩]
      push_cast; linarith
    · have nt : ¬Treated Tr v := fun ⟨z, hz⟩ => h ((htt z).1 hz).2
      have c := S.cost_three hT hW.1 ht hvt hXt had.ne htr m3 q0 nt
      rw [if_neg nt]
      push_cast; linarith

/-- Number of high wings. -/
lemma chosen_total : ∑ v with ¬IsShared G v, chosenBy G Tr v = 2 * ({v ∈ Wn G | Treated Tr v}).card := by
  have hT := S.isTreat T P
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

/-- **What must be saved is not more than the slack.** -/
lemma slack (h33 : numExtra G = 33) : ∃ Z : ℝ, 0 ≤ Z ∧
    ∑ p ∈ (Cn G).offDiag, TT G x Om p.1 p.2 ≤ Z ∧
    58800 * Z + 11775 * ({v ∈ Wn G | Treated Tr v}).card ≤ 42126 - 27587 * (b : ℝ) := by
  have hT := S.isTreat T P
  choose! c hc using fun v (h : Wing G v) => centre_of h
  have cu : ∀ X v, IsShared G X → v ∈ mates G X → c v = X := fun X v hX hv => by
    obtain ⟨h1, h2⟩ := hc v (S.wing_of hX hv)
    exact S.mate_unique h1 hX h2 hv
  refine ⟨∑ v ∈ Wn G, ∑ u ∈ partners G v, gain x Om (c v) v u,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => gain_nonneg _ _ _ _, S.gain_le Om c cu, ?_⟩
  have h0 := S.cost_total Tr
  have h1 := S.shared_total hT
  let f : V → ℝ := fun v => 311050 + ((mm G v : ℝ) - 2) * 26507 + 34075 * jj G v - 21825 * chosenBy G Tr v +
      31875 * (if Treated Tr v then 1 else 0)
  have h2 : ∑ v with ¬IsShared G v, cost G x Tr v ≤ ∑ v with ¬IsShared G v, f v -
      58800 * ∑ v ∈ Wn G, ∑ u ∈ partners G v, gain x Om (c v) v u := by
    rw [S.sum_private, S.sum_private]
    have a1 := Finset.sum_le_sum fun v (hv : v ∈ Wn G) => by
      obtain ⟨h1, h2⟩ := hc v (mem_Wn.1 hv)
      exact S.cost_wing T P h1 h2
    have a2 := Finset.sum_le_sum fun v (hv : v ∈ Ln G) => by
      have h := S.cost_private hT (mem_Ln.1 hv).1
      have : 2 - mm G v = 0 := by have := T.priv v (mem_Ln.1 hv).1; omega
      rw [this] at h
      exact h
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at a1
    simp only [Nat.cast_zero, mul_zero, sub_zero] at a2
    show _ ≤ (∑ v ∈ Wn G, f v + ∑ v ∈ Ln G, f v) - _
    linarith
  have c25 : (Finset.univ.filter fun v => ¬IsShared G v).card = 25 := by convert S.card_private
  have e1 : (∑ v with ¬IsShared G v, (jj G v : ℝ)) = 3 * nS G (Prot G) := by
    have h := S.sum_jj
    have e : (Finset.univ.filter (Prot G)).card = nS G (Prot G) := by
      unfold nS; congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h.1, h⟩, fun h => h.2⟩
    rw [e] at h
    exact_mod_cast h
  have e2 : (∑ v with ¬IsShared G v, (mm G v : ℝ)) = 54 + b := by
    have h := S.sum_mm_split
    rw [T.deg, h33] at h
    have : b ≤ 1 := by rcases T.cases with h | h <;> omega
    have : ∑ v with ¬IsShared G v, mm G v = 54 + b := by omega
    exact_mod_cast this
  have e3 : (∑ v with ¬IsShared G v, (chosenBy G Tr v : ℝ)) = 2 * ({v ∈ Wn G | Treated Tr v}).card := by
    exact_mod_cast S.chosen_total T P
  have e4 : (∑ v with ¬IsShared G v, (if Treated Tr v then (1:ℝ) else 0)) = ({v ∈ Wn G | Treated Tr v}).card := by
    rw [Finset.sum_boole, Finset.filter_filter]
    congr 2; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Wn]
    refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    obtain ⟨z, hz⟩ := h.2
    exact (P.only v z (P.sub v z hz)).1
  have e5 : ∑ v with ¬IsShared G v, f v = 25 * 311050 + ((54 + b) - 50) * 26507 + 34075 * (3 * nS G (Prot G)) -
      21825 * (2 * ({v ∈ Wn G | Treated Tr v}).card) + 31875 * ({v ∈ Wn G | Treated Tr v}).card := by
    simp only [f, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, c25, nsmul_eq_mul, e1, e2, e3, e4]
    push_cast; ring
  rw [e5] at h2
  rw [T.one, T.four] at h1
  rcases T.cases with ⟨rfl, n1, n2, n3⟩ | ⟨rfl, n1, n2, n3⟩ <;> rw [n1, n2, n3] at h1 <;> rw [n1] at h2 <;>
    push_cast at * <;> linarith

/-- **The counts.**  `p` high wings, `t` treated ones, `2 l` ends between loose bases. -/
lemma counts33 (h33 : numExtra G = 33) : ∃ p l : ℕ, p ≤ 4 + b ∧
    ({v ∈ Wn G | Treated Tr v}).card ≤ p ∧ (p = 4 + b → ({v ∈ Wn G | Treated Tr v}).card = p) ∧
    ∑ v ∈ Wn G, nb G (Wing G) v + 4 * b + 2 * ∑ v ∈ Wn G, qq G v = 22 + 2 * p + 2 * l ∧
    10 ≤ ∑ v ∈ Wn G, qq G v + 2 * b + 2 * l + p ∧
    ∑ v ∈ Wn G, (Finset.univ.filter fun u => Wing G u ∧ Om v u).card ≤ p + ({v ∈ Wn G | Treated Tr v}).card := by
  have hb : b ≤ 1 := by rcases T.cases with h | h <;> omega
  obtain ⟨l, hl⟩ := even_ends (G := G) (Lo G)
  set H := {v ∈ Wn G | mm G v = 3} with hH
  -- sums of degrees
  have m : ∑ v ∈ Wn G, mm G v + ∑ v ∈ Ln G, mm G v = 54 + b := by
    rw [← S.sum_private]
    have h := S.sum_mm_split
    rw [T.deg, h33] at h; omega
  have mW : ∑ v ∈ Wn G, mm G v = 32 + H.card := by
    rw [hH, Finset.card_filter, show 32 = ∑ v ∈ Wn G, 2 by rw [Finset.sum_const, S.card_W]; rfl, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    rcases S.wing_deg T (mem_Wn.1 hv) with h | h
    · rw [h]; rfl
    · rw [h.1]; rfl
  have mL : 18 ≤ ∑ v ∈ Ln G, mm G v := by
    rw [show 18 = ∑ v ∈ Ln G, 2 by rw [Finset.sum_const, S.card_L]; rfl]
    exact Finset.sum_le_sum fun v hv => T.priv v (mem_Ln.1 hv).1
  -- splittings
  have sW : ∑ v ∈ Wn G, mm G v = ∑ v ∈ Wn G, qq G v + ∑ v ∈ Wn G, nb G (Wing G) v + ∑ v ∈ Wn G, nb G (Lo G) v := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => S.mm_three v
  have sL : ∑ v ∈ Ln G, mm G v = ∑ v ∈ Ln G, qq G v + ∑ v ∈ Ln G, nb G (Wing G) v + ∑ v ∈ Ln G, nb G (Lo G) v := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => S.mm_three v
  have sC : ∑ v ∈ Cn G, mm G v = ∑ v ∈ Cn G, qq G v + ∑ v ∈ Cn G, nb G (Wing G) v + ∑ v ∈ Cn G, nb G (Lo G) v := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => S.mm_three v
  have y1 : ∑ v ∈ Ln G, qq G v = ∑ v ∈ Cn G, nb G (Lo G) v := sum_ends (G := G) (Lo G) (IsShared G)
  have y2 : ∑ v ∈ Wn G, qq G v = ∑ v ∈ Cn G, nb G (Wing G) v := sum_ends (G := G) (Wing G) (IsShared G)
  have y3 : ∑ v ∈ Ln G, nb G (Wing G) v = ∑ v ∈ Wn G, nb G (Lo G) v := sum_ends (G := G) (Lo G) (Wing G)
  have y4 : ∑ v ∈ Ln G, nb G (Lo G) v = 2 * l := hl
  have dC : ∑ v ∈ Cn G, mm G v = 12 - b := T.deg
  have qC := T.q
  have lt := S.loose_total
  have sub : {v ∈ Wn G | Treated Tr v} ⊆ H := fun v hv => by
    obtain ⟨h1, z, hz⟩ := Finset.mem_filter.1 hv
    exact Finset.mem_filter.2 ⟨h1, (P.only v z (P.sub v z hz)).2⟩
  refine ⟨H.card, l, by omega, Finset.card_le_card sub, fun hp => ?_, by omega, by omega, ?_⟩
  · -- all loose rays have two extra neighbours
    refine congrArg _ (Finset.Subset.antisymm sub fun v hv => ?_)
    obtain ⟨h1, h3⟩ := Finset.mem_filter.1 hv
    have low : ∀ u ∈ Ln G, 2 = mm G u := by
      refine (Finset.sum_eq_sum_iff_of_le fun u hu => T.priv u (mem_Ln.1 hu).1).1 ?_
      rw [Finset.sum_const, S.card_L]; simp only [smul_eq_mul]; omega
    obtain ⟨u₁, u₂, u₃, htr, ho, htt⟩ := P.high v (mem_Wn.1 h1) h3
    have two : ∀ u, Om v u → mm G u = 2 := fun u hu => by
      obtain ⟨a1, a2⟩ := S.om_private T P hu
      have := S.zz_private a2
      rcases Nat.lt_or_ge (zz G u) 1 with h | h
      · exact (low u (mem_Ln.2 ⟨a2, by omega⟩)).symm
      · exact S.high_wing T (mem_Wn.1 h1) h3 a1 ⟨a2, by omega⟩
    have o1 := (ho u₁).2 (Or.inl rfl)
    exact Finset.mem_filter.2 ⟨h1, u₁, (htt u₁).2 ⟨o1, two _ o1, two _ ((ho u₂).2 (Or.inr rfl))⟩⟩
  · rw [hH, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    by_cases h3 : mm G v = 3
    · obtain ⟨u₁, u₂, u₃, htr, ho, htt⟩ := P.high v (mem_Wn.1 hv) h3
      rw [if_pos h3]
      have s2 : (Finset.univ.filter fun u => Wing G u ∧ Om v u) ⊆ ({u₁, u₂} : Finset V) := fun u hu => by
        have := (ho u).1 (Finset.mem_filter.1 hu).2.2
        simpa using this
      have w2 : ∀ u, Wing G u → Om v u → mm G u = 2 := fun u h1 h2 =>
        S.high_wing T (mem_Wn.1 hv) h3 (S.om_private T P h2).1 h1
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

end

omit S in
/-- The numbers: no slack is left. -/
lemma _root_.WeightedWinners.numbers {p l t D R O b : ℕ} {Z : ℝ} (hb : b = 0 ∨ b = 1) (Z0 : 0 ≤ Z) (h1 : p ≤ 4 + b) (h2 : t ≤ p)
    (h3 : p = 4 + b → t = p) (h4 : 22 + 2 * p + 2 * l ≤ R + 4 * b + 2 * D) (h5 : 10 ≤ D + 2 * b + 2 * l + p)
    (h6 : O ≤ p + t)
    (h : ∀ L : ℝ, 177 ≤ L → L ≤ 333 → L * ((R : ℝ) - 24 + 2 * (2 * b : ℕ)) + 666 * D - 352 * O ≤ 2000 * Z)
    (hZ : 58800 * Z + 11775 * t ≤ 42126 - 27587 * (b : ℝ)) : False := by
  have a := h 177 (by norm_num) (by norm_num)
  have c := h 333 (by norm_num) (by norm_num)
  have h2' : (t:ℝ) ≤ p := by exact_mod_cast h2
  have t0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
  have h4' : 22 + 2 * (p:ℝ) + 2 * l ≤ R + 4 * b + 2 * D := by exact_mod_cast h4
  have h5' : 10 ≤ (D:ℝ) + 2 * b + 2 * l + p := by exact_mod_cast h5
  have h6' : (O:ℝ) ≤ p + t := by exact_mod_cast h6
  have D0 : (0:ℝ) ≤ D := Nat.cast_nonneg D
  push_cast at a c
  rcases hb with rfl | rfl
  · rcases eq_or_ne p 4 with rfl | hp
    · obtain rfl := h3 rfl
      push_cast at *; linarith
    · have hp : p ≤ 3 := by omega
      rcases Nat.lt_or_ge l 3 with hl | hl
      · interval_cases p <;> interval_cases l <;> push_cast at * <;> linarith
      · have hl : (3:ℝ) ≤ l := by exact_mod_cast hl
        have p0 : (0:ℝ) ≤ p := Nat.cast_nonneg p
        rcases Nat.eq_or_lt_of_le (show 3 ≤ l by exact_mod_cast hl) with rfl | hl'
        · interval_cases p <;> push_cast at * <;> linarith
        · have : (4:ℝ) ≤ l := by exact_mod_cast hl'
          push_cast at *; linarith
  · rcases eq_or_ne p 5 with rfl | hp
    · obtain rfl := h3 rfl
      push_cast at *; linarith
    · have hp : p ≤ 4 := by omega
      have p0 : (0:ℝ) ≤ p := Nat.cast_nonneg p
      have p4 : (p:ℝ) ≤ 4 := by exact_mod_cast hp
      rcases Nat.lt_or_ge l 2 with hl | hl
      · interval_cases l <;> push_cast at * <;> linarith
      · have hl : (2:ℝ) ≤ l := by exact_mod_cast hl
        push_cast at *; linarith

/-- **math-model 026d**: at least 34 extra pairs. -/
theorem thirtyFour : 34 ≤ numExtra G := by
  by_contra hn
  have h33 : numExtra G = 33 := by have := S.thirtyThree.1; omega
  obtain ⟨b, T⟩ := S.tight h33
  obtain ⟨Om, Tr, P⟩ := S.exists_plan
  obtain ⟨Z, Z0, hTT, hZ⟩ := S.slack T P h33
  obtain ⟨p, l, h1, h2, h3, h4, h5, h6⟩ := S.counts33 T P h33
  have w1 := S.ww_le
  have w2 := S.wc_le
  have w3 := S.om_le Om
  refine numbers (l := l) (R := ∑ p ∈ (Cn G).offDiag, (RR G p.1 p.2).card)
    (D := ∑ p ∈ (Cn G).offDiag, (Arr G p.1 p.2).card) (by rcases T.cases with h | h <;> omega) Z0 h1 h2 h3 (by omega) (by omega) (w3.trans h6)
    (fun L L0 L1 => ?_) hZ
  have := S.pairs_total (Om := Om) (fun v z h => (S.om_private T P h).2) L0 L1
  rw [T.q] at this
  linarith

end Sys

end WeightedWinners
