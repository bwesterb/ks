import CentreDegrees.Plan

/-!
# The second step of 026e: the five kinds of rows do not occur
-/

open Classical TriangleRules

namespace CentreDegrees

open EndPrices WeightedWinners
open ThreeLoose (numExtra)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E}

lemma cl_none {a b : ℕ} (h : cl G a b = 0) {v : V} (hv : IsShared G v) : ¬(mm G v = a ∧ qq G v = b) := fun h' => by
  have : v ∈ ({v | IsShared G v ∧ mm G v = a ∧ qq G v = b} : Finset V) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hv, h'⟩
  rw [Finset.card_eq_zero.1 h] at this; simp at this

section
variable (S : Sys G x)
include S

/-- All linear facts about the classes. -/
lemma facts : (cl G 0 0 + cl G 1 0 + cl G 1 1 + cl G 2 0 + cl G 2 1 + cl G 2 2 + cl G 3 0 + cl G 3 1 + cl G 4 0 = 4 ∧
    twoCC G = cl G 1 1 + cl G 2 1 + 2 * cl G 2 2 + cl G 3 1 ∧ cl G 3 1 + 2 * cl G 2 2 ≤ cl G 1 1 + cl G 2 1) ∧
    (cl G 4 0 + heavy G ≤ lack G ∧ (∃ b, twoCC G = 2 * b)) ∧ (cen G 2 = cl G 2 0 + cl G 2 1 + cl G 2 2 ∧
    cen G 3 = cl G 3 0 + cl G 3 1 ∧ cen G 4 = cl G 4 0) := by
  obtain ⟨c1, c2, -⟩ := counts S
  have n2 := cen_eq S 2
  have n3 := cen_eq S 3
  have n4 := cen_eq S 4
  norm_num at n2 n3 n4
  exact ⟨⟨c1, c2, Bows.cc_match S⟩, ⟨Bows.lack_ge S rfl, Bows.twoCC_even⟩, n2, n3, n4⟩

/-- **Rows with a centre of degree four**, all but 2334 with a CC at 35. -/
theorem no_four_rows (h : numExtra G = 34 ∧ Deg G 0 3 1 ∧ twoCC G = 0 ∧ lack G = 1 ∨
    numExtra G = 35 ∧ Deg G 1 2 1 ∧ twoCC G = 0 ∧ lack G = 1 ∨
    numExtra G = 36 ∧ Deg G 2 1 1 ∧ twoCC G ≤ 2 ∧ lack G = 1 ∨
    numExtra G = 36 ∧ Deg G 1 1 2 ∧ twoCC G = 2 ∧ lack G = 2) : False := by
  obtain ⟨⟨c1, c2, c3⟩, ⟨c4, b, hb⟩, n2, n3, n4⟩ := facts S
  unfold Deg at h
  rw [n2, n3, n4] at h
  have hl : lack G = cl G 4 0 := by clear * - h; omega
  have fs := four_slack S hl (by clear * - h; omega) (by clear * - h; omega)
  have z : cl G 0 0 = 0 ∧ cl G 1 0 = 0 ∧ cl G 1 1 = 0 ∧ heavy G = 0 := by clear * - h c1 c4; omega
  obtain ⟨z1, z2, z3, z4⟩ := z
  rw [z1, z2, z3] at c1
  rw [z3] at c2 c3
  unfold rhs at fs
  rw [z2, z3, z4] at fs
  rcases h with ⟨e, ⟨d2, d3, d4⟩, q, l⟩ | ⟨e, ⟨d2, d3, d4⟩, q, l⟩ | ⟨e, ⟨d2, d3, d4⟩, q, l⟩ | ⟨e, ⟨d2, d3, d4⟩, q, l⟩
  · have : cl G 2 0 = 0 ∧ cl G 2 1 = 0 ∧ cl G 2 2 = 0 ∧ cl G 3 0 = 3 ∧ cl G 3 1 = 0 := by clear * - c2 d2 d3 q; omega
    obtain ⟨a1, a2, a3, a4, a5⟩ := this
    rw [e, l, d4, a1, a2, a3, a4, a5] at fs; norm_num at fs
  · have : cl G 2 0 = 1 ∧ cl G 2 1 = 0 ∧ cl G 2 2 = 0 ∧ cl G 3 0 = 2 ∧ cl G 3 1 = 0 := by clear * - c2 d2 d3 q; omega
    obtain ⟨a1, a2, a3, a4, a5⟩ := this
    rw [e, l, d4, a1, a2, a3, a4, a5] at fs; norm_num at fs
  · have : (cl G 2 0 = 2 ∧ cl G 2 1 = 0 ∧ cl G 2 2 = 0 ∧ cl G 3 0 = 1 ∧ cl G 3 1 = 0) ∨
        (cl G 2 0 = 0 ∧ cl G 2 1 = 2 ∧ cl G 2 2 = 0 ∧ cl G 3 0 = 1 ∧ cl G 3 1 = 0) ∨
        (cl G 2 0 = 1 ∧ cl G 2 1 = 1 ∧ cl G 2 2 = 0 ∧ cl G 3 0 = 0 ∧ cl G 3 1 = 1) := by
      clear * - c2 c3 d2 d3 q hb; omega
    rcases this with ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5⟩ <;>
      rw [e, l, d4, a1, a2, a3, a4, a5] at fs <;> norm_num at fs
  · have : cl G 2 0 = 0 ∧ cl G 2 1 = 1 ∧ cl G 2 2 = 0 ∧ cl G 3 0 = 0 ∧ cl G 3 1 = 1 := by clear * - c2 c3 d2 d3 q; omega
    obtain ⟨a1, a2, a3, a4, a5⟩ := this
    rw [e, l, d4, a1, a2, a3, a4, a5] at fs; norm_num at fs

/-- **34, 2233 with two CC.** -/
theorem no_2233 (e : numExtra G = 34) (h : Deg G 2 2 0) (q : twoCC G = 4) (l : lack G = 0) : False := by
  obtain ⟨⟨c1, c2, c3⟩, ⟨c4, b, hb⟩, n2, n3, n4⟩ := facts S
  obtain ⟨d2, d3, d4⟩ := h
  rw [n2] at d2; rw [n3] at d3; rw [n4] at d4
  have : cl G 0 0 = 0 ∧ cl G 1 0 = 0 ∧ cl G 1 1 = 0 ∧ heavy G = 0 ∧ cl G 2 0 = 0 ∧ cl G 2 1 = 2 ∧ cl G 2 2 = 0 ∧
      cl G 3 0 = 0 ∧ cl G 3 1 = 2 := by clear * - c1 c2 c3 c4 d2 d3 d4 q l; omega
  obtain ⟨z1, z2, z3, z4, a1, a2, a3, a4, a5⟩ := this
  have cls : ∀ v, IsShared G v → (mm G v = 2 ∨ mm G v = 3) ∧ qq G v = 1 := fun v hv => by
    have k := WeightedWinners.Bows.kk_shared S hv
    have i := WeightedWinners.Bows.qq_le' S v
    have := cl_none z1 hv; have := cl_none z2 hv; have := cl_none z3 hv; have := cl_none a1 hv
    have := cl_none a3 hv; have := cl_none a4 hv; have := cl_none d4 hv
    unfold kk at k; omega
  have pr : ∀ v, ¬IsShared G v → 2 ≤ mm G v := fun v hv => by
    have := (Finset.sum_eq_zero_iff.1 l) v (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩)
    omega
  have C : Cond G := ⟨fun v hv => by have := cls v hv; unfold kk; omega, fun v hv h => by have := pr v hv; omega⟩
  obtain ⟨Om, Tr, P⟩ := WeightedWinners.Sys.exists_plan S
  have s := slack_plan S C P
  have o := om_count S C P
  have ht : ({v ∈ Wn G | Treated Tr v}).card ≤ ({v ∈ Wn G | mm G v = 3}).card := Finset.card_le_card fun v hv => by
    obtain ⟨h1, z, hz⟩ := Finset.mem_filter.1 hv
    exact Finset.mem_filter.2 ⟨h1, (P.only v z (P.sub v z hz)).2⟩
  obtain ⟨WC, WW, WL, CL, r, f, g, p, y, hp, hy, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := ends S C
  -- arrows start at the centres of degree two only
  have wc : WC ≤ 2 := by
    have : ∀ v ∈ Cn G, nb G (Wing G) v ≤ if mm G v = 2 ∧ qq G v = 1 then 1 else 0 := fun v hv => by
      have hv := mem_Cn.1 hv
      obtain ⟨m, q1⟩ := cls v hv
      have t := WeightedWinners.Sys.mm_three S v
      rcases m with m | m
      · rw [if_pos ⟨m, q1⟩]; omega
      · rw [if_neg (by omega)]
        refine le_of_eq (Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun u hu => ?_))
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
        have h1 := mem_partners.1 h1
        have k := WeightedWinners.Bows.pair S h1
        have q1 : 0 < qq G u := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨mem_partners.2 (partner_symm h1), hv⟩⟩
        have := pr u h2.1; have := h2.2
        unfold kk at k; omega
    rw [e2]
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [← Finset.card_filter]
    refine Eq.trans ?_ a2
    unfold Cn cl; rw [Finset.filter_filter]
  have w1 := WeightedWinners.Sys.ww_le S
  have w2 := WeightedWinners.Sys.wc_le S
  rw [← e3] at w1; rw [← e1] at w2
  have pt := WeightedWinners.Sys.pairs_total S (Om := Om) (fun v z h => om_private S C P h) (L := 333) (by norm_num) le_rfl
  have qc : ∑ X ∈ Cn G, qq G X = 4 := q
  have mc : ∑ v ∈ Cn G, mm G v = 10 := by
    have := (counts S).2.2
    unfold Cn; rw [this, z2, z3, a1, a2, a3, a4, a5, d4]
  rw [qc] at pt
  rw [q, mc] at e8
  rw [mc, e] at e10
  unfold rhs at s
  rw [e, l, z2, z3, z4, a1, a2, a3, a4, a5, d4] at s
  rw [← hp] at o ht
  generalize ({v ∈ Wn G | Treated Tr v}).card = t at *
  generalize ∑ p ∈ (Cn G).offDiag, (RR G p.1 p.2).card = R at *
  generalize ∑ p ∈ (Cn G).offDiag, (Arr G p.1 p.2).card = D at *
  generalize ∑ p ∈ (Cn G).offDiag, om G Om p.1 p.2 = O at *
  generalize ∑ p ∈ (Cn G).offDiag, TT G x Om p.1 p.2 = Z at *
  have k1 : 12 + 2 * p + 2 * r ≤ R + 2 * WC := by clear * - e4 e5 e6 e7 e8 e9 e10 l w1; omega
  have k2 : 6 ≤ 2 * r + p := by clear * - e4 e5 e6 e7 e8 e9 e10 l wc; omega
  have k1 : 12 + 2 * (p:ℝ) + 2 * r ≤ R + 2 * WC := by exact_mod_cast k1
  have k2 : 6 ≤ 2 * (r:ℝ) + p := by exact_mod_cast k2
  have w2 : (WC:ℝ) ≤ D := by exact_mod_cast w2
  have o : (O:ℝ) ≤ p + t := by exact_mod_cast o
  have t0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
  have p0 : (0:ℝ) ≤ p := Nat.cast_nonneg p
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  clear * - s pt k1 k2 w2 o t0 p0 r0
  push_cast at s pt
  linarith

/-- **35, 2334 with a CC.** -/
theorem no_2334 (e : numExtra G = 35) (h : Deg G 1 2 1) (q : twoCC G = 2) (l : lack G = 1) : False := by
  obtain ⟨⟨c1, c2, c3⟩, ⟨c4, b, hb⟩, n2, n3, n4⟩ := facts S
  obtain ⟨d2, d3, d4⟩ := h
  rw [n2] at d2; rw [n3] at d3; rw [n4] at d4
  have : cl G 0 0 = 0 ∧ cl G 1 0 = 0 ∧ cl G 1 1 = 0 ∧ heavy G = 0 ∧ cl G 2 0 = 0 ∧ cl G 2 1 = 1 ∧ cl G 2 2 = 0 ∧
      cl G 3 0 = 1 ∧ cl G 3 1 = 1 := by clear * - c1 c2 c3 c4 d2 d3 d4 q l; omega
  obtain ⟨z1, z2, z3, z4, a1, a2, a3, a4, a5⟩ := this
  have hl : lack G = cl G 4 0 := by rw [l, d4]
  obtain ⟨ff, hf, hd⟩ := deficient S hl
  have C : Cond G := ⟨fun v hv => by
    have k := WeightedWinners.Bows.kk_shared S hv
    have i := WeightedWinners.Bows.qq_le' S v
    have := cl_none z1 hv; have := cl_none z2 hv; have := cl_none z3 hv; have := cl_none a1 hv
    unfold kk at *; omega, fun v hv h => by
    obtain ⟨X, hX, mX, rfl⟩ := hd v hv h
    exact (hf X hX mX).2.2⟩
  obtain ⟨X, Y₀, Y₁, Y₂, A, F⟩ := exists_four S hl d4.ge (by rw [d4]; norm_num)
  obtain ⟨Om, Tr, P⟩ := WeightedWinners.Sys.exists_plan S
  have hO : ∀ v z, Om v z → ¬IsShared G z := fun v z h => om_private S C P h
  have s := slack_plan S C P
  have o := om_count S C P
  have un := untreated S C P
  obtain ⟨WC, WW, WL, CL, r, f, g, p, y, hp, hy, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := ends S C
  have sh : ∀ Y ∈ ({X, Y₀, Y₁, Y₂} : Finset V), IsShared G Y := fun Y h => mem_Cn.1 (by rw [F.cn]; exact h)
  have sX := sh X (by simp); have s0 := sh Y₀ (by simp); have s1 := sh Y₁ (by simp); have s2 := sh Y₂ (by simp)
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := F.ne
  -- the deficient ray is a wing
  have f1 : 1 ≤ f := by
    have hA := (Finset.mem_filter.1 F.arrow).1
    have : 2 - mm G A ≤ ∑ v ∈ Wn G, (2 - mm G v) := Finset.single_le_sum (f := fun v => 2 - mm G v)
      (fun _ _ => Nat.zero_le _) (mem_Wn.2 (WeightedWinners.Sys.wing_of S s0 hA))
    rw [F.one] at this; rw [e4]; exact this
  -- gains around `X`
  have gg := four_gain S F (Om := Om) (fun v hv u h => by have := (P.only v u h).2; have := F.two v hv; omega)
    (fun h => by have := (P.only _ _ h).2; have := F.one; omega)
  obtain ⟨w, u, H0⟩ := WeightedWinners.Sys.two S sX s0 n1
  obtain ⟨w', u', H1⟩ := WeightedWinners.Sys.two S sX s1 n2
  obtain ⟨w'', u'', H2⟩ := WeightedWinners.Sys.two S sX s2 n3
  have r0 : (Arr G Y₀ X).card ≤ 1 := (in_cells S.emb H0.swap F.arrow).2.1
  have back : ∀ {Y : V} {w u}, Two G X Y w u → (RR G X Y).card + (Arr G X Y).card = 3 →
      (Arr G Y X).card = 0 ∧ (Arr G X Y).card ≤ 1 := fun {Y w u} H h => by
    constructor
    · refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun v hv => ?_)
      obtain ⟨b1, b2⟩ := out_card S.emb H hv
      omega
    · rcases (Arr G X Y).eq_empty_or_nonempty with e | ⟨v, hv⟩
      · rw [e]; simp
      · exact (in_cells S.emb H hv).2.1
  obtain ⟨b1, b1'⟩ := back H1 F.c1
  obtain ⟨b2, b2'⟩ := back H2 F.c2
  have g1 := pair_gain S.emb H1 (Om := Om) hO sX s1 (L := 333) (by norm_num) le_rfl
  have g2 := pair_gain S.emb H2 (Om := Om) hO sX s2 (L := 333) (by norm_num) le_rfl
  rw [b1] at g1
  rw [b2] at g2
  -- the CC lies outside `X`
  have nX : ∀ Y, IsShared G Y → X ≠ Y → ¬G.Adj X Y := fun Y hY hne h => by
    have p : Partner G X Y := partner_iff.2 ⟨h, fun ⟨t, ht, a, b⟩ => hne (WeightedWinners.Bows.shared_eq S ht a b sX hY)⟩
    have := Finset.card_eq_zero.1 F.q0
    exact absurd (Finset.mem_filter.2 ⟨mem_partners.2 p, hY⟩) (by rw [this]; simp)
  have cc := WeightedWinners.Sys.cc_eq S
  rw [sum_four F.ne F.cn (fun a b => if G.Adj a b then 1 else 0), show ∑ X ∈ Cn G, qq G X = 2 from q,
    if_neg (nX _ s0 n1), if_neg (nX _ s1 n2), if_neg (nX _ s2 n3), if_neg (fun h => nX _ s0 n1 h.symm),
    if_neg (fun h => nX _ s1 n2 h.symm), if_neg (fun h => nX _ s2 n3 h.symm)] at cc
  simp only [G.adj_comm Y₁ Y₀, G.adj_comm Y₂ Y₀, G.adj_comm Y₂ Y₁] at cc
  have k01 := fun (L : ℝ) L0 L1 => pair_key S (Om := Om) hO (L := L) L0 L1 s0 s1 n4
  have k02 := fun (L : ℝ) L0 L1 => pair_key S (Om := Om) hO (L := L) L0 L1 s0 s2 n5
  have k12 := fun (L : ℝ) L0 L1 => pair_key S (Om := Om) hO (L := L) L0 L1 s1 s2 n6
  generalize (if G.Adj Y₀ Y₁ then 1 else 0 : ℕ) = j1 at *
  generalize (if G.Adj Y₀ Y₂ then 1 else 0 : ℕ) = j2 at *
  generalize (if G.Adj Y₁ Y₂ then 1 else 0 : ℕ) = j3 at *
  have w1 := WeightedWinners.Sys.ww_le S
  have w2 := WeightedWinners.Sys.wc_le S
  rw [← e3, sum_four F.ne F.cn (fun a b => (RR G a b).card), RR_swap Y₀ X, RR_swap Y₁ X, RR_swap Y₂ X, RR_swap Y₁ Y₀,
    RR_swap Y₂ Y₀, RR_swap Y₂ Y₁, F.c0.1] at w1
  rw [← e1, sum_four F.ne F.cn (fun a b => (Arr G a b).card), F.c0.2, b1, b2] at w2
  rw [sum_four F.ne F.cn (fun a b => om G Om a b)] at o
  rw [sum_four F.ne F.cn (fun a b => TT G x Om a b)] at s
  have t1 := TT_nonneg (G := G) (x := x) (Om := Om) Y₁ X
  have t2 := TT_nonneg (G := G) (x := x) (Om := Om) Y₂ X
  have t3 : ∀ a b, 0 ≤ TT G x Om a b := fun a b => TT_nonneg a b
  have mc : ∑ v ∈ Cn G, mm G v = 12 := by
    have := (counts S).2.2
    unfold Cn; rw [this, z2, z3, a1, a2, a3, a4, a5, d4]
  rw [q, mc] at e8
  rw [mc, e] at e10
  unfold rhs at s
  rw [e, l, z2, z3, z4, a1, a2, a3, a4, a5, d4] at s
  rw [← hp] at o
  rw [← hp, ← hy] at un
  have c1 := F.c1
  have c2 := F.c2
  obtain ⟨B, hB⟩ : ∃ B, B = (TT G x Om Y₀ Y₁ + TT G x Om Y₁ Y₀) + (TT G x Om Y₀ Y₂ + TT G x Om Y₂ Y₀) +
      (TT G x Om Y₁ Y₂ + TT G x Om Y₂ Y₁) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by
    rw [hB]; have := t3 Y₀ Y₁; have := t3 Y₁ Y₀; have := t3 Y₀ Y₂; have := t3 Y₂ Y₀; have := t3 Y₁ Y₂
    have := t3 Y₂ Y₁; linarith
  obtain ⟨RB, hR⟩ : ∃ RB, RB = (RR G Y₀ Y₁).card + (RR G Y₀ Y₂).card + (RR G Y₁ Y₂).card := ⟨_, rfl⟩
  obtain ⟨DB, hD⟩ : ∃ DB, DB = (Arr G Y₀ Y₁).card + (Arr G Y₁ Y₀).card + ((Arr G Y₀ Y₂).card + (Arr G Y₂ Y₀).card) +
      ((Arr G Y₁ Y₂).card + (Arr G Y₂ Y₁).card) := ⟨_, rfl⟩
  obtain ⟨OB, hOB⟩ : ∃ OB, OB = om G Om Y₀ Y₁ + om G Om Y₁ Y₀ + (om G Om Y₀ Y₂ + om G Om Y₂ Y₀) +
      (om G Om Y₁ Y₂ + om G Om Y₂ Y₁) := ⟨_, rfl⟩
  have kB : ∀ L : ℝ, 177 ≤ L → L ≤ 333 → L * ((RB:ℝ) - 4) + 333 * DB - 176 * OB ≤ 1000 * B := fun L L0 L1 => by
    have h1 := k01 L L0 L1; have h2 := k02 L L0 L1; have h3 := k12 L L0 L1
    have cc : (j1:ℝ) + j2 + j3 = 1 := by
      have : j1 + j2 + j3 = 1 := by clear * - cc; omega
      exact_mod_cast this
    have : L * ((j1:ℝ) + j2 + j3) = L := by rw [cc, mul_one]
    rw [hB, hR, hD, hOB]; push_cast; linarith
  have q1 := kB 177 le_rfl (by norm_num)
  have q2 := kB 333 (by norm_num) le_rfl
  clear k01 k02 k12 kB
  obtain ⟨o1, ho1⟩ : ∃ o1, o1 = om G Om X Y₁ + om G Om Y₁ X := ⟨_, rfl⟩
  obtain ⟨o2, ho2⟩ : ∃ o2, o2 = om G Om X Y₂ + om G Om Y₂ X := ⟨_, rfl⟩
  have o : o1 + o2 + OB ≤ p + ({v ∈ Wn G | Treated Tr v}).card := by clear * - o ho1 ho2 hOB; omega
  rw [← ho1] at g1; rw [← ho2] at g2
  have w1 : WW ≤ 2 * (2 + (RR G X Y₁).card + (RR G X Y₂).card) + 2 * RB := by clear * - w1 hR; omega
  have w2 : WC ≤ (Arr G Y₀ X).card + (Arr G X Y₁).card + (Arr G X Y₂).card + DB := by clear * - w2 hD; omega
  have c1' : ((RR G X Y₁).card : ℝ) + (Arr G X Y₁).card = 3 := by exact_mod_cast c1
  have c2' : ((RR G X Y₂).card : ℝ) + (Arr G X Y₂).card = 3 := by exact_mod_cast c2
  generalize ({v ∈ Wn G | Treated Tr v}).card = t at *
  generalize (RR G X Y₁).card = R1 at *
  generalize (RR G X Y₂).card = R2 at *
  generalize (Arr G X Y₁).card = D1 at *
  generalize (Arr G X Y₂).card = D2 at *
  generalize (Arr G Y₀ X).card = D0 at *
  obtain ⟨gg0, gg1, gg2⟩ := gg
  -- what the slack allows, in thousandths
  have key : 1000 * ((TT G x Om X Y₀ + TT G x Om Y₀ X) + (TT G x Om X Y₁ + TT G x Om Y₁ X) +
      (TT G x Om X Y₂ + TT G x Om Y₂ X)) + 1000 * B + 195 * t ≤ 520 := by
    have T0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
    rw [hB]
    clear * - s T0
    push_cast at s; linarith
  have t0 : t = 0 := by
    by_contra hn
    have : (1:ℝ) ≤ t := by exact_mod_cast Nat.pos_of_ne_zero hn
    clear * - this key gg0 gg1 gg2 t1 t2 B0
    linarith
  subst t0
  have big1 : 2 ≤ o1 := by
    by_contra hn
    have : (o1:ℝ) ≤ 1 := by exact_mod_cast (by omega : o1 ≤ 1)
    clear * - this key gg0 gg1 gg2 t1 t2 B0 g1 c1'
    push_cast at g1 key; linarith
  have big2 : 2 ≤ o2 := by
    by_contra hn
    have : (o2:ℝ) ≤ 1 := by exact_mod_cast (by omega : o2 ≤ 1)
    clear * - this key gg0 gg1 gg2 t1 t2 B0 g2 c2'
    push_cast at g2 key; linarith
  have B1 : 1000 * B < 71 + 1 := by
    clear * - key gg0 gg1 gg2 t1 t2
    push_cast at key; linarith
  have q1 : (177 * ((RB:ℤ) - 4) + 333 * DB - 176 * OB : ℤ) < 72 := by
    have : 177 * ((RB:ℝ) - 4) + 333 * DB - 176 * OB < 72 := by linarith only [q1, B1]
    exact_mod_cast this
  have q2 : (333 * ((RB:ℤ) - 4) + 333 * DB - 176 * OB : ℤ) < 72 := by
    have : 333 * ((RB:ℝ) - 4) + 333 * DB - 176 * OB < 72 := by linarith only [q2, B1]
    exact_mod_cast this
  have un := un rfl
  rw [l] at e5
  have v1 : g = 0 ∧ f = 1 := by clear * - e5 f1; omega
  obtain ⟨rfl, rfl⟩ := v1
  have p6 : p ≤ 6 := by clear * - e6 e7 e8 e10 un; omega
  have ob : OB + 4 ≤ p := by clear * - o big1 big2; omega
  have m1 : 14 + 2 * p + 2 * r = WW + 2 * WC := by clear * - e6 e8 e10; omega
  have m2 : 13 ≤ WC + 2 * r + p := by clear * - e6 e8 e9 e10; omega
  have m3 : 14 + 2 * p + 2 * r ≤ 16 + 2 * RB + 2 * D0 + 2 * DB := by
    clear * - m1 w1 w2 c1 c2; omega
  have m4 : WC ≤ 3 + DB := by clear * - w2 r0 b1' b2'; omega
  have m5 : p + r ≤ 2 + RB + DB := by clear * - m3 r0; omega
  clear * - q1 q2 p6 ob m2 m4 m5
  interval_cases p <;> omega

/-- **The second step of 026e.** -/
theorem no_second (h : SecondRow G) : False := by
  obtain ⟨-, ⟨-, b, hb⟩, -⟩ := facts S
  rcases h with ⟨e, h | h⟩ | ⟨e, d, q, l⟩ | ⟨e, h | h⟩
  · exact no_2233 S e h.1 h.2.1 h.2.2
  · exact no_four_rows S (Or.inl ⟨e, h⟩)
  · rcases (by omega : twoCC G = 0 ∨ twoCC G = 2) with q | q
    · exact no_four_rows S (Or.inr (Or.inl ⟨e, d, q, l⟩))
    · exact no_2334 S e d q l
  · exact no_four_rows S (Or.inr (Or.inr (Or.inl ⟨e, h⟩)))
  · exact no_four_rows S (Or.inr (Or.inr (Or.inr ⟨e, h⟩)))

end

theorem secondStep : SecondStep := fun _ _ S h => no_second S h

end CentreDegrees
