import CentreDegrees.Ends
import CentreDegrees.First

/-!
# The count with gains, and the shape of a system with a centre of degree four  (math-model 026e)
-/

open Classical TriangleRules

namespace CentreDegrees

open EndPrices WeightedWinners
open ThreeLoose (numExtra)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E}

/-- The right side of the first inequality, times two (`first_ineq`: at least `2 · 10⁷`). -/
noncomputable def rhs (G : SimpleGraph V) : ℤ := 25 * (2 * 311049 - 4 * 26240) +
      52480 * (2 * numExtra G - (cl G 1 0 + cl G 1 1 + 2 * (cl G 2 0 + cl G 2 1 + cl G 2 2) +
      3 * (cl G 3 0 + cl G 3 1) + 4 * cl G 4 0)) - 258569 * lack G
      + 68151 * (3 * cl G 3 0 + 2 * cl G 3 1) - 16333 * (2 * cl G 2 0 + cl G 2 1) + 16333 * heavy G
      + 2 * (234944 * (cl G 1 0 + cl G 1 1) + 469888 * (cl G 2 0 + cl G 2 1 + cl G 2 2) + 437737 * cl G 3 0 +
        481736 * cl G 3 1 + 622096 * cl G 4 0)

section
variable (S : Sys G x)
include S

/-- **The gains at the wings are paid by the slack of the first count.** -/
theorem slack {Tr : V → V → Prop} (hT : IsTreat G x Tr) {Om : V → V → Prop}
    (hw : ∀ X v, IsShared G X → v ∈ mates G X →
      cost G x Tr v ≤ bnd G Tr v - 58800 * ∑ u ∈ partners G v, gain x Om X v u) :
    2 * 10 ^ 7 + 117600 * ∑ p ∈ (Cn G).offDiag, TT G x Om p.1 p.2 ≤ (rhs G : ℝ)
      - 43649 * (∑ v with ¬IsShared G v, chosenBy G Tr v : ℕ)
      + 64285 * (({v | ¬IsShared G v ∧ Treated Tr v} : Finset V).card : ℝ) := by
  choose! c hc using fun v (h : Wing G v) => WeightedWinners.Sys.centre_of h
  have cu : ∀ X v, IsShared G X → v ∈ mates G X → c v = X := fun X v hX hv => by
    obtain ⟨h1, h2⟩ := hc v (WeightedWinners.Sys.wing_of S hX hv)
    exact WeightedWinners.Sys.mate_unique S h1 hX h2 hv
  have h := Bows.total S hT (g := fun v => if Wing G v then 58800 * ∑ u ∈ partners G v, gain x Om (c v) v u else 0)
    fun v hv => by
      by_cases hW : Wing G v
      · simp only [hW, if_true]
        exact hw _ _ (hc v hW).1 (hc v hW).2
      · simp only [hW, if_false, sub_zero]
        exact Bows.cost_private S hT hv
  have e : ∑ v with ¬IsShared G v, (if Wing G v then 58800 * ∑ u ∈ partners G v, gain x Om (c v) v u else 0) =
      58800 * ∑ v ∈ Wn G, ∑ u ∈ partners G v, gain x Om (c v) v u := by
    rw [← Finset.sum_filter, Finset.filter_filter, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr (by ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Wn]; exact
      ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩) fun _ _ => rfl
  rw [e, (counts S).2.2] at h
  have g := WeightedWinners.Sys.gain_le S Om c cu
  unfold rhs
  push_cast at h ⊢
  linarith

/-- A private ray with at most two extra neighbours, with the gains of all its ends. -/
lemma cost_low {Tr : V → V → Prop} (hT : IsTreat G x Tr) {Om : V → V → Prop} {X v : V} (hX : IsShared G X)
    (hv : v ∈ mates G X) (h2 : mm G v ≤ 2) (ho : ∀ u, ¬Om v u) :
    cost G x Tr v ≤ bnd G Tr v - 58800 * ∑ u ∈ partners G v, gain x Om X v u := by
  have hW := WeightedWinners.Sys.wing_of S hX hv
  obtain ⟨had, t, ht, hXt, hvt⟩ := mem_mates.1 hv
  have nt : ¬Treated Tr v := fun ⟨u, hu⟩ => by have := hT.three hu; omega
  have c := Bows.cost_sum S hT hW.1 ht hvt hXt had.ne nt
  rw [Finset.sum_sub_distrib, Bows.sum_pr S hT, ← Finset.mul_sum] at c
  have e : ∑ u ∈ partners G v, gain x Om X v u = ∑ u ∈ partners G v, Fd (x u) (x X) :=
    Finset.sum_congr rfl fun u _ => by unfold gain; rw [if_neg (ho u)]
  have key : (311049 / 2 : ℝ) * mm G v ≤ 311049 + ((mm G v : ℝ) - 2) * 26240 - 258569 / 2 * ((2 - mm G v : ℕ) : ℝ) := by
    interval_cases mm G v <;> norm_num
  unfold bnd
  rw [e, if_neg nt]
  linarith

omit S in
lemma card_RR_sum (X Y : V) : (RR G X Y).card = ∑ v ∈ mates G X, {u ∈ mates G Y | Partner G v u}.card := by
  unfold RR
  rw [Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]

/-- The ends at the wings of `X` that go to other bow-ties. -/
lemma side_sum {X : V} (hX : IsShared G X) : ∑ v ∈ mates G X, (qq G v + nb G (Wing G) v) ≤
    ∑ Y ∈ (Cn G).erase X, ((RR G X Y).card + (Arr G X Y).card) := by
  have np : ∀ v ∈ mates G X, ¬Partner G v X := fun v hv h => by
    obtain ⟨-, t, ht, a, b⟩ := mem_mates.1 hv
    exact (partner_iff.1 h).2 ⟨t, ht, b, a⟩
  have a : ∀ v ∈ mates G X, qq G v ≤ ∑ Y ∈ (Cn G).erase X, if Partner G v Y then 1 else 0 := fun v hv => by
    rw [← Finset.card_filter]
    refine Finset.card_le_card fun u hu => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨fun e => np v hv (e ▸ mem_partners.1 h1), mem_Cn.2 h2⟩, mem_partners.1 h1⟩
  have b : ∀ v ∈ mates G X, nb G (Wing G) v ≤ ∑ Y ∈ (Cn G).erase X, {u ∈ mates G Y | Partner G v u}.card := fun v hv => by
    refine le_trans (Finset.card_le_card fun u hu => ?_) Finset.card_biUnion_le
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    obtain ⟨Y, hY, hu⟩ := WeightedWinners.Sys.centre_of h2
    have h1 := mem_partners.1 h1
    refine Finset.mem_biUnion.2 ⟨Y, Finset.mem_erase.2 ⟨fun e => ?_, mem_Cn.2 hY⟩, Finset.mem_filter.2 ⟨hu, h1⟩⟩
    subst e
    exact h1.2 ⟨Y, (mem_mates.1 hv).1.symm, (mem_mates.1 hu).1.symm⟩
  refine (Finset.sum_le_sum fun v hv => add_le_add (a v hv) (b v hv)).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := mates G X), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [card_RR_sum, ← Finset.card_filter, add_comm]; rfl

/-- One bow-tie and the loose bases. -/
lemma loose_one {X : V} (hX : IsShared G X) : ∑ v ∈ mates G X, nb G (Lo G) v + 2 * nb G (Lo G) X ≤ 6 := by
  have h1 := Finset.sum_le_sum fun v (_ : v ∈ mates G X) => WeightedWinners.Sys.nb_loose S v
  rw [Finset.sum_comm] at h1
  have h2 := WeightedWinners.Sys.nb_loose S X
  have h3 := Finset.sum_le_sum fun t (ht : t ∈ (bases G).filter fun t => dd G t = 0) =>
    WeightedWinners.Sys.loose_pair S hX (Finset.mem_filter.1 ht).1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, WeightedWinners.Sys.card_loose_bases S] at h3
  simp only [smul_eq_mul] at h3
  omega

/-- **The deficient rays, if there are only as many as centres of degree four**: each belongs to one. -/
lemma deficient (hl : lack G = cl G 4 0) : ∃ f : V → V,
    (∀ X, IsShared G X → mm G X = 4 → ¬IsShared G (f X) ∧ Partner G X (f X) ∧ mm G (f X) = 1 ∧ qq G (f X) = 1) ∧
    ∀ v, ¬IsShared G v → mm G v < 2 → ∃ X, IsShared G X ∧ mm G X = 4 ∧ v = f X := by
  choose! f f1 f2 f3 f4 using fun v (h : IsShared G v ∧ mm G v = 4) =>
    WeightedWinners.Bows.four_partner S h.1 h.2
  refine ⟨f, fun X a b => ⟨f1 X ⟨a, b⟩, f2 X ⟨a, b⟩, f3 X ⟨a, b⟩, f4 X ⟨a, b⟩⟩, ?_⟩
  set F : Finset V := {v | IsShared G v ∧ mm G v = 4 ∧ qq G v = 0} with hF
  set D : Finset V := {v | ¬IsShared G v ∧ mm G v < 2} with hD
  have mF : ∀ v ∈ F, IsShared G v ∧ mm G v = 4 := fun v hv => by
    have := (Finset.mem_filter.1 hv).2; exact ⟨this.1, this.2.1⟩
  have inj : Set.InjOn f F := fun v hv w hw e => by
    have hv := mF v hv; have hw := mF w hw
    exact Bows.uniq_partner S (f3 v hv) (partner_symm (f2 v hv)) (by rw [e]; exact partner_symm (f2 w hw))
  have c1 : (F.image f).card = lack G := by rw [Finset.card_image_of_injOn inj, hl]; rfl
  have c2 : D.card ≤ lack G := by
    rw [Finset.card_eq_sum_ones]
    unfold lack
    refine (Finset.sum_le_sum (g := fun v => 2 - mm G v) fun v hv => ?_).trans
      (Finset.sum_le_sum_of_subset fun v hv => ?_)
    · have := (Finset.mem_filter.1 hv).2.2; omega
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv).2.1⟩
  have s : F.image f ⊆ D := fun v hv => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    have hw := mF w hw
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, f1 w hw, by rw [f3 w hw]; norm_num⟩
  have e := Finset.eq_of_subset_of_card_le s (by omega)
  intro v h1 h2
  have : v ∈ F.image f := by rw [e]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 this
  exact ⟨w, (mF w hw).1, (mF w hw).2, rfl⟩

end

/-- **What a centre `X` of degree four forces**, if its bow-tie has no deficient wing: `D` is the deficient wing at
the arrow of `X`, in the bow-tie of `Y₀`. -/
structure FourAt (G : SimpleGraph V) (X Y₀ Y₁ Y₂ D : V) : Prop where
  cn : Cn G = {X, Y₀, Y₁, Y₂}
  ne : X ≠ Y₀ ∧ X ≠ Y₁ ∧ X ≠ Y₂ ∧ Y₀ ≠ Y₁ ∧ Y₀ ≠ Y₂ ∧ Y₁ ≠ Y₂
  m4 : mm G X = 4
  q0 : qq G X = 0
  arrow : D ∈ Arr G Y₀ X
  one : mm G D = 1
  two : ∀ v ∈ mates G X, mm G v = 2
  c0 : (RR G X Y₀).card = 2 ∧ (Arr G X Y₀).card = 0
  c1 : (RR G X Y₁).card + (Arr G X Y₁).card = 3
  c2 : (RR G X Y₂).card + (Arr G X Y₂).card = 3

section
variable (S : Sys G x)
include S

theorem exists_four (hl : lack G = cl G 4 0) (h1 : 1 ≤ cl G 4 0) (h2 : cl G 4 0 ≤ 2) :
    ∃ X Y₀ Y₁ Y₂ D, FourAt G X Y₀ Y₁ Y₂ D := by
  obtain ⟨f, hf, hd⟩ := deficient S hl
  have mF : ∀ v, v ∈ ({v | IsShared G v ∧ mm G v = 4 ∧ qq G v = 0} : Finset V) ↔ IsShared G v ∧ mm G v = 4 := fun v => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
    have := WeightedWinners.Bows.kk_shared S h.1; have := h.2
    unfold kk at *; omega
  have no : ∀ X v, v ∈ mates G X → ¬Partner G X v := fun X v hv h => by
    obtain ⟨-, t, ht, a, b⟩ := mem_mates.1 hv
    exact (partner_iff.1 h).2 ⟨t, ht, a, b⟩
  -- a bow-tie without deficient wing
  obtain ⟨X, hX, m4, ok⟩ : ∃ X, IsShared G X ∧ mm G X = 4 ∧ ∀ v ∈ mates G X, 2 ≤ mm G v := by
    by_contra hn
    push Not at hn
    obtain ⟨X, hX⟩ := Finset.card_pos.1 (show 0 < ({v | IsShared G v ∧ mm G v = 4 ∧ qq G v = 0} : Finset V).card from h1)
    obtain ⟨sX, mX⟩ := (mF X).1 hX
    obtain ⟨v, hv, lv⟩ := hn X sX mX
    obtain ⟨Z, sZ, mZ, rfl⟩ := hd v (WeightedWinners.Sys.mate_private S sX hv) lv
    obtain ⟨u, hu, lu⟩ := hn Z sZ mZ
    obtain ⟨Z', sZ', mZ', rfl⟩ := hd u (WeightedWinners.Sys.mate_private S sZ hu) lu
    have n1 : X ≠ Z := fun e => no X _ hv (by subst e; exact (hf X sX mX).2.1)
    have n2 : Z ≠ Z' := fun e => no Z _ hu (by subst e; exact (hf Z sZ mZ).2.1)
    have e : X = Z' := by
      by_contra n3
      have : ({X, Z, Z'} : Finset V).card ≤ cl G 4 0 := Finset.card_le_card fun a ha => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> exact (mF _).2 ⟨by assumption, by assumption⟩
      rw [Finset.card_eq_three.2 ⟨X, Z, Z', n1, n3, n2, rfl⟩] at this
      omega
    subst e
    obtain ⟨w, u, H⟩ := WeightedWinners.Sys.two S sX sZ n1
    obtain ⟨i, j, e1⟩ := (H.bX.mem _).1 hv
    obtain ⟨k, l, e2⟩ := (H.bY.mem _).1 hu
    exact H.arrow_two (e2 ▸ (hf X sX mX).2.1.1) (e1 ▸ (hf Z sZ mZ).2.1.1)
  have k4 := WeightedWinners.Bows.kk_shared S hX
  have q0 : qq G X = 0 := by unfold kk at k4; omega
  have wings : ∀ u ∈ partners G X, Wing G u → u = f X := fun u hu hW => by
    have hu := mem_partners.1 hu
    have k := WeightedWinners.Bows.pair S hu
    have q1 : 0 < qq G u := Finset.card_pos.2 ⟨X, Finset.mem_filter.2 ⟨mem_partners.2 (partner_symm hu), hX⟩⟩
    have z1 := hW.2
    obtain ⟨Z, sZ, mZ, rfl⟩ := hd u hW.1 (by unfold kk at k; omega)
    obtain ⟨-, p, -, q⟩ := hf Z sZ mZ
    rw [WeightedWinners.Bows.uniq_shared S q (partner_symm p) (partner_symm hu) sZ hX]
  have t3 := WeightedWinners.Sys.mm_three S X
  have nW : nb G (Wing G) X ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
    rw [wings a (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2,
      wings b (Finset.mem_filter.1 hb).1 (Finset.mem_filter.1 hb).2]
  have lo := loose_one S hX
  have nW' : 0 < nb G (Wing G) X := by omega
  obtain ⟨u, hu⟩ := Finset.card_pos.1 nW'
  obtain ⟨u1, u2⟩ := Finset.mem_filter.1 hu
  obtain rfl := wings u u1 u2
  obtain ⟨-, pD, mD, -⟩ := hf X hX m4
  obtain ⟨Y₀, sY₀, hD⟩ := WeightedWinners.Sys.centre_of u2
  have n0 : X ≠ Y₀ := fun e => no X _ (e ▸ hD) pD
  have aD : f X ∈ Arr G Y₀ X := Finset.mem_filter.2 ⟨hD, partner_symm pD⟩
  obtain ⟨Y₁, Y₂, n12, he⟩ := Finset.card_eq_two.1 (show (((Cn G).erase X).erase Y₀).card = 2 by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨n0.symm, mem_Cn.2 sY₀⟩), Finset.card_erase_of_mem (mem_Cn.2 hX),
      WeightedWinners.Sys.card_C S])
  have m1 : Y₁ ∈ ((Cn G).erase X).erase Y₀ := by rw [he]; simp
  have m2 : Y₂ ∈ ((Cn G).erase X).erase Y₀ := by rw [he]; simp
  simp only [Finset.mem_erase, mem_Cn] at m1 m2
  have e1 : (Cn G).erase X = {Y₀, Y₁, Y₂} := by
    rw [← he, Finset.insert_erase (Finset.mem_erase.2 ⟨n0.symm, mem_Cn.2 sY₀⟩)]
  have e0 : Cn G = {X, Y₀, Y₁, Y₂} := by rw [← e1, Finset.insert_erase (mem_Cn.2 hX)]
  have s := side_sum S hX
  rw [e1, Finset.sum_insert (by simp [m1.1.symm, m2.1.symm]), Finset.sum_pair n12] at s
  obtain ⟨w, u, H⟩ := WeightedWinners.Sys.two S hX sY₀ n0
  obtain ⟨o1, o2⟩ := out_card S.emb H aD
  obtain ⟨w1, u1, H1⟩ := WeightedWinners.Sys.two S hX m1.2.2 m1.2.1.symm
  obtain ⟨w2, u2, H2⟩ := WeightedWinners.Sys.two S hX m2.2.2 m2.2.1.symm
  have r1 := (side (Om := fun _ _ => False) S.emb H1).1
  have r2 := (side (Om := fun _ _ => False) S.emb H2).1
  have sm : ∑ v ∈ mates G X, mm G v = ∑ v ∈ mates G X, (qq G v + nb G (Wing G) v) + ∑ v ∈ mates G X, nb G (Lo G) v := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => WeightedWinners.Sys.mm_three S v
  have c4 := WeightedWinners.Sys.card_mates S hX
  have e8 : ∑ _v ∈ mates G X, 2 = 8 := by rw [Finset.sum_const, c4]; rfl
  have l8 : ∑ _v ∈ mates G X, 2 ≤ ∑ v ∈ mates G X, mm G v := Finset.sum_le_sum ok
  have eq := (Finset.sum_eq_sum_iff_of_le ok).1 (by omega)
  exact ⟨X, Y₀, Y₁, Y₂, f X, e0, ⟨n0, m1.2.1.symm, m2.2.1.symm, m1.1.symm, m2.1.symm, n12⟩, m4, q0, aD, mD,
    fun v hv => (eq v hv).symm, ⟨by omega, o2⟩, by omega, by omega⟩

/-- **The gains around `X`.** -/
theorem four_gain {X Y₀ Y₁ Y₂ D : V} (F : FourAt G X Y₀ Y₁ Y₂ D) {Om : V → V → Prop}
    (n1 : ∀ v ∈ mates G X, ∀ u, ¬Om v u) (n2 : ¬Om D X) : 1 / 3 ≤ TT G x Om X Y₀ + TT G x Om Y₀ X ∧
      58 / 1000 ≤ TT G x Om X Y₁ ∧ 58 / 1000 ≤ TT G x Om X Y₂ := by
  have sh : ∀ Y ∈ ({X, Y₀, Y₁, Y₂} : Finset V), IsShared G Y := fun Y h => mem_Cn.1 (by rw [F.cn]; exact h)
  obtain ⟨w, u, H⟩ := WeightedWinners.Sys.two S (sh X (by simp)) (sh Y₀ (by simp)) F.ne.1
  obtain ⟨w1, u1, H1⟩ := WeightedWinners.Sys.two S (sh X (by simp)) (sh Y₁ (by simp)) F.ne.2.1
  obtain ⟨w2, u2, H2⟩ := WeightedWinners.Sys.two S (sh X (by simp)) (sh Y₂ (by simp)) F.ne.2.2.1
  exact ⟨gain_out S.emb H F.arrow F.c0.1.ge n1 n2, (side S.emb H1).2 F.c1.ge n1, (side S.emb H2).2 F.c2.ge n1⟩

omit S in
/-- The twelve ordered pairs of four centres. -/
lemma sum_four {M : Type} [AddCommMonoid M] {a b c d : V} (h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (hC : Cn G = {a, b, c, d}) (f : V → V → M) : ∑ p ∈ (Cn G).offDiag, f p.1 p.2 =
      ((f a b + f b a) + (f a c + f c a) + (f a d + f d a)) + ((f b c + f c b) + (f b d + f d b) + (f c d + f d c)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have e : (Cn G).offDiag = {(a, b), (b, a), (a, c), (c, a), (a, d), (d, a), (b, c), (c, b), (b, d), (d, b), (c, d), (d, c)} := by
    rw [hC]; ext ⟨p, q⟩
    simp only [Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl, h⟩ <;> simp at h ⊢
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [h1, h2, h3, h4, h5, h6, h1.symm, h2.symm, h3.symm,
        h4.symm, h5.symm, h6.symm]
  rw [e]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, h1, h2, h3, h4, h5, h6, h1.symm, h2.symm, h3.symm,
    h4.symm, h5.symm, h6.symm, false_and, and_false, or_false, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  abel

/-- **A centre of degree four costs `0.449`**: "wing angles" of 026e without any treated ray. -/
theorem four_slack (hl : lack G = cl G 4 0) (h1 : 1 ≤ cl G 4 0) (h2 : cl G 4 0 ≤ 2) :
    2 * 10 ^ 7 + 52802 ≤ rhs G := by
  obtain ⟨X, Y₀, Y₁, Y₂, D, F⟩ := exists_four S hl h1 h2
  have hT : IsTreat G x (fun _ _ => False) := fun _ _ h => h.elim
  set Om : V → V → Prop := fun v _ => ¬(v ∈ mates G X ∨ v = D) with hOm
  have n1 : ∀ v ∈ mates G X, ∀ u, ¬Om v u := fun v hv _ h => h (Or.inl hv)
  have g := four_gain S F n1 (fun h => h (Or.inr rfl))
  have s := slack S hT (Om := Om) fun X' v hX' hv => by
    by_cases h : v ∈ mates G X ∨ v = D
    · refine cost_low S hT hX' hv ?_ fun u hu => hu h
      rcases h with h | rfl
      · exact (F.two v h).le
      · rw [F.one]; norm_num
    · have : ∑ u ∈ partners G v, gain x Om X' v u = 0 := Finset.sum_eq_zero fun u _ => by
        unfold gain; rw [if_pos h]
      rw [this, mul_zero, sub_zero]
      exact Bows.cost_private S hT (WeightedWinners.Sys.mate_private S hX' hv)
  have c0 : ∑ v with ¬IsShared G v, chosenBy G (fun _ _ => False) v = 0 :=
    Finset.sum_eq_zero fun v _ => by simp [chosenBy]
  have t0 : (({v | ¬IsShared G v ∧ Treated (fun _ _ => False) v} : Finset V).card : ℝ) = 0 := by
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨-, -, w, hw⟩ := Finset.mem_filter.1 hv
    exact hw
  rw [c0, t0, sum_four F.ne F.cn (fun a b => TT G x Om a b)] at s
  have nn : ∀ a b, 0 ≤ TT G x Om a b := fun a b => TT_nonneg a b
  have := nn Y₁ X; have := nn Y₂ X; have := nn Y₀ Y₁; have := nn Y₁ Y₀; have := nn Y₀ Y₂; have := nn Y₂ Y₀
  have := nn Y₁ Y₂; have := nn Y₂ Y₁
  have : ((2 * 10 ^ 7 + 52802 : ℤ) : ℝ) ≤ rhs G := by push_cast at s ⊢; linarith [g.1, g.2.1, g.2.2]
  exact_mod_cast this

end

end CentreDegrees
