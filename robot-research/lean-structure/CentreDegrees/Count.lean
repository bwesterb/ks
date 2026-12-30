import CentreDegrees.Price

/-!
# The first count of 026e
-/

open Classical TriangleRules

namespace CentreDegrees

open EndPrices WeightedWinners
open ThreeLoose (numExtra)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E}

/-- The number of centres with `m = a` and `q = b`. -/
noncomputable def cl (G : SimpleGraph V) (a b : ℕ) : ℕ :=
  ({v | IsShared G v ∧ mm G v = a ∧ qq G v = b} : Finset V).card

/-- Pairs of a centre of degree two with at most one CC and a private neighbour with four or more. -/
noncomputable def heavy (G : SimpleGraph V) : ℕ :=
  ∑ u with Str4 G u, {v ∈ partners G u | ¬IsShared G v ∧ 4 ≤ mm G v}.card

namespace Bows
variable {s : ℕ} (S : WeightedWinners.Bows s G x)
include S

/-- A sum over the centres of a function of `m` and `q`: nine classes. -/
lemma classes {R : Type} [CommSemiring R] (F : ℕ → ℕ → R) : ∑ v with IsShared G v, F (mm G v) (qq G v) =
    cl G 0 0 * F 0 0 + cl G 1 0 * F 1 0 + cl G 1 1 * F 1 1 + cl G 2 0 * F 2 0 + cl G 2 1 * F 2 1 + cl G 2 2 * F 2 2 +
      cl G 3 0 * F 3 0 + cl G 3 1 * F 3 1 + cl G 4 0 * F 4 0 := by
  have e : ∀ a b, (cl G a b : R) * F a b =
      ∑ v with IsShared G v, if mm G v = a ∧ qq G v = b then F a b else 0 := fun a b => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]; rfl
  simp only [e, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v hv => ?_
  have k := WeightedWinners.Bows.kk_shared S (Finset.mem_filter.1 hv).2
  have q := WeightedWinners.Bows.qq_le' S v
  have m4 : mm G v ≤ 4 := by unfold kk at k; omega
  have q2 : qq G v ≤ 2 := by unfold kk at k; omega
  have sum : mm G v + qq G v ≤ 4 := by unfold kk at k; omega
  generalize mm G v = m at *
  generalize qq G v = r at *
  interval_cases m <;> interval_cases r <;> first | omega | simp

/-- The ends at the strong centres. -/
lemma sum_j7 : ∑ v with ¬IsShared G v, j7 G v = 3 * cl G 3 0 + 2 * cl G 3 1 := by
  have h : ∑ v with ¬IsShared G v, {u ∈ partners G v | Str7 G u}.card =
      ∑ u with Str7 G u, {v ∈ partners G u | ¬IsShared G v}.card := by
    convert sum_ends (G := G) (fun v => ¬IsShared G v) (Str7 G)
  have h2 : ∑ u with Str7 G u, {v ∈ partners G u | ¬IsShared G v}.card =
      ∑ v with IsShared G v, if mm G v = 3 then 3 - qq G v else 0 := by
    rw [← Finset.sum_filter, Finset.filter_filter]
    refine Finset.sum_congr (by ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl) fun u hu => ?_
    have hu : Str7 G u := (Finset.mem_filter.1 hu).2
    have h := card_not (partners G u) (IsShared G)
    have e2 : (partners G u).card = 3 := hu.2
    have e1 : {v ∈ partners G u | IsShared G v}.card = qq G u := rfl
    omega
  unfold j7
  rw [h, h2]
  have := classes S (R := ℕ) (fun m q => if m = 3 then 3 - q else 0)
  simp at this; rw [this]; ring

lemma sum_j4 : ∑ v with ¬IsShared G v, j4 G v = ∑ u with Str4 G u, lt G u := by
  have h : ∑ v with ¬IsShared G v ∧ mm G v ≤ 3, {u ∈ partners G v | Str4 G u}.card =
      ∑ u with Str4 G u, {v ∈ partners G u | ¬IsShared G v ∧ mm G v ≤ 3}.card := by
    convert sum_ends (G := G) (fun v => ¬IsShared G v ∧ mm G v ≤ 3) (Str4 G)
  unfold lt
  rw [← h, ← Finset.filter_filter, Finset.sum_filter (fun v => mm G v ≤ 3)]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold j4
  split_ifs with h3 <;> simp [h3]

/-- The ends at the centres of degree two. -/
lemma sum_lt : ∑ u with Str4 G u, lt G u + heavy G = 2 * cl G 2 0 + cl G 2 1 := by
  unfold heavy
  rw [← Finset.sum_add_distrib]
  have h2 : ∑ u with Str4 G u, (lt G u + {v ∈ partners G u | ¬IsShared G v ∧ 4 ≤ mm G v}.card) =
      ∑ v with IsShared G v, if mm G v = 2 ∧ qq G v ≤ 1 then 2 - qq G v else 0 := by
    rw [← Finset.sum_filter, Finset.filter_filter]
    refine Finset.sum_congr (by ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl) fun u hu => ?_
    have hu : Str4 G u := (Finset.mem_filter.1 hu).2
    have h := card_not (partners G u) (IsShared G)
    have e2 : (partners G u).card = 2 := hu.2.1
    have e1 : {v ∈ partners G u | IsShared G v}.card = qq G u := rfl
    have e3 : {v ∈ partners G u | ¬IsShared G v ∧ mm G v ≤ 3}.card + {v ∈ partners G u | ¬IsShared G v ∧ 4 ≤ mm G v}.card =
        {v ∈ partners G u | ¬IsShared G v}.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun v h1 h2 => by
        have := (Finset.mem_filter.1 h1).2.2; have := (Finset.mem_filter.1 h2).2.2; omega)]
      congr 1; ext v
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact ⟨h.1, h.2.1⟩
      · intro h
        rcases Nat.lt_or_ge (mm G v) 4 with h' | h'
        · exact Or.inl ⟨h.1, h.2, by omega⟩
        · exact Or.inr ⟨h.1, h.2, h'⟩
    change {v ∈ partners G u | ¬IsShared G v ∧ mm G v ≤ 3}.card + _ = _
    omega
  rw [h2]
  have := classes S (R := ℕ) (fun m q => if m = 2 ∧ q ≤ 1 then 2 - q else 0)
  simp at this; rw [this]; ring

/-- **The whole count**, with gains `g` at the private rays. -/
theorem total {Tr : V → V → Prop} (hT : IsTreat G x Tr) {g : V → ℝ}
    (hg : ∀ v, ¬IsShared G v → cost G x Tr v ≤ bnd G Tr v - g v) :
    (10:ℝ) ^ 7 + ∑ v with ¬IsShared G v, g v ≤ (33 - 2 * s) * (311049 - 2 * 26240) +
      26240 * ((2 * numExtra G : ℕ) - (∑ v with IsShared G v, mm G v : ℕ)) - 258569 / 2 * (lack G : ℝ)
      + 68151 / 2 * (3 * cl G 3 0 + 2 * cl G 3 1 : ℕ) - 16333 / 2 * (2 * cl G 2 0 + cl G 2 1 : ℕ) + 16333 / 2 * (heavy G : ℝ)
      - 43649 / 2 * (∑ v with ¬IsShared G v, chosenBy G Tr v : ℕ)
      + 64285 / 2 * (({v | ¬IsShared G v ∧ Treated Tr v} : Finset V).card : ℝ)
      + (234944 * (cl G 1 0 + cl G 1 1) + 469888 * (cl G 2 0 + cl G 2 1 + cl G 2 2) + 437737 * cl G 3 0 +
        481736 * cl G 3 1 + 622096 * cl G 4 0) := by
  have h0 := cost_total S Tr
  have h1 := Finset.sum_le_sum (s := Finset.univ.filter (IsShared G)) fun v hv =>
    cost_shared S hT (Finset.mem_filter.1 hv).2
  have h2 := Finset.sum_le_sum (s := Finset.univ.filter fun v => ¬IsShared G v) fun v hv => hg v (Finset.mem_filter.1 hv).2
  have c25 : ((Finset.univ.filter fun v => ¬IsShared G v).card : ℝ) = 33 - 2 * s := by
    have : (Finset.univ.filter fun v => ¬IsShared G v).card + 2 * s = 33 := by
      convert WeightedWinners.Bows.card_private S
    rw [eq_sub_iff_add_eq]; exact_mod_cast this
  have s1 : ∑ v with IsShared G v, bndS G v = (234944 * (cl G 1 0 + cl G 1 1) + 469888 * (cl G 2 0 + cl G 2 1 + cl G 2 2) +
      437737 * cl G 3 0 + 481736 * cl G 3 1 + 622096 * cl G 4 0) - 45076 * (∑ u with Str4 G u, lt G u : ℕ) := by
    unfold bndS
    rw [Finset.sum_sub_distrib]
    congr 1
    · have := classes S (R := ℝ) (fun m q => if m = 1 then (234944 : ℝ) else if m = 2 then (469888 : ℝ) else
        if m = 3 then (if q = 0 then (437737 : ℝ) else 481736) else if m = 4 then (622096 : ℝ) else 0)
      simp at this; rw [this]; ring
    · rw [← Finset.sum_filter, Finset.filter_filter, ← Finset.mul_sum]
      push_cast
      congr 2
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have e2 : (∑ v with ¬IsShared G v, (mm G v : ℝ)) =
      ((2 * numExtra G : ℕ) : ℝ) - ((∑ v with IsShared G v, mm G v : ℕ) : ℝ) := by
    have h := WeightedWinners.Bows.sum_mm_split S
    rw [eq_sub_iff_add_eq, add_comm]
    exact_mod_cast h
  have s2 : ∑ v with ¬IsShared G v, bnd G Tr v = (33 - 2 * s) * (311049 - 2 * 26240) +
      26240 * ((2 * numExtra G : ℕ) - (∑ v with IsShared G v, mm G v : ℕ)) - 258569 / 2 * (lack G : ℝ)
      + 68151 / 2 * (∑ v with ¬IsShared G v, j7 G v : ℕ) + 73819 / 2 * (∑ v with ¬IsShared G v, j4 G v : ℕ)
      - 43649 / 2 * (∑ v with ¬IsShared G v, chosenBy G Tr v : ℕ)
      + 64285 / 2 * (({v | ¬IsShared G v ∧ Treated Tr v} : Finset V).card : ℝ) := by
    unfold bnd lack
    have ct : (({v | ¬IsShared G v ∧ Treated Tr v} : Finset V).card : ℝ) =
        ∑ v with ¬IsShared G v, if Treated Tr v then (1:ℝ) else 0 := by
      rw [← Finset.filter_filter, Finset.sum_boole]
    rw [← e2, ← c25, ct]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
      nsmul_eq_mul]
    push_cast; ring
  have s3 := sum_lt S
  have s3 : ((∑ u with Str4 G u, lt G u : ℕ) : ℝ) + heavy G = (2 * cl G 2 0 + cl G 2 1 : ℕ) := by exact_mod_cast s3
  rw [Finset.sum_sub_distrib, s2, sum_j7 S, sum_j4 S] at h2
  rw [s1] at h1
  linarith

/-! ### Deficient rays -/

/-- A private ray with a neighbour outside: at most two of its extra neighbours lie in loose bases if it is loose. -/
lemma loose_two (h4 : s = 4) {v : V} (hv : ¬IsShared G v) (hz : zz G v = 0) :
    {u ∈ partners G v | ¬IsShared G u ∧ zz G u = 0}.card ≤ 2 := by
  have c := WeightedWinners.Bows.card_loose_bases S
  choose! f f1 f2 using fun u (h : ¬IsShared G u ∧ zz G u = 0) => WeightedWinners.Bows.loose_base S h.1 h.2
  have hv' : v ∉ {u ∈ partners G v | ¬IsShared G u ∧ zz G u = 0} := fun h =>
    (mem_partners.1 (Finset.mem_filter.1 h).1).1.ne rfl
  have : (insert v {u ∈ partners G v | ¬IsShared G u ∧ zz G u = 0}).card ≤ ((bases G).filter fun t => dd G t = 0).card := by
    refine Finset.card_le_card_of_injOn f (fun u hu => ?_) ?_
    · rcases Finset.mem_insert.1 hu with rfl | hu
      · exact f1 _ ⟨hv, hz⟩
      · exact f1 u (Finset.mem_filter.1 hu).2
    · have key : ∀ u, u ∈ {u ∈ partners G v | ¬IsShared G u ∧ zz G u = 0} → f v ≠ f u := fun u hu e => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
        exact (partner_iff.1 (mem_partners.1 h1)).2
          ⟨f v, (Finset.mem_filter.1 (f1 v ⟨hv, hz⟩)).1, f2 v ⟨hv, hz⟩, by rw [e]; exact f2 u h2⟩
      intro u hu w hw huw
      rcases Finset.mem_insert.1 hu with rfl | hu <;> rcases Finset.mem_insert.1 hw with rfl | hw
      · rfl
      · exact absurd huw (key w hw)
      · exact absurd huw.symm (key u hu)
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
        obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hw
        have h1 := mem_partners.1 h1
        have h3 := mem_partners.1 h3
        by_contra hne
        have b := (Finset.mem_filter.1 (f1 u h2)).1
        have := mem_of_two (WeightedWinners.Bows.sq S) b (f2 u h2) (by rw [huw]; exact f2 w h4) hne h1.1 h3.1
        exact (partner_iff.1 h1).2 ⟨_, b, this, f2 u h2⟩
  rw [Finset.card_insert_of_notMem hv'] at this
  omega

/-- A heavy neighbour of a centre of degree two has a deficient neighbour without shared neighbour. -/
lemma heavy_partner (h4 : s = 4) {u v : V} (hu : Str4 G u) (hv : ¬IsShared G v) (h : Partner G u v) (hm : 4 ≤ mm G v) :
    qq G v = 1 ∧ ∃ w, ¬IsShared G w ∧ Partner G v w ∧ mm G w = 1 ∧ qq G w = 0 := by
  have k := WeightedWinners.Bows.pair S h
  have q1 : 0 < qq G v := Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨mem_partners.2 (partner_symm h), hu.1⟩⟩
  have m2 := hu.2.1
  have hk : mm G v = 4 ∧ qq G v = 1 ∧ zz G v = 0 := by unfold kk at k; omega
  refine ⟨hk.2.1, ?_⟩
  have l := loose_two S h4 hv hk.2.2
  have c := card_not (partners G v) (IsShared G)
  have c1 : (partners G v).card = 4 := hk.1
  have c2 : {w ∈ partners G v | IsShared G w}.card = 1 := hk.2.1
  obtain ⟨w, hw, hn⟩ : ∃ w ∈ {w ∈ partners G v | ¬IsShared G w}, w ∉ {u ∈ partners G v | ¬IsShared G u ∧ zz G u = 0} := by
    by_contra hh
    push Not at hh
    have := Finset.card_le_card (show {w ∈ partners G v | ¬IsShared G w} ⊆ _ from fun w hw => hh w hw)
    omega
  obtain ⟨w1, w2⟩ := Finset.mem_filter.1 hw
  have z1 : zz G w ≠ 0 := fun e => hn (Finset.mem_filter.2 ⟨w1, w2, e⟩)
  have w1 := mem_partners.1 w1
  have k' := WeightedWinners.Bows.pair S w1
  have pw : 0 < mm G w := Finset.card_pos.2 ⟨v, mem_partners.2 (partner_symm w1)⟩
  exact ⟨w, w2, w1, by unfold kk at k'; omega, by unfold kk at k'; omega⟩

lemma uniq_partner {w a b : V} (h : mm G w = 1) (ha : Partner G w a) (hb : Partner G w b) : a = b :=
  Finset.card_le_one.1 (show (partners G w).card ≤ 1 from h.le) a (mem_partners.2 ha) b (mem_partners.2 hb)

/-- **Deficient rays**: one for each centre of degree four, another for each heavy neighbour of a centre of degree
two. -/
lemma lack_ge (h4 : s = 4) : cl G 4 0 + heavy G ≤ lack G := by
  have a : cl G 4 0 ≤ ({v | ¬IsShared G v ∧ mm G v = 1 ∧ qq G v = 1} : Finset V).card := by
    choose! f f1 f2 f3 f4 using fun v (h : IsShared G v ∧ mm G v = 4) =>
      WeightedWinners.Bows.four_partner S h.1 h.2
    refine Finset.card_le_card_of_injOn f (fun v hv => ?_) fun v hv w hw hvw => ?_
    · have hv := (Finset.mem_filter.1 hv).2
      have hv := And.intro hv.1 hv.2.1
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, f1 v hv, f3 v hv, f4 v hv⟩)
    · have hv := (Finset.mem_filter.1 hv).2
      have hw := (Finset.mem_filter.1 hw).2
      have hv := And.intro hv.1 hv.2.1
      have hw := And.intro hw.1 hw.2.1
      exact uniq_partner S (f3 v hv) (partner_symm (f2 v hv)) (by rw [hvw]; exact partner_symm (f2 w hw))
  have b : heavy G ≤ ({v | ¬IsShared G v ∧ mm G v = 1 ∧ qq G v = 0} : Finset V).card := by
    unfold heavy
    rw [← Finset.card_sigma]
    have : Nonempty V := Fintype.card_pos_iff.1 (by have := S.rays; omega)
    choose! f f1 f2 f3 f4 using fun (p : (_ : V) × V) (h : Str4 G p.1 ∧ ¬IsShared G p.2 ∧ Partner G p.1 p.2 ∧ 4 ≤ mm G p.2) =>
      (heavy_partner S h4 h.1 h.2.1 h.2.2.1 h.2.2.2).2
    have M : ∀ p ∈ (Finset.univ.filter (Str4 G)).sigma fun u => {v ∈ partners G u | ¬IsShared G v ∧ 4 ≤ mm G v},
        Str4 G p.1 ∧ ¬IsShared G p.2 ∧ Partner G p.1 p.2 ∧ 4 ≤ mm G p.2 := fun p hp => by
      obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hp
      obtain ⟨h2, h3, h4⟩ := Finset.mem_filter.1 h2
      exact ⟨(Finset.mem_filter.1 h1).2, h3, mem_partners.1 h2, h4⟩
    refine Finset.card_le_card_of_injOn f (fun p hp => ?_) fun p hp q hq hpq => ?_
    · have hp := M p hp
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, f1 p hp, f3 p hp, f4 p hp⟩)
    · have hp := M p hp
      have hq := M q hq
      have e2 : p.2 = q.2 := uniq_partner S (f3 p hp) (partner_symm (f2 p hp)) (by rw [hpq]; exact partner_symm (f2 q hq))
      have e1 : p.1 = q.1 := WeightedWinners.Bows.uniq_shared S
        (heavy_partner S h4 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).1 (partner_symm hp.2.2.1)
        (by rw [e2]; exact partner_symm hq.2.2.1) hp.1.1 hq.1.1
      obtain ⟨p1, p2⟩ := p
      obtain ⟨q1, q2⟩ := q
      simp only at e1 e2
      subst e1 e2; rfl
  refine (add_le_add a b).trans ?_
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun v h1 h2 => by
    have := (Finset.mem_filter.1 h1).2.2.2; have := (Finset.mem_filter.1 h2).2.2.2; omega)]
  unfold lack
  rw [Finset.card_eq_sum_ones]
  refine (Finset.sum_le_sum (g := fun v => 2 - mm G v) fun v hv => ?_).trans
    (Finset.sum_le_sum_of_subset fun v hv => ?_)
  · rcases Finset.mem_union.1 hv with h | h <;> have := (Finset.mem_filter.1 h).2.2.1 <;> omega
  · rcases Finset.mem_union.1 hv with h | h <;>
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2.1⟩

/-! ### CC -/

/-- Centres with `m + q = 4` and a CC: each neighbour among the centres has no other CC. -/
lemma cc_match : cl G 3 1 + 2 * cl G 2 2 ≤ cl G 1 1 + cl G 2 1 := by
  set A : V → Prop := fun v => IsShared G v ∧ mm G v + qq G v = 4 ∧ 0 < qq G v with hA
  set B : V → Prop := fun v => IsShared G v ∧ mm G v ≤ 2 ∧ qq G v = 1 with hB
  have h : ∑ v with A v, {u ∈ partners G v | B u}.card = ∑ u with B u, {v ∈ partners G u | A v}.card := by
    convert sum_ends (G := G) A B
  have h1 : ∑ v with A v, {u ∈ partners G v | B u}.card = cl G 3 1 + 2 * cl G 2 2 := by
    have := classes S (R := ℕ) (fun m q => if m + q = 4 ∧ 0 < q then q else 0)
    simp at this
    rw [show cl G 3 1 + 2 * cl G 2 2 = cl G 2 2 * 2 + cl G 3 1 by ring, ← this, ← Finset.sum_filter, Finset.filter_filter]
    refine Finset.sum_congr (by ext v; simp [hA]) fun v hv => ?_
    have hv := (Finset.mem_filter.1 hv).2
    unfold qq
    congr 1
    refine Finset.filter_congr fun u hu => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    have p := mem_partners.1 hu
    have k := WeightedWinners.Bows.pair S p
    have q1 : 0 < qq G u := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨mem_partners.2 (partner_symm p), hv.1⟩⟩
    have q2 := WeightedWinners.Bows.qq_le' S u
    have := hv.2.1
    unfold kk at k; omega
  have h2 : ∑ u with B u, {v ∈ partners G u | A v}.card ≤ cl G 1 1 + cl G 2 1 := by
    have := classes S (R := ℕ) (fun m q => if m ≤ 2 ∧ q = 1 then q else 0)
    simp at this
    rw [← this, ← Finset.sum_filter, Finset.filter_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _) |>.trans' (Finset.sum_le_sum fun u hu => ?_)
    · intro v hv; simpa [hB] using hv
    · exact Finset.card_le_card fun v hv => Finset.mem_filter.2
        ⟨(Finset.mem_filter.1 hv).1, (Finset.mem_filter.1 hv).2.1⟩
  omega

omit S in
/-- The number of ends of CC is even. -/
lemma twoCC_even : ∃ b, twoCC G = 2 * b := by
  let H : SimpleGraph V := ⟨fun a b => Partner G a b ∧ IsShared G a ∧ IsShared G b, ⟨fun a b h =>
    ⟨partner_symm h.1, h.2.2, h.2.1⟩⟩, ⟨fun a h => h.1.1.ne rfl⟩⟩
  have h := H.sum_degrees_eq_twice_card_edges
  refine ⟨_, Eq.trans ?_ h⟩
  unfold twoCC
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  split_ifs with hv
  · unfold qq; congr 1; ext u
    simp [H, hv, mem_partners]
  · symm; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    exact hv hu.2.1

end Bows

end CentreDegrees
