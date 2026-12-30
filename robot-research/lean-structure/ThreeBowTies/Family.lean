import ThreeBowTies.Statement
import WeightedWinners.Sums

/-!
# The graph of `s` bow-ties and `11 - 2 s` loose bases

The lemmas of `WeightedWinners.Graph`, `Pairs` and `Sums` that do not use "at most three loose bases", for the
structure `Fam s G x` (there: `4 ≤ s`).  The proofs are those of that library.
-/

open Classical TriangleRules
open scoped InnerProductSpace

namespace ThreeBowTies

open EndPrices WeightedWinners
open SharedWinner (basesAt Shared Extra extraDeg)
open ThreeLoose (numExtra)
open TakeOver (Position)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E}

namespace Fam
variable {s : ℕ} (S : Fam s G x)
include S

lemma sq : NoSquare G := noSquare_of S.emb

lemma pair {v u : V} (h : Partner G v u) : kk G v + kk G u ≤ 7 := by
  have := pairTheorem G x S.emb S.unc S.flat v u h
  rw [S.eleven] at this; omega

lemma card_shared : (Finset.univ.filter (IsShared G)).card = s := by
  obtain ⟨c1, c2⟩ := counts S.flat
  have r := S.rays; rw [S.eleven] at c2
  have : numShared G = s := by omega
  exact this

lemma card_private : (Finset.univ.filter fun v => ¬IsShared G v).card + 2 * s = 33 := by
  obtain ⟨c1, c2⟩ := counts S.flat
  have r := S.rays; rw [S.eleven] at c2
  have : numPrivate G + 2 * s = 33 := by omega
  exact this

lemma num_shared {v : V} (h : IsShared G v) : (basesAt (bases G) v).card = 2 := by
  have := numBases_eq S.flat v
  rwa [if_pos h] at this

lemma num_private {v : V} (h : ¬IsShared G v) : (basesAt (bases G) v).card = 1 := by
  have := numBases_eq S.flat v
  rwa [if_neg h] at this

lemma cov (v : V) : ∃ t ∈ bases G, v ∈ t := by
  have h : 0 < (basesAt (bases G) v).card := by
    by_cases h : IsShared G v
    · rw [S.num_shared h]; norm_num
    · rw [S.num_private h]; norm_num
  obtain ⟨t, ht⟩ := Finset.card_pos.1 h
  exact ⟨t, EndPrices.mem_basesAt.1 ht⟩

/-- Two shared rays are in no common base. -/
lemma shared_eq {t : Finset V} (ht : t ∈ bases G) {a b : V} (ha : a ∈ t) (hb : b ∈ t) (sa : IsShared G a)
    (sb : IsShared G b) : a = b :=
  Finset.card_le_one.1 (S.one t ht) a (Finset.mem_filter.2 ⟨ha, sa⟩) b (Finset.mem_filter.2 ⟨hb, sb⟩)

lemma zz_shared {v : V} (h : IsShared G v) : zz G v = 0 := by
  have h1 := zz_sum S.sq v
  rw [if_pos h] at h1
  have h2 : ∑ t ∈ basesAt (bases G) v, dd G t ≤ ∑ _t ∈ basesAt (bases G) v, 1 :=
    Finset.sum_le_sum fun t ht => S.one t (EndPrices.mem_basesAt.1 ht).1
  rw [Finset.sum_const, smul_eq_mul, mul_one] at h2
  unfold numBases at h1
  omega

lemma zz_private {v : V} (h : ¬IsShared G v) : zz G v ≤ 1 := by
  have h1 := zz_sum S.sq v
  rw [if_neg h] at h1
  have h2 : ∑ t ∈ basesAt (bases G) v, dd G t ≤ ∑ _t ∈ basesAt (bases G) v, 1 :=
    Finset.sum_le_sum fun t ht => S.one t (EndPrices.mem_basesAt.1 ht).1
  rw [Finset.sum_const, smul_eq_mul, mul_one, S.num_private h] at h2
  omega

/-- Rule 1': five bases without a neighbour of the ray.  So `z + m + q ≤ 4` for a shared ray. -/
lemma kk_shared {v : V} (h : IsShared G v) : kk G v ≤ 4 := by
  have h1 := touched_flat S.flat S.sq v
  have h2 := rule1' G x S.emb S.unc v (by have := S.num_shared h; exact this.le)
  have h3 : (touched G v).card + {t ∈ G.cliqueFinset 3 | ∀ u ∈ t, ¬G.Adj v u}.card = (bases G).card := by
    rw [← card_not (bases G) (fun t => ∃ u ∈ t, G.Adj v u)]
    congr 2
    · ext t; simp [bases, touched]
    · ext t; simp [bases]
  rw [S.eleven] at h3
  have h4 : numBases G v = 2 := S.num_shared h
  omega

lemma qq_le' (v : V) : qq G v ≤ mm G v := qq_le v

lemma jj_le (v : V) : jj G v ≤ qq G v :=
  Finset.card_le_card fun u hu => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    exact Finset.mem_filter.2 ⟨h1, h2.1⟩

/-- A private ray with a protected extra neighbour. -/
lemma kk_of_prot {v u : V} (h : Partner G v u) (hu : Prot G u) : kk G v ≤ 4 := by
  have := S.pair h
  have h2 : 3 ≤ kk G u := by unfold kk; have := hu.2.1; omega
  omega

lemma jj_pos {v : V} (h : 0 < jj G v) : mm G v + jj G v ≤ 4 - zz G v ∧ zz G v ≤ 4 := by
  obtain ⟨u, hu⟩ := Finset.card_pos.1 h
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
  have := S.kk_of_prot (mem_partners.1 h1) h2
  have := S.jj_le v
  unfold kk at *
  omega

lemma sum_jj : ∑ v with ¬IsShared G v, jj G v = 3 * (Finset.univ.filter (Prot G)).card := by
  unfold jj
  have h : ∑ v with ¬IsShared G v, {u ∈ partners G v | Prot G u}.card =
      ∑ u with Prot G u, {v ∈ partners G u | ¬IsShared G v}.card := by
    convert sum_ends (G := G) (fun v => ¬IsShared G v) (Prot G)
  rw [h]
  have : ∀ u ∈ Finset.univ.filter (Prot G), {v ∈ partners G u | ¬IsShared G v}.card = 3 := by
    intro u hu
    have hu := (Finset.mem_filter.1 hu).2
    have h := card_not (partners G u) (IsShared G)
    have e1 : {v ∈ partners G u | IsShared G v}.card = 0 := hu.2.2
    have e2 : (partners G u).card = 3 := hu.2.1
    omega
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]

lemma sum_mm_split : ∑ v with IsShared G v, mm G v + ∑ v with ¬IsShared G v, mm G v = 2 * numExtra G := by
  rw [Finset.sum_filter_add_sum_filter_not]; exact sum_mm

/-- A shared ray with three extra neighbours, not all private, has a shared partner, unique, with at most two
extra neighbours. -/
lemma three_unprotected {v : V} (h : IsShared G v) (h3 : mm G v = 3) (hp : ¬Prot G v) :
    ∃ u, IsShared G u ∧ Partner G v u ∧ mm G u ≤ 2 ∧ qq G u = 1 := by
  have q0 : 0 < qq G v := Nat.pos_of_ne_zero fun e => hp ⟨h, h3, e⟩
  obtain ⟨u, hu⟩ := Finset.card_pos.1 q0
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
  have h1 := mem_partners.1 h1
  have := S.pair h1
  have q1 : 0 < qq G u := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨mem_partners.2 (partner_symm h1), h⟩⟩
  have := S.qq_le' u
  refine ⟨u, h2, h1, ?_, ?_⟩ <;> unfold kk at * <;> omega

/-- Two shared partners of `u` are equal if `qq u = 1`. -/
lemma uniq_shared {u v w : V} (hq : qq G u = 1) (h1 : Partner G u v) (h2 : Partner G u w) (sv : IsShared G v)
    (sw : IsShared G w) : v = w :=
  Finset.card_le_one.1 hq.le v (Finset.mem_filter.2 ⟨mem_partners.2 h1, sv⟩) w
    (Finset.mem_filter.2 ⟨mem_partners.2 h2, sw⟩)

/-- At most as many unprotected shared rays with three extra neighbours as shared rays with at most two. -/
lemma card_three : (Finset.univ.filter fun v => IsShared G v ∧ mm G v = 3 ∧ ¬Prot G v).card ≤
    (Finset.univ.filter fun v => IsShared G v ∧ mm G v ≤ 2).card := by
  choose! f f1 f2 f3 f4 using fun v (h : IsShared G v ∧ mm G v = 3 ∧ ¬Prot G v) =>
    S.three_unprotected h.1 h.2.1 h.2.2
  refine Finset.card_le_card_of_injOn f (fun v hv => ?_) fun v hv w hw hvw => ?_
  · have hv := (Finset.mem_filter.1 hv).2
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, f1 v hv, f3 v hv⟩)
  · have hv := (Finset.mem_filter.1 hv).2
    have hw := (Finset.mem_filter.1 hw).2
    exact S.uniq_shared (f4 v hv) (partner_symm (f2 v hv)) (by rw [hvw]; exact partner_symm (f2 w hw)) hv.1 hw.1

/-! ### Loose bases -/

/-- A private ray without shared mate lies in a base without shared ray. -/
lemma loose_base {u : V} (hu : ¬IsShared G u) (hz : zz G u = 0) :
    ∃ t ∈ (bases G).filter (fun t => dd G t = 0), u ∈ t := by
  obtain ⟨t, ht, hut⟩ := S.cov u
  refine ⟨t, Finset.mem_filter.2 ⟨ht, ?_⟩, hut⟩
  have h1 := zz_sum S.sq u
  rw [if_neg hu, hz] at h1
  have := Finset.single_le_sum (f := dd G) (fun _ _ => Nat.zero_le _) (EndPrices.mem_basesAt.2 ⟨ht, hut⟩)
  omega

lemma card_loose_bases : ((bases G).filter fun t => dd G t = 0).card + 2 * s = 11 := by
  have h1 : ∑ t ∈ bases G, dd G t = 2 * s := by
    have h := sum_numBases (G := G) (Finset.univ.filter (IsShared G))
    have h2 : ∑ u with IsShared G u, numBases G u = 2 * s := by
      refine (Finset.sum_congr rfl fun u hu => S.num_shared (Finset.mem_filter.1 hu).2).trans ?_
      rw [Finset.sum_const, S.card_shared, smul_eq_mul, mul_comm]
    rw [h2] at h
    rw [h]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold dd; congr 1; ext u; simp
  have h2 : ∀ t ∈ bases G, dd G t = if ¬dd G t = 0 then 1 else 0 := fun t ht => by
    have : dd G t ≤ 1 := S.one t ht
    split_ifs <;> omega
  rw [Finset.sum_congr rfl h2, ← Finset.card_filter] at h1
  have h1 : ((bases G).filter fun t => ¬dd G t = 0).card = 2 * s := by convert h1
  have : ((bases G).filter fun t => dd G t = 0).card + ((bases G).filter fun t => ¬dd G t = 0).card = (bases G).card := by
    convert card_not (bases G) (fun t => dd G t = 0)
  rw [S.eleven] at this
  omega

lemma pos : Position G x := ⟨S.emb.ne_zero, S.emb.orth⟩

omit S in
lemma tri : ∀ t ∈ bases G, G.IsNClique 3 t := fun _ h => EndPrices.mem_bases.1 h

lemma exists_trip {v : V} (h3 : mm G v = 3) : ∃ u₁ u₂ u₃, Trip G x v u₁ u₂ u₃ := by
  obtain ⟨a, b, c, h1, h2, h4, h⟩ := Finset.card_eq_three.1 h3
  obtain ⟨t, ht, hvt⟩ := S.cov v
  obtain ⟨e, f, k1, k2, k3, -⟩ := TakeOver.others (tri t ht) hvt
  by_cases q1 : 0 ≤ quart x e f a * quart x e f b
  · exact ⟨a, b, c, h, h1, h2, h4, e, f, k1, k2, k3, q1⟩
  by_cases q2 : 0 ≤ quart x e f a * quart x e f c
  · exact ⟨a, c, b, by rw [h]; congr 1; exact Finset.pair_comm _ _, h2, h1, h4.symm, e, f, k1, k2, k3, q2⟩
  · refine ⟨b, c, a, by rw [h]; ext z; simp; tauto, h4, h1.symm, h2.symm, e, f, k1, k2, k3, ?_⟩
    push Not at q1 q2
    by_contra q3
    push Not at q3
    have := mul_pos_of_neg_of_neg q1 q2
    nlinarith [sq_nonneg (quart x e f a)]

/-- The two bases of a shared ray. -/
lemma bow {X : V} (h : IsShared G X) : ∃ w, Bow G X w := by
  obtain ⟨s, t, hne, hst⟩ := Finset.card_eq_two.1 (S.num_shared h)
  have hs : s ∈ bases G ∧ X ∈ s := EndPrices.mem_basesAt.1 (by rw [hst]; simp)
  have ht : t ∈ bases G ∧ X ∈ t := EndPrices.mem_basesAt.1 (by rw [hst]; simp)
  obtain ⟨a, b, a1, a2, a3, ea⟩ := TakeOver.others (Fam.tri s hs.1) hs.2
  obtain ⟨c, d, c1, c2, c3, ec⟩ := TakeOver.others (Fam.tri t ht.1) ht.2
  have dis : ∀ y, y ∈ s → y ∈ t → y = X := fun y h1 h2 => by
    by_contra hy
    exact hne (base_unique S.sq hs.1 ht.1 hy h1 hs.2 h2 ht.2)
  have ac : a ≠ c := fun e => a1.ne' (dis a (by rw [ea]; simp) (by rw [ec, e]; simp))
  have ad : a ≠ d := fun e => a1.ne' (dis a (by rw [ea]; simp) (by rw [ec, e]; simp))
  have bc : b ≠ c := fun e => a2.ne' (dis b (by rw [ea]; simp) (by rw [ec, e]; simp))
  have bd : b ≠ d := fun e => a2.ne' (dis b (by rw [ea]; simp) (by rw [ec, e]; simp))
  refine ⟨![![a, b], ![c, d]], ?_, ?_, ?_, fun v => ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> assumption
  · intro i j j' hj
    fin_cases i <;> fin_cases j <;> fin_cases j' <;>
      first | exact absurd rfl hj | exact a3 | exact a3.symm | exact c3 | exact c3.symm
  · intro i j i' j' e
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      first
        | exact ⟨rfl, rfl⟩
        | exact absurd e a3.ne | exact absurd e a3.ne' | exact absurd e c3.ne | exact absurd e c3.ne'
        | exact absurd e ac | exact absurd e ac.symm | exact absurd e ad | exact absurd e ad.symm
        | exact absurd e bc | exact absurd e bc.symm | exact absurd e bd | exact absurd e bd.symm
  · rw [mem_mates]
    constructor
    · rintro ⟨h1, r, hr, hX, hv⟩
      have : r ∈ SharedWinner.basesAt (bases G) X := EndPrices.mem_basesAt.2 ⟨hr, hX⟩
      rw [hst] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · rw [ea] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with e | e | e
        · exact absurd e.symm h1.ne
        · exact ⟨0, 0, e⟩
        · exact ⟨0, 1, e⟩
      · rw [ec] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with e | e | e
        · exact absurd e.symm h1.ne
        · exact ⟨1, 0, e⟩
        · exact ⟨1, 1, e⟩
    · rintro ⟨i, j, rfl⟩
      fin_cases i <;> fin_cases j
      · exact ⟨a1, s, hs.1, hs.2, by rw [ea]; simp⟩
      · exact ⟨a2, s, hs.1, hs.2, by rw [ea]; simp⟩
      · exact ⟨c1, t, ht.1, ht.2, by rw [ec]; simp⟩
      · exact ⟨c2, t, ht.1, ht.2, by rw [ec]; simp⟩

/-- A mate of a shared ray is private. -/
lemma mate_private {X v : V} (hX : IsShared G X) (h : v ∈ mates G X) : ¬IsShared G v := fun hv => by
  obtain ⟨h1, t, ht, a, b⟩ := mem_mates.1 h
  exact h1.ne (S.shared_eq ht a b hX hv)

/-- A private ray has only one shared mate. -/
lemma mate_unique {X Y v : V} (hX : IsShared G X) (hY : IsShared G Y) (h : v ∈ mates G X) (h' : v ∈ mates G Y) :
    X = Y := by
  have hv := S.mate_private hX h
  obtain ⟨h1, t, ht, a, b⟩ := mem_mates.1 h
  obtain ⟨h2, r, hr, c, d⟩ := mem_mates.1 h'
  obtain rfl := SharedWinner.eq_of_not_shared hv ht hr b d
  exact S.shared_eq ht a c hX hY

lemma wing_of {X v : V} (hX : IsShared G X) (h : v ∈ mates G X) : Wing G v := by
  have h1 := S.mate_private hX h
  refine ⟨h1, le_antisymm (S.zz_private h1) (Finset.card_pos.2 ⟨X, Finset.mem_filter.2 ⟨mates_symm h, hX⟩⟩)⟩

omit S in
lemma centre_of {v : V} (h : Wing G v) : ∃ X, IsShared G X ∧ v ∈ mates G X := by
  obtain ⟨X, hX⟩ := Finset.card_pos.1 (by rw [show ({u ∈ mates G v | IsShared G u}).card = 1 from h.2]; norm_num)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hX
  exact ⟨X, h2, mates_symm h1⟩

lemma card_mates {X : V} (hX : IsShared G X) : (mates G X).card = 4 := by
  obtain ⟨w, B⟩ := S.bow hX
  have : mates G X = Finset.univ.image fun p : Fin 2 × Fin 2 => w p.1 p.2 := by
    ext v; rw [B.mem]; simp [eq_comm]
  rw [this, Finset.card_image_of_injective _ fun p q h => Prod.ext (B.inj _ _ _ _ h).1 (B.inj _ _ _ _ h).2]
  rfl

lemma wings_eq : Wn G = (Cn G).biUnion (mates G) := by
  ext v
  simp only [mem_Wn, Finset.mem_biUnion, mem_Cn]
  exact ⟨centre_of, fun ⟨X, h1, h2⟩ => S.wing_of h1 h2⟩

lemma mates_disj : ∀ X ∈ Cn G, ∀ Y ∈ Cn G, X ≠ Y → Disjoint (mates G X) (mates G Y) := fun X hX Y hY hne =>
  Finset.disjoint_left.2 fun v h1 h2 => hne (S.mate_unique (mem_Cn.1 hX) (mem_Cn.1 hY) h1 h2)

/-- Private rays are wings or loose. -/
lemma sum_private {M : Type} [AddCommMonoid M] (f : V → M) :
    ∑ v with ¬IsShared G v, f v = ∑ v ∈ Wn G, f v + ∑ v ∈ Ln G, f v := by
  rw [← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, mem_Wn, mem_Ln, Wing, Lo]
    refine ⟨fun h => ?_, by tauto⟩
    have := S.zz_private h
    rcases Nat.lt_or_ge (zz G v) 1 with h' | h'
    · exact Or.inr ⟨h, by omega⟩
    · exact Or.inl ⟨h, by omega⟩
  · refine Finset.disjoint_left.2 fun u h1 h2 => ?_
    have := (mem_Wn.1 h1).2; have := (mem_Ln.1 h2).2; omega

/-- **A bow-tie and a loose base** have two extra pairs at most, and none if the centre has one there. -/
lemma loose_pair {X : V} (hX : IsShared G X) {t : Finset V} (ht : t ∈ bases G) :
    ∑ v ∈ mates G X, {u ∈ t | Partner G v u}.card + 2 * {u ∈ t | Partner G X u}.card ≤ 2 := by
  obtain ⟨w, B⟩ := S.bow hX
  have e : ∑ v ∈ mates G X, {u ∈ t | Partner G v u}.card =
      ∑ i, ∑ j, {u ∈ t | Partner G (w i j) u}.card := by
    have : mates G X = Finset.univ.image fun p : Fin 2 × Fin 2 => w p.1 p.2 := by
      ext v; rw [B.mem]; simp [eq_comm]
    rw [this, Finset.sum_image fun p _ q _ h => Prod.ext (B.inj _ _ _ _ h).1 (B.inj _ _ _ _ h).2,
      Fintype.sum_prod_type]
  have z : ∀ {a b}, G.Adj a b → {u ∈ t | Partner G a u}.card = 0 ∨ {u ∈ t | Partner G b u}.card = 0 := by
    intro a b hab
    by_contra hn
    push Not at hn
    obtain ⟨u, hu⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hn.1)
    obtain ⟨u', hu'⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hn.2)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hu'
    exact no_two S.sq ht hab h1 h3 h2 h4
  rw [e]
  simp only [Fin.sum_univ_two]
  have a0 := at_most ht (w 0 0); have a1 := at_most ht (w 0 1); have a2 := at_most ht (w 1 0)
  have a3 := at_most ht (w 1 1); have a4 := at_most ht X
  have z0 := z (B.tri 0 0 1 (by decide)); have z1 := z (B.tri 1 0 1 (by decide))
  have y0 := z (B.adj 0 0); have y1 := z (B.adj 0 1); have y2 := z (B.adj 1 0); have y3 := z (B.adj 1 1)
  omega

lemma nb_loose (v : V) : nb G (Lo G) v ≤ ∑ t ∈ (bases G).filter (fun t => dd G t = 0), {u ∈ t | Partner G v u}.card := by
  refine le_trans (Finset.card_le_card fun u hu => ?_) Finset.card_biUnion_le
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
  obtain ⟨t, ht, hut⟩ := S.loose_base h2.1 h2.2
  exact Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_filter.2 ⟨hut, mem_partners.1 h1⟩⟩

/-- The bow-ties of two shared rays. -/
lemma two {X Y : V} (hX : IsShared G X) (hY : IsShared G Y) (h : X ≠ Y) : ∃ w u, Two G X Y w u := by
  obtain ⟨w, B⟩ := S.bow hX
  obtain ⟨u, B'⟩ := S.bow hY
  refine ⟨w, u, S.sq, B, B', h, fun i j k l e => ?_, fun i j e => ?_, fun k l e => ?_⟩
  · exact h (S.mate_unique hX hY ((B.mem _).2 ⟨i, j, rfl⟩) ((B'.mem _).2 ⟨k, l, e⟩))
  · exact S.mate_private hX ((B.mem _).2 ⟨i, j, rfl⟩) (e ▸ hY)
  · exact S.mate_private hY ((B'.mem _).2 ⟨k, l, rfl⟩) (e ▸ hX)

end Fam

end ThreeBowTies
