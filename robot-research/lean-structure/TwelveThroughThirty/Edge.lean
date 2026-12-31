import TwelveThroughThirty.Three
import TwelveThroughThirty.Path
import AngleTables.Main

/-!
# One pair of centres and an isolated centre (056l)

* `PairNames`: `B = {a, b, c}`, `y` isolated and not at a right angle to `b`;
* `missed_le`: `U ≤ 9`, with the prices that are proved (the margin at `U = 10` is 155 of `10 ^ 7`);
* `gap`: `6 + g + (misses of Y outside B) ≤ U`;
* `form`: the frame `a, b, c` gives a form of the search.
-/

open scoped InnerProductSpace
open Classical TriangleRules

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace TwelveThroughThirty

open EndPrices
open TwoMoreLines (Covered11 ContactBound)
open ThreeLoose (numExtra)
open TwoThreefold (Place placeOf logOf placed_of sides triples Unpaired)
open TwoThreefold.Place

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

theorem common_ray (S : Covered11 x) {a b u v : V} (hab : a ≠ b) (h1 : (𝔾).Adj a u) (h2 : (𝔾).Adj b u) (h3 : (𝔾).Adj a v) (h4 : (𝔾).Adj b v) : u = v :=
  TypeCosts.common_unique (SevenApart.noSquare (TwoMoreLines.isRays S.ks)) hab h1 h2 h3 h4

/-- **The names of 056l.** -/
structure PairNames (x : V → E) (a b y c : V) : Prop where
  C : Centres x a b y
  B : ({a, b, c} : Finset V) ∈ bases (orthGraph x)
  ay : ¬Joined x a y
  yb : ¬Joined x b y
  c_private : ¬IsShared (orthGraph x) c

namespace PairNames
variable {a b y c : V}

theorem exists_names (C : Centres x a b y) (h1 : Joined x a b) (h2 : ¬Joined x a y) (h3 : ¬Joined x b y) : ∃ c, PairNames x a b y c := by
  obtain ⟨c, hB, ca, cb⟩ := third_ray h1 C.ab
  refine ⟨c, C, hB, h2, h3, fun h => ?_⟩
  rcases (C.shared c).1 h with rfl | rfl | rfl
  exacts [ca rfl, cb rfl, h2 ⟨_, hB, by simp, by simp⟩]

variable (N : PairNames x a b y c)
include N

theorem symm : PairNames x b a y c := ⟨N.C.perm₁, by have := N.B; rwa [Finset.insert_comm] at this, N.yb, N.ay, N.c_private⟩

theorem ca : c ≠ a := fun h => N.c_private (h ▸ N.C.sa)
theorem cb : c ≠ b := fun h => N.c_private (h ▸ N.C.sb)
theorem cy : c ≠ y := fun h => N.c_private (h ▸ N.C.sd)
theorem jab : Joined x a b := ⟨_, N.B, by simp, by simp⟩
theorem jac : Joined x a c := ⟨_, N.B, by simp, by simp⟩
theorem jbc : Joined x b c := ⟨_, N.B, by simp, by simp⟩
theorem aAb : (𝔾).Adj a b := N.jab.adj N.C.ab
theorem aAc : (𝔾).Adj a c := N.jac.adj N.ca.symm
theorem bAc : (𝔾).Adj b c := N.jbc.adj N.cb.symm

theorem ncy : ¬Joined x c y := fun ⟨t, ht, h1, h2⟩ => by
  rw [private_base N.C.covered N.c_private ht N.B h1 (by simp)] at h2
  exact N.ay ⟨_, N.B, by simp, h2⟩

theorem mates_y : ∀ u ∈ mates 𝔾 y, ¬IsShared 𝔾 u := by
  intro u hu hs
  obtain ⟨h1, h2⟩ := mate_iff.1 hu
  rcases (N.C.shared u).1 hs with rfl | rfl | rfl
  exacts [N.ay h2.symm, N.yb h2.symm, h1 rfl]

/-- `y` is not at a right angle to both `a` and `b`. -/
theorem not_both : ¬((𝔾).Adj a y ∧ (𝔾).Adj b y) := fun ⟨h1, h2⟩ => N.cy (common_ray N.C.covered N.C.ab N.aAc N.bAc h1 h2)

/-- The partners are the neighbours without a common base. -/
theorem partner {u v : V} (h : ¬Joined x u v) : Partner 𝔾 u v ↔ (𝔾).Adj u v := by
  rw [partner_iff]; exact ⟨fun k => k.1, fun k => ⟨k, h⟩⟩

theorem numbers : zz 𝔾 a = 1 ∧ zz 𝔾 b = 1 ∧ zz 𝔾 y = 0 ∧ zz 𝔾 c = 2 ∧ qq 𝔾 a = (if (𝔾).Adj a y then 1 else 0) ∧ qq 𝔾 b = (if (𝔾).Adj b y then 1 else 0) ∧
    qq 𝔾 y = (if (𝔾).Adj a y then 1 else 0) + (if (𝔾).Adj b y then 1 else 0) ∧ qq 𝔾 c = (if (𝔾).Adj c y then 1 else 0) := by
  have C := N.C
  have z : ∀ v, zz 𝔾 v = _ := fun v => C.count_shared (mates 𝔾 v)
  have q : ∀ v, qq 𝔾 v = _ := fun v => C.count_shared (partners 𝔾 v)
  have ab := C.ab; have ay := C.ad; have yb := C.bd
  have jab := N.jab; have jba := jab.symm; have jca := N.jac.symm; have jcb := N.jbc.symm
  have nya : ¬Joined x y a := fun h => N.ay h.symm
  have nyb : ¬Joined x y b := fun h => N.yb h.symm
  have nj : ∀ {u v}, Joined x u v → ¬Partner 𝔾 u v := fun h p => not_joined p h
  have ns : ∀ u, ¬Partner 𝔾 u u := fun u p => p.1.ne rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [z]; simp [mate_iff, jab, N.ay, ab.symm]
  · rw [z]; simp [mate_iff, jba, N.yb, ab]
  · rw [z]; simp [mate_iff, nya, nyb]
  · rw [z]; simp [mate_iff, jca, jcb, N.ncy, N.ca.symm, N.cb.symm]
  · rw [q]; simp [mem_partners, nj jab, ns, N.partner N.ay]
  · rw [q]; simp [mem_partners, nj jba, ns, N.partner N.yb]
  · rw [q]; simp [mem_partners, ns, N.partner nya, N.partner nyb, (𝔾).adj_comm y a, (𝔾).adj_comm y b]
  · rw [q]; simp [mem_partners, nj jca, nj jcb, N.partner N.ncy]

/-- **Inequality (2).** -/
theorem budget : (10 : ℤ) ^ 7 ≤ 8715585 + 73990 * ((numExtra 𝔾 : ℤ) - 33) + (price 1 (mm 𝔾 a) (qq 𝔾 a) + price 1 (mm 𝔾 b) (qq 𝔾 b)
    + price 0 (mm 𝔾 y) (qq 𝔾 y)) + 5720 * (((MarkedComparisons.weak 𝔾).card.choose 2 : ℕ) : ℤ) - 88940 * (∑ v with ¬IsShared 𝔾 v, (2 - mm 𝔾 v) : ℕ) := by
  obtain ⟨za, zb, zy, -⟩ := N.numbers
  have h := N.C.budget (fun h => N.ay h.2.1) (by omega) (by omega) (by omega)
  rw [za, zb, zy] at h
  push_cast at h ⊢
  linarith

/-- The bounds of the rays `a, b` and `y` (the last column of the table, with the prices that are proved). -/
theorem price_ab {m q u : ℕ} (hk : 1 + m + q ≤ 4) (hq : q ≤ 1) (hqm : q ≤ m) (hu : u = if 1 + m + q ≤ 2 then 1 else 0) :
    price 1 m q + 8580 * u ≤ 73990 * m + 36995 * q + 262030 := by
  subst hu
  have : m ≤ 3 := by omega
  interval_cases m <;> interval_cases q <;> first
    | omega
    | norm_num [price]

omit N in
theorem price_y {m q : ℕ} (hk : m + q ≤ 4) (hq : q ≤ 1) (hqm : q ≤ m) : price 0 m q ≤ 73990 * m + 36995 * q + 168280 := by
  have : m ≤ 4 := by omega
  interval_cases m <;> interval_cases q <;> first
    | omega
    | norm_num [price]

/-- **(1)**, doubled. -/
theorem total : ∑ t ∈ bases 𝔾, (missed 𝔾 t).card + 2 * (numExtra 𝔾 + mm 𝔾 a + mm 𝔾 b + mm 𝔾 y + ((if (𝔾).Adj a y then 1 else 0) + if (𝔾).Adj b y then 1 else 0))
    = 102 := by
  have T := N.C.total_missed
  obtain ⟨za, zb, zy, -, qa, qb, qy, -⟩ := N.numbers
  omega

/-- **`U ≤ 9`.** -/
theorem missed_le : ∑ t ∈ bases 𝔾, (missed 𝔾 t).card ≤ 18 := by
  have T := N.total
  have B := N.budget
  obtain ⟨za, zb, zy, -, qa, qb, qy, -⟩ := N.numbers
  have nb := N.not_both
  have ka := kk_le_four N.C.covered N.C.sa
  have kb := kk_le_four N.C.covered N.C.sb
  have ky := kk_le_four N.C.covered N.C.sd
  have ma := EndPrices.qq_le (G := 𝔾) a
  have mb := EndPrices.qq_le (G := 𝔾) b
  have my := EndPrices.qq_le (G := 𝔾) y
  rw [N.C.weak_card] at B
  unfold kk at ka kb ky B
  rw [za] at ka B
  rw [zb] at kb B
  rw [zy] at ky B
  have h0 : (0 : ℤ) ≤ ((∑ v with ¬IsShared 𝔾 v, (2 - mm 𝔾 v) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hw : ∀ u v w : ℕ, u ≤ 1 → v ≤ 1 → w ≤ 1 → 2 * (u + (v + w)).choose 2 ≤ 3 * (u + v) := by
    intro u v w h1 h2 h3
    interval_cases u <;> interval_cases v <;> interval_cases w <;> decide
  have qa1 : qq 𝔾 a ≤ 1 := by rw [qa]; split_ifs <;> omega
  have qb1 : qq 𝔾 b ≤ 1 := by rw [qb]; split_ifs <;> omega
  have sum : qq 𝔾 a + qq 𝔾 b = qq 𝔾 y ∧ qq 𝔾 y ≤ 1 := by
    rw [qa, qb, qy]; refine ⟨rfl, ?_⟩
    by_cases k1 : (𝔾).Adj a y <;> by_cases k2 : (𝔾).Adj b y <;> simp [k1, k2]
    exact nb ⟨k1, k2⟩
  rw [← qa, ← qb] at T
  have pa := N.price_ab ka qa1 ma rfl
  have pb := N.price_ab kb qb1 mb rfl
  have py := price_y (m := mm 𝔾 y) (q := qq 𝔾 y) (by omega) sum.2 my
  have h := hw _ _ _ (show (if 1 + mm 𝔾 a + qq 𝔾 a ≤ 2 then 1 else 0) ≤ 1 by split_ifs <;> omega) (show (if 1 + mm 𝔾 b + qq 𝔾 b ≤ 2 then 1 else 0) ≤ 1 by split_ifs <;> omega)
    (show (if 0 + mm 𝔾 y + qq 𝔾 y ≤ 2 then 1 else 0) ≤ 1 by split_ifs <;> omega)
  generalize ((∑ v with ¬IsShared 𝔾 v, (2 - mm 𝔾 v) : ℕ) : ℤ) = L at *
  generalize (if 1 + mm 𝔾 a + qq 𝔾 a ≤ 2 then 1 else 0 : ℕ) = u at *
  generalize (if 1 + mm 𝔾 b + qq 𝔾 b ≤ 2 then 1 else 0 : ℕ) = v at *
  generalize (if 0 + mm 𝔾 y + qq 𝔾 y ≤ 2 then 1 else 0 : ℕ) = w at *
  generalize (u + (v + w)).choose 2 = ch at *
  clear qa qb qy
  norm_num at B
  omega

theorem missed_B : (missed 𝔾 {a, b, c}).card + mm 𝔾 a + mm 𝔾 b + mm 𝔾 c + qq 𝔾 a + qq 𝔾 b + qq 𝔾 c = 8 := by
  obtain ⟨za, zb, zy, zc, -⟩ := N.numbers
  have h := missed_card N.C.covered N.B
  have s := fun f : V → ℕ => Finset.sum_insert (f := f) (show a ∉ ({b, c} : Finset V) by simp [N.C.ab, N.ca.symm])
  have s' := fun f : V → ℕ => Finset.sum_pair (f := f) N.cb.symm
  rw [s, s, s', s', nb N.C.covered, nb N.C.covered, nb N.C.covered, ite_eq_left N.C.sa, ite_eq_left N.C.sb, ite_eq_right N.c_private] at h
  unfold kk at h
  omega

/-- **057i**: `6 + g + (misses of Y, without B) ≤ U`, doubled. -/
theorem gap (H : ContactBound 9 30) {Y : Finset V} (hY : Y ∈ bases 𝔾) (hy : y ∈ Y) :
    12 + 2 * (missed 𝔾 {a, b, c}).card + 2 * ((missed 𝔾 Y).erase {a, b, c}).card ≤ ∑ t ∈ bases 𝔾, (missed 𝔾 t).card := by
  have hn : ({a, b, c} : Finset V) ≠ Y := fun e => N.ay ⟨Y, hY, e ▸ (by simp), hy⟩
  refine nine H N.C.covered N.B hY hn (family_of N.C.covered N.B hY (fun v hv => ?_) ⟨c, by simp, N.c_private⟩ ?_)
  · rcases (N.C.shared v).1 hv with rfl | rfl | rfl
    exacts [Or.inl (by simp), Or.inl (by simp), Or.inr hy]
  · obtain ⟨v, hv, hvy⟩ := Finset.exists_mem_ne (s := Y) (by rw [(mem_bases.1 hY).card_eq]; omega) y
    exact ⟨v, hv, N.mates_y v (mate_iff.2 ⟨hvy, Y, hY, hy, hv⟩)⟩

/-- `E ≥ 35` (042c). -/
theorem extra_35 : 35 ≤ numExtra 𝔾 := by
  obtain ⟨za, zb, zy, -⟩ := N.numbers
  refine ((AngleTables.extraPairs x 1 ⟨N.C.covered.ks, N.C.covered.flat, N.C.covered.eleven, fun v hv => ?_, ?_⟩).2 N.C.rays).2 rfl
  · rcases (N.C.shared v).1 hv with rfl | rfl | rfl <;> omega
  · unfold EndpointCaps.numWith
    rw [Finset.card_eq_one]
    refine ⟨{a, b, c}, Finset.ext fun t => ?_⟩
    rw [Finset.mem_filter, Finset.mem_singleton, N.C.count_shared]
    constructor
    · rintro ⟨ht, h⟩
      have h1 : ¬(a ∈ t ∧ y ∈ t) := fun k => N.ay ⟨t, ht, k⟩
      have h2 : ¬(b ∈ t ∧ y ∈ t) := fun k => N.yb ⟨t, ht, k⟩
      have h3 : a ∈ t ∧ b ∈ t := by
        by_cases k1 : a ∈ t <;> by_cases k2 : b ∈ t <;> by_cases k3 : y ∈ t <;> simp_all
      obtain ⟨p, q, ap, aq, pq, rfl⟩ := tri_mem (mem_bases.1 ht) h3.1
      have hj : b = p ∨ b = q := by
        have := h3.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact this.resolve_left N.C.ab.symm
      rcases hj with rfl | rfl
      · rw [common_ray N.C.covered N.C.ab aq pq N.aAc N.bAc]
      · rw [common_ray N.C.covered N.C.ab ap pq.symm N.aAc N.bAc, Finset.pair_comm]
    · rintro rfl
      refine ⟨N.B, ?_⟩
      have : y ∉ ({a, b, c} : Finset V) := by simp [N.C.ad.symm, N.C.bd.symm, N.cy.symm]
      rw [ite_eq_left (by simp), ite_eq_left (by simp), ite_eq_right this]

/-- `m(c) ≤ 2` if `y` has no neighbour among `a, b`. -/
theorem c_two (h1 : ¬(𝔾).Adj y a) (h2 : ¬(𝔾).Adj y b) : mm 𝔾 c ≤ 2 := by
  by_contra h
  obtain ⟨-, -, -, zc, -⟩ := N.numbers
  obtain ⟨u, hu, hyu⟩ := TwoMoreLines.centre_near_mate N.C.covered N.c_private (by omega) (by omega) N.C.sd
  obtain ⟨k1, t, ht, k2, k3⟩ := mate_iff.1 hu
  rw [private_base N.C.covered N.c_private ht N.B k2 (by simp)] at k3
  simp only [Finset.mem_insert, Finset.mem_singleton] at k3
  rcases k3 with rfl | rfl | rfl
  exacts [h1 hyu, h2 hyu, k1 rfl]

/-- The mates `v` of `y` have `m ≤ 3`. -/
theorem mates_three {v w : V} (hY : ({y, v, w} : Finset V) ∈ bases 𝔾) (yv : (𝔾).Adj y v) (yw : (𝔾).Adj y w) (vw : (𝔾).Adj v w) : mm 𝔾 v ≤ 3 := by
  by_contra h
  have S := N.C.covered
  have hv : ¬IsShared 𝔾 v := N.mates_y v (mate_iff.2 ⟨yv.ne', _, hY, by simp, by simp⟩)
  have hw : ¬IsShared 𝔾 w := N.mates_y w (mate_iff.2 ⟨yw.ne', _, hY, by simp, by simp⟩)
  have z1 : 1 ≤ zz 𝔾 v := by
    have : zz 𝔾 v = _ := N.C.count_shared (mates 𝔾 v)
    rw [this, ite_eq_left (c := y ∈ mates 𝔾 v) (mate_iff.2 ⟨yv.ne, _, hY, by simp, by simp⟩)]
    omega
  have near : ∀ {u}, IsShared 𝔾 u → (𝔾).Adj u y ∨ (𝔾).Adj u w := fun {u} hu => by
    obtain ⟨z, hz, k⟩ := TwoMoreLines.centre_near_mate S hv z1 (by omega) hu
    obtain ⟨k1, t, ht, k2, k3⟩ := mate_iff.1 hz
    rw [private_base S hv ht hY k2 (by simp)] at k3
    simp only [Finset.mem_insert, Finset.mem_singleton] at k3
    rcases k3 with rfl | rfl | rfl
    exacts [Or.inl k, absurd rfl k1, Or.inr k]
  have hwa : w ≠ a := fun e => hw (e ▸ N.C.sa)
  have hwb : w ≠ b := fun e => hw (e ▸ N.C.sb)
  rcases near N.C.sa with h1 | h1 <;> rcases near N.C.sb with h2 | h2
  · exact N.not_both ⟨h1, h2⟩
  · exact hwa (common_ray S N.C.bd N.aAb.symm h1.symm h2 yw).symm
  · exact hwb (common_ray S N.C.ad N.aAb h2.symm h1 yw).symm
  · have : c = w := common_ray S N.C.ab N.aAc N.bAc h1 h2
    exact N.ncy (this ▸ ⟨_, hY, by simp, by simp⟩)

omit N in
/-- One contact at most between two disjoint bases, as a count. -/
theorem contact_sum (S : Covered11 x) {s t : Finset V} (hs : s ∈ bases 𝔾) (ht : t ∈ bases 𝔾) (hd : Disjoint s t) :
    ∑ u ∈ s, ∑ v ∈ t, (if (𝔾).Adj u v then 1 else 0) + (if Miss 𝔾 s t then 1 else 0) = 1 := by
  rw [← Finset.sum_product', ← Finset.card_filter]
  by_cases h : Miss 𝔾 s t
  · rw [ite_eq_left h, Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p hp k => ?_)]
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    exact h.2 _ h1 _ h2 k
  · rw [ite_eq_right h, add_zero]
    obtain ⟨u, hu, v, hv, a⟩ : ∃ u ∈ s, ∃ v ∈ t, (𝔾).Adj u v := by
      by_contra hno; push Not at hno; exact h ⟨hd, hno⟩
    rw [Finset.card_eq_one]
    refine ⟨(u, v), Finset.ext fun ⟨u', v'⟩ => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, a'⟩
      exact TwoMoreLines.one_contact S.square hs ht hd h1 hu h2 hv a' a
    · rintro ⟨rfl, rfl⟩; exact ⟨⟨hu, hv⟩, a⟩

/-- **Inequality (3)**. -/
theorem thirty (H : ContactBound 9 30) {v w : V} (hY : ({y, v, w} : Finset V) ∈ bases 𝔾) (yv : (𝔾).Adj y v) (yw : (𝔾).Adj y w) (vw : (𝔾).Adj v w) :
    numExtra 𝔾 + 1 + (if Partner 𝔾 c v ∨ Partner 𝔾 c w then 1 else 0) ≤ 30 + mm 𝔾 c + mm 𝔾 v + mm 𝔾 w := by
  have S := N.C.covered
  have jv : Joined x y v := ⟨_, hY, by simp, by simp⟩
  have jw : Joined x y w := ⟨_, hY, by simp, by simp⟩
  have hv : ¬IsShared 𝔾 v := N.mates_y v (mate_iff.2 ⟨yv.ne', jv⟩)
  have hw : ¬IsShared 𝔾 w := N.mates_y w (mate_iff.2 ⟨yw.ne', jw⟩)
  have hd : Disjoint ({y, v, w} : Finset V) {a, b, c} := by
    refine Finset.disjoint_left.2 fun u h1 h2 => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with rfl | rfl | rfl
    exacts [N.ay ⟨_, hY, h1, by simp⟩, N.yb ⟨_, hY, h1, by simp⟩, N.ncy ⟨_, hY, h1, by simp⟩]
  have njoin : ∀ {u z}, u ∈ ({y, v, w} : Finset V) → ¬IsShared 𝔾 u → z ∈ ({a, b, c} : Finset V) → ¬Joined x u z := fun hu hp hz ⟨t, ht, k1, k2⟩ => by
    rw [private_base S hp ht hY k1 hu] at k2; exact Finset.disjoint_left.1 hd k2 hz
  -- the nine possible contacts
  have cs := contact_sum S hY N.B hd
  have s := fun f : V → ℕ => Finset.sum_insert (f := f) (show y ∉ ({v, w} : Finset V) by simp [yv.ne, yw.ne])
  have s' := fun f : V → ℕ => Finset.sum_pair (f := f) vw.ne
  have r := fun f : V → ℕ => Finset.sum_insert (f := f) (show a ∉ ({b, c} : Finset V) by simp [N.C.ab, N.ca.symm])
  have r' := fun f : V → ℕ => Finset.sum_pair (f := f) N.cb.symm
  rw [s, s'] at cs
  simp only [r, r'] at cs
  -- the numbers of `Y`
  have z : ∀ v, zz 𝔾 v = _ := fun v => N.C.count_shared (mates 𝔾 v)
  have q : ∀ v, qq 𝔾 v = _ := fun v => N.C.count_shared (partners 𝔾 v)
  have nv := fun {z} hz => njoin (u := v) (z := z) (by simp) hv hz
  have nw := fun {z} hz => njoin (u := w) (z := z) (by simp) hw hz
  have va := nv (z := a) (by simp); have vb := nv (z := b) (by simp); have vc := nv (z := c) (by simp)
  have wa := nw (z := a) (by simp); have wb := nw (z := b) (by simp); have wc := nw (z := c) (by simp)
  have zv : zz 𝔾 v = 1 := by rw [z]; simp [mate_iff, va, vb, jv.symm, yv.ne]
  have zw : zz 𝔾 w = 1 := by rw [z]; simp [mate_iff, wa, wb, jw.symm, yw.ne]
  have qv : qq 𝔾 v = (if (𝔾).Adj v a then 1 else 0) + if (𝔾).Adj v b then 1 else 0 := by
    rw [q]; simp [mem_partners, N.partner va, N.partner vb, show ¬Partner 𝔾 v y from fun k => not_joined k jv.symm]
  have qw : qq 𝔾 w = (if (𝔾).Adj w a then 1 else 0) + if (𝔾).Adj w b then 1 else 0 := by
    rw [q]; simp [mem_partners, N.partner wa, N.partner wb, show ¬Partner 𝔾 w y from fun k => not_joined k jw.symm]
  have hm := missed_card S hY
  rw [s, s, s', s', nb S, nb S, nb S, ite_eq_left N.C.sd, ite_eq_right hv, ite_eq_right hw] at hm
  have hB := N.missed_B
  have hg := N.gap H hY (by simp)
  have T := N.total
  obtain ⟨za, zb, zy, zc, qa, qb, qy, qc⟩ := N.numbers
  have er : (missed 𝔾 {y, v, w}).card ≤ ((missed 𝔾 {y, v, w}).erase {a, b, c}).card + if Miss 𝔾 {y, v, w} {a, b, c} then 1 else 0 := by
    split_ifs with h
    · rw [Finset.card_erase_of_mem (mem_missed.2 ⟨N.B, h⟩)]; omega
    · rw [Finset.erase_eq_of_notMem fun k => h (mem_missed.1 k).2]; omega
  have ind : (if Partner 𝔾 c v ∨ Partner 𝔾 c w then 1 else 0) ≤ (if (𝔾).Adj v c then 1 else 0) + if (𝔾).Adj w c then 1 else 0 := by
    by_cases k : Partner 𝔾 c v ∨ Partner 𝔾 c w
    · rw [ite_eq_left k]
      rcases k with k | k
      · rw [ite_eq_left k.1.symm]; omega
      · rw [ite_eq_left k.1.symm]; omega
    · rw [ite_eq_right k]; omega
  rw [(𝔾).adj_comm y a, (𝔾).adj_comm y b, (𝔾).adj_comm y c] at cs
  unfold kk at hm
  omega

/-- The sign test for the frame `Y`. -/
theorem signs {v w : V} (hY : ({y, v, w} : Finset V) ∈ bases 𝔾) (yv : (𝔾).Adj y v) (yw : (𝔾).Adj y w) (vw : (𝔾).Adj v w) :
    least (kk 𝔾 y) (kk 𝔾 v - 1) (kk 𝔾 w - 1) ≤ (missed 𝔾 {y, v, w}).card := by
  have S := N.C.covered
  let p : Fin 3 → V := ![y, v, w]
  have im : Finset.univ.image p = {y, v, w} := by ext z; simp [p, Fin.exists_fin_succ, eq_comm]
  have hv : ¬IsShared 𝔾 v := N.mates_y v (mate_iff.2 ⟨yv.ne', _, hY, by simp, by simp⟩)
  have hw : ¬IsShared 𝔾 w := N.mates_y w (mate_iff.2 ⟨yw.ne', _, hY, by simp, by simp⟩)
  obtain ⟨e, he, hp⟩ := frame_of (x := x) (p := p) S.ks.ne_zero (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact yv
      | exact yv.symm
      | exact yw
      | exact yw.symm
      | exact vw
      | exact vw.symm)
  have P := placed_of (SixResidual.ks_rays S.ks) he hp
  have h := least_le P (TwoThreefold.unc S.ks)
  rw [triples_eq S he hp, im] at h
  have sc := fun i => sides_card S he hp i
  have n0 : numBases 𝔾 (p 0) = 2 := by rw [nb S, ite_eq_left (show IsShared 𝔾 (p 0) from N.C.sd)]
  have n1 : numBases 𝔾 (p 1) = 1 := by rw [nb S, ite_eq_right (show ¬IsShared 𝔾 (p 1) from hv)]
  have n2 : numBases 𝔾 (p 2) = 1 := by rw [nb S, ite_eq_right (show ¬IsShared 𝔾 (p 2) from hw)]
  simp only [Fin.sum_univ_three, n0, n1, n2] at sc
  have s0 := sc 0; have s1 := sc 1; have s2 := sc 2
  rw [n0] at s0; rw [n1] at s1; rw [n2] at s2
  rw [show (sides 𝔾 (placeOf x e) p 0).card = kk 𝔾 y by change _ = kk 𝔾 (p 0); omega,
    show (sides 𝔾 (placeOf x e) p 1).card = kk 𝔾 v - 1 by change _ = kk 𝔾 (p 1) - 1; omega,
    show (sides 𝔾 (placeOf x e) p 2).card = kk 𝔾 w - 1 by change _ = kk 𝔾 (p 2) - 1; omega] at h
  exact h

/-- **Sections 1 and 2**: the frame `B` gives a form. -/
theorem form (H : ContactBound 9 30) (hn : ¬(𝔾).Adj y b ∧ ((𝔾).Adj y a ∨ mm 𝔾 a ≤ mm 𝔾 b)) :
    ∃ (p : Fin 3 → V) (e : Fin 3 → E), EdgeForm 𝔾 (placeOf x e) p (logOf x e) y := by
  have S := N.C.covered
  let p : Fin 3 → V := ![a, b, c]
  have im : Finset.univ.image p = {a, b, c} := by ext z; simp [p, Fin.exists_fin_succ, eq_comm]
  obtain ⟨e, he, hp⟩ := frame_of (x := x) (p := p) S.ks.ne_zero (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact N.aAb
      | exact N.aAb.symm
      | exact N.aAc
      | exact N.aAc.symm
      | exact N.bAc
      | exact N.bAc.symm)
  have P := placed_of (SixResidual.ks_rays S.ks) he hp
  have nab : ¬(𝔾).Adj b y := fun h => hn.1 h.symm
  have T := N.total
  rw [ite_eq_right nab, add_zero, (𝔾).adj_comm a y] at T
  have tri3 : ∀ {v w}, ({y, v, w} : Finset V) ∈ bases 𝔾 → (𝔾).Adj y v ∧ (𝔾).Adj y w ∧ (𝔾).Adj v w := fun h =>
    SimpleGraph.is3Clique_triple_iff.1 (mem_bases.1 h)
  refine ⟨p, e, ⟨⟨P, TwoThreefold.unc S.ks, N.C.rays, S.eleven, S.flat, fun i => ?_, fun v h => extra_private S h, fun v h => kk_le_five S h,
    fun v h => kk_le_four S h, fun v w h => kk_pair S h⟩, N.C.shared, fun t ht hy => ⟨fun h => N.ay ⟨t, ht, h, hy⟩, fun h => N.yb ⟨t, ht, h, hy⟩⟩, hn, ?_,
    (centre_two S N.C.sd N.mates_y).trans' (by omega), ?_, ?_, N.extra_35, ?_, ?_, ?_, ?_⟩⟩
  · exact TwoThreefold.groups_of (SixResidual.ks_rays S.ks) he hp S.ks i (TwoThreefold.five_free S.ks N.C.rays.le (p i))
  · intro i h hu
    have hm : ¬IsShared 𝔾 h ∨ ∀ w ∈ mates 𝔾 h, ¬IsShared 𝔾 w := by
      by_cases hs : IsShared 𝔾 h
      · right
        obtain ⟨⟨s, hh⟩, -⟩ := hu
        rcases (N.C.shared h).1 hs with rfl | rfl | rfl
        · have := P.axis_place 0; change placeOf x e h = _ at this; rw [hh] at this; cases this
        · have := P.axis_place 1; change placeOf x e h = _ at this; rw [hh] at this; cases this
        · exact N.mates_y
      · exact Or.inl hs
    by_cases hi : i = 0
    · subst hi
      exact further_unpaired S he hp (a := 1) N.C.sb (by decide) hu hm
    · exact further_unpaired S he hp (a := 0) N.C.sa (Ne.symm hi) hu hm
  · by_cases h : (𝔾).Adj y a
    · exact Or.inl ⟨0, h⟩
    · exact Or.inr (N.c_two h hn.1)
  · rintro v hvy ⟨t, ht, hy, hv⟩
    obtain ⟨p, q, yp, yq, pq, rfl⟩ := tri_mem (mem_bases.1 ht) hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact absurd rfl hvy
    · exact N.mates_three ht yp yq pq
    · exact N.mates_three (by rwa [Finset.pair_comm v p]) yq yp pq.symm
  · have h := N.budget
    have e1 : MarkedComparisons.weak 𝔾 = ({v | IsShared 𝔾 v ∧ kk 𝔾 v ≤ 2} : Finset V) := by
      ext v; simp [MarkedComparisons.weak, EndpointCaps.mem_Sh]
    rw [e1] at h
    exact h
  · intro v w h
    obtain ⟨h1, h2, h3⟩ := tri3 h
    exact N.thirty H h h1 h2 h3
  · intro v w h
    obtain ⟨h1, h2, h3⟩ := tri3 h
    exact N.signs h h1 h2 h3
  · intro t ht hy
    have h := N.gap H ht hy
    rw [triples_eq S he hp, im]
    change numExtra 𝔾 + mm 𝔾 a + mm 𝔾 b + mm 𝔾 y + (if (𝔾).Adj y a then 1 else 0) + _ + 6 + _ ≤ 51
    omega

end PairNames

/-- **The theorem of 056l**, from 057i and the search. -/
theorem noEdge (H : ContactBound 9 30) (Q : EdgeSearch) : NoEdge := by
  intro V _ x a b y C h1 h2 h3
  obtain ⟨c, N⟩ := PairNames.exists_names C h1 h2 h3
  have nb := N.not_both
  by_cases k1 : (orthGraph x).Adj y b
  · obtain ⟨p, e, F⟩ := N.symm.form H ⟨fun k => nb ⟨k.symm, k1.symm⟩, Or.inl k1⟩
    exact Q _ _ _ _ _ F
  · by_cases k2 : (orthGraph x).Adj y a ∨ mm (orthGraph x) a ≤ mm (orthGraph x) b
    · obtain ⟨p, e, F⟩ := N.form H ⟨k1, k2⟩
      exact Q _ _ _ _ _ F
    · push Not at k2
      obtain ⟨p, e, F⟩ := N.symm.form H ⟨k2.1, Or.inr k2.2.le⟩
      exact Q _ _ _ _ _ F

end TwelveThroughThirty
