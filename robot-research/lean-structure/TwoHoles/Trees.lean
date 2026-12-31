import TwoHoles.Slack

/-! # The remaining trees (052e, section 5) -/

open Classical TriangleRules OddHoles

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace TwoHoles
variable {V : Type} [Fintype V] {G : SimpleGraph V}

lemma third_ne {a b c : V} (h : ({a, b, c} : Finset V).card = 3) : c ≠ a ∧ c ≠ b := by
  constructor
  · rintro rfl
    have e : ({c, b, c} : Finset V) = {c, b} := by ext u; simp; tauto
    rw [e] at h; have := Finset.card_le_two (a := c) (b := b); omega
  · rintro rfl
    have e : ({a, c, c} : Finset V) = {a, c} := by ext u; simp
    rw [e] at h; have := Finset.card_le_two (a := a) (b := c); omega

/-- Counting the incidences of shared rays with bases of a given kind. -/
lemma sum_cc' : ∑ v ∈ sh G, cc G v = 3 * numQ G 3 := by
  have h1 : ∀ v, cc G v = ∑ t ∈ bases G, if v ∈ t ∧ qq G t = 3 then 1 else 0 := fun v => Finset.card_filter _ _
  have h2 : numQ G 3 = ∑ t ∈ bases G, if qq G t = 3 then 1 else 0 := Finset.card_filter _ _
  rw [Finset.sum_congr rfl fun v _ => h1 v, h2, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs with h
  · rw [← Finset.card_filter, mul_one, ← h, qq]
    congr 1; ext u; simp only [Finset.mem_filter, sh, Finset.mem_univ, true_and, and_true]; exact and_comm
  · simp [h]

/-- `2 h = a + 2 b + 3 c`. -/
lemma sum_sh_card' (cov : ∀ v, 1 ≤ r G v) (two : ∀ v, r G v ≤ 2) : 2 * (sh G).card = numQ G 1 + 2 * numQ G 2 + 3 * numQ G 3 := by
  have e1 : 2 * (sh G).card = ∑ v ∈ sh G, r G v := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun v hv => by have := two v; have : 2 ≤ r G v := by simpa [sh] using hv
                                              omega
  have e2 : ∑ v ∈ sh G, r G v = ∑ t ∈ bases G, qq G t := by
    simp only [r, mult, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, qq]
    congr 1; ext u; simp [sh, and_comm]
  rw [e1, e2]
  have : ∀ t ∈ bases G, qq G t = (if qq G t = 1 then 1 else 0) + 2 * (if qq G t = 2 then 1 else 0) + 3 * (if qq G t = 3 then 1 else 0) := fun t ht => by
    have := (show qq G t ≤ 3 from (Finset.card_filter_le _ _).trans (mem_bases.1 ht).card_eq.le)
    interval_cases qq G t <;> rfl
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold numQ; simp only [Finset.card_filter]

/-- What is used in all trees. -/
structure Slim (G : SimpleGraph V) : Prop where
  h4 : NoFourCycle G
  nr : ∀ c, ¬Ring G c
  unc : GraphUncolourable G (bases G)
  cov : ∀ v, 1 ≤ r G v
  two : ∀ v, r G v ≤ 2
  twelve : (bases G).card = 12

/-- In addition every private ray has two extra neighbours. -/
structure Thin (G : SimpleGraph V) : Prop extends Slim G where
  priv : ∀ v, r G v = 1 → 2 ≤ ex G v

/-- The number of shared extra neighbours. -/
noncomputable def es (G : SimpleGraph V) (v : V) : ℕ := {u ∈ extra G v | 2 ≤ r G u}.card

namespace Slim
variable (H : Slim G)
include H

/-- `k = z + e + (shared extra neighbours)` if every multiplicity is at most two. -/
lemma k_val (v : V) : k G v = zz G v + ex G v + es G v := by
  have h := k_split H.h4 v
  have a : ∀ s : Finset V, ∑ u ∈ s, r G u = s.card + (s.filter fun u => 2 ≤ r G u).card := fun s => by
    rw [Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by have := H.cov u; have := H.two u; split_ifs <;> omega
  rw [a, a, mates_card H.h4] at h
  unfold zz ex es; omega

lemma through_two {v : V} {s t : Finset V} (hs : s ∈ bases G) (ht : t ∈ bases G) (vs : v ∈ s) (vt : v ∈ t) (st : s ≠ t) :
    ({t ∈ bases G | v ∈ t} : Finset (Finset V)) = {s, t} := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    exacts [Finset.mem_filter.2 ⟨hs, vs⟩, Finset.mem_filter.2 ⟨ht, vt⟩]
  · rw [Finset.card_pair st]; exact H.two v

lemma shared_of {v : V} {s t : Finset V} (hs : s ∈ bases G) (ht : t ∈ bases G) (vs : v ∈ s) (vt : v ∈ t) (st : s ≠ t) : r G v = 2 := by
  change ({t ∈ bases G | v ∈ t} : Finset (Finset V)).card = 2
  rw [H.through_two hs ht vs vt st, Finset.card_pair st]

/-- A shared ray of a base lies in another base. -/
lemma other {v : V} (hv : 2 ≤ r G v) (s : Finset V) : ∃ t ∈ bases G, v ∈ t ∧ t ≠ s := by
  obtain ⟨t, ht, hne⟩ := Finset.exists_mem_ne (show 1 < ({t ∈ bases G | v ∈ t} : Finset (Finset V)).card from hv) s
  rw [Finset.mem_filter] at ht
  exact ⟨t, ht.1, ht.2, hne⟩

lemma z_val {v : V} {s t : Finset V} (hs : s ∈ bases G) (ht : t ∈ bases G) (vs : v ∈ s) (vt : v ∈ t) (st : s ≠ t) : zz G v + 2 = qq G s + qq G t := by
  have h2 := H.shared_of hs ht vs vt st
  rw [zz_eq H.h4, H.through_two hs ht vs vt st, Finset.sum_pair st, qq_eq vs, qq_eq vt, if_pos h2.ge]; ring

/-- (2) at a shared ray without extra neighbours. -/
lemma five_eq {v : V} {s t : Finset V} (hs : s ∈ bases G) (ht : t ∈ bases G) (vs : v ∈ s) (vt : v ∈ t) (st : s ≠ t) (e0 : ex G v = 0) :
    far G v + (∑ p ∈ s.erase v, k G p + ∑ p ∈ t.erase v, k G p) = 14 := by
  have h := second_identity H.h4 H.nr v
  have e : extra G v = ∅ := Finset.card_eq_zero.1 e0
  rw [sum_mates H.h4 v (k G), H.through_two hs ht vs vt st, Finset.sum_pair st, H.shared_of hs ht vs vt st, H.twelve, e, Finset.sum_empty, Finset.sum_empty, e0] at h
  omega

/-- What a vertex adds to the slack of (4). -/
noncomputable def _root_.TwoHoles.gain (G : SimpleGraph V) (v : V) : ℤ := (r G v : ℤ) * (far G v + spoil G v - 1) + if r G v = 1 ∧ zz G v ≠ 2 then prod G v else 0

lemma gain_nonneg (v : V) : 0 ≤ gain G v := by
  have : (1:ℤ) ≤ far G v + spoil G v := by exact_mod_cast one H.h4 H.nr H.unc v
  unfold gain
  have := mul_nonneg (Int.natCast_nonneg (r G v)) (sub_nonneg.2 this)
  split_ifs
  · have := prod_nonneg (G := G) v; linarith
  · linarith

lemma gain_shared {v : V} (hv : r G v = 2) {m : ℕ} (h : m ≤ far G v) : 2 * ((m : ℤ) - 1) ≤ gain G v := by
  unfold gain
  rw [hv, if_neg (by omega)]
  have : (m:ℤ) ≤ far G v := by exact_mod_cast h
  have : (0:ℤ) ≤ spoil G v := Int.natCast_nonneg _
  push_cast; linarith

lemma gain_private {q : V} (rq : r G q = 1) (zq : zz G q = 1) (kq : 4 ≤ k G q) : 2 ≤ gain G q := by
  have h1 : (1:ℤ) ≤ far G q + spoil G q := by exact_mod_cast one H.h4 H.nr H.unc q
  have h2 : (4:ℤ) ≤ k G q := by exact_mod_cast kq
  unfold gain; rw [if_pos ⟨rq, by omega⟩, rq]; unfold prod; push_cast; nlinarith

lemma gain_sum (s : Finset V) : ∑ v ∈ s, gain G v ≤ rhs4 G - 36 := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun v _ _ => H.gain_nonneg v).trans ?_
  have := slack H.h4 H.nr H.cov
  have e := sum_rZ (G := G)
  rw [H.twelve] at e
  unfold gain
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  have : ∑ v, (r G v : ℤ) * (far G v + spoil G v - 1) = ∑ v, (r G v : ℤ) * (far G v + spoil G v) - ∑ v, (r G v : ℤ) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
  rw [this, e]; push_cast; linarith

/-- The three members of a base. -/
lemma triple {t : Finset V} (ht : t ∈ bases G) {v : V} (hv : v ∈ t) : ∃ a b, a ≠ b ∧ a ≠ v ∧ b ≠ v ∧ t.erase v = {a, b} ∧ a ∈ t ∧ b ∈ t := by
  obtain ⟨a, b, ab, e⟩ := Finset.card_eq_two.1 (show (t.erase v).card = 2 by rw [Finset.card_erase_of_mem hv, (mem_bases.1 ht).card_eq])
  have ha := Finset.mem_erase.1 (show a ∈ t.erase v by rw [e]; simp)
  have hb := Finset.mem_erase.1 (show b ∈ t.erase v by rw [e]; simp)
  exact ⟨a, b, ab, ha.1, hb.1, e, ha.2, hb.2⟩

/-- In a base with three shared rays all are shared. -/
lemma all_shared {t : Finset V} (ht : t ∈ bases G) (q : qq G t = 3) {v : V} (hv : v ∈ t) : 2 ≤ r G v :=
  Finset.card_filter_eq_iff.1 (show (t.filter fun u => 2 ≤ r G u).card = t.card by rw [(mem_bases.1 ht).card_eq]; exact q) v hv

/-- In a base with one shared ray the others are private. -/
lemma leaf {t : Finset V} (ht : t ∈ bases G) (q : qq G t = 1) {v p : V} (hv : v ∈ t) (sv : 2 ≤ r G v) (hp : p ∈ t) (pv : p ≠ v) : r G p = 1 := by
  by_contra h
  have := H.cov p
  exact pv (Finset.card_le_one.1 (show (t.filter fun u => 2 ≤ r G u).card ≤ 1 from q.le) p (Finset.mem_filter.2 ⟨hp, by omega⟩) v (Finset.mem_filter.2 ⟨hv, sv⟩))

lemma q_pos {t : Finset V} {v : V} (hv : v ∈ t) (sv : 2 ≤ r G v) : 1 ≤ qq G t := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨hv, sv⟩⟩

lemma q_le {t : Finset V} (ht : t ∈ bases G) : qq G t ≤ 3 := (Finset.card_filter_le _ _).trans (mem_bases.1 ht).card_eq.le

/-- Three different bases do not meet in pairs. -/
lemma no_triangle {s t u : Finset V} (hs : s ∈ bases G) (ht : t ∈ bases G) (hu : u ∈ bases G) (st : s ≠ t) (su : s ≠ u) (tu : t ≠ u) {a b c : V}
    (as : a ∈ s) (at' : a ∈ t) (bt : b ∈ t) (bu : b ∈ u) (cu : c ∈ u) (cs : c ∈ s) (ab : a ≠ b) : False := by
  have bc : b ≠ c := by rintro rfl; exact st (base_unique H.h4 hs ht ab as cs at' bt)
  have ac : a ≠ c := by rintro rfl; exact tu (base_unique H.h4 ht hu ab at' bt cu bu)
  have hc := mem_of_two H.h4 hs as cs ac (adj_of ht at' bt ab).symm (adj_of hu bu cu bc)
  exact st (base_unique H.h4 hs ht ab as hc at' bt)

end Slim

namespace Thin
variable (H : Thin G)
include H

/-- A private member of a base with `q` shared rays has `k ≥ q + 2`. -/
lemma k_priv {p : V} {t : Finset V} (ht : t ∈ bases G) (hp : p ∈ t) (r1 : r G p = 1) : zz G p = qq G t ∧ qq G t + 2 ≤ k G p := by
  have e : ({t ∈ bases G | p ∈ t} : Finset (Finset V)) = {t} := by
    obtain ⟨s, hs⟩ := Finset.card_eq_one.1 (show ({t ∈ bases G | p ∈ t} : Finset (Finset V)).card = 1 from r1)
    have : t ∈ ({t ∈ bases G | p ∈ t} : Finset (Finset V)) := Finset.mem_filter.2 ⟨ht, hp⟩
    rw [hs, Finset.mem_singleton] at this
    rw [hs, this]
  have z : zz G p = qq G t := by rw [zz_eq H.h4, e, Finset.sum_singleton, qq_eq hp, if_neg (by omega)]; rfl
  have := H.k_val p; have := H.priv p r1
  exact ⟨z, by omega⟩

/-- **(5) of 052e**, a little sharper at a shared extra neighbour if every shared ray has two shared mates. -/
lemma five {v : V} {s t : Finset V} (hs : s ∈ bases G) (ht : t ∈ bases G) (vs : v ∈ s) (vt : v ∈ t) (st : s ≠ t) :
    far G v + (∑ p ∈ s.erase v, k G p + ∑ p ∈ t.erase v, k G p) + 2 * ex G v ≤ 14 ∧
    ((∀ u, 2 ≤ r G u → 2 ≤ zz G u) → far G v + (∑ p ∈ s.erase v, k G p + ∑ p ∈ t.erase v, k G p) + 2 * ex G v + 2 * es G v ≤ 14) := by
  have h2 := H.shared_of hs ht vs vt st
  have h := second_identity H.h4 H.nr v
  rw [sum_mates H.h4 v (k G), H.through_two hs ht vs vt st, Finset.sum_pair st, h2, H.twelve] at h
  have le : ∀ u ∈ extra G v, 1 ≤ es G u := fun u hu => Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨extra_symm.1 hu, h2.ge⟩⟩
  have le' : ∀ u ∈ extra G v, 1 ≤ ex G u := fun u hu => Finset.card_pos.2 ⟨v, extra_symm.1 hu⟩
  have a : ex G v * 4 ≤ ∑ p ∈ extra G v, (k G p + r G p) := by
    rw [ex, ← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun u hu => ?_
    have h1 := le u hu; have h1' := le' u hu; have h3 := H.k_val u; have h5 := H.cov u
    rcases Nat.lt_or_ge (r G u) 2 with h6 | h6
    · have := H.priv u (by omega); omega
    · omega
  rw [Finset.sum_add_distrib] at a
  refine ⟨by omega, fun hz => ?_⟩
  have b : ex G v * 4 + 2 * es G v ≤ ∑ p ∈ extra G v, (k G p + r G p) := by
    rw [ex, es, Finset.card_filter, Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u hu => ?_
    have h1 := le u hu; have h1' := le' u hu; have h3 := H.k_val u; have h5 := H.cov u
    split_ifs with h6
    · have := hz u h6; omega
    · have := H.priv u (by omega); omega
  rw [Finset.sum_add_distrib] at b
  omega

/-! ### 29 rays -/

/-- One end of the path: the connecting ray `X` has `U(X) ≥ 2`. -/
lemma end29 (q2 : ∀ t ∈ bases G, qq G t ≠ 2) {A B C : Finset V} (hA : A ∈ bases G) (hB : B ∈ bases G) (hC : C ∈ bases G) (qA : qq G A = 3) (qB : qq G B = 3)
    (qC : qq G C = 3) (only : ∀ t ∈ bases G, qq G t = 3 → t = A ∨ t = B ∨ t = C) (AB : A ≠ B) (BC : B ≠ C) {X Y : V} (XY : X ≠ Y)
    (XA : X ∈ A) (XB : X ∈ B) (YB : Y ∈ B) (YC : Y ∈ C) : 2 ≤ far G X := by
  have AC : A ≠ C := by rintro rfl; exact AB (base_unique H.h4 hA hB XY XA YC XB YB)
  have rX := H.shared_of hA hB XA XB AB
  have rY := H.shared_of hB hC YB YC BC
  -- the other base of a third ray has one shared ray
  have q1 : ∀ s ∈ bases G, ∀ v, v ∈ s → 2 ≤ r G v → s ≠ A → s ≠ B → s ≠ C → qq G s = 1 := fun s hs v vs sv n1 n2 n3 => by
    have h1 := H.q_pos vs sv; have h2 := H.q_le hs; have h3 := q2 s hs
    have h4 : qq G s ≠ 3 := fun h => by rcases only s hs h with e | e | e <;> contradiction
    omega
  -- the third ray of the middle base
  obtain ⟨l, -, hl⟩ := third_of hB XB YB XY
  have lB : l ∈ B := by rw [hl]; simp
  obtain ⟨lX, lY⟩ := third_ne (by rw [← hl]; exact (mem_bases.1 hB).card_eq)
  have eBl : B.erase l = {X, Y} := by
    rw [hl]; ext u; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h, h1 | h1 | h1⟩ <;> tauto
    · rintro (rfl | rfl)
      exacts [⟨lX.symm, by simp⟩, ⟨lY.symm, by simp⟩]
  have eBX : B.erase X = {Y, l} := by
    rw [hl]; ext u; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h, h1 | h1 | h1⟩ <;> tauto
    · rintro (rfl | rfl)
      exacts [⟨XY.symm, by simp⟩, ⟨lX, by simp⟩]
  have sl := H.all_shared hB qB lB
  obtain ⟨L, hL, lL, LB⟩ := H.other sl B
  have LA : L ≠ A := by rintro rfl; exact LB (base_unique H.h4 hL hB lX lL XA lB XB)
  have LC : L ≠ C := by rintro rfl; exact LB (base_unique H.h4 hL hB lY lL YC lB YB)
  have qL := q1 L hL l lL sl LA LB LC
  have fl := (H.five hL hB lL lB LB).1
  have zX := H.z_val hA hB XA XB AB
  have zY := H.z_val hB hC YB YC BC
  have zl := H.z_val hL hB lL lB LB
  have leafsum : ∀ s ∈ bases G, ∀ v, v ∈ s → 2 ≤ r G v → qq G s = 1 → 6 ≤ ∑ p ∈ s.erase v, k G p := fun s hs v vs sv q => by
    obtain ⟨p, p', pp, pv, pv', e, hp, hp'⟩ := H.triple hs vs
    rw [e, Finset.sum_pair pp]
    have := (H.k_priv hs hp (H.leaf hs q vs sv hp pv)).2
    have := (H.k_priv hs hp' (H.leaf hs q vs sv hp' pv')).2
    omega
  have l6 := leafsum L hL l lL sl qL
  rw [eBl, Finset.sum_pair XY] at fl
  have kX := H.k_val X; have kY := H.k_val Y; have kl := H.k_val l
  have esl : es G l ≤ ex G l := Finset.card_filter_le _ _
  -- the two rays at the end
  obtain ⟨a, b, ab, aX, bX, eA, aA, bA⟩ := H.triple hA XA
  have side : ∀ a b, a ≠ b → a ≠ X → b ≠ X → a ∈ A → b ∈ A → k G a = 2 + ex G a + es G a ∧ k G X + k G b + 6 + 2 * ex G a ≤ 14 := by
    intro a b ab aX bX aA bA
    have sa := H.all_shared hA qA aA
    obtain ⟨M, hM, aM, MA⟩ := H.other sa A
    have MB : M ≠ B := by rintro rfl; exact MA (base_unique H.h4 hM hA aX aM XB aA XA)
    have MC : M ≠ C := by rintro rfl; exact H.no_triangle hA hB hM AB AC BC XA XB YB YC aM aA XY
    have qM := q1 M hM a aM sa MA MB MC
    have f := (H.five hM hA aM aA MA).1
    have z := H.z_val hM hA aM aA MA
    have m6 := leafsum M hM a aM sa qM
    have eAa : A.erase a = {X, b} := by
      have : (A.erase a).card = 2 := by rw [Finset.card_erase_of_mem aA, (mem_bases.1 hA).card_eq]
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [this, Finset.card_pair bX.symm])).symm
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      exacts [Finset.mem_erase.2 ⟨aX.symm, XA⟩, Finset.mem_erase.2 ⟨ab.symm, bA⟩]
    rw [eAa, Finset.sum_pair bX.symm] at f
    have := H.k_val a
    exact ⟨by omega, by omega⟩
  obtain ⟨ka, fa⟩ := side a b ab aX bX aA bA
  obtain ⟨kb, fb⟩ := side b a ab.symm bX aX bA aA
  have esa : es G a ≤ ex G a := Finset.card_filter_le _ _
  have esb : es G b ≤ ex G b := Finset.card_filter_le _ _
  -- (5) at `X`, as an equation: no extra neighbours
  have h := H.five_eq hA hB XA XB AB (by omega)
  rw [eA, eBX, Finset.sum_pair ab, Finset.sum_pair lY.symm] at h
  omega

/-- **29 rays** (052e, section 5). -/
theorem no29 (h1 : numQ G 1 = 5) (h2 : numQ G 2 = 0) (h3 : numQ G 3 = 3) (hs : rhs4 G ≤ 38) : False := by
  have q2 : ∀ t ∈ bases G, qq G t ≠ 2 := fun t ht h => by
    have : 0 < numQ G 2 := Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, h⟩⟩
    omega
  have hh := sum_sh_card' H.cov H.two; have hc := sum_cc' (G := G)
  have ccle : ∀ v, cc G v ≤ 2 := fun v => (Finset.card_le_card (fun t ht => by
    rw [Finset.mem_filter] at ht; exact Finset.mem_filter.2 ⟨ht.1, ht.2.1⟩ : _ ⊆ ({t ∈ bases G | v ∈ t} : Finset (Finset V)))).trans (H.two v)
  have hm : 1 < ({v ∈ sh G | cc G v = 2} : Finset V).card := by
    have : ∑ v ∈ sh G, cc G v ≤ (sh G).card + ({v ∈ sh G | cc G v = 2} : Finset V).card := by
      rw [Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => by have := ccle v; split_ifs <;> omega
    omega
  obtain ⟨X, hX, Y, hY, XY⟩ := Finset.one_lt_card.1 hm
  have pairOf : ∀ v ∈ ({v ∈ sh G | cc G v = 2} : Finset V), ∃ s t, s ∈ bases G ∧ t ∈ bases G ∧ s ≠ t ∧ qq G s = 3 ∧ qq G t = 3 ∧ v ∈ s ∧ v ∈ t := fun v hv => by
    obtain ⟨s, t, st, e⟩ := Finset.card_eq_two.1 (Finset.mem_filter.1 hv).2
    have hs := Finset.mem_filter.1 (show s ∈ ({t ∈ bases G | v ∈ t ∧ qq G t = 3} : Finset (Finset V)) by rw [e]; simp)
    have ht := Finset.mem_filter.1 (show t ∈ ({t ∈ bases G | v ∈ t ∧ qq G t = 3} : Finset (Finset V)) by rw [e]; simp)
    exact ⟨s, t, hs.1, ht.1, st, hs.2.2, ht.2.2, hs.2.1, ht.2.1⟩
  obtain ⟨A, B, hA, hB, AB, qA, qB, XA, XB⟩ := pairOf X hX
  obtain ⟨C, D, hC, hD, CD, qC, qD, YC, YD⟩ := pairOf Y hY
  -- three bases are all
  have all : ∀ {P Q R : Finset V}, P ∈ bases G → Q ∈ bases G → R ∈ bases G → qq G P = 3 → qq G Q = 3 → qq G R = 3 → P ≠ Q → P ≠ R → Q ≠ R →
      ∀ t ∈ bases G, qq G t = 3 → t = P ∨ t = Q ∨ t = R := fun {P Q R} hP hQ hR a b c n1 n2 n3 t ht q => by
    have : ({P, Q, R} : Finset (Finset V)) = {t ∈ bases G | qq G t = 3} := by
      refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) ?_
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        exacts [Finset.mem_filter.2 ⟨hP, a⟩, Finset.mem_filter.2 ⟨hQ, b⟩, Finset.mem_filter.2 ⟨hR, c⟩]
      · rw [Finset.card_eq_three.2 ⟨P, Q, R, n1, n2, n3, rfl⟩]; exact h3.le
    have h : t ∈ ({P, Q, R} : Finset (Finset V)) := by rw [this]; exact Finset.mem_filter.2 ⟨ht, q⟩
    simpa using h
  -- the end of the argument for a path `A, B, C`
  have fin : ∀ {A B C : Finset V}, A ∈ bases G → B ∈ bases G → C ∈ bases G → qq G A = 3 → qq G B = 3 → qq G C = 3 → A ≠ B → B ≠ C → X ∈ A → X ∈ B → Y ∈ B → Y ∈ C → False := by
    intro A B C hA hB hC qA qB qC AB BC XA XB YB YC
    have AC : A ≠ C := by rintro rfl; exact AB (base_unique H.h4 hA hB XY XA YC XB YB)
    have o := all hA hB hC qA qB qC AB AC BC
    have uX := H.end29 q2 hA hB hC qA qB qC o AB BC XY XA XB YB YC
    have uY := H.end29 q2 hC hB hA qC qB qA (fun t ht q => by rcases o t ht q with e | e | e <;> simp [e]) BC.symm AB.symm XY.symm YC YB XB XA
    have gX := H.gain_shared (H.shared_of hA hB XA XB AB) uX
    have gY := H.gain_shared (H.shared_of hB hC YB YC BC) uY
    have := H.gain_sum {X, Y}
    rw [Finset.sum_pair XY] at this
    push_cast at gX gY; linarith
  by_cases e1 : A = C
  · subst e1; exact fin hB hA hD qB qA qD AB.symm CD XB XA YC YD
  by_cases e2 : A = D
  · subst e2; exact fin hB hA hC qB qA qC AB.symm CD.symm XB XA YD YC
  by_cases e3 : B = C
  · subst e3; exact fin hA hB hD qA qB qD AB CD XA XB YC YD
  by_cases e4 : B = D
  · subst e4; exact fin hA hB hC qA qB qC AB CD.symm XA XB YD YC
  rcases all hA hB hC qA qB qC AB e1 e3 D hD qD with e | e | e
  exacts [e2 e.symm, e4 e.symm, CD e.symm]

/-! ### 30 rays -/

set_option maxHeartbeats 1000000 in
/-- One side of the tree on 30 rays with the two bases of three shared rays apart: a ray `a` of `A` whose other base `L` adds two to the slack. -/
lemma side30 {A B D : Finset V} (hA : A ∈ bases G) (hB : B ∈ bases G) (hD : D ∈ bases G) (qA : qq G A = 3) (qB : qq G B = 3) (qD : qq G D = 2)
    (only3 : ∀ t ∈ bases G, qq G t = 3 → t = A ∨ t = B) (only2 : ∀ t ∈ bases G, qq G t = 2 → t = D) (dis : ∀ v ∈ A, v ∉ B)
    (hsh : ∀ v, 2 ≤ r G v → v ∈ A ∨ v ∈ B) {X Y p : V} (XY : X ≠ Y) (pX : p ≠ X) (pY : p ≠ Y) (eD : D = {X, Y, p}) (rp : r G p = 1) (XA : X ∈ A) (YB : Y ∈ B)
    (big : ∀ v, 2 ≤ r G v → 2 ≤ zz G v) (kY : 3 ≤ k G Y) :
    ∃ a ∈ A, ∃ L ∈ bases G, a ∈ L ∧ qq G L = 1 ∧ 2 ≤ ∑ v ∈ L, gain G v := by
  have XD : X ∈ D := by rw [eD]; simp
  have pD : p ∈ D := by rw [eD]; simp
  have AD : A ≠ D := by rintro rfl; omega
  have rX := H.shared_of hA hD XA XD AD
  have kp := (H.k_priv hD pD rp).2
  obtain ⟨a, b, ab, aX, bX, eA, aA, bA⟩ := H.triple hA XA
  have eDX : D.erase X = {Y, p} := by
    rw [eD]; ext u; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h, h1 | h1 | h1⟩ <;> tauto
    · rintro (rfl | rfl)
      exacts [⟨XY.symm, by simp⟩, ⟨pX, by simp⟩]
  have fX := (H.five hA hD XA XD AD).2 big
  rw [eA, eDX, Finset.sum_pair ab, Finset.sum_pair pY.symm] at fX
  have zX := H.z_val hA hD XA XD AD
  have kX := H.k_val X
  have key : ∀ a b, a ≠ b → a ≠ X → b ≠ X → a ∈ A → b ∈ A → ∃ L ∈ bases G, a ∈ L ∧ qq G L = 1 ∧ k G a = 2 + ex G a + es G a ∧ r G a = 2 ∧ 1 ≤ far G a ∧
      far G a + (∑ q ∈ L.erase a, k G q + (k G X + k G b)) + 2 * ex G a + 2 * es G a ≤ 14 ∧ 6 ≤ ∑ q ∈ L.erase a, k G q ∧
      (ex G a = 0 → far G a + (∑ q ∈ L.erase a, k G q + (k G X + k G b)) = 14) := by
    intro a b ab aX bX aA bA
    have sa := H.all_shared hA qA aA
    obtain ⟨L, hL, aL, LA⟩ := H.other sa A
    have LB : L ≠ B := by rintro rfl; exact dis a aA aL
    have LD : L ≠ D := by rintro rfl; exact LA (base_unique H.h4 hL hA aX aL XD aA XA)
    have qL : qq G L = 1 := by
      have h1 := H.q_pos aL sa; have h2 := H.q_le hL
      have h3 : qq G L ≠ 3 := fun h => by rcases only3 L hL h with e | e <;> contradiction
      have h4 : qq G L ≠ 2 := fun h => LD (only2 L hL h)
      omega
    have f := (H.five hL hA aL aA LA).2 big
    have z := H.z_val hL hA aL aA LA
    have eAa : A.erase a = {X, b} := by
      have : (A.erase a).card = 2 := by rw [Finset.card_erase_of_mem aA, (mem_bases.1 hA).card_eq]
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [this, Finset.card_pair bX.symm])).symm
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      exacts [Finset.mem_erase.2 ⟨aX.symm, XA⟩, Finset.mem_erase.2 ⟨ab.symm, bA⟩]
    have f0 := H.five_eq hL hA aL aA LA
    rw [eAa, Finset.sum_pair bX.symm] at f f0
    have l6 : 6 ≤ ∑ q ∈ L.erase a, k G q := by
      obtain ⟨p, p', pp, pv, pv', e, hp, hp'⟩ := H.triple hL aL
      rw [e, Finset.sum_pair pp]
      have := (H.k_priv hL hp (H.leaf hL qL aL sa hp pv)).2
      have := (H.k_priv hL hp' (H.leaf hL qL aL sa hp' pv')).2
      omega
    have ka := H.k_val a
    have zb := big b (H.all_shared hA qA bA)
    have kb := H.k_val b
    -- `J(a) = 0`
    have J : spoil G a = 0 := by
      unfold spoil
      rw [if_neg]
      rintro ⟨u, hu, w, hw, uw, su, sw⟩
      obtain ⟨q, aq, qu, qw⟩ := parent H.nr hu hw uw
      have hb := base_of qu qw uw
      have notA : ∀ y ∈ second G a, y ∉ A := fun y hy yA => (mem_second.1 hy).2.1 (adj_of hA aA yA (mem_second.1 hy).1.symm)
      have uB := (hsh u su).resolve_left (notA u hu)
      have wB := (hsh w sw).resolve_left (notA w hw)
      have eq := base_unique H.h4 hb hB uw.ne (by simp) (by simp) uB wB
      have qB' : q ∈ B := by rw [← eq]; simp
      have sq := H.all_shared hB qB qB'
      have : q ∈ extra G a := by
        by_contra hn
        have hm : q ∈ mates G a := mem_mates.2 ⟨aq, by
          rw [Finset.nonempty_iff_ne_empty]; exact fun h => hn (mem_extra.2 ⟨aq, h⟩)⟩
        obtain ⟨y, hy⟩ := (mem_mates.1 hm).2
        rw [mem_cn] at hy
        have h5 := base_of aq hy.1.symm hy.2.symm
        have : ({a, q, y} : Finset V) ∈ ({t ∈ bases G | a ∈ t} : Finset (Finset V)) := Finset.mem_filter.2 ⟨h5, by simp⟩
        rw [H.through_two hL hA aL aA LA] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with e | e
        · have h6 := H.leaf hL qL aL sa (show q ∈ L by rw [← e]; simp) aq.ne'
          omega
        · exact dis q (by rw [← e]; simp) qB'
      have es1 : 1 ≤ es G a := Finset.card_pos.2 ⟨q, Finset.mem_filter.2 ⟨this, sq⟩⟩
      have ex1 : 1 ≤ ex G a := Finset.card_pos.2 ⟨q, this⟩
      omega
    have U := one H.h4 H.nr H.unc a
    exact ⟨L, hL, aL, qL, by omega, by have := H.two a; omega, by omega, f, l6, f0⟩
  -- a ray without extra neighbours whose companions have `k` at most six
  have fin : ∀ a b, a ≠ b → a ≠ X → b ≠ X → a ∈ A → b ∈ A → ex G a = 0 → k G X + k G b ≤ 6 → ∃ a ∈ A, ∃ L ∈ bases G, a ∈ L ∧ qq G L = 1 ∧ 2 ≤ ∑ v ∈ L, gain G v := by
    intro a b ab aX bX aA bA e0 k6
    obtain ⟨L, hL, aL, qL, ka, ra, U1, f, l6, f0⟩ := key a b ab aX bX aA bA
    refine ⟨a, aA, L, hL, aL, qL, ?_⟩
    rw [← Finset.add_sum_erase L _ aL]
    obtain ⟨p, p', pp, pv, pv', e, hp, hp'⟩ := H.triple hL aL
    have sa : 2 ≤ r G a := ra.ge
    have r1 := H.leaf hL qL aL sa hp pv
    have r1' := H.leaf hL qL aL sa hp' pv'
    obtain ⟨z1, k1⟩ := H.k_priv hL hp r1
    obtain ⟨z1', k1'⟩ := H.k_priv hL hp' r1'
    have gp := H.gain_nonneg p; have gp' := H.gain_nonneg p'; have ga := H.gain_nonneg a
    have f0 := f0 e0
    rw [e, Finset.sum_pair pp] at f f0 ⊢
    by_cases c1 : 4 ≤ k G p
    · have := H.gain_private r1 (z1.trans qL) c1; linarith
    by_cases c2 : 4 ≤ k G p'
    · have := H.gain_private r1' (z1'.trans qL) c2; linarith
    · have := H.gain_shared ra (m := 2) (by omega)
      push_cast at this; linarith
  obtain ⟨La, -, -, -, ka, -, U1, f, l6, -⟩ := key a b ab aX bX aA bA
  obtain ⟨Lb, -, -, -, kb, -, U1', f', l6', -⟩ := key b a ab.symm bX aX bA aA
  have esX : es G X ≤ ex G X := Finset.card_filter_le _ _
  have esa : es G a ≤ ex G a := Finset.card_filter_le _ _
  have esb : es G b ≤ ex G b := Finset.card_filter_le _ _
  by_cases e : ex G a = 0
  · exact fin a b ab aX bX aA bA e (by omega)
  · exact fin b a ab.symm bX aX bA aA (by omega) (by omega)

/-- 30 rays, the bases of three shared rays meet: no shared ray of `D` lies outside both. -/
lemma outside30 (act : ∀ v, r G v = 2 → zz G v = 1 → 1 ≤ ex G v) {A B D : Finset V} (hA : A ∈ bases G) (hB : B ∈ bases G) (hD : D ∈ bases G) (qA : qq G A = 3)
    (qB : qq G B = 3) (qD : qq G D = 2) (only3 : ∀ t ∈ bases G, qq G t = 3 → t = A ∨ t = B) (only2 : ∀ t ∈ bases G, qq G t = 2 → t = D) (DA : D ≠ A)
    (DB : D ≠ B) (card : (sh G).card ≤ (A ∪ B).card + 1) (sub : A ∪ B ⊆ sh G) {y z p : V} (yz : y ≠ z) (py : p ≠ y) (pz : p ≠ z) (hp : D = {y, z, p})
    (sy : 2 ≤ r G y) (sz : 2 ≤ r G z) (rp : r G p = 1) (yA : y ∉ A) (yB : y ∉ B) : False := by
  have pD : p ∈ D := by rw [hp]; simp
  have yD : y ∈ D := by rw [hp]; simp
  have zD : z ∈ D := by rw [hp]; simp
  have zAB : z ∈ A ∨ z ∈ B := by
    by_contra hz
    push Not at hz
    have : insert y (insert z (A ∪ B)) ⊆ sh G := fun u hu => by
      rw [Finset.mem_insert, Finset.mem_insert] at hu
      rcases hu with rfl | rfl | hu
      exacts [Finset.mem_filter.2 ⟨Finset.mem_univ _, sy⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, sz⟩, sub hu]
    have := Finset.card_le_card this
    rw [Finset.card_insert_of_notMem (by simp [yz, yA, yB]), Finset.card_insert_of_notMem (by simp [hz])] at this
    omega
  obtain ⟨F, hF, yF, FD⟩ := H.other sy D
  have qF : qq G F = 1 := by
    have h1 := H.q_pos yF sy; have h2 := H.q_le hF
    have h3 : qq G F ≠ 3 := fun h => by rcases only3 F hF h with e | e <;> subst e <;> contradiction
    have h4 : qq G F ≠ 2 := fun h => FD (only2 F hF h)
    omega
  have zy := H.z_val hF hD yF yD FD
  have e1 := act y (H.shared_of hF hD yF yD FD) (by omega)
  have kz : 3 ≤ k G z := by
    have := H.k_val z
    rcases zAB with h | h
    · have := H.z_val hD hA zD h DA; omega
    · have := H.z_val hD hB zD h DB; omega
  have kp := (H.k_priv hD pD rp).2
  have eDy : D.erase y = {z, p} := by
    rw [hp]; ext u; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h, h1 | h1 | h1⟩ <;> tauto
    · rintro (rfl | rfl)
      exacts [⟨yz.symm, by simp⟩, ⟨py, by simp⟩]
  obtain ⟨q, q', qn, qy, qy', eF, hq, hq'⟩ := H.triple hF yF
  have l1 := (H.k_priv hF hq (H.leaf hF qF yF sy hq qy)).2
  have l2 := (H.k_priv hF hq' (H.leaf hF qF yF sy hq' qy')).2
  have f := (H.five hF hD yF yD FD).1
  rw [eF, eDy, Finset.sum_pair qn, Finset.sum_pair pz.symm] at f
  omega

set_option maxHeartbeats 1000000 in
/-- **30 rays** (052e, section 5). -/
theorem no30 (act : ∀ v, r G v = 2 → zz G v = 1 → 1 ≤ ex G v) (h1 : numQ G 1 = 4) (h2 : numQ G 2 = 1) (h3 : numQ G 3 = 2)
    (hs : (∀ v, cc G v ≤ 1) → rhs4 G ≤ 39) : False := by
  obtain ⟨A, B, AB, e3⟩ := Finset.card_eq_two.1 (show ({t ∈ bases G | qq G t = 3} : Finset (Finset V)).card = 2 from h3)
  obtain ⟨D, e2⟩ := Finset.card_eq_one.1 (show ({t ∈ bases G | qq G t = 2} : Finset (Finset V)).card = 1 from h2)
  obtain ⟨hA, qA⟩ := Finset.mem_filter.1 (show A ∈ ({t ∈ bases G | qq G t = 3} : Finset (Finset V)) by rw [e3]; simp)
  obtain ⟨hB, qB⟩ := Finset.mem_filter.1 (show B ∈ ({t ∈ bases G | qq G t = 3} : Finset (Finset V)) by rw [e3]; simp)
  obtain ⟨hD, qD⟩ := Finset.mem_filter.1 (show D ∈ ({t ∈ bases G | qq G t = 2} : Finset (Finset V)) by rw [e2]; simp)
  have only3 : ∀ t ∈ bases G, qq G t = 3 → t = A ∨ t = B := fun t ht q => by
    have : t ∈ ({t ∈ bases G | qq G t = 3} : Finset (Finset V)) := Finset.mem_filter.2 ⟨ht, q⟩
    rw [e3] at this; simpa using this
  have only2 : ∀ t ∈ bases G, qq G t = 2 → t = D := fun t ht q => by
    have : t ∈ ({t ∈ bases G | qq G t = 2} : Finset (Finset V)) := Finset.mem_filter.2 ⟨ht, q⟩
    rw [e2] at this; simpa using this
  have DA : D ≠ A := by rintro rfl; omega
  have DB : D ≠ B := by rintro rfl; omega
  have cA := (mem_bases.1 hA).card_eq
  have cB := (mem_bases.1 hB).card_eq
  have hh := sum_sh_card' H.cov H.two
  have sub : A ∪ B ⊆ sh G := fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    rcases Finset.mem_union.1 hv with h | h
    exacts [H.all_shared hA qA h, H.all_shared hB qB h]⟩
  have cU := Finset.card_union_add_card_inter A B
  obtain ⟨d, d', dd, eq⟩ := Finset.card_eq_two.1 (show (D.filter fun u => 2 ≤ r G u).card = 2 from qD)
  obtain ⟨dD, sd⟩ := Finset.mem_filter.1 (show d ∈ D.filter fun u => 2 ≤ r G u by rw [eq]; simp)
  obtain ⟨dD', sd'⟩ := Finset.mem_filter.1 (show d' ∈ D.filter fun u => 2 ≤ r G u by rw [eq]; simp)
  obtain ⟨p, -, hp⟩ := third_of hD dD dD' dd
  obtain ⟨pd, pd'⟩ := third_ne (by rw [← hp]; exact (mem_bases.1 hD).card_eq)
  have pD : p ∈ D := by rw [hp]; simp
  have rp : r G p = 1 := by
    by_contra h
    have : p ∈ D.filter fun u => 2 ≤ r G u := Finset.mem_filter.2 ⟨pD, by have := H.cov p; omega⟩
    rw [eq] at this; simp [pd, pd'] at this
  have nA : ¬(d ∈ A ∧ d' ∈ A) := fun h => DA (base_unique H.h4 hD hA dd dD dD' h.1 h.2)
  have nB : ¬(d ∈ B ∧ d' ∈ B) := fun h => DB (base_unique H.h4 hD hB dd dD dD' h.1 h.2)
  by_cases hX : ∃ X, X ∈ A ∧ X ∈ B
  · -- the two bases with three shared rays meet
    obtain ⟨X, XA, XB⟩ := hX
    have cI : (A ∩ B).card = 1 := by
      refine le_antisymm (Finset.card_le_one.2 fun a ha b hb => ?_) (Finset.card_pos.2 ⟨X, Finset.mem_inter.2 ⟨XA, XB⟩⟩)
      by_contra ab
      rw [Finset.mem_inter] at ha hb
      exact AB (base_unique H.h4 hA hB ab ha.1 hb.1 ha.2 hb.2)
    -- the ray `y` outside both lies in `D`
    have go := fun y z yz py pz hp sy sz => H.outside30 act hA hB hD qA qB qD only3 only2 DA DB (by omega) sub (y := y) (z := z) (p := p) yz py pz hp sy sz rp
    by_cases h : d ∈ A ∨ d ∈ B
    · by_cases h' : d' ∈ A ∨ d' ∈ B
      · exfalso
        rcases h with h | h <;> rcases h' with h' | h'
        · exact nA ⟨h, h'⟩
        · exact H.no_triangle hA hB hD AB DA.symm DB.symm XA XB h' dD' dD h (by rintro rfl; exact nA ⟨h, XA⟩)
        · exact H.no_triangle hA hB hD AB DA.symm DB.symm XA XB h dD dD' h' (by rintro rfl; exact nA ⟨XA, h'⟩)
        · exact nB ⟨h, h'⟩
      · push Not at h'
        exact go d' d dd.symm pd' pd (by rw [hp]; ext u; simp; tauto) sd' sd h'.1 h'.2
    · push Not at h
      exact go d d' dd pd pd' hp sd sd' h.1 h.2
  · -- they do not meet
    push Not at hX
    have dis : A ∩ B = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun v hv => hX v (Finset.mem_inter.1 hv).1 (Finset.mem_inter.1 hv).2
    rw [dis, Finset.card_empty] at cU
    have eU : A ∪ B = sh G := Finset.eq_of_subset_of_card_le sub (by omega)
    have hsh : ∀ v, 2 ≤ r G v → v ∈ A ∨ v ∈ B := fun v hv => by
      rw [← Finset.mem_union, eU]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩
    have hsl := hs fun v => Finset.card_le_one.2 fun s hs t ht => by
      rw [Finset.mem_filter] at hs ht
      by_contra st
      rcases only3 s hs.1 hs.2.2 with e | e <;> rcases only3 t ht.1 ht.2.2 with e' | e'
      · exact st (e.trans e'.symm)
      · exact hX v (e ▸ hs.2.1) (e' ▸ ht.2.1)
      · exact hX v (e' ▸ ht.2.1) (e ▸ hs.2.1)
      · exact st (e.trans e'.symm)
    have big : ∀ v, 2 ≤ r G v → 2 ≤ zz G v := fun v hv => by
      rcases hsh v hv with h | h
      · obtain ⟨t, ht, vt, tA⟩ := H.other hv A
        have := H.z_val ht hA vt h tA; have := H.q_pos vt hv; omega
      · obtain ⟨t, ht, vt, tB⟩ := H.other hv B
        have := H.z_val ht hB vt h tB; have := H.q_pos vt hv; omega
    have go : ∀ X Y, X ≠ Y → p ≠ X → p ≠ Y → D = {X, Y, p} → X ∈ A → Y ∈ B → False := by
      intro X Y XY pX pY eD XA YB
      have XD : X ∈ D := by rw [eD]; simp
      have YD : Y ∈ D := by rw [eD]; simp
      have kX : 3 ≤ k G X := by have := H.k_val X; have := H.z_val hD hA XD XA DA; omega
      have kY : 3 ≤ k G Y := by have := H.k_val Y; have := H.z_val hD hB YD YB DB; omega
      obtain ⟨a, aA, L, hL, aL, qL, gL⟩ := H.side30 hA hB hD qA qB qD only3 only2 hX hsh XY pX pY eD rp XA YB big kY
      obtain ⟨b, bB, M, hM, bM, qM, gM⟩ := H.side30 hB hA hD qB qA qD (fun t ht q => (only3 t ht q).symm) only2 (fun v hB hA => hX v hA hB)
        (fun v hv => (hsh v hv).symm) XY.symm pY pX (by rw [eD]; ext u; simp; tauto) rp YB XA big kX
      have sa := H.all_shared hA qA aA
      have sb := H.all_shared hB qB bB
      have ab : a ≠ b := by rintro rfl; exact hX a aA bB
      have LM : L ≠ M := by rintro rfl; have := H.leaf hL qL aL sa bM ab.symm; omega
      have disj : Disjoint L M := Finset.disjoint_left.2 fun u uL uM => by
        have r2 := H.shared_of hL hM uL uM LM
        have ua : u = a := by by_contra h; have := H.leaf hL qL aL sa uL h; omega
        have ub : u = b := by by_contra h; have := H.leaf hM qM bM sb uM h; omega
        exact ab (ua.symm.trans ub)
      have := H.gain_sum (L ∪ M)
      rw [Finset.sum_union disj] at this
      linarith
    rcases hsh d sd with h | h <;> rcases hsh d' sd' with h' | h'
    · exact nA ⟨h, h'⟩
    · exact go d d' dd pd pd' hp h h'
    · exact go d' d dd.symm pd' pd (by rw [hp]; ext u; simp; tauto) h' h
    · exact nB ⟨h, h'⟩

end Thin
end TwoHoles
