import SharedMate.Statement
import SharedMate.Abstract
import NoFourfold.Main
import EndPrices.Count
import Interval.Untouched

/-!
# The private rays of a configuration: types, bases, numbers of bases

`P`: the private rays.  `hh p`, `uu p`, `dd p`: the type of a private ray; `gb t`: the set of centres in a base;
`dat`: the pattern.  `K_private`, `K_centre`: the numbers `k` of the text (`SK w = k + 2 r`).
-/

open scoped InnerProductSpace

namespace SharedMate

open Classical TriangleRules NoFourfold

/-- Three statements as a bit mask. -/
noncomputable def code (a b c : Prop) : ℕ := (if a then 1 else 0) + (if b then 2 else 0) + if c then 4 else 0

lemma bit_code (a b c : Prop) : bit (code a b c) 0 = decide a ∧ bit (code a b c) 1 = decide b ∧ bit (code a b c) 2 = decide c := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [code, ha, hb, hc] <;> decide

lemma code_lt (a b c : Prop) : code a b c < 8 := by unfold code; split_ifs <;> norm_num

lemma size_code (a b c : Prop) : size (code a b c) = (if a then 1 else 0) + (if b then 1 else 0) + if c then 1 else 0 := by
  obtain ⟨h0, h1, h2⟩ := bit_code a b c
  unfold size; rw [h0, h1, h2]
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha, hb, hc]

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

section
variable {V : Type} (x : V → E) (T : Finset (Finset V)) (z : ℕ → V)

/-- The private rays. -/
noncomputable def P : Finset V := (T.biUnion id).filter fun p => p ≠ z 0 ∧ p ≠ z 1 ∧ p ≠ z 2
noncomputable def gb (t : Finset V) : ℕ := code (z 0 ∈ t) (z 1 ∈ t) (z 2 ∈ t)
noncomputable def hh (p : V) : ℕ := code (∃ t ∈ T, p ∈ t ∧ z 0 ∈ t) (∃ t ∈ T, p ∈ t ∧ z 1 ∈ t) (∃ t ∈ T, p ∈ t ∧ z 2 ∈ t)
noncomputable def uu (p : V) : ℕ := code (Extra (orthGraph x) T p (z 0)) (Extra (orthGraph x) T p (z 1)) (Extra (orthGraph x) T p (z 2))
/-- The number of private extra neighbours. -/
noncomputable def dd (p : V) : ℕ := ((P T z).filter (Extra (orthGraph x) T p)).card
noncomputable def qq (a b : ℕ) : ℕ :=
  ∑ p ∈ (P T z).filter (fun p => hh T z p = a), ((P T z).filter fun r => hh T z r = b ∧ Extra (orthGraph x) T p r).card
noncomputable def dat : Dat where
  j := decide (∃ t ∈ T, z 1 ∈ t ∧ z 2 ∈ t)
  vx := decide (Extra (orthGraph x) T (z 0) (z 1))
  vy := decide (Extra (orthGraph x) T (z 0) (z 2))
  xy := decide (Extra (orthGraph x) T (z 1) (z 2))
  mv := dd x T z (z 0)
  mx := dd x T z (z 1)
  my := dd x T z (z 2)
/-- The number of bases with a given set of centres. -/
noncomputable def nn (g : ℕ) : ℕ := (T.filter fun t => gb z t = g).card
end

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {z : ℕ → V}

lemma bit_h {p : V} {c : ℕ} (hc : c < 3) : bit (hh T z p) c = true ↔ ∃ t ∈ T, p ∈ t ∧ z c ∈ t := by
  obtain ⟨h0, h1, h2⟩ := bit_code (∃ t ∈ T, p ∈ t ∧ z 0 ∈ t) (∃ t ∈ T, p ∈ t ∧ z 1 ∈ t) (∃ t ∈ T, p ∈ t ∧ z 2 ∈ t)
  unfold hh
  interval_cases c <;> simp only [h0, h1, h2, decide_eq_true_eq]
lemma bit_u {p : V} {c : ℕ} (hc : c < 3) : bit (uu x T z p) c = true ↔ Extra (orthGraph x) T p (z c) := by
  obtain ⟨h0, h1, h2⟩ := bit_code (Extra (orthGraph x) T p (z 0)) (Extra (orthGraph x) T p (z 1)) (Extra (orthGraph x) T p (z 2))
  unfold uu
  interval_cases c <;> simp only [h0, h1, h2, decide_eq_true_eq]
lemma bit_g {t : Finset V} {c : ℕ} (hc : c < 3) : bit (gb z t) c = true ↔ z c ∈ t := by
  obtain ⟨h0, h1, h2⟩ := bit_code (z 0 ∈ t) (z 1 ∈ t) (z 2 ∈ t)
  unfold gb
  interval_cases c <;> simp only [h0, h1, h2, decide_eq_true_eq]

lemma mem_P {p : V} : p ∈ P T z ↔ Covered T p ∧ p ≠ z 0 ∧ p ≠ z 1 ∧ p ≠ z 2 := by
  unfold P; rw [Finset.mem_filter, mem_union_iff]
lemma P_ne {p : V} (hp : p ∈ P T z) {c : ℕ} (hc : c < 3) : p ≠ z c := by
  obtain ⟨-, h0, h1, h2⟩ := mem_P.1 hp
  interval_cases c <;> assumption

namespace Conf
variable (H : Conf x T z)
include H

lemma base : ∀ t ∈ T, (orthGraph x).IsNClique 3 t := fun t ht => (H.full t).1 ht
lemma ns : NoFourfold.NoSquare (orthGraph x) := noSquare H.rays
lemma mult {c : ℕ} (hc : c < 3) : (through T (z c)).card = mul c := by
  interval_cases c
  exacts [H.r0, H.r1, H.r2]
lemma ne {a b : ℕ} (ha : a < 3) (hb : b < 3) (h : a ≠ b) : z a ≠ z b := by
  interval_cases a <;> interval_cases b <;> first | exact absurd rfl h | skip
  exacts [H.ne01, H.ne02, H.ne01.symm, H.ne12, H.ne02.symm, H.ne12.symm]

/-- Three rays pairwise at right angles are a base. -/
lemma tri {a b c : V} (h1 : (orthGraph x).Adj a b) (h2 : (orthGraph x).Adj a c) (h3 : (orthGraph x).Adj b c) :
    ({a, b, c} : Finset V) ∈ T := (H.full _).2 (SimpleGraph.is3Clique_triple_iff.2 ⟨h1, h2, h3⟩)

/-- An extra pair has no common neighbour. -/
lemma no_common {a b c : V} (h : Extra (orthGraph x) T a b) (h2 : (orthGraph x).Adj a c) (h3 : (orthGraph x).Adj b c) : False :=
  h.2 _ (H.tri h.1 h2 h3) (by simp) (by simp)

lemma adj_or {a b : V} (h : (orthGraph x).Adj a b) : Extra (orthGraph x) T a b ∨ ∃ t ∈ T, a ∈ t ∧ b ∈ t := by
  by_cases k : ∃ t ∈ T, a ∈ t ∧ b ∈ t
  · exact Or.inr k
  · exact Or.inl ⟨h, fun t ht ha hb => k ⟨t, ht, ha, hb⟩⟩

lemma adj_of {t : Finset V} (ht : t ∈ T) {a b : V} (ha : a ∈ t) (hb : b ∈ t) (h : a ≠ b) : (orthGraph x).Adj a b :=
  (H.base t ht).isClique ha hb h

lemma uniq {p : V} (hp : p ∈ P T z) {s t : Finset V} (hs : s ∈ T) (ht : t ∈ T) (ps : p ∈ s) (pt : p ∈ t) : s = t := by
  obtain ⟨-, h0, h1, h2⟩ := mem_P.1 hp
  exact Finset.card_le_one.1 (H.one p h0 h1 h2) s (mem_through.2 ⟨hs, ps⟩) t (mem_through.2 ⟨ht, pt⟩)

lemma hh_eq {p : V} (hp : p ∈ P T z) {t : Finset V} (ht : t ∈ T) (pt : p ∈ t) : hh T z p = gb z t := by
  have : ∀ c, (∃ s ∈ T, p ∈ s ∧ z c ∈ s) ↔ z c ∈ t := fun c =>
    ⟨fun ⟨s, hs, ps, h⟩ => H.uniq hp hs ht ps pt ▸ h, fun h => ⟨t, ht, pt, h⟩⟩
  unfold hh gb; rw [propext (this 0), propext (this 1), propext (this 2)]

lemma gb_cases {t : Finset V} (ht : t ∈ T) : (gb z t = 0 ∧ z 0 ∉ t ∧ z 1 ∉ t ∧ z 2 ∉ t) ∨ (gb z t = 1 ∧ z 0 ∈ t ∧ z 1 ∉ t ∧ z 2 ∉ t) ∨
    (gb z t = 2 ∧ z 0 ∉ t ∧ z 1 ∈ t ∧ z 2 ∉ t) ∨ (gb z t = 4 ∧ z 0 ∉ t ∧ z 1 ∉ t ∧ z 2 ∈ t) ∨
    (gb z t = 6 ∧ z 0 ∉ t ∧ z 1 ∈ t ∧ z 2 ∈ t) := by
  have a1 := H.apart1 t ht
  have a2 := H.apart2 t ht
  unfold gb code
  by_cases h0 : z 0 ∈ t
  · simp [h0, a1 h0, a2 h0]
  · by_cases h1 : z 1 ∈ t <;> by_cases h2 : z 2 ∈ t <;> simp [h0, h1, h2]

lemma gb_mem {t : Finset V} (ht : t ∈ T) : gb z t ∈ grps := by
  rcases H.gb_cases ht with h | h | h | h | h <;> rw [h.1] <;> decide

lemma hh_mem {p : V} (hp : p ∈ P T z) : hh T z p ∈ grps := by
  obtain ⟨t, ht, pt⟩ := (mem_P.1 hp).1
  rw [H.hh_eq hp ht pt]; exact H.gb_mem ht

/-- The private rays of a base. -/
lemma card_priv {t : Finset V} (ht : t ∈ T) : (t.filter (· ∈ P T z)).card + size (gb z t) = 3 := by
  have h1 := Finset.card_filter_add_card_filter_not (s := t) (· ∈ P T z)
  rw [(H.base t ht).card_eq] at h1
  rw [← h1]; congr 1
  have : t.filter (fun p => p ∉ P T z) = ({z 0, z 1, z 2} : Finset V).filter (· ∈ t) := by
    ext p
    simp only [Finset.mem_filter, mem_P, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h, k⟩; refine ⟨?_, h⟩
      by_contra n; push Not at n; exact k ⟨⟨t, ht, h⟩, n⟩
    · rintro ⟨k, h⟩; refine ⟨h, fun ⟨_, n⟩ => ?_⟩; tauto
  rw [this, Finset.card_filter, Finset.sum_insert (by simp [H.ne01, H.ne02]), Finset.sum_pair H.ne12]
  unfold gb; rw [size_code, add_assoc]
  congr

lemma sum_P {M : Type*} [AddCommMonoid M] (f : V → M) : ∑ p ∈ P T z, f p = ∑ t ∈ T, ∑ p ∈ t.filter (· ∈ P T z), f p := by
  rw [← Finset.sum_biUnion]
  · congr 1; ext p
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hp => by obtain ⟨t, ht, pt⟩ := (mem_P.1 hp).1; exact ⟨t, ht, pt, hp⟩, fun ⟨_, _, _, h⟩ => h⟩
  · intro s hs t ht hst
    refine Finset.disjoint_left.2 fun p h1 h2 => hst ?_
    obtain ⟨h1, hp⟩ := Finset.mem_filter.1 h1
    exact H.uniq hp hs ht h1 (Finset.mem_filter.1 h2).1

/-- A sum over the private rays of a group. -/
lemma sum_group {M : Type*} [AddCommMonoid M] (g : ℕ) (f : V → M) :
    ∑ p ∈ (P T z).filter (fun p => hh T z p = g), f p = ∑ t ∈ T.filter (fun t => gb z t = g), ∑ p ∈ t.filter (· ∈ P T z), f p := by
  rw [Finset.sum_filter, H.sum_P, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t ht => ?_
  split_ifs with h
  · refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    rw [H.hh_eq h2 ht h1, ite_eq_left h]
  · refine Finset.sum_eq_zero fun p hp => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    rw [H.hh_eq h2 ht h1, ite_eq_right h]

lemma card_group (g : ℕ) : ((P T z).filter fun p => hh T z p = g).card = (3 - size g) * nn T z g := by
  rw [Finset.card_eq_sum_ones, H.sum_group, nn, mul_comm, ← smul_eq_mul]
  refine (Finset.sum_congr rfl fun t ht => ?_).trans (Finset.sum_const _)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
  have := H.card_priv h1
  rw [← Finset.card_eq_sum_ones, ← h2]; omega

/-! ### The numbers of bases of each kind -/

lemma nn_eq : ∀ g ∈ grps, nn T z g = (dat x T z).N g := by
  have cases := fun t ht => H.gb_cases (t := t) ht
  have r0 := H.r0; have r1 := H.r1; have r2 := H.r2
  have s : T.card = nn T z 0 + nn T z 1 + nn T z 2 + nn T z 4 + nn T z 6 := by
    unfold nn; simp only [Finset.card_filter]
    rw [Finset.card_eq_sum_ones]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    rcases cases t ht with h | h | h | h | h <;> simp [h.1]
  rw [H.eleven] at s
  have e0 : (through T (z 0)).card = nn T z 1 := by
    unfold nn through; congr 1
    refine Finset.filter_congr fun t ht => ?_
    rcases cases t ht with h | h | h | h | h <;> simp [h]
  have e1 : (through T (z 1)).card = nn T z 2 + nn T z 6 := by
    unfold nn through; simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    rcases cases t ht with h | h | h | h | h <;> simp [h]
  have e2 : (through T (z 2)).card = nn T z 4 + nn T z 6 := by
    unfold nn through; simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    rcases cases t ht with h | h | h | h | h <;> simp [h]
  have e6 : nn T z 6 = if ∃ t ∈ T, z 1 ∈ t ∧ z 2 ∈ t then 1 else 0 := by
    have m : ∀ t ∈ T, gb z t = 6 ↔ z 1 ∈ t ∧ z 2 ∈ t := fun t ht => by
      rcases cases t ht with h | h | h | h | h <;> simp [h]
    split_ifs with j
    · obtain ⟨t, ht, h⟩ := j
      refine le_antisymm (Finset.card_le_one.2 fun a ha b hb => ?_) (Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, (m t ht).2 h⟩⟩)
      obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
      obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
      have a3 := (m a a1).1 a2; have b3 := (m b b1).1 b2
      exact two_common H.ns H.base a1 b1 H.ne12 a3.1 a3.2 b3.1 b3.2
    · exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t ht h => j ⟨t, ht, (m t ht).1 h⟩)
  intro g hg
  simp only [grps, List.mem_cons, List.not_mem_nil, or_false] at hg
  by_cases j : ∃ t ∈ T, z 1 ∈ t ∧ z 2 ∈ t
  · have dj : (dat x T z).j = true := decide_eq_true j
    rw [ite_eq_left j] at e6
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp only [Dat.N, dj, ite_true] <;> omega
  · have dj : (dat x T z).j = false := decide_eq_false j
    rw [ite_eq_right j] at e6
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp only [Dat.N, dj, Bool.false_eq_true, ite_false] <;> omega

/-! ### The centres -/

lemma ex_iff {a b : ℕ} (ha : a < 3) (hb : b < 3) : (dat x T z).ex a b = true ↔ Extra (orthGraph x) T (z a) (z b) := by
  have irr : ∀ c, ¬Extra (orthGraph x) T (z c) (z c) := fun c h => h.1.ne rfl
  interval_cases a <;> interval_cases b <;> simp only [Dat.ex, dat, decide_eq_true_eq, Bool.false_eq_true, irr]
  all_goals exact ⟨fun h => h.symm, fun h => h.symm⟩

lemma adj_iff {a b : ℕ} (ha : a < 3) (hb : b < 3) : (dat x T z).adj a b = true ↔ (orthGraph x).Adj (z a) (z b) := by
  unfold Dat.adj
  rw [Bool.or_eq_true, H.ex_iff ha hb]
  constructor
  · rintro (h | h)
    · exact h.1
    · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨j, h⟩ := h
      obtain ⟨t, ht, h1, h2⟩ := of_decide_eq_true j
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact H.adj_of ht h1 h2 H.ne12
      · exact H.adj_of ht h2 h1 H.ne12.symm
  · intro h
    rcases H.adj_or h with k | ⟨t, ht, h1, h2⟩
    · exact Or.inl k
    · right
      have j : (z 1 ∈ t ∧ z 2 ∈ t) → (dat x T z).j = true := fun h => decide_eq_true ⟨t, ht, h.1, h.2⟩
      interval_cases a <;> interval_cases b <;> first
        | exact absurd rfl h.ne
        | exact absurd h2 (H.apart1 t ht h1) | exact absurd h2 (H.apart2 t ht h1)
        | exact absurd h1 (H.apart1 t ht h2) | exact absurd h1 (H.apart2 t ht h2)
        | (rw [j ⟨h1, h2⟩]; rfl) | (rw [j ⟨h2, h1⟩]; rfl)

omit H in
lemma m_eq {c : ℕ} (hc : c < 3) : (dat x T z).m c = dd x T z (z c) := by interval_cases c <;> rfl

lemma adj_priv {p : V} {c : ℕ} (hc : c < 3) (hp : p ∈ P T z) :
    (orthGraph x).Adj p (z c) ↔ (bit (hh T z p) c || bit (uu x T z p) c) = true := by
  rw [Bool.or_eq_true, bit_h hc, bit_u hc]
  constructor
  · exact fun h => (H.adj_or h).symm
  · rintro (⟨t, ht, h1, h2⟩ | h)
    · exact H.adj_of ht h1 h2 (P_ne hp hc)
    · exact h.1

end Conf

/-! ### The number `k` -/

section
variable [Fintype V]

/-- The sum of the numbers of bases of all neighbours. -/
noncomputable def SK (x : V → E) (T : Finset (Finset V)) (w : V) : ℕ := ∑ u with (orthGraph x).Adj w u, (through T u).card

namespace Conf
variable (H : Conf x T z)
include H

lemma bases_eq : EndPrices.bases (orthGraph x) = T := by
  ext t; rw [EndPrices.mem_bases, H.full]

lemma emb : IsEmbedding (orthGraph x) x := ⟨H.rays.ne_zero, H.rays.not_parallel, fun _ _ h => h.2⟩

lemma numBases_eq (w : V) : EndPrices.numBases (orthGraph x) w = (through T w).card := by
  unfold EndPrices.numBases SharedWinner.basesAt through; rw [H.bases_eq]

lemma SK_eq (w : V) : SK x T w = ∑ u ∈ (orthGraph x).neighborFinset w, EndPrices.numBases (orthGraph x) u := by
  unfold SK
  refine Finset.sum_congr (by ext u; simp) fun u _ => (H.numBases_eq u).symm

lemma ns' : EndPrices.NoSquare (orthGraph x) := EndPrices.noSquare_of H.emb

lemma touched_eq (w : V) : SK x T w = (EndPrices.touched (orthGraph x) w).card + (through T w).card := by
  rw [H.SK_eq, EndPrices.touched_general H.ns', H.numBases_eq]

/-- Bases without a neighbour of `w`. -/
lemma left {w : V} {c : ℕ} {S : Finset (Finset V)} (hS : c ≤ S.card) (h : ∀ t ∈ S, t ∈ T ∧ ∀ u ∈ t, ¬(orthGraph x).Adj w u) :
    SK x T w + c ≤ 11 + (through T w).card := by
  rw [H.touched_eq]
  have : (EndPrices.touched (orthGraph x) w ∪ S).card ≤ T.card := Finset.card_le_card (Finset.union_subset (fun t ht => by
    have := (Finset.mem_filter.1 ht).1; rwa [H.bases_eq] at this) fun t ht => (h t ht).1)
  rw [Finset.card_union_of_disjoint, H.eleven] at this
  · omega
  · refine Finset.disjoint_left.2 fun t h1 h2 => ?_
    obtain ⟨-, u, hu, hw⟩ := Finset.mem_filter.1 h1
    exact (h t h2).2 u hu hw

section
variable (hG : GraphUncolourable (orthGraph x) T)
include hG

lemma four (w : V) : SK x T w + 4 ≤ 11 + (through T w).card := by
  have hc : (orthGraph x).cliqueFinset 3 = T := H.bases_eq
  have := rule1 (orthGraph x) x H.emb (by rw [hc]; exact hG) w
  rw [hc] at this
  exact H.left this fun t ht => Finset.mem_filter.1 ht

lemma five {w : V} (h : (through T w).card ≤ 2) : SK x T w + 5 ≤ 11 + (through T w).card := by
  have hc : (orthGraph x).cliqueFinset 3 = T := H.bases_eq
  have := Interval.fiveGraph (orthGraph x) x H.emb (by rw [hc]; exact hG) w (by rw [hc]; exact h)
  rw [hc] at this
  refine H.left this fun t ht => ?_
  obtain ⟨h1, -, h2⟩ := Finset.mem_filter.1 ht
  exact ⟨h1, fun u hu hw => h2 u hu hw.2⟩

lemma pair {w u : V} (h : Extra (orthGraph x) T w u) :
    SK x T w + SK x T u + 4 ≤ 11 + 2 * (through T w).card + 2 * (through T u).card := by
  have hp : Partner (orthGraph x) w u := EndPrices.partner_iff.2 ⟨h.1, by
    rw [H.bases_eq]; rintro ⟨t, ht, h1, h2⟩; exact h.2 t ht h1 h2⟩
  have := EndPrices.pair_general H.ns' hp (EndPrices.four_left H.emb (by rw [H.bases_eq]; exact hG) hp)
  rwa [← H.SK_eq, ← H.SK_eq, H.numBases_eq, H.numBases_eq, H.bases_eq, H.eleven] at this
end

/-- A sum over all rays of the numbers of bases. -/
lemma sum_all (f : V → Prop) : ∑ u with f u, (through T u).card = ((P T z).filter f).card +
    ((if f (z 0) then 3 else 0) + (if f (z 1) then 2 else 0) + if f (z 2) then 2 else 0) := by
  have e : ∑ u with f u, (through T u).card = ∑ u ∈ P T z ∪ {z 0, z 1, z 2}, if f u then (through T u).card else 0 := by
    rw [Finset.sum_filter]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
    have : (through T u).card = 0 := by
      by_contra h
      obtain ⟨t, ht⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h)
      refine hu ?_
      simp only [Finset.mem_union, mem_P, Finset.mem_insert, Finset.mem_singleton]
      by_cases k : u = z 0 ∨ u = z 1 ∨ u = z 2
      · exact Or.inr k
      · push Not at k; exact Or.inl ⟨⟨t, mem_through.1 ht⟩, k⟩
    simp [this]
  rw [e, Finset.sum_union, Finset.sum_insert (by simp [H.ne01, H.ne02]), Finset.sum_pair H.ne12, H.r0, H.r1, H.r2, Finset.card_filter,
    add_assoc]
  · congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨h, h0, h1, h2⟩ := mem_P.1 hu
    have := H.one u h0 h1 h2
    have := through_pos (mem_union_iff.2 h)
    rw [show (through T u).card = 1 by omega]
  · refine Finset.disjoint_left.2 fun u h1 h2 => ?_
    obtain ⟨-, k⟩ := mem_P.1 h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2; tauto

/-- Private neighbours: extra ones and mates. -/
lemma card_nbr (w : V) : ((P T z).filter ((orthGraph x).Adj w)).card = dd x T z w +
    ((P T z).filter fun u => u ≠ w ∧ ∃ t ∈ T, w ∈ t ∧ u ∈ t).card := by
  unfold dd
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext u
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hu, h⟩
      rcases H.adj_or h with k | k
      · exact Or.inl ⟨hu, k⟩
      · exact Or.inr ⟨hu, h.ne', k⟩
    · rintro (⟨hu, h⟩ | ⟨hu, h, t, ht, h1, h2⟩)
      · exact ⟨hu, h.1⟩
      · exact ⟨hu, H.adj_of ht h1 h2 h.symm⟩
  · refine Finset.disjoint_left.2 fun u h1 h2 => ?_
    obtain ⟨-, -, t, ht, k1, k2⟩ := Finset.mem_filter.1 h2
    exact (Finset.mem_filter.1 h1).2.2 t ht k1 k2

/-- **`k` of a private ray.** -/
lemma K_private {p : V} (hp : p ∈ P T z) : SK x T p = Dat.base (hh T z p) (uu x T z p) + dd x T z p + 2 := by
  obtain ⟨t, ht, pt⟩ := (mem_P.1 hp).1
  have a := fun c (hc : c < 3) => H.adj_priv hc hp
  have m : ((P T z).filter fun u => u ≠ p ∧ ∃ t ∈ T, p ∈ t ∧ u ∈ t) = (t.filter (· ∈ P T z)).erase p := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hu, h, s, hs, h1, h2⟩; exact ⟨h, H.uniq hp hs ht h1 pt ▸ h2, hu⟩
    · rintro ⟨h, h1, hu⟩; exact ⟨hu, h, t, ht, pt, h1⟩
  have c := H.card_priv ht
  have pos : 1 ≤ (t.filter (· ∈ P T z)).card := Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨pt, hp⟩⟩
  unfold SK
  rw [H.sum_all, H.card_nbr, m, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨pt, hp⟩)]
  simp only [a 0 (by norm_num), a 1 (by norm_num), a 2 (by norm_num)]
  have no : ∀ c < 3, bit (hh T z p) c = true → bit (uu x T z p) c = false := fun c hc h => by
    obtain ⟨s, hs, h1, h2⟩ := (bit_h hc).1 h
    rw [Bool.eq_false_iff]; intro k
    exact ((bit_u hc).1 k).2 s hs h1 h2
  have n0 := no 0 (by norm_num); have n1 := no 1 (by norm_num); have n2 := no 2 (by norm_num)
  rw [← H.hh_eq hp ht pt] at c
  generalize (t.filter (· ∈ P T z)).card = k at *
  unfold Dat.base
  unfold size at c
  revert n0 n1 n2 c
  generalize bit (hh T z p) 0 = h0; generalize bit (hh T z p) 1 = h1; generalize bit (hh T z p) 2 = h2
  generalize bit (uu x T z p) 0 = u0; generalize bit (uu x T z p) 1 = u1; generalize bit (uu x T z p) 2 = u2
  intro n0 n1 n2 c
  cases h0 <;> cases h1 <;> cases h2 <;> cases u0 <;> cases u1 <;> cases u2 <;> simp at n0 n1 n2 c ⊢ <;> omega

/-- **`k` of a centre.** -/
lemma K_centre {c : ℕ} (hc : c < 3) : SK x T (z c) = (dat x T z).kc c + 2 * mul c := by
  have mates : ((P T z).filter fun u => u ≠ z c ∧ ∃ t ∈ T, z c ∈ t ∧ u ∈ t).card = ∑ t ∈ through T (z c), (3 - size (gb z t)) := by
    rw [Finset.card_filter, H.sum_P, through, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t ht => ?_
    have k := H.card_priv ht
    split_ifs with h
    · rw [← Nat.eq_sub_of_add_eq k, Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun u hu => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
      rw [ite_eq_left ⟨P_ne h2 hc, t, ht, h, h1⟩]
    · refine Finset.sum_eq_zero fun u hu => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
      rw [ite_eq_right]
      rintro ⟨-, s, hs, k1, k2⟩
      exact h (H.uniq h2 hs ht k2 h1 ▸ k1)
  have groups : ∑ t ∈ through T (z c), (3 - size (gb z t)) = (if bit 1 c then 2 * nn T z 1 else 0) + (if bit 2 c then 2 * nn T z 2 else 0) +
      (if bit 4 c then 2 * nn T z 4 else 0) + if bit 6 c then nn T z 6 else 0 := by
    unfold nn through
    simp only [Finset.card_filter, Finset.sum_filter, Finset.mul_sum]
    have ite_sum : ∀ (b : Bool) (f : Finset V → ℕ), (if b then ∑ t ∈ T, f t else 0) = ∑ t ∈ T, if b then f t else 0 := fun b f => by
      cases b <;> simp
    simp only [ite_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    interval_cases c <;> rcases H.gb_cases ht with h | h | h | h | h <;> simp only [h.1, h.2.1, h.2.2.1, h.2.2.2] <;> decide
  unfold SK
  rw [H.sum_all, H.card_nbr, mates, groups, ← m_eq hc]
  simp only [← H.adj_iff hc (show 0 < 3 by norm_num), ← H.adj_iff hc (show 1 < 3 by norm_num), ← H.adj_iff hc (show 2 < 3 by norm_num)]
  rw [H.nn_eq 1 (by decide), H.nn_eq 2 (by decide), H.nn_eq 4 (by decide), H.nn_eq 6 (by decide)]
  have xj : (dat x T z).j = true → (dat x T z).xy = false := fun j => by
    obtain ⟨t, ht, h1, h2⟩ := of_decide_eq_true j
    exact decide_eq_false fun h => h.2 t ht h1 h2
  revert xj
  generalize dat x T z = D
  intro xj
  obtain ⟨j, vx, vy, xy, mv, mx, my⟩ := D
  simp only at xj
  interval_cases c <;> cases j <;> cases vx <;> cases vy <;> cases xy <;>
    simp [Dat.kc, Dat.m, Dat.adj, Dat.ex, Dat.N, mul, bit] at xj ⊢ <;> try decide

end Conf
end

end SharedMate
