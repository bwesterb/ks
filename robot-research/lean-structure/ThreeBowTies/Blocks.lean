import ThreeBowTies.Family

/-!
# Three bow-ties and five loose bases, numbered

`c i`: the centres; `mates G (c i)`: the wings of the bow-tie `i`; `L j`: the loose bases.  Every ray is in exactly one
of these sets.
-/

open Classical TriangleRules

namespace ThreeBowTies

open EndPrices
open WeightedWinners
open ThreeLoose (numExtra)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E}

/-- A numbering of the centres and the loose bases. -/
structure Num (G : SimpleGraph V) (c : Fin 3 → V) (L : Fin 5 → Finset V) : Prop where
  cs : ∀ i, IsShared G (c i)
  ci : Function.Injective c
  ca : ∀ v, IsShared G v → ∃ i, c i = v
  lb : ∀ j, L j ∈ bases G
  l0 : ∀ j, ∀ v ∈ L j, Lo G v
  li : Function.Injective L
  la : ∀ v, Lo G v → ∃ j, v ∈ L j

lemma Num.perm {c : Fin 3 → V} {L : Fin 5 → Finset V} (N : Num G c L) (σ : Equiv.Perm (Fin 3)) (τ : Equiv.Perm (Fin 5)) :
    Num G (c ∘ σ) (L ∘ τ) where
  cs i := N.cs _
  ci := N.ci.comp σ.injective
  ca v h := by obtain ⟨i, hi⟩ := N.ca v h; exact ⟨σ.symm i, by simpa using hi⟩
  lb j := N.lb _
  l0 j := N.l0 _
  li := N.li.comp τ.injective
  la v h := by obtain ⟨i, hi⟩ := N.la v h; exact ⟨τ.symm i, by simpa using hi⟩

/-- A number for a joined pair. -/
noncomputable def pt (G : SimpleGraph V) (v u : V) : ℕ := if Partner G v u then 1 else 0

lemma pt_symm (v u : V) : pt G v u = pt G u v := by
  unfold pt; congr 1; exact propext ⟨partner_symm, partner_symm⟩

lemma pt_le (v u : V) : pt G v u ≤ 1 := by unfold pt; split_ifs <;> omega

/-- The number of extra pairs between two sets. -/
noncomputable def cn (G : SimpleGraph V) (A B : Finset V) : ℕ := ∑ v ∈ A, ∑ u ∈ B, pt G v u

lemma cn_symm (A B : Finset V) : cn G A B = cn G B A := by
  unfold cn; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => pt_symm _ _

lemma cn_pos {A B : Finset V} : 0 < cn G A B ↔ ∃ v ∈ A, ∃ u ∈ B, Partner G v u := by
  unfold cn
  rw [Finset.sum_pos_iff]
  simp only [Finset.sum_pos_iff, pt]
  constructor
  · rintro ⟨v, hv, u, hu, h⟩; exact ⟨v, hv, u, hu, by by_contra hn; rw [if_neg hn] at h; omega⟩
  · rintro ⟨v, hv, u, hu, h⟩; exact ⟨v, hv, u, hu, by rw [if_pos h]; norm_num⟩

lemma cn_eq (A B : Finset V) : cn G A B = ∑ v ∈ A, {u ∈ B | Partner G v u}.card := by
  unfold cn pt; exact Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]

lemma cn_pairs (A B : Finset V) : cn G A B = ((A ×ˢ B).filter fun p => Partner G p.1 p.2).card := by
  unfold cn pt; rw [Finset.card_filter, Finset.sum_product]

namespace Fam
variable (S : Fam 3 G x)
include S

lemma exists_num : ∃ c L, Num G c L := by
  have c3 := S.card_shared
  have c5 := S.card_loose_bases
  have c5 : ((bases G).filter fun t => dd G t = 0).card = 5 := by omega
  let e := (Finset.equivFinOfCardEq c3).symm
  let f := (Finset.equivFinOfCardEq c5).symm
  refine ⟨fun i => (e i).1, fun j => (f j).1, fun i => (Finset.mem_filter.1 (e i).2).2, fun i j h => e.injective (Subtype.ext h),
    fun v hv => ⟨e.symm ⟨v, by simp [hv]⟩, by simp⟩, fun j => (Finset.mem_filter.1 (f j).2).1, fun j v hv => ?_,
    fun i j h => f.injective (Subtype.ext h), fun v hv => ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (f j).2
    have ns : ∀ u ∈ (f j).1, ¬IsShared G u := fun u hu hs => by
      have := Finset.card_eq_zero.1 h2
      exact absurd (Finset.mem_filter.2 ⟨hu, hs⟩) (by rw [this]; simp)
    refine ⟨ns v hv, Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u hu hs => ?_)⟩
    obtain ⟨-, r, hr, a, b⟩ := mem_mates.1 hu
    obtain rfl := SharedWinner.eq_of_not_shared (ns v hv) hr h1 a hv
    exact ns u b hs
  · obtain ⟨t, ht, hvt⟩ := S.loose_base hv.1 hv.2
    exact ⟨f.symm ⟨t, ht⟩, by simpa using hvt⟩

/-- A private ray has two mates. -/
lemma card_mates_private {v : V} (hv : ¬IsShared G v) : (mates G v).card = 2 := by
  obtain ⟨t, ht, hvt⟩ := S.cov v
  have : mates G v = t.erase v := by
    ext u
    rw [mem_mates, Finset.mem_erase]
    constructor
    · rintro ⟨h, r, hr, a, b⟩
      obtain rfl := SharedWinner.eq_of_not_shared hv hr ht a hvt
      exact ⟨h.ne', b⟩
    · rintro ⟨h, hu⟩; exact ⟨tri_adj ht hvt hu h.symm, t, ht, hvt, hu⟩
  rw [this, Finset.card_erase_of_mem hvt, (Fam.tri t ht).card_eq]

end Fam

section
variable (S : Fam 3 G x) {c : Fin 3 → V} {L : Fin 5 → Finset V} (N : Num G c L)
include S N

omit S in
lemma loose_disj {j k : Fin 5} (h : j ≠ k) : Disjoint (L j) (L k) := Finset.disjoint_left.2 fun v h1 h2 =>
  h (N.li (SharedWinner.eq_of_not_shared (N.l0 j v h1).1 (N.lb j) (N.lb k) h1 h2))

lemma mates_disjoint {i k : Fin 3} (h : i ≠ k) : Disjoint (mates G (c i)) (mates G (c k)) :=
  S.mates_disj _ (mem_Cn.2 (N.cs i)) _ (mem_Cn.2 (N.cs k)) fun e => h (N.ci e)

lemma wing_loose {i : Fin 3} {j : Fin 5} {v : V} (h1 : v ∈ mates G (c i)) (h2 : v ∈ L j) : False := by
  have a := (S.wing_of (N.cs i) h1).2
  have b := (N.l0 j v h2).2
  omega

/-- A sum over the private rays. -/
lemma sum_priv {M : Type} [AddCommMonoid M] (f : V → M) :
    ∑ v with ¬IsShared G v, f v = ∑ i, ∑ v ∈ mates G (c i), f v + ∑ j, ∑ v ∈ L j, f v := by
  rw [S.sum_private]
  congr 1
  · rw [S.wings_eq, Finset.sum_biUnion S.mates_disj]
    have : Cn G = Finset.univ.image c := by
      ext v; simp only [mem_Cn, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨N.ca v, fun ⟨i, hi⟩ => hi ▸ N.cs i⟩
    rw [this, Finset.sum_image fun i _ j _ h => N.ci h]
  · have : Ln G = Finset.univ.biUnion L := by
      ext v; simp only [mem_Ln, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨N.la v, fun ⟨j, hj⟩ => N.l0 j v hj⟩
    rw [this, Finset.sum_biUnion fun j _ k _ h => loose_disj N h]

/-- A sum over the centres. -/
lemma sum_cent {M : Type} [AddCommMonoid M] (f : V → M) : ∑ v with IsShared G v, f v = ∑ i, f (c i) := by
  have : Finset.univ.filter (IsShared G) = Finset.univ.image c := by
    ext v; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨N.ca v, fun ⟨i, hi⟩ => hi ▸ N.cs i⟩
  rw [this, Finset.sum_image fun i _ j _ h => N.ci h]

/-- A sum over all rays. -/
lemma sum_all {M : Type} [AddCommMonoid M] (f : V → M) :
    ∑ v, f v = ∑ i, f (c i) + (∑ i, ∑ v ∈ mates G (c i), f v + ∑ j, ∑ v ∈ L j, f v) := by
  rw [← sum_priv S N, ← sum_cent S N, Finset.sum_filter_add_sum_filter_not]

lemma mm_split (v : V) : mm G v = ∑ i, pt G v (c i) + (∑ i, ∑ u ∈ mates G (c i), pt G v u + ∑ j, ∑ u ∈ L j, pt G v u) := by
  rw [← sum_all S N]
  unfold mm partners pt
  rw [Finset.card_filter]

/-- Extra pairs from a set. -/
lemma sum_mm_set (A : Finset V) : ∑ v ∈ A, mm G v =
    ∑ i, cn G A {c i} + (∑ i, cn G A (mates G (c i)) + ∑ j, cn G A (L j)) := by
  rw [Finset.sum_congr rfl fun v _ => mm_split S N v]
  simp only [Finset.sum_add_distrib, cn, Finset.sum_singleton]
  rw [Finset.sum_comm, Finset.sum_comm (t := (Finset.univ : Finset (Fin 3))), Finset.sum_comm (t := (Finset.univ : Finset (Fin 5)))]

/-! ### No extra pair inside a block -/

omit S N in
lemma cn_zero {A B : Finset V} (h : ∀ v ∈ A, ∀ u ∈ B, ¬Partner G v u) : cn G A B = 0 :=
  Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun u hu => by unfold pt; rw [if_neg (h v hv u hu)]

omit S N in
lemma no_partner {t : Finset V} (ht : t ∈ bases G) {v u : V} (hv : v ∈ t) (hu : u ∈ t) : ¬Partner G v u := fun h =>
  (partner_iff.1 h).2 ⟨t, ht, hv, hu⟩

omit S in
lemma ll_self (j : Fin 5) : cn G (L j) (L j) = 0 := cn_zero fun _ hv _ hu => no_partner (N.lb j) hv hu

omit S N in
lemma ww_self (X : V) : cn G (mates G X) (mates G X) = 0 := cn_zero fun _ hv _ hu h =>
  h.2 ⟨X, (mem_mates.1 hv).1.symm, (mem_mates.1 hu).1.symm⟩

omit S N in
lemma wc_self (X : V) : cn G (mates G X) {X} = 0 := cn_zero fun v hv u hu h => by
  rw [Finset.mem_singleton] at hu; subst hu
  obtain ⟨-, t, ht, a, b⟩ := mem_mates.1 hv
  exact no_partner ht b a h

omit S N in
lemma cc_self (X : V) : cn G {X} {X} = 0 := cn_zero fun v hv u hu h => by
  rw [Finset.mem_singleton] at hu hv; subst hu; subst hv; exact h.1.ne rfl

/-! ### Bounds for one pair of blocks -/

omit N in
/-- A bow-tie and a base: two pairs at most, one if the centre takes part. -/
lemma wl_le {X : V} (hX : IsShared G X) {t : Finset V} (ht : t ∈ bases G) :
    cn G (mates G X) t + 2 * cn G {X} t ≤ 2 := by
  have := S.loose_pair hX ht
  rwa [cn_eq, cn_eq, Finset.sum_singleton]

omit N in
/-- Two bases have at most one extra pair. -/
lemma bb_le {s t : Finset V} (hs : s ∈ bases G) (ht : t ∈ bases G) : cn G s t ≤ 1 := by
  rw [cn_pairs]
  refine Finset.card_le_one.2 fun p hp q hq => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
  obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hq
  obtain ⟨a1, a2⟩ := Finset.mem_product.1 h1
  obtain ⟨a3, a4⟩ := Finset.mem_product.1 h3
  by_cases e : p.1 = q.1
  · refine Prod.ext e ?_
    exact Finset.card_le_one.1 (at_most ht p.1) _ (Finset.mem_filter.2 ⟨a2, h2⟩) _ (Finset.mem_filter.2 ⟨a4, by rw [e]; exact h4⟩)
  · exact (no_two S.sq ht (tri_adj hs a1 a3 e) a2 a4 h2 h4).elim

lemma mm_total : (∑ v ∈ L 0, mm G v + ∑ v ∈ L 1, mm G v + ∑ v ∈ L 2, mm G v + ∑ v ∈ L 3, mm G v + ∑ v ∈ L 4, mm G v) +
    (∑ v ∈ mates G (c 0), mm G v + ∑ v ∈ mates G (c 1), mm G v + ∑ v ∈ mates G (c 2), mm G v) +
    (mm G (c 0) + mm G (c 1) + mm G (c 2)) = 2 * numExtra G := by
  rw [← S.sum_mm_split, sum_priv S N, sum_cent S N]
  simp only [Fin.sum_univ_three, Fin.sum_univ_five]; ring

end

/-! ### Two bow-ties -/

lemma cn_RR (X Y : V) : cn G (mates G X) (mates G Y) = (RR G X Y).card := cn_pairs _ _

lemma cn_Arr (X Y : V) : cn G (mates G X) {Y} = (Arr G X Y).card := by
  unfold cn Arr pt; rw [Finset.card_filter]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_singleton _ _

section
variable {X Y : V} {w u : Fin 2 → Fin 2 → V}

lemma arr_two (H : Two G X Y w u) (h : (Arr G Y X).Nonempty) : (Arr G Y X).card = 1 ∧ (Arr G X Y).card = 0 ∧
    ((RR G X Y).card ≤ 1 ∨ (RR G X Y).card = 2 ∧ ∃ i i' j j' k l l', i ≠ i' ∧ Partner G (w i j) (u k l) ∧ Partner G (w i' j') (u k l')) := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
  obtain ⟨k, l, rfl⟩ := (H.bY.mem v).1 hv1
  have hXu := hv2.1.symm
  refine ⟨le_antisymm (Finset.card_le_one.2 fun a ha b hb => ?_) (Finset.card_pos.2 ⟨_, hv⟩),
    Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun z hz => ?_), ?_⟩
  · obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
    obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
    obtain ⟨i, j, rfl⟩ := (H.bY.mem a).1 a1
    obtain ⟨i', j', rfl⟩ := (H.bY.mem b).1 b1
    obtain ⟨rfl, rfl⟩ := H.arrow_one a2.1.symm b2.1.symm
    rfl
  · obtain ⟨z1, z2⟩ := Finset.mem_filter.1 hz
    obtain ⟨i, j, rfl⟩ := (H.bX.mem z).1 z1
    exact H.arrow_two hXu z2.1.symm
  · have r := card_RR H
    rw [Fintype.sum_prod_type] at r
    simp only [Fin.sum_univ_two] at r
    have no : ∀ i, ¬∃ j l', Partner G (w i j) (u k l') := fun i ⟨j, l', h⟩ => H.arrow hXu h.1
    obtain ⟨k', r⟩ : ∃ k', (RR G X Y).card ≤ (if ∃ j l, Partner G (w 0 j) (u k' l) then 1 else 0) +
        (if ∃ j l, Partner G (w 1 j) (u k' l) then 1 else 0) := by
      have n0 := no 0; have n1 := no 1
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · refine ⟨1, r.trans (le_of_eq ?_)⟩
        rw [if_neg n0, if_neg n1]; ring
      · refine ⟨0, r.trans (le_of_eq ?_)⟩
        rw [if_neg n0, if_neg n1]; ring
    by_cases p0 : ∃ j l, Partner G (w 0 j) (u k' l) <;> by_cases p1 : ∃ j l, Partner G (w 1 j) (u k' l) <;>
      simp only [p0, p1, if_true, if_false] at r
    · obtain ⟨j, l, p0⟩ := p0
      obtain ⟨j', l', p1⟩ := p1
      rcases Nat.lt_or_ge (RR G X Y).card 2 with h | h
      · left; omega
      · exact Or.inr ⟨by omega, 0, 1, j, j', k', l, l', by decide, p0, p1⟩
    · left; omega
    · left; omega
    · left; omega

/-- **At most three pairs between two bow-ties**, if the centres are not at a right angle. -/
lemma pair_three (hx : IsEmbedding G x) (H : Two G X Y w u) : (RR G X Y).card + (Arr G X Y).card + (Arr G Y X).card ≤ 3 := by
  rcases (Arr G Y X).eq_empty_or_nonempty with a1 | a1
  · rcases (Arr G X Y).eq_empty_or_nonempty with a2 | a2
    · rw [a1, a2]
      have r := card_RR H
      rw [Fintype.sum_prod_type] at r
      simp only [Fin.sum_univ_two] at r
      simp only [Finset.card_empty, add_zero]
      by_contra hn
      by_cases p00 : ∃ j l, Partner G (w 0 j) (u 0 l)
      · by_cases p01 : ∃ j l, Partner G (w 0 j) (u 1 l)
        · by_cases p10 : ∃ j l, Partner G (w 1 j) (u 0 l)
          · by_cases p11 : ∃ j l, Partner G (w 1 j) (u 1 l)
            · obtain ⟨_, _, h1⟩ := p00; obtain ⟨_, _, h2⟩ := p01; obtain ⟨_, _, h3⟩ := p10; obtain ⟨_, _, h4⟩ := p11
              exact H.not_four hx h1.1 h2.1 h3.1 h4.1
            · rw [if_neg p11] at r; split_ifs at r <;> omega
          · rw [if_neg p10] at r; split_ifs at r <;> omega
        · rw [if_neg p01] at r; split_ifs at r <;> omega
      · rw [if_neg p00] at r; split_ifs at r <;> omega
    · obtain ⟨h1, h2, h3⟩ := arr_two H.swap a2
      rw [RR_swap] at h3
      rcases h3 with h3 | ⟨h3, -⟩ <;> omega
  · obtain ⟨h1, h2, h3⟩ := arr_two H a1
    rcases h3 with h3 | ⟨h3, -⟩ <;> omega

/-- None if the centres are at a right angle. -/
lemma pair_joined (H : Two G X Y w u) (h : G.Adj X Y) : (RR G X Y).card = 0 ∧ (Arr G X Y).card = 0 ∧ (Arr G Y X).card = 0 := by
  refine ⟨Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun z hz => ?_),
    Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun z hz => ?_),
    Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun z hz => ?_)⟩
  · obtain ⟨h1, h2, h3⟩ := mem_RR.1 (show (z.1, z.2) ∈ RR G X Y from hz)
    obtain ⟨i, j, e1⟩ := (H.bX.mem _).1 h1
    obtain ⟨k, l, e2⟩ := (H.bY.mem _).1 h2
    rw [e1, e2] at h3
    exact H.joined' h h3.1
  · obtain ⟨h1, h3⟩ := Finset.mem_filter.1 hz
    obtain ⟨i, j, rfl⟩ := (H.bX.mem _).1 h1
    exact H.swap.joined h.symm h3.1.symm
  · obtain ⟨h1, h3⟩ := Finset.mem_filter.1 hz
    obtain ⟨i, j, rfl⟩ := (H.bY.mem _).1 h1
    exact H.joined h h3.1.symm

end

end ThreeBowTies
