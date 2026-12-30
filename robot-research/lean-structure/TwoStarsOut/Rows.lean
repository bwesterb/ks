import TwoStarsOut.Pattern

/-!
# From the three rows of math-model 020 to three joined bases

`Closed`: at one of the two centres `c` three loose bases `A`, `B`, `C` saturate the star, `B` opposite to `A`,
and `A` is joined to `B` and to `C`.  `exists_closed`: this follows from `TwoStars.Remains`.
-/

open scoped InnerProductSpace

namespace TwoStarsOut

set_option linter.unusedSectionVars false

open Classical TriangleRules NoFourfold
open TwoStars (IsTwoStars Remains loose looseRays touched leafPairs leafLoose joined)

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {v w : V}

/-! ### The structure -/

section
variable (H : IsTwoStars x T v w)
include H

lemma ne_centres : v ≠ w := by
  obtain ⟨t, ht⟩ := Finset.card_pos.1 (by rw [H.three₁]; norm_num : 0 < (through T v).card)
  obtain ⟨ht, hv⟩ := mem_through.1 ht
  rintro rfl; exact H.apart t ht hv hv

lemma swap : IsTwoStars x T w v :=
  ⟨H.rays, H.base, H.eleven, H.cover, H.three₂, H.three₁, fun t ht hw hv => H.apart t ht hv hw⟩

/-- Only the two centres are shared. -/
lemma shared_only {u : V} (hu : Shared T u) : u = v ∨ u = w := by
  by_contra h
  push Not at h
  have sum := sum_through H.base
  rw [H.eleven] at sum
  have cov : ∀ w, 1 ≤ (through T w).card → w ∈ T.biUnion id := fun w hw => by
    obtain ⟨t, ht⟩ := Finset.card_pos.1 hw
    exact mem_union_iff.2 ⟨t, mem_through.1 ht⟩
  have h2 := shared_iff.1 hu
  have h3 := H.three₁
  have h4 := H.three₂
  have vU := cov v (by omega)
  have wU := Finset.mem_erase.2 ⟨(ne_centres H).symm, cov w (by omega)⟩
  have uU := Finset.mem_erase.2 ⟨h.2, Finset.mem_erase.2 ⟨h.1, cov u (by omega)⟩⟩
  have s1 := Finset.add_sum_erase _ (fun w => (through T w).card) vU
  have s2 := Finset.add_sum_erase _ (fun w => (through T w).card) wU
  have s3 := Finset.add_sum_erase _ (fun w => (through T w).card) uU
  have c1 := Finset.card_erase_of_mem vU
  have c2 := Finset.card_erase_of_mem wU
  have c3 := Finset.card_erase_of_mem uU
  have c0 := H.cover
  have low : ((((T.biUnion id).erase v).erase w).erase u).card ≤
      ∑ w ∈ (((T.biUnion id).erase v).erase w).erase u, (through T w).card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun y hy => through_pos
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
  beta_reduce at s1 s2 s3
  omega

lemma mem_loose {B : Finset V} : B ∈ loose T v w ↔ B ∈ T ∧ v ∉ B ∧ w ∉ B := by
  unfold loose; exact Finset.mem_filter

lemma loose_swap : loose T w v = loose T v w := by
  ext B; simp only [loose, Finset.mem_filter]; tauto

/-- A loose base has no ray in common with another base. -/
lemma loose_disjoint {B s : Finset V} (hB : B ∈ loose T v w) (hs : s ∈ T) (h : s ≠ B) :
    Disjoint s B := by
  obtain ⟨hB, h1, h2⟩ := (mem_loose H).1 hB
  refine Finset.disjoint_left.2 fun u us uB => ?_
  rcases shared_only H ⟨s, hs, B, hB, h, us, uB⟩ with rfl | rfl
  · exact h1 uB
  · exact h2 uB

lemma loose_star {B : Finset V} (hB : B ∈ loose T v w) : ∀ s ∈ through T v, Disjoint s B := fun _ hs =>
  loose_disjoint H hB (mem_through.1 hs).1 fun h =>
    ((mem_loose H).1 hB).2.1 (h ▸ (mem_through.1 hs).2)

lemma card_loose : (loose T v w).card = 5 := by
  have a := card_split (T := T) v
  have b := Finset.card_filter_add_card_filter_not (s := away T v) (fun t => w ∈ t)
  have e1 : (away T v).filter (fun t => w ∈ t) = through T w := by
    ext t; simp only [Finset.mem_filter, mem_away, mem_through]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hv => H.apart t h.1 hv h.2⟩, h.2⟩⟩
  have e2 : (away T v).filter (fun t => ¬w ∈ t) = loose T v w := by
    ext t; simp only [Finset.mem_filter, mem_away, loose]; tauto
  rw [e1, e2, H.three₂] at b
  rw [H.three₁, H.eleven] at a
  omega

/-- A right angle to a ray of a loose base is extra. -/
lemma extra_loose {B : Finset V} (hB : B ∈ loose T v w) {u b : V} (hb : b ∈ B) (hu : u ∉ B)
    (h : (orthGraph x).Adj u b) : Extra (orthGraph x) T u b := by
  refine ⟨h, fun t ht ut bt => ?_⟩
  have : t = B := by
    by_contra hne
    exact Finset.disjoint_left.1 (loose_disjoint H hB ht hne) bt hb
  exact hu (this ▸ ut)
end

/-! ### The counts -/

/-- The loose bases not touched by `v`. -/
noncomputable def untouchedBy (x : V → E) (T : Finset (Finset V)) (v w : V) : Finset (Finset V) :=
  (loose T v w).filter fun o => ¬∃ u ∈ o, Extra (orthGraph x) T v u

/-- Exactly three loose bases are not touched by `v`, and all three saturate its star. -/
def Good (x : V → E) (T : Finset (Finset V)) (v w : V) : Prop :=
  (untouchedBy x T v w).card = 3 ∧ ∀ B ∈ untouchedBy x T v w, 3 ≤ e (orthGraph x) T (leaves T v) B

section
variable (H : IsTwoStars x T v w)
include H

lemma star_le {B : Finset V} (hB : B ∈ loose T v w) :
    e (orthGraph x) T (leaves T v) B ≤ 3 ∧
      ((∃ u ∈ B, Extra (orthGraph x) T v u) → e (orthGraph x) T (leaves T v) B = 0) := by
  obtain ⟨t, ht⟩ := Finset.card_pos.1 (by rw [H.three₁]; norm_num : 0 < (through T v).card)
  have h := star_base (noSquare H.rays) H.base (v := v) ⟨t, mem_through.1 ht⟩ ((mem_loose H).1 hB).1
    ((mem_loose H).1 hB).2.1
  rw [ite_eq_left (loose_star H hB)] at h
  refine ⟨by omega, fun ⟨u, hu, h1⟩ => ?_⟩
  have : 1 ≤ e (orthGraph x) T {v} B := by
    unfold e
    rw [Finset.sum_singleton]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hu)
    rw [ite_eq_left h1]
  omega

lemma leaf_sum : leafLoose x T v w v ≤ ∑ B ∈ untouchedBy x T v w, e (orthGraph x) T (leaves T v) B := by
  refine (e_biUnion_right _ _).trans (le_of_eq ?_)
  unfold untouchedBy
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun B hB => ?_
  split_ifs with h
  · exact (star_le H hB).2 h
  · rfl

lemma card_untouched : touched x T v w v + (untouchedBy x T v w).card = 5 := by
  rw [← card_loose H]
  exact Finset.card_filter_add_card_filter_not _

lemma leaf_le : leafLoose x T v w v ≤ 3 * (5 - touched x T v w v) := by
  have h1 := card_untouched H
  have h2 : ∑ B ∈ untouchedBy x T v w, e (orthGraph x) T (leaves T v) B ≤
      (untouchedBy x T v w).card • 3 := Finset.sum_le_card_nsmul _ _ 3 fun B hB =>
    (star_le H (Finset.mem_filter.1 hB).1).1
  have h3 := leaf_sum H
  rw [smul_eq_mul] at h2; omega

lemma good_of (h2 : touched x T v w v = 2) (h9 : 9 ≤ leafLoose x T v w v) : Good x T v w := by
  have h1 := card_untouched H
  have h3 := leaf_sum H
  have c3 : (untouchedBy x T v w).card = 3 := by omega
  refine ⟨c3, fun B hB => ?_⟩
  by_contra hlt
  have := Finset.sum_lt_sum (s := untouchedBy x T v w) (g := fun _ => 3)
    (fun B hB => (star_le H (Finset.mem_filter.1 hB).1).1) ⟨B, hB, not_le.1 hlt⟩
  rw [Finset.sum_const, c3, smul_eq_mul] at this
  omega

lemma joined_le : (joined x T v w).card ≤ 10 := by
  refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
  rw [Finset.card_powersetCard, card_loose H]; decide

lemma jn_of_mem {B C : Finset V} (h : ({B, C} : Finset (Finset V)) ∈ joined x T v w) : Jn x B C := by
  obtain ⟨-, s, hs, t, ht, st, a, ha, b, hb, hab⟩ := Finset.mem_filter.1 h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact absurd rfl st
  · exact ⟨a, ha, b, hb, hab.1⟩
  · exact Jn.symm ⟨a, ha, b, hb, hab.1⟩
  · exact absurd rfl st

lemma pair_mem {B C : Finset V} (hB : B ∈ loose T v w) (hC : C ∈ loose T v w) (h : B ≠ C) :
    ({B, C} : Finset (Finset V)) ∈ (loose T v w).powersetCard 2 := by
  refine Finset.mem_powersetCard.2 ⟨fun s hs => ?_, Finset.card_pair h⟩
  rcases Finset.mem_insert.1 hs with rfl | hs
  · exact hB
  · rw [Finset.mem_singleton.1 hs]; exact hC

/-- With ten joined pairs all are joined. -/
lemma all_joined (h10 : 10 ≤ (joined x T v w).card) {B C : Finset V} (hB : B ∈ loose T v w)
    (hC : C ∈ loose T v w) (h : B ≠ C) : Jn x B C := by
  have e : joined x T v w = (loose T v w).powersetCard 2 := by
    refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_
    rw [Finset.card_powersetCard, card_loose H]; exact h10
  exact jn_of_mem H (e ▸ pair_mem H hB hC h)

/-- With nine joined pairs at most one is not joined. -/
lemma one_missing (h9 : 9 ≤ (joined x T v w).card) {B C B' C' : Finset V} (hB : B ∈ loose T v w)
    (hC : C ∈ loose T v w) (h : B ≠ C) (hB' : B' ∈ loose T v w) (hC' : C' ∈ loose T v w) (h' : B' ≠ C')
    (n : ¬Jn x B C) (n' : ¬Jn x B' C') : (B = B' ∧ C = C') ∨ (B = C' ∧ C = B') := by
  have e : ({B, C} : Finset (Finset V)) = {B', C'} := by
    by_contra hne
    have sub : joined x T v w ⊆ (((loose T v w).powersetCard 2).erase {B, C}).erase {B', C'} := fun q hq => by
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, (Finset.mem_filter.1 hq).1⟩⟩
      · rintro rfl; exact n' (jn_of_mem H hq)
      · rintro rfl; exact n (jn_of_mem H hq)
    have := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hne, pair_mem H hB' hC' h'⟩),
      Finset.card_erase_of_mem (pair_mem H hB hC h), Finset.card_powersetCard, card_loose H] at this
    have : (5:ℕ).choose 2 = 10 := by decide
    omega
  have h1 : B ∈ ({B', C'} : Finset (Finset V)) := e ▸ by simp
  have h2 : C ∈ ({B', C'} : Finset (Finset V)) := e ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact absurd rfl h
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl h

/-- The two numbers of touched bases and of right angles do not depend on the order of the centres. -/
lemma touched_swap (c : V) : touched x T w v c = touched x T v w c := by
  unfold touched; rw [loose_swap H]
lemma leafLoose_swap (c : V) : leafLoose x T w v c = leafLoose x T v w c := by
  unfold leafLoose looseRays; rw [loose_swap H]

/-- **What is used of the rows.** -/
lemma rows [Fintype V] (R : Remains x T v w) :
    ((Good x T v w ∨ Good x T w v) ∧ 10 ≤ (joined x T v w).card) ∨
      (Good x T v w ∧ Good x T w v ∧ 9 ≤ (joined x T v w).card) := by
  obtain ⟨miss, hr, hs, -⟩ := R.row
  have a := leaf_le H
  have b := leaf_le (swap H)
  rw [touched_swap H, leafLoose_swap H] at b
  have j := joined_le H
  have gv := good_of H
  have gw := good_of (swap H)
  rw [touched_swap H, leafLoose_swap H] at gw
  rcases hr with ⟨h1, h2, -, h4⟩ | ⟨h1, h2, -, h4⟩ | ⟨h1, h2, -, h4⟩
  · rw [h1, h2] at hs; rw [h1] at a; rw [h2] at b
    exact Or.inl ⟨Or.inr (gw h2 (by omega)), by omega⟩
  · rw [h1, h2] at hs; rw [h1] at a; rw [h2] at b
    exact Or.inl ⟨Or.inr (gw h2 (by omega)), by omega⟩
  · rw [h1, h2] at hs; rw [h1] at a; rw [h2] at b
    by_cases h9 : 9 ≤ leafLoose x T v w v
    · by_cases h9' : 9 ≤ leafLoose x T v w w
      · exact Or.inr ⟨gv h1 h9, gw h2 h9', by omega⟩
      · exact Or.inl ⟨Or.inl (gv h1 h9), by omega⟩
    · exact Or.inl ⟨Or.inr (gw h2 (by omega)), by omega⟩
end

/-! ### The three bases at one centre -/

/-- The three loose bases not touched by `v`, as a pattern. -/
structure Three (x : V → E) (T : Finset (Finset V)) (v w : V) (l l' : Fin 3 → V) (A B C : Finset V)
    (g g' g'' : Fin 3 → V) (d : E) : Prop where
  star : Star x T v l l'
  pat : Pat x v l l' A B C g g' g'' d
  hA : A ∈ loose T v w
  hB : B ∈ loose T v w
  hC : C ∈ loose T v w
  AB : A ≠ B
  AC : A ≠ C
  BC : B ≠ C
  nA : ∀ b ∈ A, ⟪x v, x b⟫_ℝ ≠ 0
  nB : ∀ b ∈ B, ⟪x v, x b⟫_ℝ ≠ 0
  nC : ∀ b ∈ C, ⟪x v, x b⟫_ℝ ≠ 0
  only : ∀ D ∈ loose T v w, (∀ b ∈ D, ⟪x v, x b⟫_ℝ ≠ 0) → D = A ∨ D = B ∨ D = C

lemma exists_three (H : IsTwoStars x T v w) (hG : Good x T v w) :
    ∃ l l' A B C g g' g'' d, Three x T v w l l' A B C g g' g'' d := by
  obtain ⟨h3, sat⟩ := hG
  obtain ⟨l, l', hs⟩ := exists_star H.base H.three₁
  obtain ⟨A, B, C, AB, AC, BC, e⟩ := Finset.card_eq_three.1 h3
  have inU : ∀ {D}, D = A ∨ D = B ∨ D = C → D ∈ untouchedBy x T v w := fun h => by rw [e]; simpa using h
  have L : ∀ {D}, D = A ∨ D = B ∨ D = C → D ∈ loose T v w := fun h => (Finset.mem_filter.1 (inU h)).1
  have LT : ∀ {D}, D = A ∨ D = B ∨ D = C → D ∈ T := fun h => ((mem_loose H).1 (L h)).1
  have st : ∀ {D}, D = A ∨ D = B ∨ D = C → ∃ g, Sat x l l' D g := fun h =>
    exists_sat H.rays H.base hs (LT h) (loose_star H (L h)) (sat _ (inU h))
  have nt : ∀ {D}, D = A ∨ D = B ∨ D = C → ∀ b ∈ D, ⟪x v, x b⟫_ℝ ≠ 0 := fun h =>
    sat_ne H.rays H.base hs (LT h) (loose_star H (L h)) (sat _ (inU h))
  have a1 : A = A ∨ A = B ∨ A = C := Or.inl rfl
  have b1 : B = A ∨ B = B ∨ B = C := Or.inr (Or.inl rfl)
  have c1 : C = A ∨ C = B ∨ C = C := Or.inr (Or.inr rfl)
  obtain ⟨g, sA⟩ := st a1
  obtain ⟨g', sB⟩ := st b1
  obtain ⟨g'', sC⟩ := st c1
  obtain ⟨A', B', C', h, h', h'', d, hp, e'⟩ := exists_pat H.rays H.base hs (LT a1) (LT b1) (LT c1)
    (loose_disjoint H (L b1) (LT a1) AB) (loose_disjoint H (L c1) (LT a1) AC)
    (loose_disjoint H (L c1) (LT b1) BC) sA sB sC (nt a1) (nt b1) (nt c1)
  have m : ∀ {D}, D = A' ∨ D = B' ∨ D = C' ↔ D = A ∨ D = B ∨ D = C := fun {D} => by
    have := Finset.ext_iff.1 e' D; simpa using this
  have card3 : ({A', B', C'} : Finset (Finset V)).card = 3 := by
    rw [e', Finset.card_eq_three]; exact ⟨A, B, C, AB, AC, BC, rfl⟩
  have ne3 : A' ≠ B' ∧ A' ≠ C' ∧ B' ≠ C' := by
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · have := Finset.card_le_two (a := A') (b := C'); simp at card3; omega
    · have := Finset.card_le_two (a := A') (b := B')
      rw [show ({A', B', A'} : Finset (Finset V)) = {A', B'} by ext; simp; tauto] at card3; omega
    · have := Finset.card_le_two (a := A') (b := B'); simp at card3; omega
  have a2 := m.1 (Or.inl rfl : A' = A' ∨ A' = B' ∨ A' = C')
  have b2 := m.1 (Or.inr (Or.inl rfl) : B' = A' ∨ B' = B' ∨ B' = C')
  have c2 := m.1 (Or.inr (Or.inr rfl) : C' = A' ∨ C' = B' ∨ C' = C')
  refine ⟨l, l', A', B', C', h, h', h'', d, hs, hp, L a2, L b2, L c2, ne3.1, ne3.2.1, ne3.2.2, nt a2, nt b2,
    nt c2, fun D hD hn => m.2 ?_⟩
  have : D ∈ untouchedBy x T v w :=
    Finset.mem_filter.2 ⟨hD, fun ⟨u, hu, h⟩ => hn u hu h.1.2⟩
  rw [e] at this; simpa using this

/-- **Three joined bases at one centre.** -/
theorem exists_closed [Fintype V] (H : IsTwoStars x T v w) (R : Remains x T v w) :
    ∃ v' w', IsTwoStars x T v' w' ∧ ∃ l l' A B C g g' g'' d, Three x T v' w' l l' A B C g g' g'' d ∧
      Jn x A B ∧ Jn x A C := by
  have H' := swap H
  rcases rows H R with ⟨hG, h10⟩ | ⟨g1, g2, h9⟩
  · have key : ∀ v' w', IsTwoStars x T v' w' → loose T v' w' = loose T v w → Good x T v' w' →
        ∃ v' w', IsTwoStars x T v' w' ∧ ∃ l l' A B C g g' g'' d, Three x T v' w' l l' A B C g g' g'' d ∧
          Jn x A B ∧ Jn x A C := by
      intro v' w' K hL G
      obtain ⟨l, l', A, B, C, g, g', g'', d, t⟩ := exists_three K G
      exact ⟨v', w', K, l, l', A, B, C, g, g', g'', d, t,
        all_joined H h10 (hL ▸ t.hA) (hL ▸ t.hB) t.AB, all_joined H h10 (hL ▸ t.hA) (hL ▸ t.hC) t.AC⟩
    rcases hG with G | G
    · exact key v w H rfl G
    · exact key w v H' (loose_swap H) G
  · obtain ⟨l, l', A, B, C, g, g', g'', d, t⟩ := exists_three H g1
    obtain ⟨m, m', A', B', C', h, h', h'', d', t'⟩ := exists_three H' g2
    have hL := loose_swap H
    -- if the opposite pair is joined, so are the others
    have third : ∀ {v' w' l l' A B C g g' g'' d}, IsTwoStars x T v' w' → loose T v' w' = loose T v w →
        Three x T v' w' l l' A B C g g' g'' d → Jn x A B → Jn x A C := by
      intro v' w' l l' A B C g g' g'' d K hL t j
      by_contra n
      have n2 : ¬Jn x B C := fun j2 => n (t.pat.join K.rays
        (loose_disjoint K t.hC ((mem_loose K).1 t.hA).1 t.AC) j2)
      rcases one_missing H h9 (hL ▸ t.hA) (hL ▸ t.hC) t.AC (hL ▸ t.hB) (hL ▸ t.hC) t.BC n n2 with h | h
      · exact t.AB h.1
      · exact t.AC h.1
    by_cases j : Jn x A B
    · exact ⟨v, w, H, l, l', A, B, C, g, g', g'', d, t, j, third H rfl t j⟩
    by_cases j' : Jn x A' B'
    · exact ⟨w, v, H', m, m', A', B', C', h, h', h'', d', t', j', third H' hL t' j'⟩
    exfalso
    have same := one_missing H h9 t.hA t.hB t.AB (hL ▸ t'.hA) (hL ▸ t'.hB) t'.AB j j'
    have nA' : ∀ b ∈ A, ⟪x w, x b⟫_ℝ ≠ 0 := by
      rcases same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact t'.nA
      · exact t'.nB
    obtain ⟨n, ne⟩ := clash H.rays H.base t.pat t'.pat ((mem_loose H).1 t.hA).1 t.nA nA' R.centres
      (ne_centres H) same
    rcases t'.only C (hL ▸ t.hC) n with h | h | h
    · rcases same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact t.AC h.symm
      · exact t.BC h.symm
    · rcases same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact t.BC h.symm
      · exact t.AC h.symm
    · exact ne h

/-- **Full lists.** -/
theorem full : FullTheorem := by
  intro h20 V _ x T v w H hall hG
  obtain ⟨v, w, H, l, l', A, B, C, g, g', g'', d, t, j, -⟩ :
      ∃ v' w', IsTwoStars x T v' w' ∧ ∃ l l' A B C g g' g'' d, Three x T v' w' l l' A B C g g' g'' d ∧
        Jn x A B ∧ Jn x A C := by
    rcases h20 x T v w H hG with R | R
    · exact exists_closed H R
    · exact exists_closed (swap H) R
  have hA := ((mem_loose H).1 t.hA).1
  obtain ⟨i, hi⟩ := t.pat.opp H.rays H.base hA t.nA j
  -- the leaf at a right angle to both
  obtain ⟨m, hm, vm⟩ : ∃ m, (orthGraph x).Adj m (g i) ∧ (orthGraph x).Adj v m := by
    rcases t.pat.sA.leaf i with h | h
    · exact ⟨_, h, t.star.cl i⟩
    · exact ⟨_, h, t.star.cl' i⟩
  have dm : ⟪d, x m⟫_ℝ = 0 := (t.pat.centre H.rays _).2 vm.2
  have m2 : ⟪x m, x (g' i)⟫_ℝ = 0 := by
    rw [(t.pat.ab i).inner]
    unfold half
    rw [inner_sub_right, inner_smul_right, hm.2, real_inner_comm d (x m), dm]; ring
  have mne : m ≠ g' i := by
    rintro rfl
    exact t.nB _ (t.pat.sB.mem i) vm.2
  have cl : (orthGraph x).IsNClique 3 {g i, g' i, m} :=
    SimpleGraph.is3Clique_triple_iff.2 ⟨hi, hm.symm, SimpleGraph.Adj.symm (show (orthGraph x).Adj m (g' i) from ⟨mne, m2⟩)⟩
  have hT := hall _ cl
  have gA := t.pat.sA.mem i
  have gB := t.pat.sB.mem i
  by_cases e : ({g i, g' i, m} : Finset V) = A
  · have : g' i ∈ A := e ▸ by simp
    exact Finset.disjoint_left.1 (loose_disjoint H t.hB hA t.AB) this gB
  · exact Finset.disjoint_left.1 (loose_disjoint H t.hA hT e) (by simp) gA

end TwoStarsOut
