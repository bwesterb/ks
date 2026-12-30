import ThreeBowTies.Pay

/-!
# Sums of gains between blocks
-/

open Classical TriangleRules

namespace ThreeBowTies

open EndPrices
open WeightedWinners
open Boxes

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E} {g : V → V → ℝ} {Om : V → V → Prop}

/-- The gains at the ends in `A` of the extra pairs to `B`. -/
noncomputable def gs (G : SimpleGraph V) (g : V → V → ℝ) (A B : Finset V) : ℝ :=
  ∑ v ∈ A, ∑ u ∈ B, if Partner G v u then g v u else 0

/-- The gains at both ends. -/
noncomputable def pay (G : SimpleGraph V) (g : V → V → ℝ) (A B : Finset V) : ℝ := gs G g A B + gs G g B A

lemma pay_symm (A B : Finset V) : pay G g A B = pay G g B A := add_comm _ _

section
variable (h0 : ∀ v u, 0 ≤ g v u)
include h0

lemma gs_nonneg (A B : Finset V) : 0 ≤ gs G g A B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exacts [h0 _ _, le_rfl]

lemma pay_nonneg (A B : Finset V) : 0 ≤ pay G g A B := add_nonneg (gs_nonneg h0 _ _) (gs_nonneg h0 _ _)

lemma gs_ge {A B : Finset V} {v u : V} (hv : v ∈ A) (hu : u ∈ B) (h : Partner G v u) : g v u ≤ gs G g A B := by
  have h1 := Finset.single_le_sum (f := fun v => ∑ u ∈ B, if Partner G v u then g v u else 0)
    (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exacts [h0 _ _, le_rfl]) hv
  have h2 := Finset.single_le_sum (f := fun u => if Partner G v u then g v u else 0)
    (fun _ _ => by split_ifs; exacts [h0 _ _, le_rfl]) hu
  simp only [if_pos h] at h2
  exact h2.trans h1

lemma pay_ge {A B : Finset V} {v u : V} (hv : v ∈ A) (hu : u ∈ B) (h : Partner G v u) : g v u + g u v ≤ pay G g A B :=
  add_le_add (gs_ge h0 hv hu h) (gs_ge h0 hu hv (partner_symm h))

end

lemma gs_pairs (A B : Finset V) : gs G g A B = ∑ p ∈ (A ×ˢ B).filter (fun p => Partner G p.1 p.2), g p.1 p.2 := by
  unfold gs; rw [Finset.sum_filter, Finset.sum_product]

lemma gs_two (h0 : ∀ v u, 0 ≤ g v u) {A B : Finset V} {v u v' u' : V} (hv : v ∈ A) (hu : u ∈ B) (h : Partner G v u)
    (hv' : v' ∈ A) (hu' : u' ∈ B) (h' : Partner G v' u') (hne : (v, u) ≠ (v', u')) : g v u + g v' u' ≤ gs G g A B := by
  rw [gs_pairs, ← Finset.sum_pair (f := fun p : V × V => g p.1 p.2) hne]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun p _ _ => h0 _ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hv, hu⟩, h⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hv', hu'⟩, h'⟩

lemma gs_zero_of_cn {A B : Finset V} (h : cn G A B = 0) : gs G g A B = 0 := by
  refine Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun u hu => if_neg fun hp => ?_
  have := cn_pos.2 ⟨v, hv, u, hu, hp⟩; omega

lemma gs_union {A A' B : Finset V} (h : Disjoint A A') : gs G g (A ∪ A') B = gs G g A B + gs G g A' B :=
  Finset.sum_union h

lemma gs_union' {A B B' : Finset V} (h : Disjoint B B') : gs G g A (B ∪ B') = gs G g A B + gs G g A B' := by
  unfold gs; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_union h

lemma pay_union {A A' B : Finset V} (h : Disjoint A A') : pay G g (A ∪ A') B = pay G g A B + pay G g A' B := by
  unfold pay; rw [gs_union h, gs_union' h]; ring

lemma exists_two {A B : Finset V} (h : 1 < cn G A B) : ∃ v ∈ A, ∃ u ∈ B, ∃ v' ∈ A, ∃ u' ∈ B, Partner G v u ∧ Partner G v' u' ∧
    (v, u) ≠ (v', u') := by
  rw [cn_pairs] at h
  obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.1 h
  obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hp
  obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hq
  obtain ⟨a1, a3⟩ := Finset.mem_product.1 a1
  obtain ⟨b1, b3⟩ := Finset.mem_product.1 b1
  exact ⟨_, a1, _, a3, _, b1, _, b3, a2, b2, hne⟩

/-! ### Between two bow-ties -/

/-- The gains between two bow-ties. -/
noncomputable def PP (G : SimpleGraph V) (g : V → V → ℝ) (X Y : V) : ℝ :=
  pay G g (mates G X) (mates G Y) + gs G g (mates G X) {Y} + gs G g (mates G Y) {X}

lemma PP_symm (X Y : V) : PP G g X Y = PP G g Y X := by unfold PP; rw [pay_symm]; ring

lemma PP_nonneg (h0 : ∀ v u, 0 ≤ g v u) (X Y : V) : 0 ≤ PP G g X Y :=
  add_nonneg (add_nonneg (pay_nonneg h0 _ _) (gs_nonneg h0 _ _)) (gs_nonneg h0 _ _)

section
variable (S : Fam 3 G x) (H : Gains G x g Om)
include S H

omit S H in
lemma TT_eq (Q : V → V → Prop) (X Y : V) : TT G x Q X Y = gs G (gain x Q X) (mates G X) (mates G Y) + gs G (gain x Q X) (mates G X) {Y} := by
  unfold TT
  congr 1
  · rw [gs_pairs]; rfl
  · unfold gs Arr; rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_singleton _ _).symm

omit S H in
lemma om_gs (Q : V → V → Prop) (X Y : V) : ((om G Q X Y : ℕ) : ℝ) = gs G (oo Q) (mates G X) (mates G Y) := by
  rw [om_eq, gs_pairs]; rfl

/-- An arrow whose end is omitted: the two other right angles are a double contact. -/
lemma pair_omitted {X Y : V} (hX : IsShared G X) (hY : IsShared G Y) (hne : X ≠ Y) {v : V} (hv : v ∈ mates G Y)
    (hp : Partner G v X) (ho : Om v X) : 333 * (((RR G X Y).card + (Arr G X Y).card + (Arr G Y X).card : ℕ) - 2 : ℝ)
      - 180 * PP G (oo Om) X Y ≤ 1000 * PP G g X Y := by
  obtain ⟨w, u, T⟩ := S.two hX hY hne
  have o0 := fun v u => oo_nonneg (Om := Om) v u
  have a : v ∈ Arr G Y X := Finset.mem_filter.2 ⟨hv, hp⟩
  obtain ⟨c1, c2, c3⟩ := arr_two T ⟨v, a⟩
  have p0 := PP_nonneg (G := G) H.nonneg X Y
  have o1 : 1 ≤ gs G (oo Om) (mates G Y) {X} := by
    have := gs_ge o0 hv (Finset.mem_singleton_self X) hp
    rwa [oo, if_pos ho] at this
  have o2 := pay_nonneg (G := G) o0 (mates G X) (mates G Y)
  have o3 := gs_nonneg (G := G) o0 (mates G X) {Y}
  rw [c1, c2]
  rcases c3 with c3 | ⟨c3, i, i', j, j', k, l, l', hi, h1, h2⟩
  · have : ((RR G X Y).card : ℝ) ≤ 1 := by exact_mod_cast c3
    unfold PP at *; push_cast; linarith
  have hl : l ≠ l' := fun e => by subst e; exact hi (T.swap.right h1.1.symm h2.1.symm).1
  have mX := fun i j => WeightedWinners.mateX T i j
  have mY := fun i j => WeightedWinners.mateY T i j
  have d := double H S.emb (mates_symm (mX i j)) h1
    (mem_mates.2 ⟨T.bY.tri k l l' hl, ⟨_, base_of (T.bY.tri k l l' hl) (T.bY.adj k l).symm (T.bY.adj k l').symm, by simp, by simp⟩⟩)
    (partner_symm h2) (mates_symm (mX i' j')) (fun e => hi (T.bX.inj _ _ _ _ e).1) (S.mate_private hX (mX i j))
    (S.mate_private hY (mY k l)) (S.mate_private hY (mY k l')) (S.mate_private hX (mX i' j'))
  have ne : (w i j, u k l) ≠ (w i' j', u k l') := fun e => hi (T.bX.inj _ _ _ _ (Prod.ext_iff.1 e).1).1
  have ne' : (u k l, w i j) ≠ (u k l', w i' j') := fun e => ne (by rw [Prod.ext_iff] at e ⊢; exact ⟨e.2, e.1⟩)
  have g1 := gs_two (G := G) H.nonneg (mX i j) (mY k l) h1 (mX i' j') (mY k l') h2 ne
  have g2 := gs_two (G := G) H.nonneg (mY k l) (mX i j) (partner_symm h1) (mY k l') (mX i' j') (partner_symm h2) ne'
  have g3 := gs_two (G := G) o0 (mX i j) (mY k l) h1 (mX i' j') (mY k l') h2 ne
  have g4 := gs_two (G := G) o0 (mY k l) (mX i j) (partner_symm h1) (mY k l') (mX i' j') (partner_symm h2) ne'
  have n1 := gs_nonneg (G := G) H.nonneg (mates G X) {Y}
  have n2 := gs_nonneg (G := G) H.nonneg (mates G Y) {X}
  have q1 := o0 (u k l) (w i j); have q2 := o0 (u k l') (w i' j')
  rw [c3]
  unfold PP pay at *; push_cast; linarith

/-- **Two bow-ties.** -/
theorem pair_pay {X Y : V} (hX : IsShared G X) (hY : IsShared G Y) (hne : X ≠ Y) :
    333 * (((cn G (mates G X) (mates G Y) + cn G (mates G X) {Y} + cn G (mates G Y) {X} + 2 * cn G {X} {Y} : ℕ) : ℝ) - 2)
      - 180 * PP G (oo Om) X Y ≤ 1000 * PP G g X Y := by
  obtain ⟨w, u, T⟩ := S.two hX hY hne
  have o0 := fun v u => oo_nonneg (Om := Om) v u
  have p0 := PP_nonneg (G := G) H.nonneg X Y
  have q0 := PP_nonneg (G := G) o0 X Y
  rw [cn_RR, cn_Arr, cn_Arr]
  by_cases J : G.Adj X Y
  · obtain ⟨z1, z2, z3⟩ := pair_joined T J
    have : cn G {X} {Y} ≤ 1 := by unfold cn; rw [Finset.sum_singleton, Finset.sum_singleton]; exact pt_le _ _
    have : ((cn G {X} {Y} : ℕ) : ℝ) ≤ 1 := by exact_mod_cast this
    rw [z1, z2, z3]; push_cast; linarith
  have z : cn G {X} {Y} = 0 := cn_zero fun v hv u hu h => by
    rw [Finset.mem_singleton] at hv hu; subst hv; subst hu; exact J h.1
  rw [z]
  by_cases o1 : ∃ v ∈ mates G Y, Partner G v X ∧ Om v X
  · obtain ⟨v, h1, h2, h3⟩ := o1
    have := pair_omitted S H hX hY hne h1 h2 h3
    push_cast at *; linarith
  by_cases o2 : ∃ v ∈ mates G X, Partner G v Y ∧ Om v Y
  · obtain ⟨v, h1, h2, h3⟩ := o2
    have := pair_omitted S H hY hX hne.symm h1 h2 h3
    rw [PP_symm, PP_symm (g := g), RR_swap] at this
    push_cast at *; linarith
  push Not at o1 o2
  -- no arrow has an omitted end
  let Q : V → V → Prop := fun v z => Om v z ∧ ¬IsShared G z
  have t := pair_gain (Om := Q) S.emb T (fun v z h => h.2) hX hY (L := 333) (by norm_num) le_rfl
  have le1 : ∀ {A B : V}, IsShared G A → (∀ v ∈ mates G A, Partner G v B → ¬Om v B) → IsShared G B →
      TT G x Q A B ≤ gs G g (mates G A) (mates G B) + gs G g (mates G A) {B} := fun {A B} hA ho hB => by
    rw [TT_eq]
    refine add_le_add (Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun z hz => ?_)
      (Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun z hz => ?_)
    · split_ifs with h
      · unfold gain; split_ifs with k
        · exact H.nonneg _ _
        · exact H.keep v z (S.mate_private hA hv) h (fun e => k ⟨e, S.mate_private hB hz⟩) A (mates_symm hv)
      · exact le_rfl
    · rw [Finset.mem_singleton] at hz; subst hz
      split_ifs with h
      · unfold gain; split_ifs with k
        · exact H.nonneg _ _
        · exact H.keep v z (S.mate_private hA hv) h (ho v hv h) A (mates_symm hv)
      · exact le_rfl
  have le2 : ∀ {A B : V}, ((om G Q A B : ℕ) : ℝ) ≤ gs G (oo Om) (mates G A) (mates G B) := fun {A B} => by
    rw [om_gs]
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun z _ => ?_
    split_ifs
    · unfold oo; by_cases h : Om v z
      · rw [if_pos h]; split_ifs <;> norm_num
      · rw [if_neg h, if_neg fun k : Q v z => h k.1]
    · exact le_rfl
  have a1 := le1 hX o2 hY
  have a2 := le1 hY o1 hX
  have b1 := le2 (A := X) (B := Y)
  have b2 := le2 (A := Y) (B := X)
  have q1 := gs_nonneg (G := G) o0 (mates G X) {Y}
  have q2 := gs_nonneg (G := G) o0 (mates G Y) {X}
  have q3 := gs_nonneg (G := G) o0 (mates G X) (mates G Y)
  have q4 := gs_nonneg (G := G) o0 (mates G Y) (mates G X)
  unfold PP pay at *; push_cast at *; linarith

/-- **A bow-tie and a loose base.** -/
theorem loose_pay {X : V} (hX : IsShared G X) {t : Finset V} (ht : t ∈ bases G) (hp : ∀ v ∈ t, ¬IsShared G v) :
    180 * (((cn G (mates G X) t + cn G {X} t : ℕ) : ℝ) - 1) - 180 * gs G (oo Om) (mates G X) t
      - 90 * gs G (oo Om) t (mates G X) ≤ 1000 * pay G g (mates G X) t := by
  have o0 := fun v u => oo_nonneg (Om := Om) v u
  have p0 := pay_nonneg (G := G) H.nonneg (mates G X) t
  have q1 := gs_nonneg (G := G) o0 (mates G X) t
  have q2 := gs_nonneg (G := G) o0 t (mates G X)
  have le := wl_le S hX ht
  rcases Nat.lt_or_ge (cn G (mates G X) t + cn G {X} t) 2 with h | h
  · have : ((cn G (mates G X) t + cn G {X} t : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 h
    linarith
  have e : cn G (mates G X) t + cn G {X} t = 2 := by omega
  obtain ⟨v, hv, u, hu, v', hv', u', hu', h1, h2, hne⟩ := exists_two (show 1 < cn G (mates G X) t by omega)
  have nu : u ≠ u' := fun e => by
    subst e
    by_cases ev : v = v'
    · exact hne (by rw [ev])
    · exact S.sq X u v v' (fun e => hp u hu (e ▸ hX)) ev (mate_adj hv) (mate_adj hv') h1.1.symm h2.1.symm
  have nv : v ≠ v' := fun e => by
    subst e
    exact nu (Finset.card_le_one.1 (at_most ht v) _ (Finset.mem_filter.2 ⟨hu, h1⟩) _ (Finset.mem_filter.2 ⟨hu', h2⟩))
  have d := double H S.emb (mates_symm hv) h1 (mem_mates.2 ⟨tri_adj ht hu hu' nu, _, ht, hu, hu'⟩) (partner_symm h2)
    (mates_symm hv') nv (S.mate_private hX hv) (hp _ hu) (hp _ hu') (S.mate_private hX hv')
  have ne' : (u, v) ≠ (u', v') := fun e => nu (Prod.ext_iff.1 e).1
  have g1 := gs_two (G := G) H.nonneg hv hu h1 hv' hu' h2 hne
  have g2 := gs_two (G := G) H.nonneg hu hv (partner_symm h1) hu' hv' (partner_symm h2) ne'
  have g3 := gs_two (G := G) o0 hv hu h1 hv' hu' h2 hne
  have g4 := gs_two (G := G) o0 hu hv (partner_symm h1) hu' hv' (partner_symm h2) ne'
  rw [e]; unfold pay; push_cast; linarith

end

end ThreeBowTies
