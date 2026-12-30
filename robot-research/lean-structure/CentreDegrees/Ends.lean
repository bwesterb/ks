import WeightedWinners.Final

/-!
# Gains on one side of a pair of bow-ties  (math-model 026e, "What a degree-four centre forces")

`X`, `Y` two centres.  Only the ends at the wings of `X` are used, and the end of an arrow from `X`.  The text
finds `0.332`, `0.075` and `0.250` by a computer search over boxes; here `1/3`, `0.058` and `0.058` by hand, which is
enough.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace CentreDegrees

open EndPrices WeightedWinners
open TakeOver (Position)

/-- An arrow into `X` and two WW, only the ends at `X`. -/
theorem phi_in {a b c d r : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (a1 : a ≤ 1) (b1 : b ≤ 1) (h : a + b + r = 1)
    (hc : (1 - a) * (1 - c) = r) (hd : (1 - b) * (1 - d) = r) : 58 / 1000 ≤ phi c + phi d + phi r := by
  unfold phi
  obtain ⟨p, hp⟩ : ∃ p, p = 1 - 2 * c := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - 2 * d := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 1 - 2 * r := ⟨_, rfl⟩
  rw [← hp, ← hq, ← hz]
  have key : (1 - a) * p + (1 - b) * q + 3 / 2 * z = 1 / 2 := by
    rw [hp, hq, hz]; nlinarith
  have t1 : (1 - a) ^ 2 ≤ 1 := by nlinarith
  have t2 : (1 - b) ^ 2 ≤ 1 := by nlinarith
  linarith [sq_nonneg (p - 2 / 17 * (1 - a)), sq_nonneg (q - 2 / 17 * (1 - b)), sq_nonneg (z - 2 / 17 * (3 / 2))]

/-- Three WW, only the ends at `X`. -/
theorem phi_three_side {a a' c c' d r : ℝ} (c0 : 0 ≤ c) (c0' : 0 ≤ c') (r0 : 0 ≤ r) (h : a + a' + r = 1)
    (h' : c + c' + r = 1)
    (hc : (1 - a) * (1 - c) = r) (hd : (1 - a') * (1 - d) = r) : 58 / 1000 ≤ phi c + phi c' + phi d := by
  unfold phi
  by_contra hn
  push Not at hn
  have k1 := sq_nonneg (1 - 2 * c)
  have k2 := sq_nonneg (1 - 2 * c')
  have k3 := sq_nonneg (1 - 2 * d)
  have x1 := abs_le_of_sq_le_sq' (show (1 - 2 * c) ^ 2 ≤ (241 / 1000) ^ 2 by nlinarith) (by norm_num)
  have x3 := abs_le_of_sq_le_sq' (show (1 - 2 * d) ^ 2 ≤ (241 / 1000) ^ 2 by nlinarith) (by norm_num)
  have x2 := abs_le_of_sq_le_sq' (show ((1 - 2 * c) + (1 - 2 * c')) ^ 2 ≤ (341 / 1000) ^ 2 by
    nlinarith [sq_nonneg ((1 - 2 * c) - (1 - 2 * c'))]) (by norm_num)
  have r1 : r ≤ 0.1705 := by linarith [x2.2]
  -- `(1 - d) (1 - c - r c) = r (1 - c)`
  have e : (1 - d) * (1 - c - r * c) = r * (1 - c) := by
    have a2 : 1 - a' = a + r := by linarith
    rw [a2] at hd
    have : (a + r) * (1 - c) = 1 - c - r * c := by linear_combination -hc
    rw [← this]; linear_combination (1 - c) * hd
  have c1 : c ≤ 0.6205 := by linarith [x1.1]
  have c2 : 0.3795 ≤ c := by linarith [x1.2]
  have d1 : 0.379 ≤ 1 - d := by linarith [x3.1]
  have rc : r * c ≤ 0.1705 * 0.6205 := mul_le_mul r1 c1 c0 (by norm_num)
  have f : 0.27 ≤ 1 - c - r * c := by linarith
  have g : 0.379 * (1 - c - r * c) ≤ r * (1 - c) := by rw [← e]; exact mul_le_mul_of_nonneg_right d1 (by linarith)
  nlinarith

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E} {X Y : V} {w u : Fin 2 → Fin 2 → V} {Om : V → V → Prop}

lemma flip' (j : Fin 2) : ∃ j', j ≠ j' := ⟨j + 1, by fin_cases j <;> decide⟩

/-- `edge_rel` for a contact between two bow-ties, and the bounds. -/
lemma contact (hx : IsEmbedding G x) (H : Two G X Y w u) {i j k l : Fin 2} (h : G.Adj (w i j) (u k l)) :
    (1 - cosq (x (w i j)) (x Y)) * (1 - cosq (x (u k l)) (x X)) = cosq (x X) (x Y) := by
  obtain ⟨j', hj⟩ := flip' j
  exact edge_rel ⟨hx.ne_zero, hx.orth⟩ (H.bX.adj i j) (H.bX.adj i j') (H.bX.tri i _ _ hj) (H.bY.adj k l) h

lemma frameX (hx : IsEmbedding G x) (H : Two G X Y w u) {i j j' : Fin 2} (hj : j ≠ j') :
    cosq (x (w i j)) (x Y) + cosq (x (w i j')) (x Y) + cosq (x X) (x Y) = 1 := by
  have := frame_sum ⟨hx.ne_zero, hx.orth⟩ (H.bX.adj i j) (H.bX.adj i j') (H.bX.tri i _ _ hj) Y
  rw [cosq_comm (x Y), cosq_comm (x Y), cosq_comm (x Y)] at this
  linarith

section
variable (hx : IsEmbedding G x) (H : Two G X Y w u)
include hx H

/-- An arrow from `X`: at most two WW, none back, and one arrow. -/
lemma out_card {v : V} (hv : v ∈ Arr G Y X) : (RR G X Y).card ≤ 2 ∧ (Arr G X Y).card = 0 := by
  obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
  obtain ⟨k, l, rfl⟩ := (H.bY.mem v).1 hv1
  have hXu := hv2.1.symm
  refine ⟨?_, Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun z hz => ?_)⟩
  · have r := card_RR H
    rw [Fintype.sum_prod_type] at r
    simp only [Fin.sum_univ_two] at r
    have no : ∀ i, ¬∃ j l', Partner G (w i j) (u k l') := fun i ⟨j, l', h⟩ => H.arrow hXu h.1
    have n0 := no 0; have n1 := no 1
    refine r.trans ?_
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · rw [if_neg n0, if_neg n1]; split_ifs <;> norm_num
    · rw [if_neg n0, if_neg n1]; split_ifs <;> norm_num
  · obtain ⟨z1, z2⟩ := Finset.mem_filter.1 hz
    obtain ⟨i, j, rfl⟩ := (H.bX.mem z).1 z1
    exact H.arrow_two hXu z2.1.symm

/-- Two WW beside an arrow from `X`. -/
lemma out_cells {v : V} (hv : v ∈ Arr G Y X) (h2 : 2 ≤ (RR G X Y).card) : ∃ k j l j' l',
    Partner G (w 0 j) (u k l) ∧ Partner G (w 1 j') (u k l') := by
  obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
  obtain ⟨k, l, rfl⟩ := (H.bY.mem v).1 hv1
  have hXu := hv2.1.symm
  have r := card_RR H
  rw [Fintype.sum_prod_type] at r
  simp only [Fin.sum_univ_two] at r
  have no : ∀ i, ¬∃ j l', Partner G (w i j) (u k l') := fun i ⟨j, l', h⟩ => H.arrow hXu h.1
  have n0 := no 0; have n1 := no 1
  have key : ∃ k', (∃ j l, Partner G (w 0 j) (u k' l)) ∧ ∃ j l, Partner G (w 1 j) (u k' l) := by
    by_contra hh
    push Not at hh
    have h0 := hh 0; have h1 := hh 1
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · rw [if_neg n0, if_neg n1] at r
      by_cases p : ∃ j l, Partner G (w 0 j) (u 1 l)
      · rw [if_pos p, if_neg (by push Not; exact h1 (by simpa using p))] at r; omega
      · rw [if_neg p] at r; split_ifs at r <;> omega
    · rw [if_neg n0, if_neg n1] at r
      by_cases p : ∃ j l, Partner G (w 0 j) (u 0 l)
      · rw [if_pos p, if_neg (by push Not; exact h0 (by simpa using p))] at r; omega
      · rw [if_neg p] at r; split_ifs at r <;> omega
  obtain ⟨k', ⟨j, l, a⟩, j', l', b⟩ := key
  exact ⟨k', j, l, j', l', a, b⟩

/-- **An arrow from `X` and two WW**: a third at the ends at `X` and the end of the arrow. -/
theorem gain_out {v : V} (hv : v ∈ Arr G Y X) (h2 : 2 ≤ (RR G X Y).card) (n1 : ∀ v ∈ mates G X, ∀ u, ¬Om v u)
    (n2 : ¬Om v X) : 1 / 3 ≤ TT G x Om X Y + TT G x Om Y X := by
  obtain ⟨k, j, l, j', l', p, p'⟩ := out_cells hx H hv h2
  have pos : Position G x := ⟨hx.ne_zero, hx.orth⟩
  have hl : l ≠ l' := fun e => by subst e; exact absurd (H.swap.right p.1.symm p'.1.symm).1 (by decide)
  have f3 := phi_base (frame_sum pos (H.bY.adj k l) (H.bY.adj k l') (H.bY.tri k _ _ hl) X)
  rw [cosq_comm (x X) (x (u k l)), cosq_comm (x X) (x (u k l'))] at f3
  have m1 : (w 0 j, u k l) ∈ RR G X Y := mem_RR.2 ⟨mateX H _ _, mateY H _ _, p⟩
  have m2 : (w 1 j', u k l') ∈ RR G X Y := mem_RR.2 ⟨mateX H _ _, mateY H _ _, p'⟩
  have d1 : (w 0 j, u k l) ≠ (w 1 j', u k l') := fun e => absurd (H.bX.inj _ _ _ _ (Prod.mk.inj e).1).1 (by decide)
  have t1 := RR_two (f := fun p => gain x Om X p.1 p.2) (fun _ => gain_nonneg _ _ _ _) m1 m2 d1
  have t2 : gain x Om Y v X ≤ ∑ v ∈ Arr G Y X, gain x Om Y v X :=
    Finset.single_le_sum (f := fun v => gain x Om Y v X) (fun _ _ => gain_nonneg _ _ _ _) hv
  have r1 : 0 ≤ ∑ v ∈ Arr G X Y, gain x Om X v Y := Finset.sum_nonneg fun _ _ => gain_nonneg _ _ _ _
  have r2 : 0 ≤ ∑ p ∈ RR G Y X, gain x Om Y p.1 p.2 := Finset.sum_nonneg fun _ _ => gain_nonneg _ _ _ _
  have e1 : gain x Om X (w 0 j) (u k l) = phi (cosq (x (u k l)) (x X)) := by
    unfold gain; rw [if_neg (n1 _ (mateX H _ _) _)]; rfl
  have e2 : gain x Om X (w 1 j') (u k l') = phi (cosq (x (u k l')) (x X)) := by
    unfold gain; rw [if_neg (n1 _ (mateX H _ _) _)]; rfl
  have e3 : gain x Om Y v X = phi (cosq (x X) (x Y)) := by unfold gain; rw [if_neg n2]; rfl
  simp only at t1
  rw [e1, e2] at t1
  rw [e3] at t2
  unfold TT
  linarith

/-- An arrow into `X` leaves two WW, in the other base of `X`. -/
lemma in_cells {v : V} (hv : v ∈ Arr G X Y) : (RR G X Y).card ≤ 2 ∧ (Arr G X Y).card ≤ 1 ∧ (2 ≤ (RR G X Y).card →
    ∃ i j l j' l', Partner G (w i j) (u 0 l) ∧ Partner G (w i j') (u 1 l')) := by
  have c := out_card hx H.swap hv
  rw [RR_swap] at c
  refine ⟨c.1, Finset.card_le_one.2 fun a ha b hb => ?_, fun h2 => ?_⟩
  · obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
    obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
    obtain ⟨i, j, rfl⟩ := (H.bX.mem a).1 a1
    obtain ⟨i', j', rfl⟩ := (H.bX.mem b).1 b1
    obtain ⟨rfl, rfl⟩ := H.swap.arrow_one a2.1.symm b2.1.symm
    rfl
  · rw [RR_swap] at h2
    obtain ⟨k, j, l, j', l', a, b⟩ := out_cells hx H.swap hv h2
    exact ⟨k, l, j, l', j', partner_symm a, partner_symm b⟩

/-- **An arrow into `X` and two WW**, the ends at `X`. -/
theorem gain_in {v : V} (hv : v ∈ Arr G X Y) (h2 : 2 ≤ (RR G X Y).card) (n1 : ∀ v ∈ mates G X, ∀ u, ¬Om v u) :
    58 / 1000 ≤ TT G x Om X Y := by
  obtain ⟨i, j, l, j', l', p, p'⟩ := (in_cells hx H hv).2.2 h2
  have pos : Position G x := ⟨hx.ne_zero, hx.orth⟩
  have hj : j ≠ j' := fun e => by subst e; exact absurd (H.right p.1 p'.1).1 (by decide)
  have F := frameX hx H (i := i) hj
  have f := phi_in (cosq_nonneg _ _) (cosq_nonneg _ _)
    (by have := cosq_nonneg (x (w i j')) (x Y); have := cosq_nonneg (x X) (x Y); linarith)
    (by have := cosq_nonneg (x (w i j)) (x Y); have := cosq_nonneg (x X) (x Y); linarith) F (contact hx H p.1)
    (contact hx H p'.1)
  have m1 : (w i j, u 0 l) ∈ RR G X Y := mem_RR.2 ⟨mateX H _ _, mateY H _ _, p⟩
  have m2 : (w i j', u 1 l') ∈ RR G X Y := mem_RR.2 ⟨mateX H _ _, mateY H _ _, p'⟩
  have d1 : (w i j, u 0 l) ≠ (w i j', u 1 l') := fun e => hj (H.bX.inj _ _ _ _ (Prod.mk.inj e).1).2
  have t1 := RR_two (f := fun p => gain x Om X p.1 p.2) (fun _ => gain_nonneg _ _ _ _) m1 m2 d1
  have t2 : gain x Om X v Y ≤ ∑ v ∈ Arr G X Y, gain x Om X v Y :=
    Finset.single_le_sum (f := fun v => gain x Om X v Y) (fun _ _ => gain_nonneg _ _ _ _) hv
  have e1 : gain x Om X (w i j) (u 0 l) = phi (cosq (x (u 0 l)) (x X)) := by
    unfold gain; rw [if_neg (n1 _ (mateX H _ _) _)]; rfl
  have e2 : gain x Om X (w i j') (u 1 l') = phi (cosq (x (u 1 l')) (x X)) := by
    unfold gain; rw [if_neg (n1 _ (mateX H _ _) _)]; rfl
  have e3 : gain x Om X v Y = phi (cosq (x X) (x Y)) := by
    unfold gain; rw [if_neg (n1 _ (Finset.mem_filter.1 hv).1 _), cosq_comm]; rfl
  simp only at t1
  rw [e1, e2] at t1
  rw [e3] at t2
  unfold TT
  linarith

/-- Three WW in an angle: `i` the repeated base of `X`, `k` that of `Y`. -/
lemma gain_wwCells {i i' k k' j j' j'' l l' l'' : Fin 2} (hi : i ≠ i') (hk : k ≠ k') (p : Partner G (w i j) (u k l))
    (p' : Partner G (w i j') (u k' l')) (p'' : Partner G (w i' j'') (u k l''))
    (n1 : ∀ v ∈ mates G X, ∀ u, ¬Om v u) : 58 / 1000 ≤ TT G x Om X Y := by
  have hj : j ≠ j' := fun e => by subst e; exact hk (H.right p.1 p'.1).1
  have hl : l ≠ l'' := fun e => by subst e; exact hi (H.swap.right p.1.symm p''.1.symm).1
  have F := frameX hx H (i := i) hj
  have F' := frameX hx H.swap (i := k) hl
  rw [cosq_comm (x Y) (x X)] at F'
  have f := phi_three_side (cosq_nonneg _ _) (cosq_nonneg _ _) (cosq_nonneg _ _) F F' (contact hx H p.1)
    (contact hx H p'.1)
  have m1 : (w i j, u k l) ∈ RR G X Y := mem_RR.2 ⟨mateX H _ _, mateY H _ _, p⟩
  have m2 : (w i j', u k' l') ∈ RR G X Y := mem_RR.2 ⟨mateX H _ _, mateY H _ _, p'⟩
  have m3 : (w i' j'', u k l'') ∈ RR G X Y := mem_RR.2 ⟨mateX H _ _, mateY H _ _, p''⟩
  have d1 : (w i j, u k l) ≠ (w i j', u k' l') := fun e => hj (H.bX.inj _ _ _ _ (Prod.mk.inj e).1).2
  have d2 : (w i j, u k l) ≠ (w i' j'', u k l'') := fun e => hi (H.bX.inj _ _ _ _ (Prod.mk.inj e).1).1
  have d3 : (w i j', u k' l') ≠ (w i' j'', u k l'') := fun e => hi (H.bX.inj _ _ _ _ (Prod.mk.inj e).1).1
  have t : ∑ p ∈ ({(w i j, u k l), (w i j', u k' l'), (w i' j'', u k l'')} : Finset (V × V)), gain x Om X p.1 p.2 ≤
      ∑ p ∈ RR G X Y, gain x Om X p.1 p.2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => gain_nonneg _ _ _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto), Finset.sum_pair d3] at t
  have e : ∀ i j z, gain x Om X (w i j) z = phi (cosq (x z) (x X)) := fun i j z => by
    unfold gain; rw [if_neg (n1 _ (mateX H _ _) _)]; rfl
  simp only [e] at t
  have r1 : 0 ≤ ∑ v ∈ Arr G X Y, gain x Om X v Y := Finset.sum_nonneg fun _ _ => gain_nonneg _ _ _ _
  unfold TT
  linarith

/-- **WW without an arrow**: at most three, and with three a gain at the ends at `X`. -/
theorem three_ww : (RR G X Y).card ≤ 3 ∧ (3 ≤ (RR G X Y).card → (∀ v ∈ mates G X, ∀ u, ¬Om v u) →
    58 / 1000 ≤ TT G x Om X Y) := by
  have r := card_RR H
  rw [Fintype.sum_prod_type] at r
  simp only [Fin.sum_univ_two] at r
  by_cases p00 : ∃ j l, Partner G (w 0 j) (u 0 l) <;> by_cases p01 : ∃ j l, Partner G (w 0 j) (u 1 l) <;>
    by_cases p10 : ∃ j l, Partner G (w 1 j) (u 0 l) <;> by_cases p11 : ∃ j l, Partner G (w 1 j) (u 1 l) <;>
    simp only [p00, p01, p10, p11, if_true, if_false] at r <;>
    try exact ⟨by omega, fun h => by omega⟩
  · obtain ⟨_, _, h1⟩ := p00; obtain ⟨_, _, h2⟩ := p01; obtain ⟨_, _, h3⟩ := p10; obtain ⟨_, _, h4⟩ := p11
    exact (H.not_four hx h1.1 h2.1 h3.1 h4.1).elim
  · obtain ⟨_, _, h1⟩ := p00; obtain ⟨_, _, h2⟩ := p01; obtain ⟨_, _, h3⟩ := p10
    exact ⟨r, fun _ n => gain_wwCells hx H (by decide) (by decide) h1 h2 h3 n⟩
  · obtain ⟨_, _, h1⟩ := p01; obtain ⟨_, _, h2⟩ := p00; obtain ⟨_, _, h3⟩ := p11
    exact ⟨r, fun _ n => gain_wwCells hx H (by decide) (by decide) h1 h2 h3 n⟩
  · obtain ⟨_, _, h1⟩ := p10; obtain ⟨_, _, h2⟩ := p11; obtain ⟨_, _, h3⟩ := p00
    exact ⟨r, fun _ n => gain_wwCells hx H (by decide) (by decide) h1 h2 h3 n⟩
  · obtain ⟨_, _, h1⟩ := p11; obtain ⟨_, _, h2⟩ := p10; obtain ⟨_, _, h3⟩ := p01
    exact ⟨r, fun _ n => gain_wwCells hx H (by decide) (by decide) h1 h2 h3 n⟩

/-- **At most three contacts at the wings of `X`**, and with three a gain there. -/
theorem side : (RR G X Y).card + (Arr G X Y).card ≤ 3 ∧ (3 ≤ (RR G X Y).card + (Arr G X Y).card →
    (∀ v ∈ mates G X, ∀ u, ¬Om v u) → 58 / 1000 ≤ TT G x Om X Y) := by
  rcases (Arr G X Y).eq_empty_or_nonempty with e | ⟨v, hv⟩
  · rw [e, Finset.card_empty, add_zero]; exact three_ww hx H
  · obtain ⟨c1, c2, -⟩ := in_cells hx H hv
    exact ⟨by omega, fun h n => gain_in hx H hv (by omega) n⟩

end

end CentreDegrees
