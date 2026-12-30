import PromotedCentres.Cost
import WeightedWinners.Sums

/-!
# The savings between two bow-ties  (math-model 043, section 4)

The projection table is the hypothesis `P : Projection`.  `TG X Y`: the savings `Gn` at the mates of `X` towards the
bow-tie of `Y`.  Because the savings at ordinary blockers are cut off at 20200, no ends have to be omitted.
-/

open Classical TriangleRules
open scoped InnerProductSpace

namespace PromotedCentres

open EndPrices WeightedWinners

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E}

/-- The savings at the mates of `X` towards the bow-tie of `Y`. -/
noncomputable def TG (G : SimpleGraph V) (x : V → E) (X Y : V) : ℝ :=
  ∑ p ∈ RR G X Y, Gn G x X p.2 + ∑ _v ∈ Arr G X Y, Gn G x X Y

lemma TG_nonneg (X Y : V) : 0 ≤ TG G x X Y :=
  add_nonneg (Finset.sum_nonneg fun _ _ => Gn_nonneg _ _) (Finset.sum_nonneg fun _ _ => Gn_nonneg _ _)

/-- The cut-off saving of an ordinary blocker. -/
noncomputable def cut (q : ℝ) : ℝ := min (2 * q) 20200

lemma cut_or (q : ℝ) : cut q = 2 * q ∨ cut q = 20200 := by unfold cut; exact min_choice _ _

lemma cut_nonneg {q : ℝ} (h : 0 ≤ q) : 0 ≤ cut q := le_min (by linarith) (by norm_num)

lemma four_cut {f : Fin 4 → ℝ} {c : ℝ} (h0 : ∀ i, 0 ≤ f i) (c0 : 0 ≤ c) (h : 32400 ≤ c + ∑ i, f i)
    (h1 : ∀ i, 10100 ≤ c + (∑ i, f i - f i)) : 40400 ≤ 2 * c + (cut (f 0) + cut (f 1) + cut (f 2) + cut (f 3)) := by
  have a0 := h0 0; have a1 := h0 1; have a2 := h0 2; have a3 := h0 3
  have b0 := h1 0; have b1 := h1 1; have b2 := h1 2; have b3 := h1 3
  simp only [Fin.sum_univ_four] at h b0 b1 b2 b3
  rcases cut_or (f 0) with e0 | e0 <;> rcases cut_or (f 1) with e1 | e1 <;> rcases cut_or (f 2) with e2 | e2 <;>
    rcases cut_or (f 3) with e3 | e3 <;> rw [e0, e1, e2, e3] <;> linarith

lemma six_cut {f : Fin 6 → ℝ} (h0 : ∀ i, 0 ≤ f i) (h : 95000 ≤ ∑ i, f i) (h1 : ∀ i, 42000 ≤ ∑ i, f i - f i)
    (h2 : ∀ i j, i ≠ j → 13000 ≤ ∑ i, f i - f i - f j) :
    60600 ≤ cut (f 0) + cut (f 1) + cut (f 2) + cut (f 3) + cut (f 4) + cut (f 5) := by
  have a0 := h0 0; have a1 := h0 1; have a2 := h0 2; have a3 := h0 3; have a4 := h0 4; have a5 := h0 5
  have b0 := h1 0; have b1 := h1 1; have b2 := h1 2; have b3 := h1 3; have b4 := h1 4; have b5 := h1 5
  have c01 := h2 0 1 (by decide); have c02 := h2 0 2 (by decide); have c03 := h2 0 3 (by decide)
  have c04 := h2 0 4 (by decide); have c05 := h2 0 5 (by decide); have c12 := h2 1 2 (by decide)
  have c13 := h2 1 3 (by decide); have c14 := h2 1 4 (by decide); have c15 := h2 1 5 (by decide)
  have c23 := h2 2 3 (by decide); have c24 := h2 2 4 (by decide); have c25 := h2 2 5 (by decide)
  have c34 := h2 3 4 (by decide); have c35 := h2 3 5 (by decide); have c45 := h2 4 5 (by decide)
  clear h0 h1 h2
  simp only [Fin.sum_univ_six] at *
  have p0 := cut_nonneg a0; have p1 := cut_nonneg a1; have p2 := cut_nonneg a2
  have p3 := cut_nonneg a3; have p4 := cut_nonneg a4; have p5 := cut_nonneg a5
  generalize f 0 = g0 at *; generalize f 1 = g1 at *; generalize f 2 = g2 at *
  generalize f 3 = g3 at *; generalize f 4 = g4 at *; generalize f 5 = g5 at *
  rcases cut_or g0 with e0 | e0 <;> rcases cut_or g1 with e1 | e1 <;> rcases cut_or g2 with e2 | e2 <;>
    rcases cut_or g3 with e3 | e3 <;> rcases cut_or g4 with e4 | e4 <;> rcases cut_or g5 with e5 | e5 <;>
    linarith

variable {X Y : V} {w u : Fin 2 → Fin 2 → V}

lemma Gn_cut {X v : V} (h : ¬IsShared G v) : Gn G x X v = cut (qW (cosq (x v) (x X))) := by
  unfold Gn cut; rw [if_neg h]

/-- A few terms of a sum. -/
lemma sum_two {A : Type} {s : Finset A} {f : A → ℝ} (h0 : ∀ a, 0 ≤ f a) {p q : A} (hp : p ∈ s) (hq : q ∈ s) (h : p ≠ q) :
    f p + f q ≤ ∑ a ∈ s, f a := by
  rw [← Finset.sum_pair h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (by intro z; simp; rintro (rfl | rfl) <;> assumption) fun p _ _ => h0 p

lemma sum_three {A : Type} {s : Finset A} {f : A → ℝ} (h0 : ∀ a, 0 ≤ f a) {p q r : A} (hp : p ∈ s) (hq : q ∈ s)
    (hr : r ∈ s) (h : p ≠ q) (h' : p ≠ r) (h'' : q ≠ r) : f p + (f q + f r) ≤ ∑ a ∈ s, f a := by
  rw [← Finset.sum_pair h'', ← Finset.sum_insert (by simp [h, h'])]
  exact Finset.sum_le_sum_of_subset_of_nonneg (by intro z; simp; rintro (rfl | rfl | rfl) <;> assumption) fun p _ _ => h0 p

/-- The savings at the ends between mates, and at the ends at a centre. -/
lemma TG_ge {r : ℝ} (hs : r ≤ ∑ p ∈ RR G X Y, Gn G x X p.2) : r ≤ TG G x X Y := by
  have h2 : 0 ≤ ∑ _v ∈ Arr G X Y, Gn G x X Y := Finset.sum_nonneg fun _ _ => Gn_nonneg _ _
  unfold TG; linarith

lemma TG_ge' {r : ℝ} (hs : r ≤ ∑ p ∈ RR G X Y, Gn G x X p.2) {v : V} (hv : v ∈ Arr G X Y) (hY : IsShared G Y) :
    r + 2 * qC (cosq (x Y) (x X)) ≤ TG G x X Y := by
  have h2 := Finset.single_le_sum (f := fun _ => Gn G x X Y) (fun _ _ => Gn_nonneg _ _) hv
  unfold TG
  have : Gn G x X Y = 2 * qC (cosq (x Y) (x X)) := by unfold Gn; rw [if_pos hY]
  simp only [this] at h2 ⊢; linarith

section
variable {a b a' b' a'' b'' : V}

lemma ends_one (h : (a, b) ∈ RR G X Y) : Gn G x X b ≤ ∑ p ∈ RR G X Y, Gn G x X p.2 :=
  Finset.single_le_sum (f := fun p : V × V => Gn G x X p.2) (fun p _ => Gn_nonneg X p.2) h

lemma ends_two (h : (a, b) ∈ RR G X Y) (h' : (a', b') ∈ RR G X Y) (n : a ≠ a') :
    Gn G x X b + Gn G x X b' ≤ ∑ p ∈ RR G X Y, Gn G x X p.2 :=
  sum_two (f := fun p : V × V => Gn G x X p.2) (fun p => Gn_nonneg X p.2) h h' fun e => n (Prod.mk.inj e).1

lemma ends_three (h : (a, b) ∈ RR G X Y) (h' : (a', b') ∈ RR G X Y) (h'' : (a'', b'') ∈ RR G X Y) (n : a ≠ a')
    (n' : a ≠ a'') (n'' : a' ≠ a'') : Gn G x X b + (Gn G x X b' + Gn G x X b'') ≤ ∑ p ∈ RR G X Y, Gn G x X p.2 := by
  have e1 : (a, b) ≠ (a', b') := fun e => n (Prod.mk.inj e).1
  have e2 : (a, b) ≠ (a'', b'') := fun e => n' (Prod.mk.inj e).1
  have e3 : (a', b') ≠ (a'', b'') := fun e => n'' (Prod.mk.inj e).1
  have := sum_three (s := RR G X Y) (f := fun p : V × V => Gn G x X p.2) (fun p => Gn_nonneg X p.2) h h' h'' e1 e2 e3
  exact this
end

attribute [local irreducible] qW qC cut cosq

variable (P : Projection) (hx : IsEmbedding G x) (H : Two G X Y w u) (sY : ∀ v ∈ mates G Y, ¬IsShared G v)
  (sX : ∀ v ∈ mates G X, ¬IsShared G v)
include P hx H sX sY

/-- **Three right angles** between mates. -/
theorem save_three {i i' k k' j₁ j₂ j₃ l₁ l₂ l₃ : Fin 2} (hi : i ≠ i') (hk : k ≠ k')
    (h1 : Partner G (w i j₁) (u k l₁)) (h2 : Partner G (w i j₂) (u k' l₂)) (h3 : Partner G (w i' j₃) (u k l₃)) :
    60600 ≤ TG G x X Y + TG G x Y X := by
  have pos : TakeOver.Position G x := ⟨hx.ne_zero, hx.orth⟩
  have hj : j₁ ≠ j₂ := fun e => by subst e; exact hk (H.right h1.1 h2.1).1
  have hl : l₁ ≠ l₃ := fun e => by subst e; exact hi (H.swap.right h1.1.symm h3.1.symm).1
  obtain ⟨m₂, hm2⟩ : ∃ l', l₂ ≠ l' := ⟨l₂ + 1, by fin_cases l₂ <;> decide⟩
  obtain ⟨m₃, hm3⟩ : ∃ l', j₃ ≠ l' := ⟨j₃ + 1, by fin_cases j₃ <;> decide⟩
  have s1 := frame_sum pos (H.bX.adj i j₁) (H.bX.adj i j₂) (H.bX.tri i _ _ hj) Y
  have s2 := frame_sum pos (H.bY.adj k l₁) (H.bY.adj k l₃) (H.bY.tri k _ _ hl) X
  have er := edge_rel pos (H.bX.adj i j₁) (H.bX.adj i j₂) (H.bX.tri i _ _ hj) (H.bY.adj k l₁) h1.1
  have er2 := edge_rel pos (H.bX.adj i j₂) (H.bX.adj i j₁) (H.bX.tri i _ _ hj.symm) (H.bY.adj k' l₂) h2.1
  have er3 := edge_rel pos (H.bX.adj i' j₃) (H.bX.adj i' m₃) (H.bX.tri i' _ _ hm3) (H.bY.adj k l₃) h3.1
  have le2 : cosq (x (u k' l₂)) (x X) ≤ 1 := by
    have := frame_sum pos (H.bY.adj k' l₂) (H.bY.adj k' m₂) (H.bY.tri k' _ _ hm2) X
    rw [cosq_comm (x X) (x (u k' l₂))] at this
    have := cosq_nonneg (x X) (x Y); have := cosq_nonneg (x X) (x (u k' m₂)); linarith
  have le3 : cosq (x (w i' j₃)) (x Y) ≤ 1 := by
    have := frame_sum pos (H.bX.adj i' j₃) (H.bX.adj i' m₃) (H.bX.tri i' _ _ hm3) Y
    rw [cosq_comm (x Y) (x (w i' j₃))] at this
    have := cosq_nonneg (x Y) (x X); have := cosq_nonneg (x Y) (x (w i' m₃)); linarith
  rw [cosq_comm (x Y) (x X), cosq_comm (x Y) (x (w i j₁)), cosq_comm (x Y) (x (w i j₂))] at s1
  rw [cosq_comm (x X) (x (u k l₁)), cosq_comm (x X) (x (u k l₃))] at s2
  have m1 : (w i j₁, u k l₁) ∈ RR G X Y := mem_RR.2 ⟨mateX H _ _, mateY H _ _, h1⟩
  have m2 : (w i j₂, u k' l₂) ∈ RR G X Y := mem_RR.2 ⟨mateX H _ _, mateY H _ _, h2⟩
  have m3 : (w i' j₃, u k l₃) ∈ RR G X Y := mem_RR.2 ⟨mateX H _ _, mateY H _ _, h3⟩
  have n1 : (u k l₁, w i j₁) ∈ RR G Y X := mem_RR.2 ⟨mateY H _ _, mateX H _ _, partner_symm h1⟩
  have n2 : (u k' l₂, w i j₂) ∈ RR G Y X := mem_RR.2 ⟨mateY H _ _, mateX H _ _, partner_symm h2⟩
  have n3 : (u k l₃, w i' j₃) ∈ RR G Y X := mem_RR.2 ⟨mateY H _ _, mateX H _ _, partner_symm h3⟩
  have w12 : w i j₁ ≠ w i j₂ := fun e => hj (H.bX.inj _ _ _ _ e).2
  have w13 : w i j₁ ≠ w i' j₃ := fun e => hi (H.bX.inj _ _ _ _ e).1
  have w23 : w i j₂ ≠ w i' j₃ := fun e => hi (H.bX.inj _ _ _ _ e).1
  have u12 : u k l₁ ≠ u k' l₂ := fun e => hk (H.bY.inj _ _ _ _ e).1
  have u13 : u k l₁ ≠ u k l₃ := fun e => hl (H.bY.inj _ _ _ _ e).2
  have u23 : u k' l₂ ≠ u k l₃ := fun e => hk (H.bY.inj _ _ _ _ e).1.symm
  have t1 := TG_ge (x := x) (ends_three m1 m2 m3 w12 w13 w23)
  have t2 := TG_ge (x := x) (ends_three n1 n2 n3 u12 u13 u23)
  simp only [Gn_cut (sY _ (mateY H _ _)), Gn_cut (sX _ (mateX H _ _))] at t1 t2
  have x0 := cosq_nonneg (x (u k' l₂)) (x X)
  have y0 := cosq_nonneg (x (w i' j₃)) (x Y)
  have α0 := cosq_nonneg (x (w i j₁)) (x Y)
  have β0 := cosq_nonneg (x (u k l₁)) (x X)
  have c0 := cosq_nonneg (x X) (x Y)
  have α2 := cosq_nonneg (x (w i j₂)) (x Y)
  have β2 := cosq_nonneg (x (u k l₃)) (x X)
  generalize cosq (x X) (x Y) = c at *
  generalize cosq (x (w i j₁)) (x Y) = α at *
  generalize cosq (x (u k l₁)) (x X) = β at *
  generalize cosq (x (w i j₂)) (x Y) = a₂ at *
  generalize cosq (x (u k l₃)) (x X) = b₂ at *
  generalize cosq (x (u k' l₂)) (x X) = X₂ at *
  generalize cosq (x (w i' j₃)) (x Y) = Y₂ at *
  obtain rfl : a₂ = (1 - α) * β := by linarith
  obtain rfl : b₂ = (1 - β) * α := by linarith
  obtain ⟨p1, p2, p3⟩ := P.three α β X₂ Y₂ α0 (by linarith) β0 (by linarith) x0 le2 y0 le3 (by linarith) (by linarith) _ rfl
  have := six_cut (f := ![qW α, qW β, qW ((1 - α) * β), qW X₂, qW ((1 - β) * α), qW Y₂])
    (by simp [Fin.forall_fin_succ, qW_nonneg]) p1 p2 p3
  change 60600 ≤ cut (qW α) + cut (qW β) + cut (qW ((1 - α) * β)) + cut (qW X₂) + cut (qW ((1 - β) * α)) + cut (qW Y₂) at this
  linarith

/-- **An arrow and one right angle** between mates. -/
theorem save_one (hX : IsShared G X) {v : V} (hv : v ∈ Arr G Y X) {i j k l : Fin 2} (h : Partner G (w i j) (u k l)) :
    11000 ≤ TG G x X Y + TG G x Y X := by
  have pos : TakeOver.Position G x := ⟨hx.ne_zero, hx.orth⟩
  obtain ⟨j', hj⟩ : ∃ j', j ≠ j' := ⟨j + 1, by fin_cases j <;> decide⟩
  obtain ⟨l', hl⟩ : ∃ l', l ≠ l' := ⟨l + 1, by fin_cases l <;> decide⟩
  have er := edge_rel pos (H.bX.adj i j) (H.bX.adj i j') (H.bX.tri i _ _ hj) (H.bY.adj k l) h.1
  have f := P.one _ _ (cosq_nonneg (x (w i j)) (x Y))
    (cosq_le_one pos (H.bY.adj k l) (H.bY.adj k l') (H.bY.tri k l l' hl) _) (cosq_nonneg (x (u k l)) (x X))
    (cosq_le_one pos (H.bX.adj i j) (H.bX.adj i j') (H.bX.tri i j j' hj) _)
  rw [er] at f
  have m1 : (w i j, u k l) ∈ RR G X Y := mem_RR.2 ⟨mateX H _ _, mateY H _ _, h⟩
  have m3 : (u k l, w i j) ∈ RR G Y X := mem_RR.2 ⟨mateY H _ _, mateX H _ _, partner_symm h⟩
  have t1 := TG_ge (x := x) (ends_one m1)
  have t2 := TG_ge' (x := x) (ends_one m3) hv hX
  simp only [Gn_cut (sY _ (mateY H _ _)), Gn_cut (sX _ (mateX H _ _))] at t1 t2
  have a1 := qW_nonneg (cosq (x (w i j)) (x Y))
  have a2 := qW_nonneg (cosq (x (u k l)) (x X))
  have a3 := qC_nonneg (cosq (x X) (x Y))
  have a4 := cut_nonneg a1
  have a5 := cut_nonneg a2
  rcases cut_or (qW (cosq (x (w i j)) (x Y))) with e | e <;> rcases cut_or (qW (cosq (x (u k l)) (x X))) with e' | e' <;>
    linarith

/-- **An arrow and two right angles** between mates. -/
theorem save_two (hX : IsShared G X) {v : V} (hv : v ∈ Arr G Y X) {i i' j j' k l l' : Fin 2} (hi : i ≠ i')
    (h : Partner G (w i j) (u k l)) (h' : Partner G (w i' j') (u k l')) : 40400 ≤ TG G x X Y + TG G x Y X := by
  have pos : TakeOver.Position G x := ⟨hx.ne_zero, hx.orth⟩
  have hl : l ≠ l' := fun e => by subst e; exact hi (H.swap.right h.1.symm h'.1.symm).1
  obtain ⟨n, hn⟩ : ∃ j', j ≠ j' := ⟨j + 1, by fin_cases j <;> decide⟩
  obtain ⟨n', hn'⟩ : ∃ l', j' ≠ l' := ⟨j' + 1, by fin_cases j' <;> decide⟩
  have er := edge_rel pos (H.bX.adj i j) (H.bX.adj i n) (H.bX.tri i _ _ hn) (H.bY.adj k l) h.1
  have er' := edge_rel pos (H.bX.adj i' j') (H.bX.adj i' n') (H.bX.tri i' _ _ hn') (H.bY.adj k l') h'.1
  have s := frame_sum pos (H.bY.adj k l) (H.bY.adj k l') (H.bY.tri k _ _ hl) X
  rw [cosq_comm (x X) (x (u k l)), cosq_comm (x X) (x (u k l'))] at s
  have m1 : (w i j, u k l) ∈ RR G X Y := mem_RR.2 ⟨mateX H _ _, mateY H _ _, h⟩
  have m2 : (w i' j', u k l') ∈ RR G X Y := mem_RR.2 ⟨mateX H _ _, mateY H _ _, h'⟩
  have m3 : (u k l, w i j) ∈ RR G Y X := mem_RR.2 ⟨mateY H _ _, mateX H _ _, partner_symm h⟩
  have m4 : (u k l', w i' j') ∈ RR G Y X := mem_RR.2 ⟨mateY H _ _, mateX H _ _, partner_symm h'⟩
  have w12 : w i j ≠ w i' j' := fun e => hi (H.bX.inj _ _ _ _ e).1
  have u12 : u k l ≠ u k l' := fun e => hl (H.bY.inj _ _ _ _ e).2
  have t1 := TG_ge (x := x) (ends_two m1 m2 w12)
  have t2 := TG_ge' (x := x) (ends_two m3 m4 u12) hv hX
  simp only [Gn_cut (sY _ (mateY H _ _)), Gn_cut (sX _ (mateX H _ _))] at t1 t2
  have le : cosq (x (w i j)) (x Y) ≤ 1 := by
    have := frame_sum pos (H.bX.adj i j) (H.bX.adj i n) (H.bX.tri i _ _ hn) Y
    rw [cosq_comm (x Y) (x (w i j))] at this
    have := cosq_nonneg (x Y) (x X); have := cosq_nonneg (x Y) (x (w i n)); linarith
  have le' : cosq (x (w i' j')) (x Y) ≤ 1 := by
    have := frame_sum pos (H.bX.adj i' j') (H.bX.adj i' n') (H.bX.tri i' _ _ hn') Y
    rw [cosq_comm (x Y) (x (w i' j'))] at this
    have := cosq_nonneg (x Y) (x X); have := cosq_nonneg (x Y) (x (w i' n')); linarith
  have a1 := cosq_nonneg (x (w i j)) (x Y)
  have a2 := cosq_nonneg (x (w i' j')) (x Y)
  have a3 := cosq_nonneg (x (u k l)) (x X)
  have a4 := cosq_nonneg (x (u k l')) (x X)
  have a5 := cosq_nonneg (x X) (x Y)
  generalize cosq (x X) (x Y) = c at *
  generalize cosq (x (w i j)) (x Y) = X₂ at *
  generalize cosq (x (w i' j')) (x Y) = Y₂ at *
  generalize cosq (x (u k l)) (x X) = α at *
  generalize cosq (x (u k l')) (x X) = β at *
  obtain rfl : c = 1 - α - β := by linarith
  obtain ⟨p1, p2⟩ := P.two α β X₂ Y₂ a3 a4 (by linarith) a1 le a2 le' (by linarith) (by linarith) _ rfl
  have := four_cut (f := ![qW α, qW X₂, qW β, qW Y₂]) (by simp [Fin.forall_fin_succ, qW_nonneg]) (qC_nonneg _) p1 p2
  change 40400 ≤ 2 * qC (1 - α - β) + (cut (qW α) + cut (qW X₂) + cut (qW β) + cut (qW Y₂)) at this
  linarith

/-- With an arrow. -/
theorem save_arrow (hX : IsShared G X) (hA : (Arr G Y X).Nonempty) {β : ℝ} (L0 : 14700 ≤ β) :
    2 * (20200 * ((Arr G X Y).card + (Arr G Y X).card) + β * ((RR G X Y).card - 2)) ≤ TG G x X Y + TG G x Y X := by
  obtain ⟨v, hv⟩ := hA
  obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
  obtain ⟨k, l, rfl⟩ := (H.bY.mem v).1 hv1
  have hXu := hv2.1.symm
  have c1 : (Arr G X Y).card = 0 := by
    refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun z hz => ?_)
    obtain ⟨z1, z2⟩ := Finset.mem_filter.1 hz
    obtain ⟨i, j, rfl⟩ := (H.bX.mem z).1 z1
    exact H.arrow_two hXu z2.1.symm
  have c2 : (Arr G Y X).card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
    obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
    obtain ⟨i, j, rfl⟩ := (H.bY.mem a).1 a1
    obtain ⟨i', j', rfl⟩ := (H.bY.mem b).1 b1
    obtain ⟨rfl, rfl⟩ := H.arrow_one a2.1.symm b2.1.symm
    rfl
  have c2' : ((Arr G Y X).card : ℝ) ≤ 1 := by exact_mod_cast c2
  have r := card_RR H
  rw [Fintype.sum_prod_type] at r
  simp only [Fin.sum_univ_two] at r
  have no : ∀ i, ¬∃ j l', Partner G (w i j) (u k l') := fun i ⟨j, l', h⟩ => H.arrow hXu h.1
  obtain ⟨k', hk, r⟩ : ∃ k', k ≠ k' ∧ (RR G X Y).card ≤ (if ∃ j l, Partner G (w 0 j) (u k' l) then 1 else 0) +
      (if ∃ j l, Partner G (w 1 j) (u k' l) then 1 else 0) := by
    have n0 := no 0; have n1 := no 1
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · refine ⟨1, by decide, r.trans (le_of_eq ?_)⟩
      rw [if_neg n0, if_neg n1]; ring
    · refine ⟨0, by decide, r.trans (le_of_eq ?_)⟩
      rw [if_neg n0, if_neg n1]; ring
  have t0 : 0 ≤ TG G x X Y + TG G x Y X := add_nonneg (TG_nonneg _ _) (TG_nonneg _ _)
  rw [c1]
  by_cases p0 : ∃ j l, Partner G (w 0 j) (u k' l) <;> by_cases p1 : ∃ j l, Partner G (w 1 j) (u k' l) <;>
    simp only [p0, p1, if_true, if_false] at r
  · obtain ⟨j, l, p0⟩ := p0
    obtain ⟨j', l', p1⟩ := p1
    have g := save_two P hx H sY sX hX hv (show (0 : Fin 2) ≠ 1 by decide) p0 p1
    have r : ((RR G X Y).card : ℝ) ≤ 2 := by exact_mod_cast r
    push_cast at *; nlinarith
  · obtain ⟨j, l, p0⟩ := p0
    have g := save_one P hx H sY sX hX hv p0
    have r : ((RR G X Y).card : ℝ) ≤ 1 := by exact_mod_cast r
    push_cast at *; nlinarith
  · obtain ⟨j, l, p1⟩ := p1
    have g := save_one P hx H sY sX hX hv p1
    have r : ((RR G X Y).card : ℝ) ≤ 1 := by exact_mod_cast r
    push_cast at *; nlinarith
  · have r : ((RR G X Y).card : ℝ) ≤ 0 := by exact_mod_cast r
    push_cast at *; nlinarith

/-- **The savings of a pair of bow-ties**, for `β` between 14700 and 30300. -/
theorem save_pair (hX : IsShared G X) (hY : IsShared G Y) {β : ℝ} (L0 : 14700 ≤ β) (L1 : β ≤ 30300) :
    2 * (20200 * ((Arr G X Y).card + (Arr G Y X).card) + β * ((RR G X Y).card - 2)) ≤ TG G x X Y + TG G x Y X := by
  rcases (Arr G Y X).eq_empty_or_nonempty with a1 | a1
  swap
  · exact save_arrow P hx H sY sX hX a1 L0
  rcases (Arr G X Y).eq_empty_or_nonempty with a2 | a2
  swap
  · have := save_arrow P hx H.swap sX sY hY a2 L0
    rw [RR_swap Y X, add_comm (TG G x Y X), add_comm ((Arr G Y X).card : ℝ)] at this
    exact this
  rw [a1, a2]
  have t0 : 0 ≤ TG G x X Y + TG G x Y X := add_nonneg (TG_nonneg _ _) (TG_nonneg _ _)
  have r := card_RR H
  rw [Fintype.sum_prod_type] at r
  simp only [Fin.sum_univ_two] at r
  have triv : (RR G X Y).card ≤ 2 →
      2 * (20200 * (((∅ : Finset V).card : ℝ) + (∅ : Finset V).card) + β * ((RR G X Y).card - 2)) ≤ TG G x X Y + TG G x Y X := fun h => by
    have h : ((RR G X Y).card : ℝ) ≤ 2 := by exact_mod_cast h
    simp only [Finset.card_empty, Nat.cast_zero]; nlinarith
  have fin : (RR G X Y).card ≤ 3 → 60600 ≤ TG G x X Y + TG G x Y X →
      2 * (20200 * (((∅ : Finset V).card : ℝ) + (∅ : Finset V).card) + β * ((RR G X Y).card - 2)) ≤ TG G x X Y + TG G x Y X := fun h g => by
    have h : ((RR G X Y).card : ℝ) ≤ 3 := by exact_mod_cast h
    simp only [Finset.card_empty, Nat.cast_zero]; nlinarith
  have s := @save_three _ _ _ _ _ _ _ _ P hx H sY sX
  by_cases p00 : ∃ j l, Partner G (w 0 j) (u 0 l) <;> by_cases p01 : ∃ j l, Partner G (w 0 j) (u 1 l) <;>
    by_cases p10 : ∃ j l, Partner G (w 1 j) (u 0 l) <;> by_cases p11 : ∃ j l, Partner G (w 1 j) (u 1 l) <;>
    simp only [p00, p01, p10, p11, if_true, if_false] at r <;> try exact triv (by omega)
  · obtain ⟨_, _, h1⟩ := p00; obtain ⟨_, _, h2⟩ := p01; obtain ⟨_, _, h3⟩ := p10; obtain ⟨_, _, h4⟩ := p11
    exact (H.not_four hx h1.1 h2.1 h3.1 h4.1).elim
  · obtain ⟨_, _, h1⟩ := p00; obtain ⟨_, _, h2⟩ := p01; obtain ⟨_, _, h3⟩ := p10
    exact fin r (s (by decide) (by decide) h1 h2 h3)
  · obtain ⟨_, _, h1⟩ := p01; obtain ⟨_, _, h2⟩ := p00; obtain ⟨_, _, h3⟩ := p11
    exact fin r (s (by decide) (by decide) h1 h2 h3)
  · obtain ⟨_, _, h1⟩ := p10; obtain ⟨_, _, h2⟩ := p11; obtain ⟨_, _, h3⟩ := p00
    exact fin r (s (by decide) (by decide) h1 h2 h3)
  · obtain ⟨_, _, h1⟩ := p11; obtain ⟨_, _, h2⟩ := p10; obtain ⟨_, _, h3⟩ := p01
    exact fin r (s (by decide) (by decide) h1 h2 h3)

end PromotedCentres
