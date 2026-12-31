import ExceptionalTurn.Reward
import ExceptionalTurn.Repeat

/-!
# (7) of 057v, the harmonic part: prices, rewards and sharing pairs
-/

open scoped InnerProductSpace
open Matrix TriangleRules Classical

namespace ExceptionalTurn

open Turns hiding mates
open TwoAverages (partners marks numContacts repeats unique_angle Con card_ordered)
open TurnsHarmonic (Fend JJ Jp js)

/-- The kernel `P₄`. -/
noncomputable abbrev φ4 : ℝ → ℝ := ker {2} fun _ => 1

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

theorem JB_four (h0 : ∀ v, x v ≠ 0) (hT : Bases x T) {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) :
    JB φ4 x A B = Jp x A B := by
  obtain ⟨b, hb⟩ := exists_list (hT A hA)
  obtain ⟨d, hd⟩ := exists_list (hT B hB)
  rw [JB_trans hb hd, JK_four (trans_orth h0 hb hd), TurnsHarmonic.Jp_trans hb hd]

/-- **The formula of 040b** for a matrix with a zero, exact. -/
theorem JJ_zero {R : Mat} (hR : Orth R) (h : R 0 0 = 0) :
    JJ R = JXY ((1 - 2 * R 1 0 ^ 2) ^ 2) ((1 - 2 * R 0 1 ^ 2) ^ 2) := by
  obtain ⟨σ, hσ, hA⟩ := cofactors hR
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have r0 := row_sq hR 0 0
  have k0 := col_sq hR 0 0
  rw [adjugate_fin_three] at hA
  have o11 := congrFun (congrFun hA 1) 1
  have o12 := congrFun (congrFun hA 1) 2
  have o21 := congrFun (congrFun hA 2) 1
  have o22 := congrFun (congrFun hA 2) 2
  simp [Matrix.smul_apply] at o11 o12 o21 o22
  simp only [zero_add] at r0 k0
  rw [h] at r0 k0 o11 o12 o21 o22
  have q : ∀ {a b : ℝ}, a = σ * b → b ^ 2 = a ^ 2 := by
    intro a b e; rw [e, mul_pow, hσ2, one_mul]
  have e11 : R 1 1 ^ 2 = R 0 2 ^ 2 * R 2 0 ^ 2 := by rw [q o11]; ring
  have e21 : R 2 1 ^ 2 = R 0 2 ^ 2 * R 1 0 ^ 2 := by rw [q o12]; ring
  have e12 : R 1 2 ^ 2 = R 0 1 ^ 2 * R 2 0 ^ 2 := by rw [q o21]; ring
  have e22 : R 2 2 ^ 2 = R 0 1 ^ 2 * R 1 0 ^ 2 := by rw [q o22]; ring
  have f2 : R 0 2 ^ 2 = 1 - R 0 1 ^ 2 := by linarith
  have g2 : R 2 0 ^ 2 = 1 - R 1 0 ^ 2 := by linarith
  have s : ∀ a : ℝ, a ^ 4 = (a ^ 2) ^ 2 := fun a => by ring
  unfold TurnsHarmonic.JJ TurnsHarmonic.quart JXY
  simp only [Fin.sum_univ_three]
  rw [h, s (R 0 1), s (R 0 2), s (R 1 0), s (R 1 1), s (R 1 2), s (R 2 0), s (R 2 1), s (R 2 2), e11, e12, e21, e22, f2, g2]
  ring

/-- `J` of two bases in contact. -/
theorem JB_contact (h0 : ∀ v, x v ≠ 0) (hT : Bases x T) {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) {v y : V} (hv : v ∈ A)
    (hy : y ∈ B) (h : ⟪x v, x y⟫_ℝ = 0) : JB φ4 x A B = JXY (Fend x A v y) (Fend x B y v) := by
  obtain ⟨e, he, hev⟩ := Finset.exists_mem_ne (by rw [(hT A hA).card_eq]; norm_num) v
  obtain ⟨f, hf, hfy⟩ := Finset.exists_mem_ne (by rw [(hT B hB).card_eq]; norm_num) y
  obtain ⟨b, hb, b0, b1⟩ := TurnsHarmonic.list_other (hT A hA) hv he hev
  obtain ⟨d, hd, d0, d1⟩ := TurnsHarmonic.list_other (hT B hB) hy hf hfy
  have hR := trans_orth h0 hb hd
  rw [JB_trans hb hd, JK_four hR, JJ_zero hR (by rw [Turns.trans, b0, d0]; exact nx_zero h),
    TurnsHarmonic.Fend_eq h0 (hT A hA) hv he hev h, TurnsHarmonic.Fend_eq h0 (hT B hB) hy hf hfy (by rw [real_inner_comm]; exact h)]
  have e1 : Turns.trans x b d 1 0 ^ 2 = cosSq x y e := by rw [Turns.trans, nx_sq, b1, d0, cosSq_comm]
  have e2 : Turns.trans x b d 0 1 ^ 2 = cosSq x v f := by rw [Turns.trans, nx_sq, b0, d1]
  rw [e1, e2]; rfl

/-- `J` of two bases that share `v`. -/
theorem JB_share (h0 : ∀ v, x v ≠ 0) (hT : Bases x T) {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) {v y : V} (hv : v ∈ A)
    (hv' : v ∈ B) (hy : y ∈ B) (hyv : y ≠ v) : JB φ4 x A B = 21 / 4 - 35 * (1 - Fend x A v y) / 8 := by
  obtain ⟨e, he, hev⟩ := Finset.exists_mem_ne (by rw [(hT A hA).card_eq]; norm_num) v
  rw [JB_four h0 hT hA hB, TurnsHarmonic.Jp_shared h0 (hT A hA) (hT B hB) hv hv' he hy hev hyv,
    TurnsHarmonic.Fend_eq h0 (hT A hA) hv he hev ((hT B hB).1 hv' hy hyv.symm).2]
  have : cosTwoSq x e y = cosTwoSq x y e := by unfold cosTwoSq; rw [cosSq_comm]
  rw [this]; unfold TurnsHarmonic.js; ring

/-! ### The prices -/

/-- The prices of the contacts at the rays of `A` with `B`. -/
noncomputable def Mc (x : V → E) (A B : Finset V) : ℝ :=
  ∑ v ∈ A, ∑ y ∈ B with (orthGraph x).Adj v y, price (Fend x A v y) (Fend x B y v)

theorem Mc_zero {A B : Finset V} (h : ¬∃ a ∈ A, ∃ b ∈ B, (orthGraph x).Adj a b) : Mc x A B = 0 :=
  Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun y hy => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
    exact absurd ⟨v, hv, y, h1, h2⟩ h

theorem Mc_eq (hx : BowTies.IsRays x) (hT : Bases x T) {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) (d : Disjoint A B)
    {v y : V} (hv : v ∈ A) (hy : y ∈ B) (h : (orthGraph x).Adj v y) : Mc x A B = price (Fend x A v y) (Fend x B y v) := by
  unfold Mc
  rw [Finset.sum_eq_single v, Finset.sum_eq_single y]
  · intro y' h' ne
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h'
    exact absurd (unique_angle hx hT hA hB d hv hv h1 hy h2 h).2 ne
  · exact fun hn => absurd (Finset.mem_filter.2 ⟨hy, h⟩) hn
  · intro v' hv' ne
    refine Finset.sum_eq_zero fun y' h' => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h'
    exact absurd (unique_angle hx hT hA hB d hv' hv h1 hy h2 h).1 ne
  · exact fun hn => absurd hv hn

/-- "The two prices sum to `400 J`." -/
theorem Mc_add (hx : BowTies.IsRays x) (hT : Bases x T) {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) (c : Con x A B) :
    Mc x A B + Mc x B A = 400 * JB φ4 x A B := by
  obtain ⟨d, v, hv, y, hy, h⟩ := c
  rw [Mc_eq hx hT hA hB d hv hy h, Mc_eq hx hT hB hA d.symm hy hv h.symm, JB_contact hx.ne_zero hT hA hB hv hy h.2]
  unfold price JXY; ring

/-- The prices of all occurrences. -/
theorem sum_prices (hx : BowTies.IsRays x) (hT : Bases x T) :
    ∑ A ∈ T, ∑ v ∈ A, ∑ B ∈ partners x T A v, ∑ y ∈ B with (orthGraph x).Adj v y, price (Fend x A v y) (Fend x B y v) =
      200 * ∑ q ∈ T ×ˢ T with Con x q.1 q.2, JB φ4 x q.1 q.2 := by
  have h1 : ∑ A ∈ T, ∑ v ∈ A, ∑ B ∈ partners x T A v, ∑ y ∈ B with (orthGraph x).Adj v y, price (Fend x A v y) (Fend x B y v) =
      ∑ q ∈ T ×ˢ T with Con x q.1 q.2, Mc x q.1 q.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun A hA => ?_
    have : ∀ v ∈ A, ∑ B ∈ partners x T A v, ∑ y ∈ B with (orthGraph x).Adj v y, price (Fend x A v y) (Fend x B y v) =
        ∑ B ∈ T, if Disjoint A B then ∑ y ∈ B with (orthGraph x).Adj v y, price (Fend x A v y) (Fend x B y v) else 0 := by
      intro v hv
      rw [← Finset.sum_filter]
      refine Finset.sum_subset (fun B hB => ?_) fun B hB hn => ?_
      · obtain ⟨a, b, -⟩ := mem_partners.1 hB; exact Finset.mem_filter.2 ⟨a, b⟩
      · obtain ⟨a, b⟩ := Finset.mem_filter.1 hB
        refine Finset.sum_eq_zero fun y hy => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
        exact absurd (mem_partners.2 ⟨a, b, y, h1, h2⟩) hn
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun B hB => ?_
    dsimp only
    by_cases c : Con x A B
    · rw [ite_eq_left c]; simp only [ite_eq_left c.1]; rfl
    · rw [ite_eq_right c]
      by_cases d : Disjoint A B
      · simp only [ite_eq_left d]; exact Mc_zero fun h => c ⟨d, h⟩
      · simp only [ite_eq_right d]; simp
  have h2 : ∑ q ∈ T ×ˢ T with Con x q.1 q.2, Mc x q.1 q.2 = ∑ q ∈ T ×ˢ T with Con x q.1 q.2, Mc x q.2 q.1 := by
    refine Finset.sum_bij' (fun q _ => q.swap) (fun q _ => q.swap) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) <;>
    · intro q hq
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hq
      obtain ⟨a1, a2⟩ := Finset.mem_product.1 a
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨a2, a1⟩, b.symm⟩
  have h3 : ∑ q ∈ T ×ˢ T with Con x q.1 q.2, Mc x q.1 q.2 + ∑ q ∈ T ×ˢ T with Con x q.1 q.2, Mc x q.2 q.1 =
      400 * ∑ q ∈ T ×ˢ T with Con x q.1 q.2, JB φ4 x q.1 q.2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hq
    obtain ⟨a1, a2⟩ := Finset.mem_product.1 a
    exact Mc_add hx hT a1 a2 b
  rw [h1]; linarith

/-! ### The payments -/

/-- The three kinds of ordered pairs of different bases. -/
theorem kinds (f : Finset V × Finset V → ℝ) :
    ∑ q ∈ T.offDiag with ¬(Disjoint q.1 q.2 ∧ ∀ b ∈ q.1, ∀ c ∈ q.2, ⟪x b, x c⟫_ℝ ≠ 0), f q =
      ∑ q ∈ T ×ˢ T with Con x q.1 q.2, f q + ∑ q ∈ T.offDiag with ¬Disjoint q.1 q.2, f q := by
  have e : (T.offDiag.filter fun q => ¬(Disjoint q.1 q.2 ∧ ∀ b ∈ q.1, ∀ c ∈ q.2, ⟪x b, x c⟫_ℝ ≠ 0)) =
      ((T ×ˢ T).filter fun q => Con x q.1 q.2) ∪ T.offDiag.filter fun q => ¬Disjoint q.1 q.2 := by
    ext ⟨A, B⟩
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_offDiag, Finset.mem_product]
    constructor
    · rintro ⟨⟨a, b, c⟩, h⟩
      by_cases d : Disjoint A B
      · left
        push Not at h
        obtain ⟨v, hv, y, hy, h0⟩ := h d
        exact ⟨⟨a, b⟩, d, v, hv, y, hy, fun e => Finset.disjoint_left.1 d hv (e ▸ hy), h0⟩
      · exact Or.inr ⟨⟨a, b, c⟩, d⟩
    · rintro (⟨⟨a, b⟩, c⟩ | ⟨h, d⟩)
      · refine ⟨⟨a, b, c.ne⟩, fun h => ?_⟩
        obtain ⟨-, v, hv, y, hy, e⟩ := c
        exact h.2 v hv y hy e.2
      · exact ⟨h, fun h' => d h'.1⟩
  rw [e, Finset.sum_union]
  rw [Finset.disjoint_left]
  intro q h1 h2
  exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2.1

/-- The number of ordered missing pairs. -/
theorem missing_ordered : ((T.offDiag.filter fun p => Disjoint p.1 p.2 ∧ ∀ b ∈ p.1, ∀ c ∈ p.2, ⟪x b, x c⟫_ℝ ≠ 0).card : ℝ) =
    2 * untouched x T := by
  have h : ((T.offDiag.filter fun p => Disjoint p.1 p.2 ∧ ∀ b ∈ p.1, ∀ c ∈ p.2, ⟪x b, x c⟫_ℝ ≠ 0).card : ℝ) =
      2 * ((pairsU x T).card : ℝ) := by
    rw [← Finset.sum_boole, TurnsHarmonic.sum_offDiag, pairsU, ← Finset.sum_boole, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    obtain ⟨B, C, hBC, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hS).2
    rw [TurnsHarmonic.offDiag_pair hBC]
    have sy : (Disjoint C B ∧ ∀ b ∈ C, ∀ c ∈ B, ⟪x b, x c⟫_ℝ ≠ 0) ↔ (Disjoint B C ∧ ∀ b ∈ B, ∀ c ∈ C, ⟪x b, x c⟫_ℝ ≠ 0) := by
      rw [disjoint_comm]
      exact and_congr_right fun _ => ⟨fun h b hb c hc => by rw [real_inner_comm]; exact h c hc b hb,
        fun h b hb c hc => by rw [real_inner_comm]; exact h c hc b hb⟩
    have co : (∀ B' ∈ ({B, C} : Finset (Finset V)), ∀ C' ∈ ({B, C} : Finset (Finset V)), B' ≠ C' →
        Disjoint B' C' ∧ ∀ b ∈ B', ∀ c ∈ C', ⟪x b, x c⟫_ℝ ≠ 0) ↔ (Disjoint B C ∧ ∀ b ∈ B, ∀ c ∈ C, ⟪x b, x c⟫_ℝ ≠ 0) := by
      constructor
      · intro h; exact h B (by simp) C (by simp) hBC
      · intro h B' hB' C' hC' hne
        simp only [Finset.mem_insert, Finset.mem_singleton] at hB' hC'
        rcases hB' with rfl | rfl <;> rcases hC' with rfl | rfl
        · exact absurd rfl hne
        · exact h
        · exact sy.2 h
        · exact absurd rfl hne
    dsimp only
    simp only [sy, co]
    split_ifs <;> norm_num
  rw [h]; rfl

/-- **The payments**: the rewards of any list of turns, and `D₀ - J` for sharing pairs, each used at most once (`Bs`: ordered
pairs, no pair in both orders). -/
theorem payments (hx : BowTies.IsRays x) (hT : Bases x T) {P : Finset (Turn V)} (hP : TurnList x T P)
    (Bs : Finset (Finset V × Finset V)) (h1 : ∀ q ∈ Bs, q ∈ T.offDiag ∧ ¬Disjoint q.1 q.2)
    (h2 : ∀ q ∈ Bs, ∀ r ∈ Bs, q.swap ≠ r) :
    ∑ p ∈ P, rew (sT x p) (tT x p) (uT x p) + ∑ q ∈ Bs, (21 / 4 - JB φ4 x q.1 q.2) ≤
      21 / 4 * ((T.card : ℝ) ^ 2 / 2 - numContacts x T) + (∑ q ∈ T ×ˢ T with Con x q.1 q.2, JB φ4 x q.1 q.2) / 2 := by
  have ha : ∀ n ∈ ({2} : Finset ℕ), (0 : ℝ) ≤ (fun _ => 1) n := fun _ _ => zero_le_one
  have c := count (N := {2}) (a := fun _ => 1) ha (rule_qE w5_nonneg) (sub_qE w5_nonneg) hx hT hP (Z := 21 / 4)
    (by rw [D_four])
  have e : ∑ p ∈ P with sT x p < tT x p * uT x p, summand (ker {2} fun _ => 1) (qE w5) (21 / 4) x p =
      ∑ p ∈ P, rew (sT x p) (tT x p) (uT x p) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨s0, t0, t1, u0, u1⟩ := turn_pos hx hT (hP.1 p hp)
    split_ifs with h
    · have s1 := h.trans_le (mul_le_one₀ t1 u0.le u1)
      exact summand_qE s0 t0 t1 u0 u1 h fun ε he => orth_Rmat he (pow_le_one₀ s0.le s1.le)
    · unfold rew; rw [ite_eq_right h]
  rw [e, D_four, otherJ, kinds] at c
  -- the sharing pairs
  have J0 : ∀ q ∈ T.offDiag, 0 ≤ 21 / 4 - JB φ4 x q.1 q.2 := by
    intro q hq
    obtain ⟨a, b, -⟩ := Finset.mem_offDiag.1 hq
    have := JB_le ha hx.ne_zero hT a b
    rw [D_four] at this; linarith
  have sh : 2 * ∑ q ∈ Bs, (21 / 4 - JB φ4 x q.1 q.2) ≤ ∑ q ∈ T.offDiag with ¬Disjoint q.1 q.2, (21 / 4 - JB φ4 x q.1 q.2) := by
    have d : Disjoint Bs (Bs.image Prod.swap) := by
      rw [Finset.disjoint_left]
      intro q hq hq'
      obtain ⟨r, hr, e⟩ := Finset.mem_image.1 hq'
      exact h2 r hr q hq e
    have i : ∑ q ∈ Bs.image Prod.swap, (21 / 4 - JB φ4 x q.1 q.2) = ∑ q ∈ Bs, (21 / 4 - JB φ4 x q.1 q.2) := by
      rw [Finset.sum_image fun _ _ _ _ h => Prod.swap_injective h]
      exact Finset.sum_congr rfl fun q _ => by rw [Prod.fst_swap, Prod.snd_swap, JB_comm]
    rw [two_mul]
    nth_rw 2 [← i]
    rw [← Finset.sum_union d]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun q hq _ => J0 q (Finset.mem_filter.1 hq).1
    rcases Finset.mem_union.1 hq with hq | hq
    · exact Finset.mem_filter.2 (h1 q hq)
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨a, b⟩ := h1 r hr
      obtain ⟨a1, a2, a3⟩ := Finset.mem_offDiag.1 a
      exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨a2, a1, a3.symm⟩, fun h => b h.symm⟩
  have sh2 : ∑ q ∈ T.offDiag with ¬Disjoint q.1 q.2, (21 / 4 - JB φ4 x q.1 q.2) =
      (T.offDiag.filter fun q => ¬Disjoint q.1 q.2).card * (21 / 4) - ∑ q ∈ T.offDiag with ¬Disjoint q.1 q.2, JB φ4 x q.1 q.2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [sh2] at sh
  -- the number of pairs
  have n : (2 * untouched x T : ℝ) + (2 * numContacts x T + (T.offDiag.filter fun q => ¬Disjoint q.1 q.2).card) =
      (T.card : ℝ) ^ 2 - T.card := by
    have k := kinds (x := x) (T := T) fun _ => (1 : ℝ)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at k
    have o : (((T ×ˢ T).filter fun q => Con x q.1 q.2).card : ℝ) = 2 * numContacts x T := by exact_mod_cast card_ordered (x := x) (T := T)
    rw [o] at k
    rw [← k, ← missing_ordered]
    have := Finset.card_filter_add_card_filter_not (s := T.offDiag) (fun p => Disjoint p.1 p.2 ∧ ∀ b ∈ p.1, ∀ c ∈ p.2, ⟪x b, x c⟫_ℝ ≠ 0)
    have h3 : (T.offDiag.card : ℝ) = (T.card : ℝ) ^ 2 - T.card := by
      rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
    rw [← h3]; exact_mod_cast this
  linarith

end ExceptionalTurn
