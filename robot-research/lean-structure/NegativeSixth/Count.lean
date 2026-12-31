import NegativeSixth.Constant
import ExceptionalTurn.Thirty

/-! # Section 3: rewards, prices and inequality (6) -/

open MeasureTheory
open scoped InnerProductSpace
open Matrix TriangleRules Classical

namespace NegativeSixth

open Turns hiding mates
open ExceptionalTurn (leg JK JB JP Mat ker Rule Sub summand sT tT uT Rmat TurnList qE kinds Wb)
open TwoAverages (partners marks numContacts NoChoice unique_angle Con card_ordered)
open TurnsHarmonic (Fend)
open PatternRule (dir)

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-! ### The turns supplied by one pair of bases, for any even kernel -/

/-- As `ExceptionalTurn.fibre`, for any even kernel `φ` with `J ≤ Z` at this pair (there: nonnegative combinations of Legendre
polynomials). -/
theorem fibre {q : Mat → Fin 3 → Fin 3 → ℝ} {φ : ℝ → ℝ} (hφ : ∀ t, φ (-t) = φ t) (hq : Rule q) (hs : Sub q) (hx : BowTies.IsRays x)
    (hT : Bases x T) {Z : ℝ} {A B : Finset V} (hZ : JB φ x A B ≤ Z) (hA : A ∈ T) (hB : B ∈ T) (P : Finset (Turn V))
    (hP : ∀ p ∈ P, IsTurn x T p ∧ sT x p < tT x p * uT x p ∧ p.pair = {A, B})
    (hinj : ∀ p ∈ P, ∀ q ∈ P, p.m = q.m → s(p.y, p.z) = s(q.y, q.z) → p = q) :
    ∑ p ∈ P, summand φ q Z x p ≤ Z - JB φ x A B := by
  obtain ⟨b, hb⟩ := exists_list (hT _ hA)
  obtain ⟨d, hd⟩ := exists_list (hT _ hB)
  have hR := trans_orth hx.ne_zero hb hd
  have hD : 0 ≤ Z - JB φ x A B := by linarith
  have ex : ∀ p : Turn V, ∃ ij : Fin 3 × Fin 3, p ∈ P → s(b ij.1, d ij.2) = s(p.y, p.z) ∧
      summand φ q Z x p ≤ q (Turns.trans x b d) ij.1 ij.2 * (Z - JB φ x A B) := by
    intro p
    by_cases hp : p ∈ P
    swap
    · exact ⟨(0, 0), fun h => absurd h hp⟩
    obtain ⟨h, hlt, he⟩ := hP p hp
    have hne : p.B ≠ p.C := by
      intro e; have hd := h.disjoint hx hT
      rw [← e] at hd; exact Finset.disjoint_left.1 hd h.yB h.yB
    have hBm : p.B = A ∨ p.B = B := by
      have : p.B ∈ p.pair := by simp [Turn.pair]
      simpa [he] using this
    have hCm : p.C = A ∨ p.C = B := by
      have : p.C ∈ p.pair := by simp [Turn.pair]
      simpa [he] using this
    rcases hBm with eB | eB <;> rcases hCm with eC | eC
    · exact absurd (eB.trans eC.symm) hne
    · obtain ⟨i, hi⟩ := (hb.mem _).1 (eB ▸ h.yB)
      obtain ⟨j, hj⟩ := (hd.mem _).1 (eC ▸ h.zC)
      refine ⟨(i, j), fun _ => ⟨by rw [hi, hj], ?_⟩⟩
      rw [ExceptionalTurn.JB_trans hb hd]
      exact ExceptionalTurn.summand_le hq hφ hx hT h hlt Z (by rwa [eB]) (by rwa [eC]) hi hj
    · obtain ⟨i, hi⟩ := (hd.mem _).1 (eB ▸ h.yB)
      obtain ⟨j, hj⟩ := (hb.mem _).1 (eC ▸ h.zC)
      refine ⟨(j, i), fun _ => ⟨by rw [hi, hj, Sym2.eq_swap], ?_⟩⟩
      have := ExceptionalTurn.summand_le hq hφ hx hT h hlt Z (b := d) (d := b) (by rwa [eB]) (by rwa [eC]) hi hj
      rwa [← trans_transpose, hq.transpose _ hR, ExceptionalTurn.JK_transpose, ← ExceptionalTurn.JB_trans hb hd] at this
    · exact absurd (eB.trans eC.symm) hne
  choose f hf using ex
  calc ∑ p ∈ P, summand φ q Z x p
      ≤ ∑ ij : Fin 3 × Fin 3, q (Turns.trans x b d) ij.1 ij.2 * (Z - JB φ x A B) := by
        refine Finset.sum_le_sum_of_injOn f ?_ (Finset.subset_univ _) ?_ fun _ _ _ => mul_nonneg (hq.nonneg _ hR _ _) hD
        · intro p hp r hr e
          have e1 : s(p.y, p.z) = s(r.y, r.z) := by rw [← (hf p hp).1, ← (hf r hr).1, e]
          exact hinj p hp r hr (mid_unique hx (hP p hp).1 (hP r hr).1 e1) e1
        · intro p hp; exact (hf p hp).2
    _ = (∑ i, ∑ j, q (Turns.trans x b d) i j) * (Z - JB φ x A B) := by
        rw [← Finset.sum_mul, Fintype.sum_prod_type]
    _ ≤ 1 * (Z - JB φ x A B) := mul_le_mul_of_nonneg_right (hs _ hR) hD
    _ = _ := one_mul _

/-- **Only missing pairs supply rewards, each at most `Z - J`**, for any even kernel with `J ≤ Z` on the pairs of `T`. -/
theorem rewards_le {q : Mat → Fin 3 → Fin 3 → ℝ} {φ : ℝ → ℝ} (hφ : ∀ t, φ (-t) = φ t) (hq : Rule q) (hs : Sub q) (hx : BowTies.IsRays x)
    (hT : Bases x T) {P : Finset (Turn V)} (hP : TurnList x T P) {Z : ℝ} (hZ : ∀ A ∈ T, ∀ B ∈ T, JB φ x A B ≤ Z) :
    ∑ p ∈ P with sT x p < tT x p * uT x p, summand φ q Z x p ≤ ∑ S ∈ pairsU x T, (Z - JP φ x S) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Turn.pair) (t := pairsU x T)]
  · refine Finset.sum_le_sum fun S hS => ?_
    have hS' := Finset.mem_powersetCard.1 (Finset.mem_filter.1 hS).1
    obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.1 hS'.2
    rw [ExceptionalTurn.JP_pair hAB]
    refine fibre hφ hq hs hx hT (hZ _ (hS'.1 (by simp)) _ (hS'.1 (by simp))) (hS'.1 (by simp)) (hS'.1 (by simp)) _ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter] at hp
      exact ⟨hP.1 p hp.1.1, hp.1.2, hp.2⟩
    · intro p hp r hr
      simp only [Finset.mem_filter] at hp hr
      exact hP.2 p hp.1.1 r hr.1.1
  · intro p hp
    rw [Finset.mem_filter] at hp
    exact ExceptionalTurn.turn_missing hx hT (hP.1 p hp.1) hp.2

/-! ### The reward of the text -/

theorem w19_nonneg (v : ℝ) : 0 ≤ w19 v := le_max_left _ _

theorem summand_qE {p : Turn V} (s0 : 0 < sT x p) (t0 : 0 < tT x p) (t1 : tT x p ≤ 1)
    (u0 : 0 < uT x p) (u1 : uT x p ≤ 1) (h : sT x p < tT x p * uT x p) :
    summand kap (qE w19) (11 / 4) x p = rew39 (sT x p) (tT x p) (uT x p) := by
  have key : ∀ ε, ε = 1 ∨ ε = -1 → ∀ i j k l : Fin 3,
      (if ε = 1 then (1 : Equiv.Perm (Fin 3)) else Equiv.swap 1 2) i = j →
      (if ε = 1 then (1 : Equiv.Perm (Fin 3)) else Equiv.swap 1 2) k = l → i = 1 → k = 2 →
      qE w19 (Rmat ε (sT x p) (tT x p) (uT x p)) 0 0 * (11 / 4 - JK kap (Rmat ε (sT x p) (tT x p) (uT x p))) =
        rewA (Rmat ε (sT x p) (tT x p) (uT x p)) (sT x p) i j k l := by
    intro ε he i j k l hij hkl hi hk
    have nf := ExceptionalTurn.nf_Rmat he s0 t0 t1 u0 u1 h
    have p0 : (if ε = 1 then (1 : Equiv.Perm (Fin 3)) else Equiv.swap 1 2) 0 = 0 := by split_ifs <;> decide
    have e : (Finset.univ.filter fun ρ : Equiv.Perm (Fin 3) => ExceptionalTurn.Exc (Rmat ε (sT x p) (tT x p) (uT x p)) ρ) =
        {if ε = 1 then (1 : Equiv.Perm (Fin 3)) else Equiv.swap 1 2} := by ext ρ; simp [nf.exc]
    rw [rewA, qE, ite_eq_left (nf.active rfl), e, Finset.sum_singleton, Fin.sum_univ_three, p0, nf.e00,
      abs_of_pos s0]
    subst hi hk
    rw [hij, hkl]
  unfold summand rew39
  rw [ite_eq_left h, key 1 (Or.inl rfl) 1 1 2 2 (by simp) (by simp) rfl rfl,
    key (-1) (Or.inr rfl) 1 2 2 1 (by rw [ite_eq_right (by norm_num)]; decide) (by rw [ite_eq_right (by norm_num)]; decide) rfl rfl]

theorem JB_le (h0 : ∀ v, x v ≠ 0) (hT : Bases x T) : ∀ A ∈ T, ∀ B ∈ T, JB kap x A B ≤ 11 / 4 := by
  intro A hA B hB
  obtain ⟨b, hb⟩ := exists_list (hT _ hA)
  obtain ⟨d, hd⟩ := exists_list (hT _ hB)
  rw [ExceptionalTurn.JB_trans hb hd]
  exact (equalityCase _ (trans_orth h0 hb hd)).1

/-- `D - J` over the missing pairs. -/
theorem sum_missing (φ : ℝ → ℝ) (Z : ℝ) : 2 * ∑ S ∈ pairsU x T, (Z - JP φ x S) =
    ∑ q ∈ T.offDiag with (Disjoint q.1 q.2 ∧ ∀ b ∈ q.1, ∀ c ∈ q.2, ⟪x b, x c⟫_ℝ ≠ 0), (Z - JB φ x q.1 q.2) := by
  rw [Finset.sum_filter, TurnsHarmonic.sum_offDiag, pairsU, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  obtain ⟨B, C, hBC, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hS).2
  rw [TurnsHarmonic.offDiag_pair hBC, ExceptionalTurn.JP_pair hBC]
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
  split_ifs
  · rw [ExceptionalTurn.JB_comm C B]; ring
  · ring

/-- **The rewards of any list of turns.** -/
theorem payments (hx : BowTies.IsRays x) (hT : Bases x T) {P : Finset (Turn V)} (hP : TurnList x T P) :
    ∑ p ∈ P, rew39 (sT x p) (tT x p) (uT x p) ≤
      11 / 4 * ((T.card : ℝ) ^ 2 / 2 - numContacts x T) + 5 * EE x T / 4 + (∑ q ∈ T ×ˢ T with Con x q.1 q.2, JB kap x q.1 q.2) / 2 := by
  have c := rewards_le kap_neg (ExceptionalTurn.rule_qE w19_nonneg) (ExceptionalTurn.sub_qE w19_nonneg) hx hT hP (JB_le hx.ne_zero hT)
  have e : ∑ p ∈ P with sT x p < tT x p * uT x p, summand kap (qE w19) (11 / 4) x p = ∑ p ∈ P, rew39 (sT x p) (tT x p) (uT x p) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨s0, t0, t1, u0, u1⟩ := ExceptionalTurn.turn_pos hx hT (hP.1 p hp)
    split_ifs with h
    · exact summand_qE s0 t0 t1 u0 u1 h
    · unfold rew39; rw [ite_eq_right h]
  rw [e] at c
  have m := sum_missing (x := x) (T := T) kap (11 / 4)
  have k := kinds (x := x) (T := T) fun q => 11 / 4 - JB kap x q.1 q.2
  have s := Finset.sum_filter_add_sum_filter_not T.offDiag (fun p => Disjoint p.1 p.2 ∧ ∀ b ∈ p.1, ∀ c ∈ p.2, ⟪x b, x c⟫_ℝ ≠ 0)
    fun q => 11 / 4 - JB kap x q.1 q.2
  have five := inequalityFive x T hx.ne_zero hT
  have sh : 0 ≤ ∑ q ∈ T.offDiag with ¬Disjoint q.1 q.2, (11 / 4 - JB kap x q.1 q.2) := Finset.sum_nonneg fun q hq => by
    obtain ⟨a, b, -⟩ := Finset.mem_offDiag.1 (Finset.mem_filter.1 hq).1
    linarith [JB_le hx.ne_zero hT _ a _ b]
  have o : (((T ×ˢ T).filter fun q => Con x q.1 q.2).card : ℝ) = 2 * numContacts x T := by exact_mod_cast card_ordered (x := x) (T := T)
  have co : ∑ q ∈ T ×ˢ T with Con x q.1 q.2, (11 / 4 - JB kap x q.1 q.2) =
      2 * numContacts x T * (11 / 4) - ∑ q ∈ T ×ˢ T with Con x q.1 q.2, JB kap x q.1 q.2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, o]
  linarith

/-! ### The prices -/

/-- `J` of two bases in contact, from the two angles. -/
theorem JB_contact (h0 : ∀ v, x v ≠ 0) (hT : Bases x T) {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) {v y : V} (hv : v ∈ A)
    (hy : y ∈ B) (h : ⟪x v, x y⟫_ℝ = 0) : JB kap x A B = (176 - 385 * (1 - Fend x A v y) * (1 - Fend x B y v)) / 64 := by
  obtain ⟨e, he, hev⟩ := Finset.exists_mem_ne (by rw [(hT A hA).card_eq]; norm_num) v
  obtain ⟨f, hf, hfy⟩ := Finset.exists_mem_ne (by rw [(hT B hB).card_eq]; norm_num) y
  obtain ⟨b, hb, b0, b1⟩ := TurnsHarmonic.list_other (hT A hA) hv he hev
  obtain ⟨d, hd, d0, d1⟩ := TurnsHarmonic.list_other (hT B hB) hy hf hfy
  have hR := trans_orth h0 hb hd
  rw [ExceptionalTurn.JB_trans hb hd, contactValue _ hR (by rw [Turns.trans, b0, d0]; exact nx_zero h),
    TurnsHarmonic.Fend_eq h0 (hT A hA) hv he hev h, TurnsHarmonic.Fend_eq h0 (hT B hB) hy hf hfy (by rw [real_inner_comm]; exact h)]
  have e1 : Turns.trans x b d 1 0 ^ 2 = cosSq x y e := by rw [Turns.trans, nx_sq, b1, d0, cosSq_comm]
  have e2 : Turns.trans x b d 0 1 ^ 2 = cosSq x v f := by rw [Turns.trans, nx_sq, b0, d1]
  rw [e1, e2]; rfl

/-- The prices of the contacts at the rays of `A` with `B`, for any price `M`. -/
noncomputable def Mc (M : ℝ → ℝ → ℝ) (x : V → E) (A B : Finset V) : ℝ :=
  ∑ v ∈ A, ∑ y ∈ B with (orthGraph x).Adj v y, M (Fend x A v y) (Fend x B y v)

theorem Mc_zero {M : ℝ → ℝ → ℝ} {A B : Finset V} (h : ¬∃ a ∈ A, ∃ b ∈ B, (orthGraph x).Adj a b) : Mc M x A B = 0 :=
  Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun y hy => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
    exact absurd ⟨v, hv, y, h1, h2⟩ h

theorem Mc_eq {M : ℝ → ℝ → ℝ} (hx : BowTies.IsRays x) (hT : Bases x T) {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) (d : Disjoint A B)
    {v y : V} (hv : v ∈ A) (hy : y ∈ B) (h : (orthGraph x).Adj v y) : Mc M x A B = M (Fend x A v y) (Fend x B y v) := by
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

/-- "The two prices sum to `μ J`." -/
theorem mu39_add (X Y : ℝ) : mu39 X Y + mu39 Y X = 565 * ((176 - 385 * (1 - X) * (1 - Y)) / 64) := by
  have : ∑ i : Fin 5, ∑ j : Fin 5, coef i j * (Y ^ (i : ℕ) * X ^ (j : ℕ) - X ^ (i : ℕ) * Y ^ (j : ℕ)) =
      -∑ i : Fin 5, ∑ j : Fin 5, coef i j * (X ^ (i : ℕ) * Y ^ (j : ℕ) - Y ^ (i : ℕ) * X ^ (j : ℕ)) := by
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  unfold mu39; rw [this]; ring

/-- The prices of all occurrences. -/
theorem sum_prices (hx : BowTies.IsRays x) (hT : Bases x T) :
    ∑ A ∈ T, ∑ v ∈ A, ∑ B ∈ partners x T A v, ∑ y ∈ B with (orthGraph x).Adj v y, mu39 (Fend x A v y) (Fend x B y v) =
      565 / 2 * ∑ q ∈ T ×ˢ T with Con x q.1 q.2, JB kap x q.1 q.2 := by
  have h1 : ∑ A ∈ T, ∑ v ∈ A, ∑ B ∈ partners x T A v, ∑ y ∈ B with (orthGraph x).Adj v y, mu39 (Fend x A v y) (Fend x B y v) =
      ∑ q ∈ T ×ˢ T with Con x q.1 q.2, Mc mu39 x q.1 q.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun A hA => ?_
    have : ∀ v ∈ A, ∑ B ∈ partners x T A v, ∑ y ∈ B with (orthGraph x).Adj v y, mu39 (Fend x A v y) (Fend x B y v) =
        ∑ B ∈ T, if Disjoint A B then ∑ y ∈ B with (orthGraph x).Adj v y, mu39 (Fend x A v y) (Fend x B y v) else 0 := by
      intro v hv
      rw [← Finset.sum_filter]
      refine Finset.sum_subset (fun B hB => ?_) fun B hB hn => ?_
      · obtain ⟨a, b, -⟩ := ExceptionalTurn.mem_partners.1 hB; exact Finset.mem_filter.2 ⟨a, b⟩
      · obtain ⟨a, b⟩ := Finset.mem_filter.1 hB
        refine Finset.sum_eq_zero fun y hy => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
        exact absurd (ExceptionalTurn.mem_partners.2 ⟨a, b, y, h1, h2⟩) hn
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun B hB => ?_
    dsimp only
    by_cases c : Con x A B
    · rw [ite_eq_left c]; simp only [ite_eq_left c.1]; rfl
    · rw [ite_eq_right c]
      by_cases d : Disjoint A B
      · simp only [ite_eq_left d]; exact Mc_zero fun h => c ⟨d, h⟩
      · simp only [ite_eq_right d]; simp
  have h2 : ∑ q ∈ T ×ˢ T with Con x q.1 q.2, Mc mu39 x q.1 q.2 = ∑ q ∈ T ×ˢ T with Con x q.1 q.2, Mc mu39 x q.2 q.1 := by
    refine Finset.sum_bij' (fun q _ => q.swap) (fun q _ => q.swap) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) <;>
    · intro q hq
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hq
      obtain ⟨a1, a2⟩ := Finset.mem_product.1 a
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨a2, a1⟩, b.symm⟩
  have h3 : ∑ q ∈ T ×ˢ T with Con x q.1 q.2, Mc mu39 x q.1 q.2 + ∑ q ∈ T ×ˢ T with Con x q.1 q.2, Mc mu39 x q.2 q.1 =
      565 * ∑ q ∈ T ×ˢ T with Con x q.1 q.2, JB kap x q.1 q.2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hq
    obtain ⟨a1, a2⟩ := Finset.mem_product.1 a
    obtain ⟨d, v, hv, y, hy, h⟩ := b
    rw [Mc_eq hx hT a1 a2 d hv hy h, Mc_eq hx hT a2 a1 d.symm hy hv h.symm, JB_contact hx.ne_zero hT a1 a2 hv hy h.2, mu39_add]
  rw [h1]; linarith

/-- **Inequality (6).** -/
theorem inequalitySix : InequalitySix := by
  intro V x T hx hT hN P hP
  have a := ExceptionalTurn.sum_W hx hT hN
  rw [Finset.sum_sigma] at a
  have b := sum_prices hx hT
  have c := payments hx hT hP
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [b]
  linarith

end NegativeSixth
