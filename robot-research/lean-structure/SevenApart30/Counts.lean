import SevenApart30.SevenMain

/-!
# Multiplicities (math-model 056e, section 1)

For every bound `m` for the bases that avoid a frame; 056e is `m = 7`, and `m = 8` applies where 056f and 056g do.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual
open TwelveInterior hiding pos

namespace SevenApart30

variable {V : Type} {x : V → E} {L : Finset (Finset V)}

/-- At least `m` listed bases avoid every frame. -/
def Leaves (x : V → E) (L : Finset (Finset V)) (m : ℕ) : Prop := ∀ e : Fin 3 → E, Orthonormal ℝ e → m ≤ (residual x L e).card

/-- **`r(a) + r(b) + r(c) ≤ T - m + 2 [B listed]`** for three pairwise orthogonal lines, present or not. -/
theorem triple_sum (hx : Cutting.IsRays x) (hT : Realizes x L) {m : ℕ} (hm : Leaves x L m) {p : Fin 3 → E} (h0 : ∀ i, p i ≠ 0)
    (ho : ∀ i j, i ≠ j → ⟪p i, p j⟫_ℝ = 0) :
    SixResidual.mult x L (p 0) + SixResidual.mult x L (p 1) + SixResidual.mult x L (p 2) + m ≤ L.card + if Listed x L p then 2 else 0 := by
  have h1 := residual_card hT hx (unit_orthonormal h0 ho)
  have h2 := hm _ (unit_orthonormal h0 ho)
  have h3 : Listed x L (unit p) ↔ Listed x L p := by simp only [Listed, unit_onLine h0]
  simp only [unit_mult h0, h3, Fin.sum_univ_three] at h1
  omega

/-- Three rays of a listed base. -/
theorem base_sum (hx : Cutting.IsRays x) (hT : Realizes x L) {m : ℕ} (hm : Leaves x L m) {t : Finset V} (ht : t ∈ L) :
    ∑ v ∈ t, times L v + m ≤ L.card + 2 := by
  obtain ⟨p, hp, hpm, hall⟩ := exists_enum (hT t ht).1
  have im : t = Finset.univ.image p := by
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun h => (hall v h).imp fun _ => Eq.symm, by rintro ⟨j, rfl⟩; exact hpm j⟩
  have := triple_sum hx hT hm (p := fun i => x (p i)) (fun i => hx.ne_zero _) fun i j hij =>
    (hT t ht).2.2 _ (hpm i) _ (hpm j) (hp.ne hij)
  simp only [mult_eq hx] at this
  rw [im, Finset.sum_image fun i _ j _ h => hp h, Fin.sum_univ_three]
  split_ifs at this <;> omega

/-- **`∑ r(v)² ≤ T (T + 2 - m)`**; for `m = 7` this is `T (T - 5)`. -/
theorem square_sum (hx : Cutting.IsRays x) (hT : Realizes x L) {m : ℕ} (hm : Leaves x L m) (S : Finset V) :
    ∑ v ∈ S, times L v ^ 2 + m * L.card ≤ L.card * (L.card + 2) := by
  have h1 : ∑ v ∈ S, times L v ^ 2 ≤ ∑ t ∈ L, ∑ v ∈ t, times L v := by
    have : ∀ v, times L v ^ 2 = ∑ t ∈ L, if v ∈ t then times L v else 0 := fun v => by
      rw [← Finset.sum_filter, Finset.sum_const, sq]; simp [times]
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset fun v hv => (Finset.mem_filter.1 hv).2
  have h2 : ∑ t ∈ L, ∑ v ∈ t, times L v + ∑ _t ∈ L, m ≤ ∑ _t ∈ L, (L.card + 2) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun t ht => base_sum hx hT hm ht
  simp only [Finset.sum_const, smul_eq_mul] at h2
  rw [mul_comm m]; omega

/-- **A perpendicular pair**: `r(a) + r(b) ≤ T - m + 1`; if equality holds then `a`, `b` are in a listed base whose third ray is
in no other listed base; without a listed base `r(a) + r(b) ≤ T - m`. -/
theorem pair_bound (hx : Cutting.IsRays x) (hT : Realizes x L) {m : ℕ} (hm : Leaves x L m) {a b : V} (hab : ⟪x a, x b⟫_ℝ = 0) :
    times L a + times L b + m ≤ L.card ∨
      ∃ t ∈ L, a ∈ t ∧ b ∈ t ∧ times L a + times L b + m ≤ L.card + 1 ∧
        (times L a + times L b + m = L.card + 1 → ∀ v ∈ t, v ≠ a → v ≠ b → times L v = 1) := by
  by_cases h : ∃ t ∈ L, a ∈ t ∧ b ∈ t
  · right
    obtain ⟨t, ht, ha, hb⟩ := h
    have hne : a ≠ b := by rintro rfl; exact hx.ne_zero a (inner_self_eq_zero.1 hab)
    have s := base_sum hx hT hm ht
    have key : ∀ v ∈ t, v ≠ a → v ≠ b → times L a + times L b + times L v + m ≤ L.card + 2 := fun v hv h1 h2 => by
      have sub : ({a, b, v} : Finset V) ⊆ t := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl | rfl <;> assumption
      have := Finset.sum_le_sum_of_subset (f := times L) sub
      rw [Finset.sum_insert (by simp [hne, h1.symm]), Finset.sum_insert (by simp [h2.symm]), Finset.sum_singleton] at this
      omega
    have one : ∀ v ∈ t, 1 ≤ times L v := fun v hv => Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hv⟩⟩
    obtain ⟨v, hv, h1⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b}) (t := t) (by rw [(hT t ht).1, Finset.card_pair hne]; norm_num)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1
    have k1 := key v hv h1.1 h1.2
    have k2 := one v hv
    refine ⟨t, ht, ha, hb, by omega, fun e w hw w1 w2 => ?_⟩
    have := key w hw w1 w2; have := one w hw
    omega
  · left
    obtain ⟨n, n0, na, nb⟩ := exists_normal (x a) (x b)
    have na' : ⟪x a, n⟫_ℝ = 0 := by rw [real_inner_comm]; exact na
    have nb' : ⟪x b, n⟫_ℝ = 0 := by rw [real_inner_comm]; exact nb
    have hba : ⟪x b, x a⟫_ℝ = 0 := by rw [real_inner_comm]; exact hab
    have := triple_sum hx hT hm (p := ![x a, x b, n]) (fun i => by fin_cases i; exacts [hx.ne_zero _, hx.ne_zero _, n0])
      (fun i j hij => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption)
    rw [if_neg] at this
    · simp only [Matrix.cons_val, mult_eq hx] at this; omega
    · rintro ⟨t, ht, h3⟩
      obtain ⟨v, hv, h4⟩ := h3 0
      obtain ⟨w, hw, h5⟩ := h3 1
      exact h ⟨t, ht, onLine_unique hx (p := x a) ⟨1, (one_smul _ _).symm⟩ h4 ▸ hv, onLine_unique hx (p := x b) ⟨1, (one_smul _ _).symm⟩ h5 ▸ hw⟩

section Seven
variable [Fintype V] (H : FourteenInterior) (S : SevenSearch) (hx : Cutting.IsRays x) (hT : Realizes x L)
    (hK : VectorUncolourable x L) (hn : Fintype.card V ≤ 30)
include H S hx hT hK hn

theorem leaves_seven : Leaves x L 7 := fun _ he => seven_remain H S hx hT hK hn he

/-- **The three displayed bounds of 056e, section 1.** -/
theorem seven_multiplicities : (∀ t ∈ L, ∑ v ∈ t, times L v + 5 ≤ L.card) ∧ ∑ v, times L v ^ 2 + 5 * L.card ≤ L.card ^ 2 ∧
    (∀ a b, ⟪x a, x b⟫_ℝ = 0 → times L a + times L b + 6 ≤ L.card) ∧
    ∀ a b, ⟪x a, x b⟫_ℝ = 0 → L.card < times L a + times L b + 7 →
      ∃ t ∈ L, a ∈ t ∧ b ∈ t ∧ ∀ v ∈ t, v ≠ a → v ≠ b → times L v = 1 := by
  have h := leaves_seven H S hx hT hK hn
  refine ⟨fun t ht => ?_, ?_, fun a b hab => ?_, fun a b hab hs => ?_⟩
  · have := base_sum hx hT h ht; omega
  · have := square_sum hx hT h Finset.univ; nlinarith
  · rcases pair_bound hx hT h hab with h | ⟨-, -, -, -, h, -⟩ <;> omega
  · rcases pair_bound hx hT h hab with h | ⟨t, ht, ha, hb, h1, h2⟩
    · omega
    · exact ⟨t, ht, ha, hb, h2 (by omega)⟩

/-- `T = 12`: two rays of multiplicity 3 at a right angle are in a listed base with a private third ray. -/
theorem twelve_bullet (h12 : L.card = 12) {a b : V} (hab : ⟪x a, x b⟫_ℝ = 0) (ha : times L a = 3) (hb : times L b = 3) :
    ∃ t ∈ L, a ∈ t ∧ b ∈ t ∧ ∀ v ∈ t, v ≠ a → v ≠ b → times L v = 1 :=
  (seven_multiplicities H S hx hT hK hn).2.2.2 a b hab (by omega)

/-- `T = 13`: two rays of multiplicity 4 are not at a right angle; 4 and 3 only in a listed base with a private third ray; no
base has three rays of multiplicity 3 or more. -/
theorem thirteen_bullet (h13 : L.card = 13) :
    (∀ a b, ⟪x a, x b⟫_ℝ = 0 → times L a = 4 → times L b ≠ 4) ∧
    (∀ a b, ⟪x a, x b⟫_ℝ = 0 → times L a = 4 → times L b = 3 → ∃ t ∈ L, a ∈ t ∧ b ∈ t ∧ ∀ v ∈ t, v ≠ a → v ≠ b → times L v = 1) ∧
    ∀ t ∈ L, ∃ v ∈ t, times L v < 3 := by
  obtain ⟨h1, -, h2, h3⟩ := seven_multiplicities H S hx hT hK hn
  refine ⟨fun a b hab ha hb => ?_, fun a b hab ha hb => h3 a b hab (by omega), fun t ht => ?_⟩
  · have := h2 a b hab; omega
  · by_contra hc
    push Not at hc
    have := h1 t ht
    have := Finset.card_nsmul_le_sum t (fun v => times L v) 3 hc
    rw [(hT t ht).1, smul_eq_mul] at this; omega

/-- `T = 14`: 4 and 4, or 5 and 3, only in a listed base with a private third ray. -/
theorem fourteen_bullet (h14 : L.card = 14) {a b : V} (hab : ⟪x a, x b⟫_ℝ = 0)
    (h : times L a = 4 ∧ times L b = 4 ∨ times L a = 5 ∧ times L b = 3) :
    ∃ t ∈ L, a ∈ t ∧ b ∈ t ∧ ∀ v ∈ t, v ≠ a → v ≠ b → times L v = 1 :=
  (seven_multiplicities H S hx hT hK hn).2.2.2 a b hab (by omega)

end Seven
end SevenApart30
