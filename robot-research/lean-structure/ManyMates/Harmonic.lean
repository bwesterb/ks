import ManyMates.Statement
import TurnsHarmonic.Harmonic

/-!
# The exact correction to the contact harmonic: section 1, formula (2)

For a contact with the values `X`, `Y` at its two ends, `j(X) + j(Y) - J = 35 (X - Y)²/64`.
-/

open scoped InnerProductSpace
open TriangleRules Classical

namespace ManyMates

open Turns TurnsHarmonic

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- The fourth powers of the entries of an orthogonal matrix with a zero in the first place. -/
theorem quart_zero {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Orth R) (h : R 0 0 = 0) :
    quart R = ((R 0 1 ^ 2) ^ 2 + (R 0 2 ^ 2) ^ 2) + ((R 1 0 ^ 2) ^ 2 + (R 2 0 ^ 2) ^ 2)
      + ((R 0 1 ^ 2) ^ 2 + (R 0 2 ^ 2) ^ 2) * ((R 1 0 ^ 2) ^ 2 + (R 2 0 ^ 2) ^ 2) := by
  obtain ⟨σ, hσ, hA⟩ := cofactors hR
  have s2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [Matrix.adjugate_fin_three] at hA
  have o11 := congrFun (congrFun hA 1) 1
  have o12 := congrFun (congrFun hA 1) 2
  have o21 := congrFun (congrFun hA 2) 1
  have o22 := congrFun (congrFun hA 2) 2
  simp [Matrix.smul_apply] at o11 o12 o21 o22
  rw [h] at o11 o12 o21 o22
  have k : ∀ {p q : ℝ}, p = σ * q → q ^ 4 = p ^ 4 := fun {p q} e => by
    rw [e, mul_pow, show σ ^ 4 = (σ ^ 2) ^ 2 by ring, s2]; ring
  unfold quart
  simp only [Fin.sum_univ_three]
  rw [k o11, k o12, k o21, k o22, h]
  ring

/-- **(2)**: the exact value of `J` for two bases with a right angle between them; `Jp_contact` with the correction. -/
theorem Jp_exact (h0 : ∀ v, x v ≠ 0) {B C : Finset V} (hB : (orthGraph x).IsNClique 3 B)
    (hC : (orthGraph x).IsNClique 3 C) {v u e f : V} (hv : v ∈ B) (hu : u ∈ C) (he : e ∈ B) (hf : f ∈ C)
    (hev : e ≠ v) (hfu : f ≠ u) (h : ⟪x v, x u⟫_ℝ = 0) :
    jc (cosTwoSq x u e) + jc (cosTwoSq x v f) - Jp x B C = 35 / 64 * (cosTwoSq x u e - cosTwoSq x v f) ^ 2 := by
  obtain ⟨b, hb, b0, b1⟩ := list_other hB hv he hev
  obtain ⟨d, hd, d0, d1⟩ := list_other hC hu hf hfu
  have hR := trans_orth h0 hb hd
  have r00 : Turns.trans x b d 0 0 = 0 := by rw [Turns.trans, b0, d0]; exact nx_zero h
  have h1 := quart_zero hR r00
  have r1 := row_sq hR 0 0
  have k1 := col_sq hR 0 0
  have e1 : Turns.trans x b d 0 1 ^ 2 = cosSq x v f := by rw [Turns.trans, nx_sq, b0, d1]
  have e2 : Turns.trans x b d 1 0 ^ 2 = cosSq x u e := by rw [Turns.trans, nx_sq, b1, d0, cosSq_comm]
  simp only [zero_add] at r1 k1
  rw [r00] at r1 k1
  have e3 : Turns.trans x b d 0 2 ^ 2 = 1 - cosSq x v f := by linarith
  have e4 : Turns.trans x b d 2 0 ^ 2 = 1 - cosSq x u e := by linarith
  rw [e1, e2, e3, e4] at h1
  rw [Jp_trans hb hd, JJ, jc, jc, h1]
  unfold cosTwoSq
  ring

/-- Half the correction for the contact of `v ∈ B` and `u ∈ C`. -/
noncomputable def sqd (x : V → E) (B C : Finset V) (v u : V) : ℝ := 35 / 128 * (Fend x B v u - Fend x C u v) ^ 2

/-- A sum over the contacts at `v`, of a function that depends on both bases. -/
noncomputable def conH (x : V → E) (T : Finset (Finset V)) (g : Finset V → Finset V → V → V → ℝ) (v : V) : ℝ :=
  ∑ B ∈ T with v ∈ B, ∑ C ∈ T with Disjoint B C, ∑ u ∈ C with ⟪x v, x u⟫_ℝ = 0, g B C v u

/-- The part of the correction that is given to `v`: one half for each contact at `v`. -/
noncomputable def corr (x : V → E) (T : Finset (Finset V)) (v : V) : ℝ := conH x T (sqd x) v

/-- A sum over the contacts between `B` and `C`. -/
noncomputable def KKH (x : V → E) (g : Finset V → Finset V → V → V → ℝ) (B C : Finset V) : ℝ :=
  ∑ v ∈ B, ∑ u ∈ C with ⟪x v, x u⟫_ℝ = 0, g B C v u

theorem KKH_zero {g : Finset V → Finset V → V → V → ℝ} {B C : Finset V} (h : ∀ b ∈ B, ∀ c ∈ C, ⟪x b, x c⟫_ℝ ≠ 0) :
    KKH x g B C = 0 :=
  Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun u hu => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    exact absurd h2 (h v hv u h1)

theorem KKH_eq (hx : BowTies.IsRays x) {g : Finset V → Finset V → V → V → ℝ} {B C : Finset V} (hB : (orthGraph x).IsNClique 3 B)
    (hC : (orthGraph x).IsNClique 3 C) (hd : Disjoint B C) {v u : V} (hv : v ∈ B) (hu : u ∈ C)
    (h : ⟪x v, x u⟫_ℝ = 0) : KKH x g B C = g B C v u := by
  unfold KKH
  rw [Finset.sum_eq_single v, Finset.sum_eq_single u]
  · intro u' hu' hne
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu'
    exact absurd (contact_unique hx hB hC hd hv hv h1 hu h2 h).2 hne
  · exact fun hn => absurd (Finset.mem_filter.2 ⟨hu, h⟩) hn
  · intro v' hv' hne
    refine Finset.sum_eq_zero fun u' hu' => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu'
    exact absurd (contact_unique hx hB hC hd hv' hv h1 hu h2 h).1 hne
  · exact fun hn => absurd hv hn

/-- The sum over all rays, as a sum over ordered pairs of bases. -/
theorem sum_conH [Fintype V] (g : Finset V → Finset V → V → V → ℝ) :
    ∑ v, conH x T g v = ∑ p ∈ T.offDiag with Disjoint p.1 p.2, KKH x g p.1 p.2 := by
  have h1 : ∑ v, conH x T g v = ∑ B ∈ T, ∑ C ∈ T with Disjoint B C, KKH x g B C := by
    unfold conH KKH
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => ?_
    split_ifs
    · rfl
    · exact Finset.sum_const_zero
  rw [h1]
  simp only [Finset.sum_filter]
  rw [← Finset.sum_product', ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _)]
  rw [Finset.sum_diag, Finset.sum_eq_zero, zero_add]
  intro B hB
  split_ifs with h
  · have : B = ∅ := by simpa using h
    subst this
    simp [KKH]
  · rfl

theorem sum_corr [Fintype V] : ∑ v, corr x T v = ∑ p ∈ T.offDiag with Disjoint p.1 p.2, KKH x (sqd x) p.1 p.2 := sum_conH _

theorem JS_exact (hx : BowTies.IsRays x) {B C : Finset V} (hB : (orthGraph x).IsNClique 3 B)
    (hC : (orthGraph x).IsNClique 3 C) (hd : Disjoint B C) {v u : V} (hv : v ∈ B) (hu : u ∈ C)
    (h : ⟪x v, x u⟫_ℝ = 0) :
    Jp x B C = (KK x B C - KKH x (sqd x) B C) + (KK x C B - KKH x (sqd x) C B) := by
  have h' : ⟪x u, x v⟫_ℝ = 0 := by rw [real_inner_comm]; exact h
  rw [KK_eq hx hB hC hd hv hu h, KK_eq hx hC hB hd.symm hu hv h', KKH_eq hx hB hC hd hv hu h,
    KKH_eq hx hC hB hd.symm hu hv h', sqd, sqd]
  obtain ⟨e, he, hev⟩ := Finset.exists_mem_ne (by rw [hB.card_eq]; norm_num) v
  obtain ⟨f, hf, hfu⟩ := Finset.exists_mem_ne (by rw [hC.card_eq]; norm_num) u
  rw [Fend_eq hx.ne_zero hB hv he hev h, Fend_eq hx.ne_zero hC hu hf hfu h']
  linear_combination -Jp_exact hx.ne_zero hB hC hv hu he hf hev hfu h

/-- The harmonic sum over the pairs without a contact, from below. -/
theorem harmonic_corr [Fintype V] (hx : BowTies.IsRays x) (hT : Bases x T) :
    -(21 / 8 * (T.card : ℝ) + ∑ v, (con x T v + sh x T v - corr x T v)) ≤ ∑ S ∈ pairsU x T, JS x S := by
  have h := energy_pairs hx.ne_zero hT
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_sh hx hT, sum_con, sum_corr]
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
  have e1 := Finset.sum_filter_add_sum_filter_not (T.powersetCard 2)
    (fun S => ∀ B ∈ S, ∀ C ∈ S, B ≠ C → Disjoint B C) (JS x)
  -- the pairs without a common ray
  have e2 : ∑ S ∈ T.powersetCard 2 with ∀ B ∈ S, ∀ C ∈ S, B ≠ C → Disjoint B C, JS x S ≤
      ∑ S ∈ pairsU x T, JS x S + ∑ p ∈ T.offDiag with Disjoint p.1 p.2, (KK x p.1 p.2 - KKH x (sqd x) p.1 p.2) := by
    have e3 : ∑ p ∈ T.offDiag with Disjoint p.1 p.2, (KK x p.1 p.2 - KKH x (sqd x) p.1 p.2) =
        ∑ S ∈ T.powersetCard 2 with ∀ B ∈ S, ∀ C ∈ S, B ≠ C → Disjoint B C, ∑ p ∈ S.offDiag, (KK x p.1 p.2 - KKH x (sqd x) p.1 p.2) := by
      rw [Finset.sum_filter, sum_offDiag, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S hS => ?_
      obtain ⟨B, C, hBC, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hS).2
      rw [offDiag_pair hBC, offDiag_pair hBC]
      have : (∀ D ∈ ({B, C} : Finset (Finset V)), ∀ F ∈ ({B, C} : Finset (Finset V)), D ≠ F → Disjoint D F) ↔
          Disjoint B C := by
        constructor
        · exact fun h => h B (by simp) C (by simp) hBC
        · intro h D hD F hF hDF
          simp only [Finset.mem_insert, Finset.mem_singleton] at hD hF
          rcases hD with rfl | rfl <;> rcases hF with rfl | rfl
          · exact absurd rfl hDF
          · exact h
          · exact h.symm
          · exact absurd rfl hDF
      simp only [this, disjoint_comm (a := C)]
      split_ifs <;> simp
    have e4 : ∑ S ∈ pairsU x T, JS x S =
        ∑ S ∈ T.powersetCard 2 with ∀ B ∈ S, ∀ C ∈ S, B ≠ C → Disjoint B C, if S ∈ pairsU x T then JS x S else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext S
      simp only [mem_pairsU, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun B hB C hC hne => (h2 B hB C hC hne).1⟩, h1, h2⟩
      · exact fun h => h.2
    rw [e3, e4, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun S hS => ?_
    obtain ⟨hS1, hdis⟩ := Finset.mem_filter.1 hS
    obtain ⟨hST, hS2⟩ := Finset.mem_powersetCard.1 hS1
    obtain ⟨B, C, hBC, rfl⟩ := Finset.card_eq_two.1 hS2
    have hB := hT B (hST (by simp))
    have hC := hT C (hST (by simp))
    have hd := hdis B (by simp) C (by simp) hBC
    rw [offDiag_pair hBC, JS_pair hBC]
    by_cases hc : ∃ b ∈ B, ∃ c ∈ C, ⟪x b, x c⟫_ℝ = 0
    · obtain ⟨b, hb, c, hc, h0⟩ := hc
      have : ({B, C} : Finset (Finset V)) ∉ pairsU x T := by
        intro hm
        rw [mem_pairsU] at hm
        exact (hm.2 B (by simp) C (by simp) hBC).2 b hb c hc h0
      simp only [this, ite_false, zero_add]
      rw [JS_exact hx hB hC hd hb hc h0]
    · push Not at hc
      have : ({B, C} : Finset (Finset V)) ∈ pairsU x T := by
        rw [mem_pairsU]
        refine ⟨hS1, fun D hD F hF hDF => ⟨hdis D hD F hF hDF, ?_⟩⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hD hF
        rcases hD with rfl | rfl <;> rcases hF with rfl | rfl
        · exact absurd rfl hDF
        · exact hc
        · intro b hb c hc'; rw [real_inner_comm]; exact hc c hc' b hb
        · exact absurd rfl hDF
      simp only [this, ite_true]
      · rw [KK_zero hc, KK_zero (fun b hb c hc' => by rw [real_inner_comm]; exact hc c hc' b hb)]
        rw [KKH_zero hc, KKH_zero (fun b hb c hc' => by rw [real_inner_comm]; exact hc c hc' b hb)]
        simp
  linarith


end ManyMates
