import CubicCurve.Quad

/-!
# Ten special directions forming a Petersen graph give four weights

Section 1 of 067e: among the five stars of the Petersen graph there is one whose four rays can be
scaled to have all products -1.
-/

open scoped InnerProductSpace
open TriangleRules (E)

namespace CubicCurve

/-- The cross product. -/
noncomputable def cr (a b : E) : E :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

theorem cr_inner (a b c d : E) :
    ⟪cr a b, cr c d⟫_ℝ = ⟪a, c⟫_ℝ * ⟪b, d⟫_ℝ - ⟪a, d⟫_ℝ * ⟪b, c⟫_ℝ := by
  simp only [ip, cr]; simp; ring

/-- A common normal of `a, b` is a multiple of the cross product. -/
theorem normal {a b n : E} (h : cr a b ≠ 0) (ha : ⟪n, a⟫_ℝ = 0) (hb : ⟪n, b⟫_ℝ = 0) :
    ∃ r : ℝ, n = r • cr a b := by
  have h0 : ⟪cr a b, cr a b⟫_ℝ ≠ 0 := fun e => h (inner_self_eq_zero.1 e)
  refine ⟨⟪n, cr a b⟫_ℝ / ⟪cr a b, cr a b⟫_ℝ, ?_⟩
  have key : ⟪cr a b, cr a b⟫_ℝ • n = ⟪n, cr a b⟫_ℝ • cr a b := by
    rw [ip] at ha hb
    ext i
    fin_cases i
    · simp only [PiLp.smul_apply, smul_eq_mul, ip]
      simp [cr]
      linear_combination ((a 2 * b 0 - a 0 * b 2) * a 2 - (a 0 * b 1 - a 1 * b 0) * a 1) * hb -
        ((a 2 * b 0 - a 0 * b 2) * b 2 - (a 0 * b 1 - a 1 * b 0) * b 1) * ha
    · simp only [PiLp.smul_apply, smul_eq_mul, ip]
      simp [cr]
      linear_combination ((a 0 * b 1 - a 1 * b 0) * a 0 - (a 1 * b 2 - a 2 * b 1) * a 2) * hb -
        ((a 0 * b 1 - a 1 * b 0) * b 0 - (a 1 * b 2 - a 2 * b 1) * b 2) * ha
    · simp only [PiLp.smul_apply, smul_eq_mul, ip]
      simp [cr]
      linear_combination ((a 1 * b 2 - a 2 * b 1) * a 1 - (a 2 * b 0 - a 0 * b 2) * a 0) * hb -
        ((a 1 * b 2 - a 2 * b 1) * b 1 - (a 2 * b 0 - a 0 * b 2) * b 0) * ha
  rw [div_eq_inv_mul, mul_smul, ← key, smul_smul, inv_mul_cancel₀ h0, one_smul]

/-- Three rays with products 1, all longer than 1: the normals of the three pairs have a negative
product of their mutual products. -/
theorem normals_neg {a b c n1 n2 n3 : E} (ab : ⟪a, b⟫_ℝ = 1) (ac : ⟪a, c⟫_ℝ = 1)
    (bc : ⟪b, c⟫_ℝ = 1) (ha : 1 < ⟪a, a⟫_ℝ) (hb : 1 < ⟪b, b⟫_ℝ) (hc : 1 < ⟪c, c⟫_ℝ)
    (h1 : n1 ≠ 0) (h2 : n2 ≠ 0) (h3 : n3 ≠ 0)
    (h1b : ⟪n1, b⟫_ℝ = 0) (h1c : ⟪n1, c⟫_ℝ = 0) (h2a : ⟪n2, a⟫_ℝ = 0) (h2c : ⟪n2, c⟫_ℝ = 0)
    (h3a : ⟪n3, a⟫_ℝ = 0) (h3b : ⟪n3, b⟫_ℝ = 0) :
    ⟪n1, n2⟫_ℝ * ⟪n1, n3⟫_ℝ * ⟪n2, n3⟫_ℝ < 0 := by
  have ba : ⟪b, a⟫_ℝ = 1 := by rw [real_inner_comm, ab]
  have ca : ⟪c, a⟫_ℝ = 1 := by rw [real_inner_comm, ac]
  have cb : ⟪c, b⟫_ℝ = 1 := by rw [real_inner_comm, bc]
  have nz : ∀ x y : E, ⟪x, y⟫_ℝ = 1 → 1 < ⟪x, x⟫_ℝ → 1 < ⟪y, y⟫_ℝ → cr x y ≠ 0 := by
    intro x y xy hx hy e
    have := cr_inner x y x y
    have yx : ⟪y, x⟫_ℝ = 1 := by rw [real_inner_comm, xy]
    rw [e, inner_zero_left, xy, yx] at this
    nlinarith
  obtain ⟨r, rfl⟩ := normal (nz b c bc hb hc) h1b h1c
  obtain ⟨s, rfl⟩ := normal (nz c a ca hc ha) h2c h2a
  obtain ⟨t, rfl⟩ := normal (nz a b ab ha hb) h3a h3b
  have r0 := left_ne_zero_of_smul h1
  have s0 := left_ne_zero_of_smul h2
  have t0 := left_ne_zero_of_smul h3
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, cr_inner, ab, bc, ba, ca,
    cb]
  have k : 0 < (r * s * t) ^ 2 * ((⟪a, a⟫_ℝ - 1) * (⟪b, b⟫_ℝ - 1) * (⟪c, c⟫_ℝ - 1)) :=
    mul_pos (by positivity) (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
  nlinarith

/-- Four rays with the product identities (2) of the text and the sign `σ` can be scaled to have all
products `σ`. -/
theorem normalise {x : Fin 4 → E} {σ : ℝ} (hσ : σ * σ = 1) (h0 : ∀ i j, i ≠ j → ⟪x i, x j⟫_ℝ ≠ 0)
    (h1 : ⟪x 0, x 1⟫_ℝ * ⟪x 2, x 3⟫_ℝ = ⟪x 0, x 2⟫_ℝ * ⟪x 1, x 3⟫_ℝ)
    (h2 : ⟪x 0, x 1⟫_ℝ * ⟪x 2, x 3⟫_ℝ = ⟪x 0, x 3⟫_ℝ * ⟪x 1, x 2⟫_ℝ)
    (hs : 0 < σ * (⟪x 0, x 1⟫_ℝ * ⟪x 0, x 2⟫_ℝ * ⟪x 1, x 2⟫_ℝ)) :
    ∃ c : Fin 4 → ℝ, (∀ i, c i ≠ 0) ∧ ∀ i j, i ≠ j → ⟪c i • x i, c j • x j⟫_ℝ = σ := by
  have g01 := h0 0 1 (by decide)
  have g02 := h0 0 2 (by decide)
  have g03 := h0 0 3 (by decide)
  have g12 := h0 1 2 (by decide)
  have g13 := h0 1 3 (by decide)
  have g23 := h0 2 3 (by decide)
  have s0 : σ ≠ 0 := left_ne_zero_of_mul (by rw [hσ]; exact one_ne_zero)
  generalize hg01 : ⟪x 0, x 1⟫_ℝ = a at *
  generalize hg02 : ⟪x 0, x 2⟫_ℝ = b at *
  generalize hg03 : ⟪x 0, x 3⟫_ℝ = c at *
  generalize hg12 : ⟪x 1, x 2⟫_ℝ = d at *
  generalize hg13 : ⟪x 1, x 3⟫_ℝ = e at *
  generalize hg23 : ⟪x 2, x 3⟫_ℝ = f at *
  have q0 : 0 < σ * d / (a * b) := by
    have : σ * d / (a * b) = σ * (a * b * d) / (a * b) ^ 2 := by field_simp
    rw [this]
    exact div_pos hs (by positivity)
  obtain ⟨r, r0, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = σ * d / (a * b) :=
    ⟨Real.sqrt _, Real.sqrt_pos.2 q0, Real.sq_sqrt q0.le⟩
  have hr' : r ^ 2 * (a * b) = σ * d := by rw [hr]; field_simp
  have r1 := r0.ne'
  set cc : Fin 4 → ℝ := ![r, σ / (r * a), σ / (r * b), σ / (r * c)] with hcc
  have e01 : cc 0 * cc 1 * a = σ := by simp [hcc]; field_simp
  have e02 : cc 0 * cc 2 * b = σ := by simp [hcc]; field_simp
  have e03 : cc 0 * cc 3 * c = σ := by simp [hcc]; field_simp
  have e12 : cc 1 * cc 2 * d = σ := by
    simp [hcc]; field_simp
    linear_combination -hr'
  have e13 : cc 1 * cc 3 * e = σ := by
    simp [hcc]; field_simp
    apply mul_left_cancel₀ g02
    linear_combination (-c) * hr' - σ * h1 + σ * h2
  have e23 : cc 2 * cc 3 * f = σ := by
    simp [hcc]; field_simp
    apply mul_left_cancel₀ g01
    linear_combination (-c) * hr' + σ * h2
  refine ⟨cc, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [hcc, s0, r1, g01, g02, g03]
  · have sym : ∀ i j, ⟪cc i • x i, cc j • x j⟫_ℝ = cc i * cc j * ⟪x i, x j⟫_ℝ := by
      intro i j
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
    have lt : ∀ i j, i < j → ⟪cc i • x i, cc j • x j⟫_ℝ = σ := by
      intro i j hij
      rw [sym]
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hg01, hg02, hg03, hg12, hg13, hg23]
           assumption)
    intro i j hij
    rcases lt_or_gt_of_ne hij with q | q
    · exact lt i j q
    · rw [real_inner_comm]; exact lt j i q

/-- Four vectors with all products 1, no two parallel: all but one are longer than 1. -/
theorem one_short {A : Fin 4 → E} (h : ∀ i j, i ≠ j → ⟪A i, A j⟫_ℝ = 1)
    (hc : ∀ i j, i ≠ j → cr (A i) (A j) ≠ 0) : ∃ i, ∀ j, j ≠ i → 1 < ⟪A j, A j⟫_ℝ := by
  have cs : ∀ i j, i ≠ j → 1 < ⟪A i, A i⟫_ℝ * ⟪A j, A j⟫_ℝ := by
    intro i j hij
    have k := cr_inner (A i) (A j) (A i) (A j)
    rw [h i j hij, h j i hij.symm] at k
    have : 0 < ⟪cr (A i) (A j), cr (A i) (A j)⟫_ℝ := real_inner_self_pos.2 (hc i j hij)
    linarith
  by_cases ex : ∃ i, ⟪A i, A i⟫_ℝ ≤ 1
  · obtain ⟨i, hi⟩ := ex
    refine ⟨i, fun j hj => ?_⟩
    have := cs i j hj.symm
    have p := real_inner_self_nonneg (x := A j)
    by_contra hn
    push Not at hn
    nlinarith [real_inner_self_nonneg (x := A i)]
  · exfalso
    push Not at ex
    obtain ⟨k, hk, i0, hi0⟩ := relation A
    have e : ∀ j, k j * (⟪A j, A j⟫_ℝ - 1) = -∑ i, k i := by
      intro j
      have := congrArg (fun x => ⟪x, A j⟫_ℝ) hk
      simp only [sum_inner, inner_smul_left, inner_zero_left, RCLike.conj_to_real] at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at this ⊢
      rw [Finset.sum_congr rfl fun i hi => by rw [h i j (Finset.ne_of_mem_erase hi), mul_one]]
        at this
      linarith
    set K := ∑ i, k i with hK
    by_cases K0 : K = 0
    · have := e i0
      rw [K0, neg_zero] at this
      exact hi0 ((mul_eq_zero.1 this).resolve_right (by linarith [ex i0]))
    · have neg : ∀ j ∈ Finset.univ, k j * K ≤ 0 := by
        intro j _
        have e1 : k j * K * (⟪A j, A j⟫_ℝ - 1) = -K ^ 2 := by linear_combination K * e j
        by_contra hn
        push Not at hn
        nlinarith [mul_pos hn (sub_pos.2 (ex j)), sq_nonneg K]
      have := Finset.sum_nonpos neg
      rw [← Finset.sum_mul, ← hK] at this
      exact K0 (mul_self_eq_zero.1 (le_antisymm this (mul_self_nonneg K)))

section
variable {v : Finset (Fin 5) → E}

theorem IsPetersen.perp (h : IsPetersen v) {a b c d : Fin 5} (ab : a ≠ b) (cd : c ≠ d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) : ⟪v {a, b}, v {c, d}⟫_ℝ = 0 := by
  refine (h _ _ (Finset.card_pair ab) (Finset.card_pair cd)).2 ?_
  simp [Finset.disjoint_left, ac, ad, bc, bd]

theorem IsPetersen.meet (h : IsPetersen v) {a b c : Fin 5} (ab : a ≠ b) (ac : a ≠ c) :
    ⟪v {a, b}, v {a, c}⟫_ℝ ≠ 0 := by
  rw [Ne, h _ _ (Finset.card_pair ab) (Finset.card_pair ac)]
  simp [Finset.disjoint_left]

theorem IsPetersen.ne_zero (h : IsPetersen v) {a b : Fin 5} (ab : a ≠ b) : v {a, b} ≠ 0 := by
  intro e
  have := h.meet ab ab
  rw [e, inner_zero_left] at this
  exact this rfl

/-- Two rays of a star are not parallel. -/
theorem IsPetersen.cr_ne (h : IsPetersen v) {o a b c : Fin 5} (oa : o ≠ a) (ob : o ≠ b)
    (oc : o ≠ c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : cr (v {o, a}) (v {o, b}) ≠ 0 := by
  intro e
  have k := cr_inner (v {o, a}) (v {o, b}) (v {o, a}) (v {b, c})
  rw [e, inner_zero_left, h.perp oa bc ob oc ab ac, zero_mul, sub_zero] at k
  have h1 : ⟪v {o, b}, v {b, c}⟫_ℝ ≠ 0 := by
    rw [Finset.pair_comm o b]; exact h.meet ob.symm bc
  exact (mul_ne_zero (inner_self_ne_zero.2 (h.ne_zero oa)) h1) k.symm

/-- The identities (2) of the text. -/
theorem IsPetersen.identity (h : IsPetersen v) {o a b c d : Fin 5} (oa : o ≠ a) (ob : o ≠ b)
    (oc : o ≠ c) (od : o ≠ d) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (cd : c ≠ d) :
    ⟪v {o, a}, v {o, c}⟫_ℝ * ⟪v {o, b}, v {o, d}⟫_ℝ =
      ⟪v {o, a}, v {o, d}⟫_ℝ * ⟪v {o, b}, v {o, c}⟫_ℝ := by
  obtain ⟨r, hr⟩ := normal (h.cr_ne oa ob oc ab ac bc)
    (h.perp cd oa oc.symm ac.symm od.symm ad.symm) (h.perp cd ob oc.symm bc.symm od.symm bd.symm)
  obtain ⟨s, hs⟩ := normal (h.cr_ne oc od oa cd ac.symm ad.symm)
    (h.perp ab oc oa.symm ac ob.symm bc) (h.perp ab od oa.symm ad ob.symm bd)
  have r0 : r ≠ 0 := fun e => h.ne_zero cd (by rw [hr, e, zero_smul])
  have s0 : s ≠ 0 := fun e => h.ne_zero ab (by rw [hs, e, zero_smul])
  have k := h.perp cd ab ac.symm bc.symm ad.symm bd.symm
  rw [hr, hs, inner_smul_left, inner_smul_right, cr_inner] at k
  have := (mul_eq_zero.1 ((mul_eq_zero.1 k).resolve_left (by simpa using r0))).resolve_left s0
  linarith

/-- The star of the symbol `L 0`, for a numbering `L` of the symbols. -/
def star (v : Finset (Fin 5) → E) (L : Fin 5 → Fin 5) (i : Fin 4) : E := v {L 0, L i.succ}

theorem IsPetersen.star_scale (h : IsPetersen v) {L : Fin 5 → Fin 5} (hL : Function.Injective L)
    {σ : ℝ} (hσ : σ * σ = 1)
    (hs : 0 < σ * (⟪star v L 0, star v L 1⟫_ℝ * ⟪star v L 0, star v L 2⟫_ℝ *
      ⟪star v L 1, star v L 2⟫_ℝ)) :
    ∃ c : Fin 4 → ℝ, (∀ i, c i ≠ 0) ∧
      ∀ i j, i ≠ j → ⟪c i • star v L i, c j • star v L j⟫_ℝ = σ := by
  have ne : ∀ i j, i ≠ j → L i ≠ L j := fun i j => hL.ne
  refine normalise hσ (fun i j _ => h.meet (ne _ _ (Fin.succ_ne_zero i).symm)
    (ne _ _ (Fin.succ_ne_zero j).symm)) ?_ ?_ hs
  · have := h.identity (ne 0 1 (by decide)) (ne 0 4 (by decide)) (ne 0 2 (by decide))
      (ne 0 3 (by decide)) (ne 1 4 (by decide)) (ne 1 2 (by decide)) (ne 1 3 (by decide))
      (ne 4 2 (by decide)) (ne 4 3 (by decide)) (ne 2 3 (by decide))
    rw [real_inner_comm (v {L 0, L 3}) (v {L 0, L 4}),
      real_inner_comm (v {L 0, L 2}) (v {L 0, L 4})] at this
    exact this
  · have := h.identity (ne 0 1 (by decide)) (ne 0 3 (by decide)) (ne 0 2 (by decide))
      (ne 0 4 (by decide)) (ne 1 3 (by decide)) (ne 1 2 (by decide)) (ne 1 4 (by decide))
      (ne 3 2 (by decide)) (ne 3 4 (by decide)) (ne 2 4 (by decide))
    rw [real_inner_comm (v {L 0, L 2}) (v {L 0, L 3})] at this
    exact this

/-- Renumbering that starts with another symbol and puts `0` last. -/
theorem renumber (i : Fin 4) : ∃ τ : Fin 5 → Fin 5, ∃ a b c : Fin 4, Function.Injective τ ∧
    τ 0 = i.succ ∧ τ 1 = a.succ ∧ τ 2 = b.succ ∧ τ 3 = c.succ ∧
    i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  fin_cases i
  · exact ⟨![1, 2, 3, 4, 0], 1, 2, 3, by decide, by decide⟩
  · exact ⟨![2, 1, 3, 4, 0], 0, 2, 3, by decide, by decide⟩
  · exact ⟨![3, 1, 2, 4, 0], 0, 1, 3, by decide, by decide⟩
  · exact ⟨![4, 1, 2, 3, 0], 0, 1, 2, by decide, by decide⟩

/-- **Some star of the Petersen graph can be scaled to have all products -1.** -/
theorem IsPetersen.exists_quad (h : IsPetersen v) :
    ∃ L : Fin 5 → Fin 5, Function.Injective L ∧ ∃ c : Fin 4 → ℝ, (∀ i, c i ≠ 0) ∧
      IsQuad fun i => c i • star v L i := by
  have fin : ∀ L : Fin 5 → Fin 5, Function.Injective L →
      ⟪star v L 0, star v L 1⟫_ℝ * ⟪star v L 0, star v L 2⟫_ℝ * ⟪star v L 1, star v L 2⟫_ℝ < 0 →
      ∃ L : Fin 5 → Fin 5, Function.Injective L ∧ ∃ c : Fin 4 → ℝ, (∀ i, c i ≠ 0) ∧
        IsQuad fun i => c i • star v L i := by
    intro L hL hn
    obtain ⟨c, hc, hq⟩ := h.star_scale hL (σ := -1) (by norm_num) (by linarith)
    exact ⟨L, hL, c, hc, hq⟩
  have ne : ∀ i j : Fin 5, i ≠ j → id i ≠ id j := fun i j hij => hij
  have m : ∀ i j : Fin 4, i ≠ j → ⟪star v id i, star v id j⟫_ℝ ≠ 0 := fun i j _ =>
    h.meet (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm
  rcases lt_or_gt_of_ne (mul_ne_zero (mul_ne_zero (m 0 1 (by decide)) (m 0 2 (by decide)))
    (m 1 2 (by decide))) with q | q
  · exact fin id Function.injective_id q
  obtain ⟨c, hc, hq⟩ := h.star_scale Function.injective_id (σ := 1) (by norm_num) (by linarith)
  have crn : ∀ i j : Fin 4, i ≠ j → cr (c i • star v id i) (c j • star v id j) ≠ 0 := by
    intro i j hij e
    obtain ⟨k, ki, kj⟩ : ∃ k : Fin 4, i ≠ k ∧ j ≠ k :=
      (by decide : ∀ i j : Fin 4, ∃ k : Fin 4, i ≠ k ∧ j ≠ k) i j
    have s := Fin.succ_injective 4
    refine h.cr_ne (o := 0) (a := i.succ) (b := j.succ) (c := k.succ) (Fin.succ_ne_zero i).symm
      (Fin.succ_ne_zero j).symm (Fin.succ_ne_zero k).symm (s.ne hij) (s.ne ki) (s.ne kj) ?_
    have : cr (c i • star v id i) (c j • star v id j) =
        (c i * c j) • cr (star v id i) (star v id j) := by
      ext l
      fin_cases l <;> simp [cr] <;> ring
    rw [this] at e
    exact (smul_eq_zero.1 e).resolve_left (mul_ne_zero (hc i) (hc j))
  obtain ⟨i, hi⟩ := one_short hq crn
  obtain ⟨τ, a, b, d, hτ, t0, t1, t2, t3, ia, ib, id', ab, ad, bd⟩ := renumber i
  refine fin τ hτ ?_
  have s := Fin.succ_injective 4
  have z : ∀ k : Fin 4, (0 : Fin 5) ≠ k.succ := fun k => (Fin.succ_ne_zero k).symm
  -- the normal labelled `{i, x}` is perpendicular to the ray labelled `{0, y}`
  have pp : ∀ x y : Fin 4, i ≠ x → i ≠ y → x ≠ y →
      ⟪v {i.succ, x.succ}, c y • star v id y⟫_ℝ = 0 := by
    intro x y ix iy xy
    rw [inner_smul_right]
    have := h.perp (s.ne ix) (z y) (z i).symm (s.ne iy) (z x).symm (s.ne xy)
    simp only [star, id]
    rw [this, mul_zero]
  have nz : ∀ x : Fin 4, i ≠ x → v {i.succ, x.succ} ≠ 0 := fun x ix => h.ne_zero (s.ne ix)
  have e0 : star v τ 0 = v {i.succ, a.succ} := by
    simp only [star, Fin.succ_zero_eq_one, t0, t1]
  have e1 : star v τ 1 = v {i.succ, b.succ} := by
    simp only [star, Fin.succ_one_eq_two, t0, t2]
  have e2 : star v τ 2 = v {i.succ, d.succ} := by
    simp only [star, show (2 : Fin 4).succ = 3 from rfl, t0, t3]
  rw [e0, e1, e2]
  exact normals_neg (hq a b ab) (hq a d ad) (hq b d bd) (hi a ia.symm) (hi b ib.symm)
    (hi d id'.symm) (nz a ia) (nz b ib) (nz d id') (pp a b ia ib ab) (pp a d ia id' ad)
    (pp b a ib ia ab.symm) (pp b d ib id' bd) (pp d a id' ia ad.symm) (pp d b id' ib bd.symm)

end

end CubicCurve
