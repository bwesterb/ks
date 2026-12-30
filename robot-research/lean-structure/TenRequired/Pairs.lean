import TenRequired.Quarter
import TenRequired.Statement

/-! # Two bases: right angles, marks, costs -/

namespace TenRequired

open Real
open TriangleRules (E)
open scoped InnerProductSpace

/-! ### Orthonormal bases -/

lemma parseval {u : Fin 3 → E} (hu : Orthonormal ℝ u) (x y : E) : ∑ k, ⟪u k, x⟫_ℝ * ⟪u k, y⟫_ℝ = ⟪x, y⟫_ℝ := by
  let B := basisOfOrthonormalOfCardEqFinrank hu (by simp)
  have hB : ⇑B = u := coe_basisOfOrthonormalOfCardEqFinrank hu (by simp)
  let O := B.toOrthonormalBasis (by rw [hB]; exact hu)
  have hO : ⇑O = u := by simp [O, hB]
  rw [← O.sum_inner_mul_inner x y, hO]
  exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm]

lemma sum_from (f : Fin 3 → ℝ) (p : Fin 3) : ∑ k, f k = f p + f (p + 1) + f (p + 2) := by
  rw [Fin.sum_univ_three]; fin_cases p <;> simp <;> ring

lemma sum_norm {u : Fin 3 → E} (hu : Orthonormal ℝ u) {x : E} (hx : ‖x‖ = 1) (p : Fin 3) :
    ⟪u p, x⟫_ℝ ^ 2 + ⟪u (p + 1), x⟫_ℝ ^ 2 + ⟪u (p + 2), x⟫_ℝ ^ 2 = 1 := by
  have h := parseval hu x x
  rw [real_inner_self_eq_norm_sq, hx, sum_from _ p] at h
  nlinarith

lemma others {p k : Fin 3} (h : k ≠ p) : k = p + 1 ∨ k = p + 2 := by revert p k; decide
lemma ne1 (p : Fin 3) : p + 1 ≠ p := by revert p; decide
lemma ne2 (p : Fin 3) : p + 2 ≠ p := by revert p; decide
lemma ne12 (p : Fin 3) : p + 1 ≠ p + 2 := by revert p; decide
lemma third {p k l : Fin 3} (h1 : k ≠ p) (h2 : l ≠ p) (h3 : k ≠ l) (m : Fin 3) : m = p ∨ m = k ∨ m = l := by
  revert p k l m; decide

/-- A unit vector orthogonal to two members of a base lies on the third. -/
lemma on_third {u : Fin 3 → E} (hu : Orthonormal ℝ u) {x : E} (hx : ‖x‖ = 1) {p k l : Fin 3} (h1 : k ≠ p) (h2 : l ≠ p)
    (h3 : k ≠ l) (hk : ⟪u k, x⟫_ℝ = 0) (hl : ⟪u l, x⟫_ℝ = 0) : ⟪u p, x⟫_ℝ ^ 2 = 1 := by
  have h := sum_norm hu hx p
  rcases others h1 with rfl | rfl <;> rcases others h2 with rfl | rfl
  · exact absurd rfl h3
  · rw [hk, hl] at h; linarith
  · rw [hk, hl] at h; linarith
  · exact absurd rfl h3

/-- A common perpendicular of two rays is unique. -/
lemma perp_unique {u : Fin 3 → E} (hu : Orthonormal ℝ u) {c d v : E} (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) (hv : ‖v‖ = 1) {p : Fin 3}
    (h1 : ⟪u p, c⟫_ℝ = 0) (h2 : ⟪u p, d⟫_ℝ = 0) (h : ⟪c, d⟫_ℝ ^ 2 < 1) (h3 : ⟪c, v⟫_ℝ = 0) (h4 : ⟪d, v⟫_ℝ = 0) :
    ⟪u p, v⟫_ℝ ^ 2 = 1 := by
  have c1 := sum_norm hu hc p
  have d1 := sum_norm hu hd p
  have v1 := sum_norm hu hv p
  have cd := parseval hu c d
  have cv := parseval hu c v
  have dv := parseval hu d v
  rw [sum_from _ p] at cd cv dv
  rw [h1] at c1 cd cv; rw [h2] at d1 cd dv; rw [h3] at cv; rw [h4] at dv
  generalize ⟪u (p + 1), c⟫_ℝ = c1' at *
  generalize ⟪u (p + 2), c⟫_ℝ = c2' at *
  generalize ⟪u (p + 1), d⟫_ℝ = d1' at *
  generalize ⟪u (p + 2), d⟫_ℝ = d2' at *
  generalize ⟪u (p + 1), v⟫_ℝ = x at *
  generalize ⟪u (p + 2), v⟫_ℝ = y at *
  rw [← cd] at h
  have det : (c1' * d2' - c2' * d1') ^ 2 = 1 - (0 * 0 + c1' * d1' + c2' * d2') ^ 2 := by
    have : (c1' ^ 2 + c2' ^ 2) * (d1' ^ 2 + d2' ^ 2) = 1 := by
      rw [show c1' ^ 2 + c2' ^ 2 = 1 by linarith, show d1' ^ 2 + d2' ^ 2 = 1 by linarith]; ring
    linear_combination this
  have dn : c1' * d2' - c2' * d1' ≠ 0 := fun e => by rw [e] at det; linarith
  have x0 : x = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left dn
    linear_combination d2' * cv - c2' * dv
  have y0 : y = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left dn
    linear_combination c1' * dv - d1' * cv
  rw [x0, y0] at v1; linarith

/-! ### Two bases -/

section two
variable {u v : Fin 3 → E}

/-- The bases share no ray. -/
def Disj (u v : Fin 3 → E) : Prop := ∀ k l, ⟪u k, v l⟫_ℝ ^ 2 ≠ 1

lemma Disj.symm (h : Disj u v) : Disj v u := fun k l => by rw [real_inner_comm]; exact h l k

/-- The bases are in contact. -/
def Con (u v : Fin 3 → E) : Prop := Disj u v ∧ ∃ p q, ⟪u p, v q⟫_ℝ = 0

lemma Con.symm (h : Con u v) : Con v u := ⟨h.1.symm, let ⟨p, q, e⟩ := h.2; ⟨q, p, by rw [real_inner_comm]; exact e⟩⟩

lemma not_disj_self (hu : Orthonormal ℝ u) : ¬Disj u u := fun h => h 0 0 (by
  rw [real_inner_self_eq_norm_sq, hu.1]; norm_num)

variable (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
include hu hv

/-- A contact has only one right angle. -/
lemma contact_unique (h : Disj u v) {p q p' q' : Fin 3} (h1 : ⟪u p, v q⟫_ℝ = 0) (h2 : ⟪u p', v q'⟫_ℝ = 0) :
    p = p' ∧ q = q' := by
  by_cases e : p = p'
  · subst e
    refine ⟨rfl, ?_⟩
    by_contra ne
    obtain ⟨r, r1, r2⟩ : ∃ r : Fin 3, q ≠ r ∧ q' ≠ r := by revert ne; clear h1 h2; revert q q'; decide
    exact h p r (by rw [real_inner_comm]; exact on_third hv (hu.1 p) r1 r2 ne (by rw [real_inner_comm]; exact h1) (by rw [real_inner_comm]; exact h2))
  · by_cases e' : q = q'
    · subst e'
      obtain ⟨r, r1, r2⟩ : ∃ r : Fin 3, p ≠ r ∧ p' ≠ r := by revert e; clear h1 h2; revert p p'; decide
      exact absurd (on_third hu (hv.1 q) r1 r2 e h1 h2) (h r q)
    · exfalso
      -- a ring of four right angles
      have pp : ⟪u p, u p'⟫_ℝ = 0 := hu.2 e
      have qq : ⟪v q, v q'⟫_ℝ = 0 := hv.2 e'
      by_cases c : ⟪u p, v q'⟫_ℝ ^ 2 < 1
      · refine h p' q (perp_unique hu (hu.1 p) (hv.1 q') (hv.1 q) (p := p') ?_ h2 c h1 ?_)
        · rw [real_inner_comm]; exact pp
        · rw [real_inner_comm]; exact qq
      · have := sum_norm hu (hv.1 q') p
        exact h p q' (by nlinarith [sq_nonneg ⟪u (p + 1), v q'⟫_ℝ, sq_nonneg ⟪u (p + 2), v q'⟫_ℝ])

/-- The other inner products of two bases with `u p ⟂ v q`. -/
lemma contact_entries {p q k k' l l' : Fin 3} (h : ⟪u p, v q⟫_ℝ = 0) (k1 : k ≠ p) (k2 : k' ≠ p) (k3 : k ≠ k')
    (l1 : l ≠ q) (l2 : l' ≠ q) (l3 : l ≠ l') : ⟪u k, v l⟫_ℝ ^ 2 = ⟪u k', v q⟫_ℝ ^ 2 * ⟪u p, v l'⟫_ℝ ^ 2 := by
  have three : ∀ f : Fin 3 → ℝ, ∑ m, f m = f q + f l + f l' := by
    intro f; rw [sum_from f q]
    rcases others l1 with rfl | rfl <;> rcases others l2 with rfl | rfl
    · exact absurd rfl l3
    · rfl
    · ring
    · exact absurd rfl l3
  have three' : ∀ f : Fin 3 → ℝ, ∑ m, f m = f p + f k + f k' := by
    intro f; rw [sum_from f p]
    rcases others k1 with rfl | rfl <;> rcases others k2 with rfl | rfl
    · exact absurd rfl k3
    · rfl
    · ring
    · exact absurd rfl k3
  have a := parseval hv (u p) (u p)
  have b := parseval hv (u k) (u k)
  have c := parseval hv (u p) (u k)
  have d := parseval hu (v q) (v q)
  rw [three] at a b c
  rw [three'] at d
  rw [real_inner_self_eq_norm_sq, hu.1] at a b
  rw [real_inner_self_eq_norm_sq, hv.1] at d
  rw [hu.2 k1.symm] at c
  simp only [real_inner_comm (u _) (v _)] at a b c
  simp only [h] at a c d
  generalize ⟪u p, v l⟫_ℝ = x at *
  generalize ⟪u p, v l'⟫_ℝ = y at *
  generalize ⟪u k, v l⟫_ℝ = s at *
  generalize ⟪u k, v l'⟫_ℝ = t at *
  generalize ⟪u k, v q⟫_ℝ = w at *
  generalize ⟪u k', v q⟫_ℝ = z at *
  have e1 : x ^ 2 + y ^ 2 = 1 := by linarith
  have e2 : z ^ 2 = s ^ 2 + t ^ 2 := by nlinarith
  have e3 : x * s = -(y * t) := by linarith
  have e4 : x ^ 2 * s ^ 2 = y ^ 2 * t ^ 2 := by rw [← mul_pow, e3]; ring
  rw [e2]; linear_combination e4 - s ^ 2 * e1

end two

/-! ### The sum of `K` over two bases -/

/-- The sum of `K` over the inner products. -/
noncomputable def J (u v : Fin 3 → E) : ℝ := ∑ k, ∑ l, K ⟪u k, v l⟫_ℝ

noncomputable def D0 : ℝ := 3 * K 1 + 6 * K 0

lemma K_neg (t : ℝ) : K (-t) = K t := by rw [K_eq, K_eq, neg_sq]

lemma J_self {u : Fin 3 → E} (hu : Orthonormal ℝ u) : J u u = D0 := by
  have e : ∀ k l, K ⟪u k, u l⟫_ℝ = if k = l then K 1 else K 0 := by
    intro k l
    split
    · next h => subst h; rw [real_inner_self_eq_norm_sq, hu.1]; norm_num
    · next h => rw [hu.2 h]
  unfold J D0; simp only [e, Fin.sum_univ_three]; simp; ring

lemma J_contact {u v : Fin 3 → E} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) {p q k l : Fin 3} (h : ⟪u p, v q⟫_ℝ = 0)
    (hk : k ≠ p) (hl : l ≠ q) : J u v = nine (⟪u k, v q⟫_ℝ ^ 2) (⟪u p, v l⟫_ℝ ^ 2) := by
  have one : J u v = nine (⟪u (p + 1), v q⟫_ℝ ^ 2) (⟪u p, v (q + 1)⟫_ℝ ^ 2) := by
    have r1 := sum_norm hu (hv.1 q) p
    have r2 := sum_norm hv (hu.1 p) q
    simp only [real_inner_comm (u p)] at r2
    rw [h] at r1 r2
    have c2 : ⟪u (p + 2), v q⟫_ℝ ^ 2 = 1 - ⟪u (p + 1), v q⟫_ℝ ^ 2 := by linarith
    have d2 : ⟪u p, v (q + 2)⟫_ℝ ^ 2 = 1 - ⟪u p, v (q + 1)⟫_ℝ ^ 2 := by linarith
    have e := fun k k' l l' a b c d e f => contact_entries hu hv (k := k) (k' := k') (l := l) (l' := l') h a b c d e f
    unfold J nine
    simp only [K_eq]
    rw [sum_from _ p, sum_from _ q, sum_from _ q, sum_from _ q, h,
      e (p + 1) (p + 2) (q + 1) (q + 2) (ne1 p) (ne2 p) (ne12 p) (ne1 q) (ne2 q) (ne12 q),
      e (p + 1) (p + 2) (q + 2) (q + 1) (ne1 p) (ne2 p) (ne12 p) (ne2 q) (ne1 q) (ne12 q).symm,
      e (p + 2) (p + 1) (q + 1) (q + 2) (ne2 p) (ne1 p) (ne12 p).symm (ne1 q) (ne2 q) (ne12 q),
      e (p + 2) (p + 1) (q + 2) (q + 1) (ne2 p) (ne1 p) (ne12 p).symm (ne2 q) (ne1 q) (ne12 q).symm, c2, d2]
    rw [show (0:ℝ) ^ 2 = 0 by norm_num]; ring
  have r1 := sum_norm hu (hv.1 q) p
  have r2 := sum_norm hv (hu.1 p) q
  simp only [real_inner_comm (u p)] at r2
  rw [h] at r1 r2
  rw [one]
  rcases others hk with rfl | rfl <;> rcases others hl with rfl | rfl
  · rfl
  · rw [← nine_flip', show 1 - ⟪u p, v (q + 1)⟫_ℝ ^ 2 = ⟪u p, v (q + 2)⟫_ℝ ^ 2 by linarith]
  · rw [← nine_flip, show 1 - ⟪u (p + 1), v q⟫_ℝ ^ 2 = ⟪u (p + 2), v q⟫_ℝ ^ 2 by linarith]
  · rw [← nine_flip', ← nine_flip, show 1 - ⟪u p, v (q + 1)⟫_ℝ ^ 2 = ⟪u p, v (q + 2)⟫_ℝ ^ 2 by linarith,
      show 1 - ⟪u (p + 1), v q⟫_ℝ ^ 2 = ⟪u (p + 2), v q⟫_ℝ ^ 2 by linarith]

/-- **Positivity.** -/
theorem J_psd {ι : Type*} [Fintype ι] (c : ι → ℝ) (b : ι → Fin 3 → E) (hb : ∀ i, Orthonormal ℝ (b i)) :
    0 ≤ ∑ i, ∑ j, c i * c j * J (b i) (b j) := by
  have co : ∀ x y : E, ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have un : ∀ a : ι × Fin 3, (b a.1 a.2) 0 ^ 2 + (b a.1 a.2) 1 ^ 2 + (b a.1 a.2) 2 ^ 2 = 1 := by
    intro a
    have h := co (b a.1 a.2) (b a.1 a.2)
    rw [real_inner_self_eq_norm_sq, (hb a.1).1] at h; nlinarith
  have P := fun l => leg_psd l (Finset.univ : Finset (ι × Fin 3)) (fun a => c a.1) (fun a => (b a.1 a.2) 0)
    (fun a => (b a.1 a.2) 1) (fun a => (b a.1 a.2) 2) un
  simp only [← co] at P
  have e : ∑ i, ∑ j, c i * c j * J (b i) (b j) =
      ∑ a : ι × Fin 3, ∑ a' : ι × Fin 3, c a.1 * c a'.1 * K ⟪b a.1 a.2, b a'.1 a'.2⟫_ℝ := by
    simp only [Fintype.sum_prod_type, J, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  rw [e]
  unfold K
  simp only [mul_add, Finset.sum_add_distrib]
  have sc : ∀ (l : ℕ) (r : ℝ), 0 ≤ r →
      0 ≤ ∑ a : ι × Fin 3, ∑ a' : ι × Fin 3, c a.1 * c a'.1 * (r * leg l ⟪b a.1 a.2, b a'.1 a'.2⟫_ℝ) := by
    intro l r hr
    have := mul_nonneg hr (P l)
    simp only [Finset.mul_sum] at this
    refine this.trans_eq (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring)
  have := sc 4 (284141 / 1000000000) (by norm_num)
  have := sc 10 (154281 / 1000000000) (by norm_num)
  have := sc 14 (743 / 20000000) (by norm_num)
  have := sc 26 (25309 / 500000000) (by norm_num)
  linarith

lemma J_symm (u v : Fin 3 → E) : J u v = J v u := by
  unfold J; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [real_inner_comm]

lemma J_le {u v : Fin 3 → E} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) : J u v ≤ D0 := by
  have h := J_psd ![1, -1] ![u, v] (by intro i; fin_cases i <;> assumption)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, J_self hu, J_self hv, J_symm v u] at h
  linarith

/-! ### The penalty in a pair of bases -/

lemma acc0 : 0 < acc := by norm_num [acc]

lemma bump_three {x y z : ℝ} (h0 : 0 ≤ x) (h1 : 0 ≤ y) (h2 : 0 ≤ z) (h : x + y + z = 1) :
    bump x + bump y + bump z ≤ acc / 64 := by
  have a0 := acc0
  rcases le_total x (1 / 2) with a | a
  · rcases le_total y (1 / 2) with b | b
    · rw [bump_low a, bump_low b]; linarith [bump_le z]
    · rw [bump_low a, bump_low (z := z) (by linarith)]; linarith [bump_le y]
  · rw [bump_low (z := y) (by linarith), bump_low (z := z) (by linarith)]; linarith [bump_le x]

lemma bump_nine {u v : Fin 3 → E} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) :
    ∑ k, ∑ l, bump (⟪u k, v l⟫_ℝ ^ 2) ≤ 3 * (acc / 64) := by
  have h : ∀ k, ∑ l, bump (⟪u k, v l⟫_ℝ ^ 2) ≤ acc / 64 := by
    intro k
    have := sum_norm hv (hu.1 k) 0
    simp only [real_inner_comm (u k)] at this
    rw [sum_from _ 0]
    exact bump_three (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) this
  rw [Fin.sum_univ_three]; linarith [h 0, h 1, h 2]

lemma contact_four {x y : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ π / 2) (y0 : 0 ≤ y) (y1 : y ≤ π / 2) :
    2 * nine (cos x ^ 2) (cos y ^ 2) + (bump (cos x ^ 2 * cos y ^ 2) + bump (cos x ^ 2 * (1 - cos y ^ 2)) +
      bump ((1 - cos x ^ 2) * cos y ^ 2) + bump ((1 - cos x ^ 2) * (1 - cos y ^ 2))) - Gf x - Gf y ≤ P0 := by
  have flip : ∀ x, cos (π / 2 - x) ^ 2 = 1 - cos x ^ 2 := fun x => by
    rw [cos_pi_div_two_sub]; linarith [sin_sq_add_cos_sq x]
  have h1 := contact x0 x1 y0 y1
  have h2 := contact x0 x1 (y := π / 2 - y) (by linarith) (by linarith)
  have h3 := contact (x := π / 2 - x) (by linarith) (by linarith) y0 y1
  have h4 := contact (x := π / 2 - x) (by linarith) (by linarith) (y := π / 2 - y) (by linarith) (by linarith)
  rw [flip, Gf_symm y0 y1, nine_flip'] at h2
  rw [flip, Gf_symm x0 x1, nine_flip] at h3
  rw [flip, flip, Gf_symm x0 x1, Gf_symm y0 y1, nine_flip, nine_flip'] at h4
  have hx := cos_sq_le_one x; have hy := cos_sq_le_one y
  have hx0 := sq_nonneg (cos x); have hy0 := sq_nonneg (cos y)
  generalize cos x ^ 2 = C at *
  generalize cos y ^ 2 = D at *
  have z : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 / 2 → 0 ≤ b → b ≤ 1 → bump (a * b) = 0 ∧ bump (b * a) = 0 := by
    intro a b a0 a1 b0 b1
    exact ⟨bump_low (by nlinarith), bump_low (by nlinarith)⟩
  rcases le_total C (1 / 2) with a | a <;> rcases le_total D (1 / 2) with b | b
  · rw [(z C D hx0 a hy0 hy).1, (z C (1 - D) hx0 a (by linarith) (by linarith)).1,
      (z D (1 - C) hy0 b (by linarith) (by linarith)).2]; linarith
  · rw [(z C D hx0 a hy0 hy).1, (z C (1 - D) hx0 a (by linarith) (by linarith)).1,
      (z (1 - D) (1 - C) (by linarith) (by linarith) (by linarith) (by linarith)).2]; linarith
  · rw [(z D C hy0 b hx0 hx).2, (z (1 - C) D (by linarith) (by linarith) hy0 hy).1,
      (z (1 - C) (1 - D) (by linarith) (by linarith) (by linarith) (by linarith)).1]; linarith
  · rw [(z (1 - D) C (by linarith) (by linarith) hx0 hx).2, (z (1 - C) D (by linarith) (by linarith) hy0 hy).1,
      (z (1 - C) (1 - D) (by linarith) (by linarith) (by linarith) (by linarith)).1]; linarith

/-- **The cost of a contact** `u p ⟂ v q` with the mark angles `x`, `y`. -/
theorem contact_cost {u v : Fin 3 → E} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) {p q k l : Fin 3} (h : ⟪u p, v q⟫_ℝ = 0)
    (hk : k ≠ p) (hl : l ≠ q) {x y : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ π / 2) (y0 : 0 ≤ y) (y1 : y ≤ π / 2)
    (hx : cos x ^ 2 = ⟪u k, v q⟫_ℝ ^ 2) (hy : cos y ^ 2 = ⟪u p, v l⟫_ℝ ^ 2) :
    2 * J u v + (∑ k, ∑ l, if k ≠ p ∧ l ≠ q then bump (⟪u k, v l⟫_ℝ ^ 2) else 0) - Gf x - Gf y ≤ P0 := by
  have h4 := contact_four x0 x1 y0 y1
  rw [hx, hy, ← J_contact hu hv h hk hl] at h4
  have e := fun k k' l l' a b c d e f => contact_entries hu hv (k := k) (k' := k') (l := l) (l' := l') h a b c d e f
  have s : ∑ k, ∑ l, (if k ≠ p ∧ l ≠ q then bump (⟪u k, v l⟫_ℝ ^ 2) else 0) =
      bump (⟪u (p + 1), v (q + 1)⟫_ℝ ^ 2) + bump (⟪u (p + 1), v (q + 2)⟫_ℝ ^ 2) +
        bump (⟪u (p + 2), v (q + 1)⟫_ℝ ^ 2) + bump (⟪u (p + 2), v (q + 2)⟫_ℝ ^ 2) := by
    rw [sum_from _ p, sum_from _ q, sum_from _ q, sum_from _ q]
    simp; ring
  rw [s, e (p + 1) (p + 2) (q + 1) (q + 2) (ne1 p) (ne2 p) (ne12 p) (ne1 q) (ne2 q) (ne12 q),
      e (p + 1) (p + 2) (q + 2) (q + 1) (ne1 p) (ne2 p) (ne12 p) (ne2 q) (ne1 q) (ne12 q).symm,
      e (p + 2) (p + 1) (q + 1) (q + 2) (ne2 p) (ne1 p) (ne12 p).symm (ne1 q) (ne2 q) (ne12 q),
      e (p + 2) (p + 1) (q + 2) (q + 1) (ne2 p) (ne1 p) (ne12 p).symm (ne2 q) (ne1 q) (ne12 q).symm]
  have r1 := sum_norm hu (hv.1 q) p
  have r2 := sum_norm hv (hu.1 p) q
  simp only [real_inner_comm (u p)] at r2
  rw [h] at r1 r2
  rcases others hk with rfl | rfl <;> rcases others hl with rfl | rfl
  · rw [show 1 - ⟪u (p + 1), v q⟫_ℝ ^ 2 = ⟪u (p + 2), v q⟫_ℝ ^ 2 by linarith,
      show 1 - ⟪u p, v (q + 1)⟫_ℝ ^ 2 = ⟪u p, v (q + 2)⟫_ℝ ^ 2 by linarith] at h4; linarith
  · rw [show 1 - ⟪u (p + 1), v q⟫_ℝ ^ 2 = ⟪u (p + 2), v q⟫_ℝ ^ 2 by linarith,
      show 1 - ⟪u p, v (q + 2)⟫_ℝ ^ 2 = ⟪u p, v (q + 1)⟫_ℝ ^ 2 by linarith] at h4; linarith
  · rw [show 1 - ⟪u (p + 2), v q⟫_ℝ ^ 2 = ⟪u (p + 1), v q⟫_ℝ ^ 2 by linarith,
      show 1 - ⟪u p, v (q + 1)⟫_ℝ ^ 2 = ⟪u p, v (q + 2)⟫_ℝ ^ 2 by linarith] at h4; linarith
  · rw [show 1 - ⟪u (p + 2), v q⟫_ℝ ^ 2 = ⟪u (p + 1), v q⟫_ℝ ^ 2 by linarith,
      show 1 - ⟪u p, v (q + 2)⟫_ℝ ^ 2 = ⟪u p, v (q + 1)⟫_ℝ ^ 2 by linarith] at h4; linarith

/-! ### The numbers -/

theorem numbers : 60 * (qv 240 - 1 / 3 + eps) + 45 * (P0 + 2 * eps) + 10 * D0 < 1 ∧ 2 * D0 + 9 * (acc / 64) ≤ P0 ∧
    0 ≤ qv 240 - 1 / 3 ∧ 0 ≤ D0 ∧ 0 ≤ P0 := by
  have hπ := pi_pos
  have p2 : π ^ 2 < 9.8697 := by have := pi_lt_d4; nlinarith
  have p1 := pi_lt_d4
  have eh : hD ^ 2 = π ^ 2 / 230400 := by unfold hD; ring
  have ee : eps = (π / 2 + 5 / 2 * acc * π ^ 2) / 1843200 := by unfold eps; rw [eh]; field_simp; ring
  have q : qv 240 = (qI.getD 240 0 : ℤ) / 10 ^ 10 := rfl
  have q' : qI.getD 240 0 = 3449016328 := by decide +kernel
  have k1 : K 1 = 526190 / 1000000000 := by
    unfold K leg; norm_num [Finset.sum_range_succ]
  have k0 : K 0 = (222124244897 / 4194304000000000) := by rw [K_eq]; unfold kk; norm_num
  have eD : D0 = 3 * (526190 / 1000000000) + 6 * (222124244897 / 4194304000000000) := by unfold D0; rw [k1, k0]
  have eP : P0 = 63691430 / 10 ^ 10 + (1083 / 10000 + 5 / 2 * acc) / 4 * (π ^ 2 / 230400) := by unfold P0; rw [eh]
  have np := no_mark
  refine ⟨?_, ?_, by linarith, by rw [eD]; norm_num, by rw [eP]; have := acc0; positivity⟩
  · rw [ee, eP, q, q', eD]; unfold acc; push_cast; norm_num at *; linarith
  · rw [eP, eD]; unfold acc; norm_num; nlinarith [sq_nonneg π]

end TenRequired
