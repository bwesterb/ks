import TenRequired.Pairs

/-! # The marks of a list of bases, and the sums over pairs of bases -/

namespace TenRequired

open Real Classical
open TriangleRules (E)
open scoped InnerProductSpace

/-- The two mates of `u p`, turned by a quarter in the second case. -/
noncomputable def e₁ (u : Fin 3 → E) (p : Fin 3) (σ : Fin 2) : E := if σ = 0 then u (p + 1) else u (p + 2)
noncomputable def e₂ (u : Fin 3 → E) (p : Fin 3) (σ : Fin 2) : E := if σ = 0 then u (p + 2) else -u (p + 1)

/-- The index of the first mate. -/
def ix (p : Fin 3) (σ : Fin 2) : Fin 3 := if σ = 0 then p + 1 else p + 2

lemma ix_ne (p : Fin 3) (σ : Fin 2) : ix p σ ≠ p := by revert p σ; decide

lemma e₁_ix (u : Fin 3 → E) (p : Fin 3) (σ : Fin 2) : e₁ u p σ = u (ix p σ) := by
  unfold e₁ ix; split <;> rfl

/-- `v q` is a mark at the ray `u p`, in the quarter `σ`. -/
def Sup (u v : Fin 3 → E) (p : Fin 3) (σ : Fin 2) (q : Fin 3) : Prop :=
  Con u v ∧ ⟪u p, v q⟫_ℝ = 0 ∧ 0 < ⟪v q, e₁ u p σ⟫_ℝ * ⟪v q, e₂ u p σ⟫_ℝ

/-- The angle of the mark, from the first mate. -/
noncomputable def ang (u v : Fin 3 → E) (p : Fin 3) (σ : Fin 2) (q : Fin 3) : ℝ := arccos |⟪v q, e₁ u p σ⟫_ℝ|

section two
variable {u v : Fin 3 → E} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
include hu hv

lemma Sup.unique {p p' q q' : Fin 3} {σ σ' : Fin 2} (h : Sup u v p σ q) (h' : Sup u v p' σ' q') :
    p = p' ∧ σ = σ' ∧ q = q' := by
  obtain ⟨rfl, rfl⟩ := contact_unique hu hv h.1.1 h.2.1 h'.2.1
  refine ⟨rfl, ?_, rfl⟩
  by_contra ne
  have a := h.2.2; have b := h'.2.2
  unfold e₁ e₂ at a b
  have : (σ = 0 ∧ σ' = 1) ∨ (σ = 1 ∧ σ' = 0) := by clear a b h h'; revert σ σ'; decide
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at a b <;> nlinarith

lemma sup_cases (h : Con u v) {p q : Fin 3} (h0 : ⟪u p, v q⟫_ℝ = 0) : Sup u v p 0 q ∨ Sup u v p 1 q := by
  have a : ⟪v q, u (p + 1)⟫_ℝ ≠ 0 := fun e => ne1 p (contact_unique hu hv h.1 h0 (by rw [real_inner_comm]; exact e)).1.symm
  have b : ⟪v q, u (p + 2)⟫_ℝ ≠ 0 := fun e => ne2 p (contact_unique hu hv h.1 h0 (by rw [real_inner_comm]; exact e)).1.symm
  rcases (mul_ne_zero a b).lt_or_gt with c | c
  · right; refine ⟨h, h0, ?_⟩
    simp only [e₁, e₂, one_ne_zero, ite_false, inner_neg_right]; linarith
  · left; refine ⟨h, h0, ?_⟩
    simpa only [e₁, e₂, ite_true] using c

/-- The mark as a vector. -/
lemma mark_vec {p q : Fin 3} {σ : Fin 2} (h : Sup u v p σ q) : 0 < ang u v p σ q ∧ ang u v p σ q < π / 2 ∧
    ∃ r : ℝ, r ^ 2 = 1 ∧ v q = r • (cos (ang u v p σ q) • e₁ u p σ + sin (ang u v p σ q) • e₂ u p σ) := by
  have hn := hv.1 q
  have n1 := sum_norm hu hn p
  have h0 := h.2.1
  have pos := h.2.2
  -- squares
  have sq : ⟪v q, e₁ u p σ⟫_ℝ ^ 2 + ⟪v q, e₂ u p σ⟫_ℝ ^ 2 = 1 := by
    rw [h0] at n1
    unfold e₁ e₂
    split <;> simp only [inner_neg_right, real_inner_comm (u _) (v q)] <;> linarith
  have vec : v q = ⟪v q, e₁ u p σ⟫_ℝ • e₁ u p σ + ⟪v q, e₂ u p σ⟫_ℝ • e₂ u p σ := by
    refine ext_inner_right ℝ fun w => ?_
    rw [← parseval hu (v q) w, sum_from _ p, h0, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    unfold e₁ e₂
    split <;> simp only [inner_neg_right, inner_neg_left, real_inner_comm (u _) (v q)] <;> ring
  set A := ⟪v q, e₁ u p σ⟫_ℝ with hA
  set B := ⟪v q, e₂ u p σ⟫_ℝ
  have A0 : A ≠ 0 := fun e => by rw [e] at pos; simp at pos
  have B0 : B ≠ 0 := fun e => by rw [e] at pos; simp at pos
  have a0 : 0 < |A| := abs_pos.2 A0
  have a1 : |A| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one, ]; nlinarith [sq_pos_of_ne_zero B0]
  have c : cos (ang u v p σ q) = |A| := by unfold ang; rw [← hA]; exact cos_arccos (by linarith) a1.le
  have t0 : 0 < ang u v p σ q := by unfold ang; rw [← hA]; exact arccos_pos.2 a1
  have t1 : ang u v p σ q < π / 2 := by unfold ang; rw [← hA]; exact arccos_lt_pi_div_two.2 a0
  have s : sin (ang u v p σ q) = |B| := by
    have s0 := sin_pos_of_pos_of_lt_pi t0 (by linarith [pi_pos])
    have := sin_sq_add_cos_sq (ang u v p σ q)
    rw [c, sq_abs] at this
    rw [← abs_of_pos s0]; exact sq_eq_sq_iff_abs_eq_abs _ _ |>.1 (by linarith)
  refine ⟨t0, t1, ?_⟩
  rw [c, s]
  rcases lt_or_gt_of_ne A0 with a | a
  · have b : B < 0 := by by_contra hc; push Not at hc; nlinarith
    exact ⟨-1, by norm_num, by rw [abs_of_neg a, abs_of_neg b]; nth_rw 1 [vec]; module⟩
  · have b : 0 < B := by by_contra hc; push Not at hc; nlinarith
    exact ⟨1, by norm_num, by rw [abs_of_pos a, abs_of_pos b]; nth_rw 1 [vec]; module⟩

lemma cos_ang {p q : Fin 3} {σ : Fin 2} (_ : Sup u v p σ q) : cos (ang u v p σ q) ^ 2 = ⟪u (ix p σ), v q⟫_ℝ ^ 2 := by
  have le : |⟪v q, e₁ u p σ⟫_ℝ| ≤ 1 := by
    have := abs_real_inner_le_norm (v q) (u (ix p σ))
    rwa [hu.1, hv.1, one_mul, ← e₁_ix u p σ] at this
  unfold ang
  rw [cos_arccos (by linarith [abs_nonneg ⟪v q, e₁ u p σ⟫_ℝ]) le, sq_abs, e₁_ix, real_inner_comm]

end two

lemma e_frame {u : Fin 3 → E} (hu : Orthonormal ℝ u) (p : Fin 3) (σ : Fin 2) :
    ⟪e₁ u p σ, e₁ u p σ⟫_ℝ = 1 ∧ ⟪e₂ u p σ, e₂ u p σ⟫_ℝ = 1 ∧ ⟪e₁ u p σ, e₂ u p σ⟫_ℝ = 0 := by
  have o := hu.2 (ne12 p)
  have o' := hu.2 (ne12 p).symm
  unfold e₁ e₂
  split <;> simp only [inner_neg_right, inner_neg_left, neg_neg, real_inner_self_eq_norm_sq, hu.1, o, o'] <;> norm_num

/-- The inner product of two marks in a quarter. -/
lemma two_marks {u v w : Fin 3 → E} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) (hw : Orthonormal ℝ w) {p q q' : Fin 3}
    {σ : Fin 2} (h : Sup u v p σ q) (h' : Sup u w p σ q') :
    ⟪v q, w q'⟫_ℝ ^ 2 = cos (ang u w p σ q' - ang u v p σ q) ^ 2 := by
  obtain ⟨-, -, r, hr, e⟩ := mark_vec hu hv h
  obtain ⟨-, -, r', hr', e'⟩ := mark_vec hu hw h'
  obtain ⟨a, b, c⟩ := e_frame hu p σ
  have c' : ⟪e₂ u p σ, e₁ u p σ⟫_ℝ = 0 := by rw [real_inner_comm]; exact c
  rw [e, e', cos_sub]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, a, b, c, c']
  generalize cos (ang u v p σ q) = x
  generalize sin (ang u v p σ q) = y
  generalize cos (ang u w p σ q') = x'
  generalize sin (ang u w p σ q') = y'
  linear_combination (x * x' + y * y') ^ 2 * (r' ^ 2 * hr + hr')

lemma sum_image_le {α : Type*} (S : Finset α) (f : α → ℝ) (F : ℝ → ℝ) (nn : ∀ z, 0 ≤ F (f z)) :
    ∑ θ ∈ S.image f, F θ ≤ ∑ z ∈ S, F (f z) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hm : f a ∈ S.image f
    · rw [Finset.insert_eq_of_mem hm]; linarith [nn a]
    · rw [Finset.sum_insert hm]; linarith

/-! ### A list of bases -/

section list
variable {n : ℕ} (b : Fin n → Fin 3 → E)

/-- A quarter: a base, a ray of it, one of its two quarters. -/
abbrev Qu (n : ℕ) := Fin n × Fin 3 × Fin 2

/-- The marks of a quarter. -/
noncomputable def marks (t : Qu n) : Finset ℝ :=
  (Finset.univ.filter fun z : Fin n × Fin 3 => Sup (b t.1) (b z.1) t.2.1 t.2.2 z.2).image
    fun z => ang (b t.1) (b z.1) t.2.1 t.2.2 z.2

variable {b}

lemma mem_marks {t : Qu n} {θ : ℝ} : θ ∈ marks b t ↔ ∃ z : Fin n × Fin 3, Sup (b t.1) (b z.1) t.2.1 t.2.2 z.2 ∧
    ang (b t.1) (b z.1) t.2.1 t.2.2 z.2 = θ := by simp [marks]

variable (hb : ∀ i, Orthonormal ℝ (b i))
include hb

lemma marks_range {t : Qu n} {θ : ℝ} (h : θ ∈ marks b t) : 0 < θ ∧ θ < π / 2 := by
  obtain ⟨z, hz, rfl⟩ := mem_marks.1 h
  have := mark_vec (hb _) (hb _) hz
  exact ⟨this.1, this.2.1⟩

/-- The cost of the marks of a contact, as a sum over the quarters. -/
noncomputable def zc (F : ℝ → ℝ) (u v : Fin 3 → E) : ℝ :=
  ∑ s : Fin 3 × Fin 2 × Fin 3, if Sup u v s.1 s.2.1 s.2.2 then F (ang u v s.1 s.2.1 s.2.2) else 0

omit hb in
lemma zc_none (F : ℝ → ℝ) {u v : Fin 3 → E} (h : ¬Con u v) : zc F u v = 0 :=
  Finset.sum_eq_zero fun _ _ => ite_eq_right fun hs => h hs.1

omit hb in
lemma zc_one (F : ℝ → ℝ) {u v : Fin 3 → E} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) {p q : Fin 3} {σ : Fin 2}
    (h : Sup u v p σ q) : zc F u v = F (ang u v p σ q) := by
  unfold zc
  rw [Finset.sum_eq_single (p, σ, q)]
  · exact ite_eq_left h
  · rintro ⟨p', σ', q'⟩ - ne
    refine ite_eq_right fun h' => ne ?_
    obtain ⟨rfl, rfl, rfl⟩ := Sup.unique hu hv h h'
    rfl
  · intro h'; exact absurd (Finset.mem_univ _) h'

omit hb in
/-- The marks, one by one, are paid by the ordered contacts. -/
lemma marks_le (F : ℝ → ℝ) (hF : ∀ θ, 0 ≤ θ → 0 ≤ F θ) :
    ∑ t : Qu n, ∑ θ ∈ marks b t, F θ ≤ ∑ i, ∑ j, zc F (b i) (b j) := by
  have h1 : ∀ t : Qu n, ∑ θ ∈ marks b t, F θ ≤
      ∑ z : Fin n × Fin 3, if Sup (b t.1) (b z.1) t.2.1 t.2.2 z.2 then F (ang (b t.1) (b z.1) t.2.1 t.2.2 z.2) else 0 := by
    intro t
    rw [← Finset.sum_filter]
    unfold marks
    exact sum_image_le _ _ F fun z => hF _ (arccos_nonneg _)
  refine (Finset.sum_le_sum fun t _ => h1 t).trans (le_of_eq ?_)
  unfold zc
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc _ = ∑ p : Fin 3, ∑ j : Fin n, ∑ σ : Fin 2, ∑ q : Fin 3, _ := Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-! ### The gaps between marks -/

/-- What is needed of a pair of rays that carries a penalty. -/
def Carry (u v : Fin 3 → E) (k l : Fin 3) : Prop :=
  Disj u v ∧ ∀ p q, ⟪u p, v q⟫_ℝ = 0 → k ≠ p ∧ l ≠ q

omit hb in
/-- Two marks with a positive penalty: their bases share no ray, and the marks are no ends of a contact. -/
lemma carry {u v w : Fin 3 → E} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) (hw : Orthonormal ℝ w) {p k l : Fin 3}
    (cv : Disj u v) (cw : Disj u w) (h1 : ⟪u p, v k⟫_ℝ = 0) (h2 : ⟪u p, w l⟫_ℝ = 0) (hp : 0 < bump (⟪v k, w l⟫_ℝ ^ 2)) :
    Carry v w k l := by
  have z0 : 1 / 2 < ⟪v k, w l⟫_ℝ ^ 2 := by by_contra h; rw [bump_low (not_lt.1 h)] at hp; exact lt_irrefl _ hp
  have z1 : ⟪v k, w l⟫_ℝ ^ 2 < 3 / 4 := by by_contra h; rw [bump_high (not_lt.1 h)] at hp; exact lt_irrefl _ hp
  have h1' : ⟪v k, u p⟫_ℝ = 0 := by rw [real_inner_comm]; exact h1
  have h2' : ⟪w l, u p⟫_ℝ = 0 := by rw [real_inner_comm]; exact h2
  -- a ray of `v` orthogonal to `w l` other than `v k` would be the ray `u p`
  have A : ∀ a, a ≠ k → ⟪v a, w l⟫_ℝ ≠ 0 := fun a ha e =>
    cv p a (by rw [real_inner_comm]; exact perp_unique hv (hv.1 k) (hw.1 l) (hu.1 p) (hv.2 ha) e (by linarith) h1' h2')
  have B : ∀ a, a ≠ l → ⟪v k, w a⟫_ℝ ≠ 0 := fun a ha e =>
    cw p a (by
      rw [real_inner_comm]
      exact perp_unique hw (hw.1 l) (hv.1 k) (hu.1 p) (hw.2 ha) (by rw [real_inner_comm]; exact e)
        (by rw [real_inner_comm]; linarith) h2' h1')
  have S : ∀ a a', ⟪v a, w a'⟫_ℝ ^ 2 = 1 → ∀ k', k' ≠ a → ⟪v k', w a'⟫_ℝ = 0 := by
    intro a a' h k' hk
    have s := sum_norm hv (hw.1 a') a
    rcases others hk with rfl | rfl
    · exact pow_eq_zero_iff (two_ne_zero) |>.1 (by nlinarith [sq_nonneg ⟪v (a + 1), w a'⟫_ℝ, sq_nonneg ⟪v (a + 2), w a'⟫_ℝ])
    · exact pow_eq_zero_iff (two_ne_zero) |>.1 (by nlinarith [sq_nonneg ⟪v (a + 1), w a'⟫_ℝ, sq_nonneg ⟪v (a + 2), w a'⟫_ℝ])
  have S' : ∀ a a', ⟪v a, w a'⟫_ℝ ^ 2 = 1 → ∀ k', k' ≠ a' → ⟪v a, w k'⟫_ℝ = 0 := by
    intro a a' h k' hk
    have s := sum_norm hw (hv.1 a) a'
    simp only [real_inner_comm (v a)] at s
    rcases others hk with rfl | rfl
    · exact pow_eq_zero_iff (two_ne_zero) |>.1 (by nlinarith [sq_nonneg ⟪v a, w (a' + 1)⟫_ℝ, sq_nonneg ⟪v a, w (a' + 2)⟫_ℝ])
    · exact pow_eq_zero_iff (two_ne_zero) |>.1 (by nlinarith [sq_nonneg ⟪v a, w (a' + 1)⟫_ℝ, sq_nonneg ⟪v a, w (a' + 2)⟫_ℝ])
  have dj : Disj v w := by
    intro a a' h
    by_cases e : a' = l
    · subst e
      by_cases e' : a = k
      · subst e'; linarith
      · have := S a a' h k (Ne.symm e'); rw [this] at z0; norm_num at z0
    · by_cases e' : a = k
      · subst e'; have := S' a a' h l (Ne.symm e); rw [this] at z0; norm_num at z0
      · exact A a e' (S' a a' h l (Ne.symm e))
  refine ⟨dj, fun a a' h => ?_⟩
  constructor
  · rintro rfl
    by_cases e : a' = l
    · subst e; rw [h] at z0; norm_num at z0
    · exact B a' e h
  · rintro rfl
    by_cases e : a = k
    · subst e; rw [h] at z0; norm_num at z0
    · exact A a e h

/-- The cost of the gaps carried by a pair of bases. -/
noncomputable def wc (u v : Fin 3 → E) : ℝ := ∑ k, ∑ l, if Carry u v k l then bump (⟪u k, v l⟫_ℝ ^ 2) else 0

omit hb in
lemma wc_disj {u v : Fin 3 → E} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) : wc u v ≤ 3 * (acc / 64) := by
  refine le_trans (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_) (bump_nine hu hv)
  split
  · exact le_rfl
  · exact bump_nonneg _

omit hb in
lemma wc_share {u v : Fin 3 → E} (h : ¬Disj u v) : wc u v = 0 :=
  Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ite_eq_right fun c => h c.1

omit hb in
/-- The cost of a pair of bases. -/
theorem pair_cost {u v : Fin 3 → E} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) :
    zc (fun θ => -Gf θ + eps) u v + zc (fun θ => -Gf θ + eps) v u + wc u v + (if Disj u v then 0 else 9 * (acc / 64)) ≤
      P0 + 2 * eps - 2 * J u v := by
  have e0 : 0 ≤ eps := by
    unfold eps; have := acc0; positivity
  have nn := numbers.2.1
  have jj := J_le hu hv
  have a0 := acc0
  by_cases h : Con u v
  · obtain ⟨p, q, h0⟩ := h.2
    have h0' : ⟪v q, u p⟫_ℝ = 0 := by rw [real_inner_comm]; exact h0
    obtain ⟨σ, hs⟩ : ∃ σ, Sup u v p σ q := by rcases sup_cases hu hv h h0 with s | s <;> exact ⟨_, s⟩
    obtain ⟨τ, ht⟩ : ∃ τ, Sup v u q τ p := by rcases sup_cases hv hu h.symm h0' with s | s <;> exact ⟨_, s⟩
    rw [zc_one _ hu hv hs, zc_one _ hv hu ht, ite_eq_left h.1]
    have m1 := mark_vec hu hv hs
    have m2 := mark_vec hv hu ht
    have c := contact_cost hu hv h0 (ix_ne p σ) (ix_ne q τ) m1.1.le m1.2.1.le m2.1.le m2.2.1.le (cos_ang hu hv hs)
      (by rw [cos_ang hv hu ht, real_inner_comm])
    have w : wc u v ≤ ∑ k, ∑ l, if k ≠ p ∧ l ≠ q then bump (⟪u k, v l⟫_ℝ ^ 2) else 0 := by
      refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
      split
      · next c => rw [ite_eq_left (c.2 p q h0)]
      · split
        · exact bump_nonneg _
        · exact le_rfl
    linarith
  · rw [zc_none _ h, zc_none _ fun h' => h h'.symm]
    split
    · have := wc_disj hu hv; linarith
    · next h' => rw [wc_share h']; linarith

end list

end TenRequired
