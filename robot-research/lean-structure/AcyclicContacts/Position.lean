import AcyclicContacts.Statement
import BalancedCuts.Basics

/-!
# The bases on two rays in logarithmic coordinates (056bp46, section 2)

`gram`: products of heights over the plane of `a`, `b`.  For a ray `p` at a right angle to `a` the slope is `(p·H)/(p·b)`, with `H = a × b`.  The slopes of the two free slots of a base on `a` have product `-|a|²`, and
a right angle between free slots prescribes the product of the slopes.  `position`: so there are positions `f`, `g` on a line such that contacts are at one fixed distance.
-/

open scoped Classical InnerProductSpace
open TriangleRules hiding cross
open BowTies BalancedCuts

namespace AcyclicContacts

variable {V : Type} {x : V → E} {a b : V} {X Y : Finset (Finset V)} {P Q : Finset V}

theorem gram (p v a b : E) : ⟪p, cross a b⟫_ℝ * ⟪v, cross a b⟫_ℝ =
    ⟪p, v⟫_ℝ * (⟪a, a⟫_ℝ * ⟪b, b⟫_ℝ - ⟪a, b⟫_ℝ ^ 2) - ⟪p, a⟫_ℝ * (⟪v, a⟫_ℝ * ⟪b, b⟫_ℝ - ⟪a, b⟫_ℝ * ⟪v, b⟫_ℝ) + ⟪p, b⟫_ℝ * (⟪v, a⟫_ℝ * ⟪a, b⟫_ℝ - ⟪a, a⟫_ℝ * ⟪v, b⟫_ℝ) := by
  simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp
  ring

/-! ### Bases -/

theorem IsBasis.orth (h : IsBasis x P) {u v : V} (hu : u ∈ P) (hv : v ∈ P) (n : u ≠ v) : Orth x u v := h.2 u hu v hv n

theorem IsBasis.slots (h : IsBasis x P) (ha : a ∈ P) : ∃ p q, p ≠ q ∧ p ≠ a ∧ q ≠ a ∧ P = {a, p, q} := by
  obtain ⟨p, q, pq, e⟩ := Finset.card_eq_two.1 (show (P.erase a).card = 2 by rw [Finset.card_erase_of_mem ha, h.1])
  have hp : p ∈ P.erase a := by rw [e]; simp
  have hq : q ∈ P.erase a := by rw [e]; simp
  exact ⟨p, q, pq, (Finset.mem_erase.1 hp).1, (Finset.mem_erase.1 hq).1, by rw [← e, Finset.insert_erase ha]⟩

/-- Two rays determine the base. -/
theorem two_common (hx : IsRays x) (h : IsBasis x P) (h' : IsBasis x Q) {u v : V} (n : u ≠ v) (h1 : u ∈ P) (h2 : v ∈ P) (h3 : u ∈ Q) (h4 : v ∈ Q) : P = Q := by
  have key : ∀ {P : Finset V}, IsBasis x P → u ∈ P → v ∈ P → ∃ w, Orth x w u ∧ Orth x w v ∧ P = {u, v, w} := fun {P} h h1 h2 => by
    obtain ⟨p, q, pq, pu, qu, e⟩ := h.slots h1
    have hp : p ∈ P := by rw [e]; simp
    have hq : q ∈ P := by rw [e]; simp
    rw [e] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with h2 | rfl | rfl
    · exact absurd h2.symm n
    · exact ⟨q, h.orth hq h1 qu, h.orth hq hp pq.symm, e⟩
    · exact ⟨p, h.orth hp h1 pu, h.orth hp hq pq, by rw [e, Finset.pair_comm]⟩
  obtain ⟨w, w1, w2, e⟩ := key h h1 h2
  obtain ⟨w', w1', w2', e'⟩ := key h' h3 h4
  rw [e, e', normal_unique hx n w1 w2 w1' w2']

/-- Disjoint bases have at most one right angle across. -/
theorem one_contact (hx : IsRays x) (h : IsBasis x P) (h' : IsBasis x Q) (d : Disjoint P Q) {u v u' v' : V} (h1 : u ∈ P) (h2 : v ∈ Q) (h3 : u' ∈ P) (h4 : v' ∈ Q) (o : Orth x u v) (o' : Orth x u' v') : u = u' ∧ v = v' := by
  have ne : ∀ {p q}, p ∈ P → q ∈ Q → p ≠ q := fun hp hq e => Finset.disjoint_left.1 d hp (e ▸ hq)
  -- one ray against two of the other base
  have one : ∀ {P Q : Finset V}, IsBasis x P → IsBasis x Q → Disjoint P Q → ∀ {u v v'}, u ∈ P → v ∈ Q → v' ∈ Q → Orth x u v → Orth x u v' → v = v' := fun {P Q} h h' d {u v v'} h1 h2 h4 o o' => by
    by_contra n
    obtain ⟨p, q, pq, pv, qv, e⟩ := h'.slots h2
    have hp : p ∈ Q := by rw [e]; simp
    have hq : q ∈ Q := by rw [e]; simp
    obtain ⟨w, hw, w1, w2⟩ : ∃ w ∈ Q, Orth x w v ∧ Orth x w v' := by
      rw [e] at h4; simp only [Finset.mem_insert, Finset.mem_singleton] at h4
      rcases h4 with k | rfl | rfl
      · exact absurd k.symm n
      · exact ⟨q, hq, h'.orth hq h2 qv, h'.orth hq hp pq.symm⟩
      · exact ⟨p, hp, h'.orth hp h2 pv, h'.orth hp hq pq⟩
    exact Finset.disjoint_left.1 d h1 (normal_unique hx n o o' w1 w2 ▸ hw)
  by_cases k : u = u'
  · subst k; exact ⟨rfl, one h h' d h1 h2 h4 o o'⟩
  · by_cases k' : v = v'
    · subst k'; exact absurd (one h' h d.symm h2 h1 h3 (orth_symm o) (orth_symm o')) k
    · exact (no_ring_of_four hx (a := u) (b := v) (c := v') (d := u') (ne h1 h4) (ne h3 h2).symm o (h'.orth h2 h4 k') (orth_symm o') (h.orth h3 h1 (Ne.symm k))).elim

/-! ### Slopes -/

/-- The slope of `p` for bases on `a`. -/
noncomputable def slope (x : V → E) (a b p : V) : ℝ := ⟪x p, cross (x a) (x b)⟫_ℝ / ⟪x p, x b⟫_ℝ

theorem self_pos (hx : IsRays x) (a : V) : 0 < ⟪x a, x a⟫_ℝ := real_inner_self_pos.2 (hx.ne_zero a)

theorem det_pos (hx : IsRays x) (ab : a ≠ b) : 0 < ⟪x a, x a⟫_ℝ * ⟪x b, x b⟫_ℝ - ⟪x a, x b⟫_ℝ ^ 2 := by
  have h := self_pos hx a
  have k : x b - (⟪x a, x b⟫_ℝ / ⟪x a, x a⟫_ℝ) • x a ≠ 0 := fun e => hx.not_parallel a b ab _ (sub_eq_zero.1 e)
  have := real_inner_self_pos.2 k
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left, real_inner_comm (x b) (x a)] at this
  simp only [conj_trivial] at this
  have e : ⟪x a, x a⟫_ℝ * (⟪x b, x b⟫_ℝ - ⟪x a, x b⟫_ℝ / ⟪x a, x a⟫_ℝ * ⟪x a, x b⟫_ℝ - (⟪x a, x b⟫_ℝ / ⟪x a, x a⟫_ℝ * ⟪x a, x b⟫_ℝ - ⟪x a, x b⟫_ℝ / ⟪x a, x a⟫_ℝ * (⟪x a, x b⟫_ℝ / ⟪x a, x a⟫_ℝ * ⟪x a, x a⟫_ℝ))) =
      ⟪x a, x a⟫_ℝ * ⟪x b, x b⟫_ℝ - ⟪x a, x b⟫_ℝ ^ 2 := by field_simp; ring
  rw [← e]
  rw [real_inner_comm (x a) (x b)] at this
  exact mul_pos h this

theorem slope_mul {p q : V} (pa : Orth x p a) (qa : Orth x q a) (pq : Orth x p q) (pb : ¬Orth x p b) (qb : ¬Orth x q b) : slope x a b p * slope x a b q = -⟪x a, x a⟫_ℝ := by
  unfold Orth at *
  have g := gram (x p) (x q) (x a) (x b)
  rw [pa, qa, pq] at g
  rw [slope, slope, div_mul_div_comm, g]; field_simp; ring

theorem slope_contact {p v : V} (pa : Orth x p a) (vb : Orth x v b) (pv : Orth x p v) (pb : ¬Orth x p b) (va : ¬Orth x v a) : slope x a b p * slope x b a v = -⟪x a, x b⟫_ℝ := by
  unfold Orth at *
  have g := gram (x p) (x v) (x a) (x b)
  have e : ⟪x v, cross (x b) (x a)⟫_ℝ = -⟪x v, cross (x a) (x b)⟫_ℝ := by
    simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; simp; ring
  rw [pa, vb, pv] at g
  rw [slope, slope, div_mul_div_comm, e, mul_neg, g]; field_simp; ring

theorem slope_inj (hx : IsRays x) (ab : a ≠ b) {p q : V} (pa : Orth x p a) (qa : Orth x q a) (pb : ¬Orth x p b) (qb : ¬Orth x q b) (e : slope x a b p = slope x a b q) : p = q := by
  unfold Orth at *
  by_contra n
  rw [slope, slope, div_eq_div_iff pb qb] at e
  have w0 : ⟪x q, x b⟫_ℝ • x p - ⟪x p, x b⟫_ℝ • x q = 0 := by
    have g := gram (⟪x q, x b⟫_ℝ • x p - ⟪x p, x b⟫_ℝ • x q) (⟪x q, x b⟫_ℝ • x p - ⟪x p, x b⟫_ℝ • x q) (x a) (x b)
    have h1 : ⟪⟪x q, x b⟫_ℝ • x p - ⟪x p, x b⟫_ℝ • x q, cross (x a) (x b)⟫_ℝ = 0 := by rw [inner_sub_left, inner_smul_left, inner_smul_left]; simp only [conj_trivial]; linarith
    have h2 : ⟪⟪x q, x b⟫_ℝ • x p - ⟪x p, x b⟫_ℝ • x q, x a⟫_ℝ = 0 := by rw [inner_sub_left, inner_smul_left, inner_smul_left, pa, qa]; simp
    have h3 : ⟪⟪x q, x b⟫_ℝ • x p - ⟪x p, x b⟫_ℝ • x q, x b⟫_ℝ = 0 := by rw [inner_sub_left, inner_smul_left, inner_smul_left]; simp only [conj_trivial]; ring
    rw [h1, h2, h3] at g
    have : ⟪⟪x q, x b⟫_ℝ • x p - ⟪x p, x b⟫_ℝ • x q, ⟪x q, x b⟫_ℝ • x p - ⟪x p, x b⟫_ℝ • x q⟫_ℝ = 0 := by
      have d := det_pos hx ab
      have : ⟪⟪x q, x b⟫_ℝ • x p - ⟪x p, x b⟫_ℝ • x q, ⟪x q, x b⟫_ℝ • x p - ⟪x p, x b⟫_ℝ • x q⟫_ℝ * (⟪x a, x a⟫_ℝ * ⟪x b, x b⟫_ℝ - ⟪x a, x b⟫_ℝ ^ 2) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right d.ne'
    exact inner_self_eq_zero.1 this
  refine hx.not_parallel p q n (⟪x q, x b⟫_ℝ / ⟪x p, x b⟫_ℝ) ?_
  rw [div_eq_inv_mul, mul_smul, sub_eq_zero.1 w0, smul_smul, inv_mul_cancel₀ pb, one_smul]

/-- **One side.**  For `k ≠ 0` each ordinary base on `a` has one free slot whose slope has the sign of `k`. -/
theorem side (hx : IsRays x) (hP : IsBasis x P) (ha : a ∈ P) (ord : ¬∃ h ∈ P, Orth x h b) {k : ℝ} (k0 : k ≠ 0) :
    ∃ p ∈ P, p ≠ a ∧ 0 < slope x a b p * k ∧ ∀ q ∈ P, q ≠ a → q ≠ p → slope x a b p * slope x a b q = -⟪x a, x a⟫_ℝ := by
  obtain ⟨p, q, pq, pa, qa, e⟩ := hP.slots ha
  have hp : p ∈ P := by rw [e]; simp
  have hq : q ∈ P := by rw [e]; simp
  have ob : ∀ {h}, h ∈ P → ¬Orth x h b := fun hh o => ord ⟨_, hh, o⟩
  have m := slope_mul (b := b) (hP.orth hp ha pa) (hP.orth hq ha qa) (hP.orth hp hq pq) (ob hp) (ob hq)
  have s := self_pos hx a
  have other : ∀ r ∈ P, r ≠ a → r = p ∨ r = q := fun r hr ra => by rw [e] at hr; simpa [ra] using hr
  have neg : slope x a b p * k * (slope x a b q * k) < 0 := by
    have : slope x a b p * k * (slope x a b q * k) = -(⟪x a, x a⟫_ℝ * k ^ 2) := by rw [← neg_mul, ← m]; ring
    rw [this]; have := pow_pos (abs_pos.2 k0) 2; rw [sq_abs] at this; nlinarith [mul_pos s this]
  by_cases h : 0 < slope x a b p * k
  · exact ⟨p, hp, pa, h, fun r hr ra rp => by rw [(other r hr ra).resolve_left rp, m]⟩
  · refine ⟨q, hq, qa, by by_contra h'; push Not at h h'; exact absurd (mul_nonneg_of_nonpos_of_nonpos h h') (not_le.2 neg), fun r hr ra rq => by rw [(other r hr ra).resolve_right rq, mul_comm, m]⟩

/-- The ordinary bases. -/
theorem mem_ordinary {b : V} : P ∈ X \ exceptional x b X ↔ P ∈ X ∧ ¬∃ h ∈ P, Orth x h b := by
  rw [Finset.mem_sdiff, exceptional, Finset.mem_filter]
  exact ⟨fun h => ⟨h.1, fun k => h.2 ⟨h.1, k⟩⟩, fun h => ⟨h.1, fun k => h.2 k.2⟩⟩

theorem TwoStars.symm (h : TwoStars x a b X Y) : TwoStars x b a Y X := ⟨h.rays, h.ne.symm, fun o => h.oblique (orth_symm o), h.right, h.left⟩

/-- **Positions**: contacts of ordinary bases are at one fixed distance. -/
theorem position (h : TwoStars x a b X Y) : ∃ (f g : Finset V → ℝ) (d : ℝ), 0 < d ∧ Set.InjOn f (X \ exceptional x b X : Finset (Finset V)) ∧ Set.InjOn g (Y \ exceptional x a Y : Finset (Finset V)) ∧
    ∀ P ∈ X \ exceptional x b X, ∀ Q ∈ Y \ exceptional x a Y, Contact x P Q → g Q = f P + d ∨ g Q = f P - d := by
  have hx := h.rays
  haveI : Nonempty V := ⟨a⟩
  set κ : ℝ := -⟪x a, x b⟫_ℝ with hκ
  have κ0 : κ ≠ 0 := neg_ne_zero.2 h.oblique
  have s1 := fun P (hP : P ∈ X \ exceptional x b X) => side hx (h.left P (mem_ordinary.1 hP).1).1 (h.left P (mem_ordinary.1 hP).1).2 (mem_ordinary.1 hP).2 one_ne_zero
  have s2 := fun Q (hQ : Q ∈ Y \ exceptional x a Y) => side hx (h.right Q (mem_ordinary.1 hQ).1).1 (h.right Q (mem_ordinary.1 hQ).1).2 (mem_ordinary.1 hQ).2 κ0
  choose! p p1 p2 p3 p4 using s1
  choose! v v1 v2 v3 v4 using s2
  have A := self_pos hx a; have B := self_pos hx b
  have D := det_pos hx h.ne
  have κ2 : κ ^ 2 < ⟪x a, x a⟫_ℝ * ⟪x b, x b⟫_ℝ := by rw [hκ, neg_sq]; linarith
  have ka := abs_pos.2 κ0
  have L : Real.log |κ| < Real.log (⟪x a, x a⟫_ℝ * ⟪x b, x b⟫_ℝ / |κ|) := Real.log_lt_log ka (by rw [lt_div_iff₀ ka, ← sq, sq_abs]; exact κ2)
  set α := Real.log |κ|
  set β := Real.log (⟪x a, x a⟫_ℝ * ⟪x b, x b⟫_ℝ / |κ|)
  have pp : ∀ P ∈ X \ exceptional x b X, 0 < slope x a b (p P) := fun P hP => by simpa using p3 P hP
  refine ⟨fun P => Real.log (slope x a b (p P)), fun Q => (α + β) / 2 - Real.log |slope x b a (v Q)|, (β - α) / 2, by linarith, ?_, ?_, ?_⟩
  · intro P hP P' hP' e
    have hP : P ∈ X \ exceptional x b X := hP
    have hP' : P' ∈ X \ exceptional x b X := hP'
    obtain ⟨m, o⟩ := mem_ordinary.1 hP; obtain ⟨m', o'⟩ := mem_ordinary.1 hP'
    have e := Real.log_injOn_pos (pp P hP) (pp P' hP') e
    have q := slope_inj hx h.ne ((h.left P m).1.orth (p1 P hP) (h.left P m).2 (p2 P hP)) ((h.left P' m').1.orth (p1 P' hP') (h.left P' m').2 (p2 P' hP')) (fun k => o ⟨_, p1 P hP, k⟩) (fun k => o' ⟨_, p1 P' hP', k⟩) e
    exact two_common hx (h.left P m).1 (h.left P' m').1 (p2 P hP) (p1 P hP) (h.left P m).2 (q ▸ p1 P' hP') (h.left P' m').2
  · intro Q hQ Q' hQ' e
    have hQ : Q ∈ Y \ exceptional x a Y := hQ
    have hQ' : Q' ∈ Y \ exceptional x a Y := hQ'
    obtain ⟨m, o⟩ := mem_ordinary.1 hQ; obtain ⟨m', o'⟩ := mem_ordinary.1 hQ'
    have z := v3 Q hQ; have z' := v3 Q' hQ'
    have n0 : slope x b a (v Q) ≠ 0 := fun k => by rw [k, zero_mul] at z; exact lt_irrefl _ z
    have n0' : slope x b a (v Q') ≠ 0 := fun k => by rw [k, zero_mul] at z'; exact lt_irrefl _ z'
    have e : |slope x b a (v Q)| = |slope x b a (v Q')| := Real.log_injOn_pos (abs_pos.2 n0) (abs_pos.2 n0') (by simp only at e; linarith)
    have e : slope x b a (v Q) = slope x b a (v Q') := by
      rcases abs_eq_abs.1 e with e | e
      · exact e
      · rw [e] at z; nlinarith
    have q := slope_inj hx h.ne.symm ((h.right Q m).1.orth (v1 Q hQ) (h.right Q m).2 (v2 Q hQ)) ((h.right Q' m').1.orth (v1 Q' hQ') (h.right Q' m').2 (v2 Q' hQ')) (fun k => o ⟨_, v1 Q hQ, k⟩) (fun k => o' ⟨_, v1 Q' hQ', k⟩) e
    exact two_common hx (h.right Q m).1 (h.right Q' m').1 (v2 Q hQ) (v1 Q hQ) (h.right Q m).2 (q ▸ v1 Q' hQ') (h.right Q' m').2
  · rintro P hP Q hQ ⟨-, r, hr, w, hw, o⟩
    obtain ⟨m, op⟩ := mem_ordinary.1 hP; obtain ⟨m', oq⟩ := mem_ordinary.1 hQ
    have ra : r ≠ a := by rintro rfl; exact oq ⟨w, hw, orth_symm o⟩
    have wb : w ≠ b := by rintro rfl; exact op ⟨r, hr, o⟩
    have c := slope_contact ((h.left P m).1.orth hr (h.left P m).2 ra) ((h.right Q m').1.orth hw (h.right Q m').2 wb) o (fun k => op ⟨r, hr, k⟩) (fun k => oq ⟨w, hw, k⟩)
    rw [← hκ] at c
    have s := pp P hP; have s' := v3 Q hQ
    have t0 : slope x b a (v Q) ≠ 0 := fun k => by rw [k, zero_mul] at s'; exact lt_irrefl _ s'
    have mk : slope x a b (p P) * |slope x b a (v Q)| = |slope x a b (p P) * slope x b a (v Q)| := by rw [abs_mul, abs_of_pos s]
    by_cases k : r = p P
    · by_cases k' : w = v Q
      · rw [k, k'] at c
        left
        have : Real.log (slope x a b (p P)) + Real.log |slope x b a (v Q)| = α := by rw [← Real.log_mul s.ne' (abs_pos.2 t0).ne', mk, c]
        simp only; linarith
      · have q := v4 Q hQ w hw wb k'
        rw [k] at c
        exfalso
        have : slope x a b (p P) * (slope x b a (v Q) * slope x b a w) = κ * slope x b a (v Q) := by rw [← c]; ring
        rw [q] at this; nlinarith [mul_pos s B]
    · have q := p4 P hP r hr ra k
      by_cases k' : w = v Q
      · rw [k'] at c
        exfalso
        have : slope x a b (p P) * slope x a b r * (slope x b a (v Q) * slope x b a (v Q)) = slope x a b (p P) * (slope x b a (v Q) * κ) := by rw [← c]; ring
        rw [q] at this; nlinarith [mul_pos s s', mul_pos A (mul_self_pos.2 t0)]
      · have q' := v4 Q hQ w hw wb k'
        right
        have e : slope x a b (p P) * slope x b a (v Q) * κ = ⟪x a, x a⟫_ℝ * ⟪x b, x b⟫_ℝ := by
          rw [← c]; linear_combination (slope x b a (v Q) * slope x b a w) * q - ⟪x a, x a⟫_ℝ * q'
        have : Real.log (slope x a b (p P)) + Real.log |slope x b a (v Q)| = β := by
          rw [← Real.log_mul s.ne' (abs_pos.2 t0).ne', mk]
          congr 1
          rw [eq_div_iff ka.ne', ← abs_mul, e, abs_of_pos (mul_pos A B)]
        simp only; linarith

end AcyclicContacts
