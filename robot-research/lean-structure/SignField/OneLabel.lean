import SignField.Zero

/-! # If one label is zero: assembly (math-model 049l, section 3) -/

open scoped InnerProductSpace
open TriangleRules LinearRelations CosineField

namespace SignField

variable {V : Type} {x : V → E} {S : Set V} {K L : Subfield ℝ}

theorem t_rot (a b c : V) : t x a b c = t x b c a := by rw [t, t]; ring

theorem t_flip (a b c : V) : t x a b c = t x b a c := by rw [t, t, g_comm a b, g_comm b c, g_comm c a]; ring

theorem t_right (a b c : V) : t x a b c = t x a c b := by rw [t_rot, t_flip, ← t_rot]

/-- **The four labels of four rays have sum zero**, equal rays allowed. -/
theorem Selection.fourth (h : Selection x S) (hL : partField x S ≤ L) {a b c d : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (h1 : t x a b c * t x a b d ∈ L)
    (h2 : t x a c d ∈ L) : t x b c d ∈ L := by
  have n1 := h.t_ne ha hb hc; have n2 := h.t_ne ha hb hd; have n3 := h.t_ne ha hc hd
  have m : t x a b c * t x a b d * t x a c d * t x b c d ∈ L := by
    rw [show t x a b c * t x a b d * t x a c d * t x b c d = g x a b ^ 2 * g x a c ^ 2 * g x a d ^ 2 * g x b c ^ 2 * g x b d ^ 2 * g x c d ^ 2 by
      rw [t, t, t, t, g_comm c a, g_comm d a, g_comm d b]; ring]
    exact L.mul_mem (L.mul_mem (L.mul_mem (L.mul_mem (L.mul_mem (g_mem hL ha hb) (g_mem hL ha hc)) (g_mem hL ha hd)) (g_mem hL hb hc)) (g_mem hL hb hd)) (g_mem hL hc hd)
  have := L.div_mem m (L.mul_mem h1 h2)
  rwa [mul_div_cancel_left₀ _ (mul_ne_zero (mul_ne_zero n1 n2) n3)] at this

/-- Two products outside the field in one class: from `t t' ∈ L` and `t' t'' ∈ L`. -/
theorem trans_mem {p q r : ℝ} (q0 : q ≠ 0) (q2 : q ^ 2 ∈ L) (h1 : p * q ∈ L) (h2 : q * r ∈ L) : p * r ∈ L := by
  have := L.div_mem (L.mul_mem h1 h2) q2
  rwa [show p * q * (q * r) / q ^ 2 = p * r by field_simp] at this

/-! ### An independent triangle with label zero -/

theorem exists_perp (p q : E) : ∃ n : E, n ≠ 0 ∧ ⟪n, p⟫_ℝ = 0 ∧ ⟪n, q⟫_ℝ = 0 := by
  have dep : ¬LinearIndependent ℝ ![(!₂[p 0, q 0] : EuclideanSpace ℝ (Fin 2)), !₂[p 1, q 1], !₂[p 2, q 2]] := fun c => by
    have := c.fintype_card_le_finrank
    simp at this
  rw [Fintype.not_linearIndependent_iff] at dep
  obtain ⟨c, hc, i, hi⟩ := dep
  rw [Fin.sum_univ_three] at hc
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hc
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hc
  simp at h0 h1
  refine ⟨!₂[c 0, c 1, c 2], fun e => hi ?_, ?_, ?_⟩
  · have := congrArg (fun v : E => v i) e
    fin_cases i <;> simpa using this
  · simp only [PiLp.inner_apply, Fin.sum_univ_three]; simp; linear_combination h0
  · simp only [PiLp.inner_apply, Fin.sum_univ_three]; simp; linear_combination h1

/-- Three vectors at a right angle to one direction are dependent. -/
theorem not_indep_of_perp {n : E} (n0 : n ≠ 0) {y : Fin 3 → E} (h : ∀ m, ⟪n, y m⟫_ℝ = 0) : ¬LinearIndependent ℝ y := fun li => by
  let β := basisOfLinearIndependentOfCardEqFinrank li (by simp)
  exact n0 (ext_dots β fun m => by simp [β, h m])

theorem indep_of_perp {n p q r : E} (hp : p ≠ 0) (hpq : ∀ s : ℝ, q ≠ s • p) (h1 : ⟪n, p⟫_ℝ = 0) (h2 : ⟪n, q⟫_ℝ = 0) (h3 : ⟪n, r⟫_ℝ ≠ 0) : LinearIndependent ℝ ![p, q, r] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_three] at hc
  change c 0 • p + c 1 • q + c 2 • r = 0 at hc
  have c2 : c 2 = 0 := by
    have := congrArg (fun v => ⟪n, v⟫_ℝ) hc
    simp only [inner_add_right, real_inner_smul_right, h1, h2, inner_zero_right, mul_zero, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_right h3
  rw [c2, zero_smul, add_zero] at hc
  have c1 : c 1 = 0 := by
    by_contra c1
    refine hpq (-(c 1)⁻¹ * c 0) ?_
    have : c 1 • q = -(c 0 • p) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hc
    rw [← one_smul ℝ q, ← inv_mul_cancel₀ c1, ← smul_smul, this, smul_neg, smul_smul, neg_mul, neg_smul]
  rw [c1, zero_smul, add_zero] at hc
  have c0 := (smul_eq_zero.1 hc).resolve_right hp
  intro m; fin_cases m <;> assumption

theorem Selection.indep_iff (h : Selection x S) {i : Fin 3 → V} (hi : ∀ m, i m ∈ S) : LinearIndependent ℝ (fun m => x (i m)) →
    LinearIndependent ℝ (fun m => ‖x (i m)‖⁻¹ • x (i m)) := fun li =>
  li.units_smul (fun m => Units.mk0 _ (inv_ne_zero (h.norm (hi m))))

/-- Labels that are not zero belong to three different rays. -/
theorem Selection.distinct (h : Selection x S) (hL : partField x S ≤ L) {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (n : t x a b c ∉ L) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have d : ∀ a b, a ∈ S → b ∈ S → t x a a b ∈ L := fun a b ha hb => by rw [t, h.g_self ha, one_mul, g_comm b a, ← pow_two]; exact g_mem hL ha hb
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; exact n (d _ _ ha hc)
  · rintro rfl; exact n (by rw [t_right]; exact d _ _ ha hb)
  · rintro rfl; exact n (by rw [t_rot]; exact d _ _ hb ha)

/-- A zero label gives one on an independent triangle, or all labels are zero. -/
theorem Selection.independent_zero (h : Selection x S) (hL : partField x S ≤ L) (hz : ZeroLabel L x S) :
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, t x a b c ∈ L) ∨ ∃ i : Fin 3 → V, (∀ m, i m ∈ S) ∧ LinearIndependent ℝ (fun m => ‖x (i m)‖⁻¹ • x (i m)) ∧ t x (i 0) (i 1) (i 2) ∈ L := by
  obtain ⟨i, hi, j, hj, k, hk, ij, ik, jk, ht⟩ := hz
  rw [tri_eq] at ht
  obtain ⟨n, n0, ni, nj⟩ := exists_perp (x i) (x j)
  have mk : ∀ {a b c : V}, a ∈ S → b ∈ S → c ∈ S → a ≠ b → ⟪n, x a⟫_ℝ = 0 → ⟪n, x b⟫_ℝ = 0 → ⟪n, x c⟫_ℝ ≠ 0 → t x a b c ∈ L →
      ∃ i : Fin 3 → V, (∀ m, i m ∈ S) ∧ LinearIndependent ℝ (fun m => ‖x (i m)‖⁻¹ • x (i m)) ∧ t x (i 0) (i 1) (i 2) ∈ L := fun {a b c} ha hb hc ab na nb nc htt => by
    have mem : ∀ m, ![a, b, c] m ∈ S := fun m => by fin_cases m <;> assumption
    refine ⟨![a, b, c], mem, h.indep_iff mem ?_, htt⟩
    have := indep_of_perp (h.ne_zero a ha) (h.lines a ha b hb ab) na nb nc
    convert this using 1
    ext m; fin_cases m <;> rfl
  by_cases nk : ⟪n, x k⟫_ℝ = 0
  · by_cases all : ∀ l ∈ S, ⟪n, x l⟫_ℝ = 0
    · left
      intro a ha b hb c hc
      by_contra nt
      have mem : ∀ m, ![a, b, c] m ∈ S := fun m => by fin_cases m <;> assumption
      refine not_indep_of_perp n0 (fun m => ?_) (h.indep hL mem nt)
      rw [real_inner_smul_right, all _ (mem m), mul_zero]
    · push Not at all
      obtain ⟨l, hl, nl⟩ := all
      right
      have il : i ≠ l := by rintro rfl; exact nl ni
      have jl : j ≠ l := by rintro rfl; exact nl nj
      have kl : k ≠ l := by rintro rfl; exact nl nk
      have q := h.four hL hi hj hk hl ij ik il jk jl kl
      have eA : g x i j * g x i k * g x j k = t x i j k := by rw [t, g_comm k i]; ring
      have eB : g x i j * g x i l * g x j l = t x i j l := by rw [t, g_comm l i]; ring
      have eC : g x i k * g x i l * g x k l = t x i k l := by rw [t, g_comm l i]; ring
      have p := q.pairs
      rw [eA, eB, eC, (cl_eq_one (h.t_ne hi hj hk)).2 ht] at p
      have eD : g x j k * g x j l * g x k l = t x j k l := by rw [t, g_comm l j]; ring
      rw [eD] at p
      rcases p with p | p | p
      · exact mk hi hj hl ij ni nj nl ((cl_eq_one (h.t_ne hi hj hl)).1 p.1.symm)
      · exact mk hi hk hl ik ni nk nl ((cl_eq_one (h.t_ne hi hk hl)).1 p.1.symm)
      · exact mk hj hk hl jk nj nk nl ((cl_eq_one (h.t_ne hj hk hl)).1 p.1.symm)
  · right; exact mk hi hj hk ij ni nj nk ht

/-! ### At most one class -/

theorem two_others : ∀ a : Fin 3, ∃ j k : Fin 3, a ≠ j ∧ a ≠ k ∧ j ≠ k := by decide

theorem third_other : ∀ a b : Fin 3, ∃ k : Fin 3, a ≠ k ∧ b ≠ k := by decide

section Triple
variable {i : Fin 3 → V} {β : Module.Basis (Fin 3) ℝ E}

/-- For every ray of `S` one of the three triangles with two of the given rays has label zero, if the triangle of these has. -/
theorem Selection.type (h : Selection x S) (hL : partField x S ≤ L) (hi : ∀ m, i m ∈ S) (inj : Function.Injective i) (ht : t x (i 0) (i 1) (i 2) ∈ L) {p : V} (hp : p ∈ S) :
    ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ t x p (i b) (i c) ∈ L := by
  have ins := h.inside hL hi ht
  by_cases e : ∃ m, p = i m
  · obtain ⟨m, rfl⟩ := e
    exact ⟨0, 1, 2, by decide, by decide, by decide, ins m 1 2⟩
  push Not at e
  have q := h.four hL hp (hi 0) (hi 1) (hi 2) (e 0) (e 1) (e 2) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
  have eA : g x p (i 0) * g x p (i 1) * g x (i 0) (i 1) = t x p (i 0) (i 1) := by rw [t, g_comm (i 1) p]; ring
  have eB : g x p (i 0) * g x p (i 2) * g x (i 0) (i 2) = t x p (i 0) (i 2) := by rw [t, g_comm (i 2) p]; ring
  have eC : g x p (i 1) * g x p (i 2) * g x (i 1) (i 2) = t x p (i 1) (i 2) := by rw [t, g_comm (i 2) p]; ring
  have eD : g x (i 0) (i 1) * g x (i 0) (i 2) * g x (i 1) (i 2) = t x (i 0) (i 1) (i 2) := by rw [t, g_comm (i 2) (i 0)]; ring
  have k := q.pairs
  rw [eA, eB, eC, eD, (cl_eq_one (h.t_ne (hi 0) (hi 1) (hi 2))).2 ht] at k
  rcases k with k | k | k
  · exact ⟨0, 1, 2, by decide, by decide, by decide, (cl_eq_one (h.t_ne hp (hi 1) (hi 2))).1 k.2⟩
  · exact ⟨1, 0, 2, by decide, by decide, by decide, (cl_eq_one (h.t_ne hp (hi 0) (hi 2))).1 k.2⟩
  · exact ⟨2, 0, 1, by decide, by decide, by decide, (cl_eq_one (h.t_ne hp (hi 0) (hi 1))).1 k.1⟩

/-- `p` has its label (not zero) at the ray `i a`: the triangle with the two others has label zero, those with `i a` have not. -/
def Odd (L : Subfield ℝ) (x : V → E) (i : Fin 3 → V) (p : V) (a : Fin 3) : Prop :=
  (∀ b c, b ≠ a → c ≠ a → t x p (i b) (i c) ∈ L) ∧ ∀ b, b ≠ a → t x p (i a) (i b) ∉ L

theorem Selection.all_or_odd (h : Selection x S) (hL : partField x S ≤ L) (hi : ∀ m, i m ∈ S) (inj : Function.Injective i) (ht : t x (i 0) (i 1) (i 2) ∈ L) {p : V} (hp : p ∈ S) :
    (∀ m n, t x p (i m) (i n) ∈ L) ∨ ∃ a, Odd L x i p a := by
  have ins := h.inside hL hi ht
  obtain ⟨a, b, c, ab, ac, bc, hbc⟩ := h.type hL hi inj ht hp
  have dg : ∀ m, t x p (i m) (i m) ∈ L := fun m => by
    by_contra n; exact (h.distinct hL hp (hi m) (hi m) n).2.2 rfl
  have tri3 : ∀ m : Fin 3, m = a ∨ m = b ∨ m = c := fun m => by omega
  have move : ∀ {b c : Fin 3}, t x p (i b) (i c) ∈ L → t x p (i a) (i b) ∈ L → t x p (i a) (i c) ∈ L := fun {b c} h1 h2 => by
    have := h.fourth hL (a := i b) (b := p) (c := i a) (d := i c) (hi b) hp (hi a) (hi c)
      (L.mul_mem (by rw [t_rot]; exact h2) (by rw [t_flip]; exact h1)) (ins b a c)
    exact this
  have hcb : t x p (i c) (i b) ∈ L := by rw [t_right]; exact hbc
  by_cases k : t x p (i a) (i b) ∈ L
  · left
    have k2 := move hbc k
    have sy : ∀ {m n}, t x p (i m) (i n) ∈ L → t x p (i n) (i m) ∈ L := fun hh => by rw [t_right]; exact hh
    intro m n
    rcases tri3 m with rfl | rfl | rfl <;> rcases tri3 n with rfl | rfl | rfl <;> first | exact dg _ | assumption | exact sy (by assumption)
  · right
    refine ⟨a, fun m n hm hn => ?_, fun m hm => ?_⟩
    · rcases (tri3 m).resolve_left hm with rfl | rfl <;> rcases (tri3 n).resolve_left hn with rfl | rfl <;> first | exact dg _ | assumption
    · rcases (tri3 m).resolve_left hm with rfl | rfl
      · exact k
      · exact fun k' => k (move hcb k')

theorem Odd.same (h : Selection x S) (hL : partField x S ≤ L) (hi : ∀ m, i m ∈ S) (ht : t x (i 0) (i 1) (i 2) ∈ L) {p : V} (hp : p ∈ S) {a b c : Fin 3} (o : Odd L x i p a)
    (hb : b ≠ a) (hc : c ≠ a) : t x p (i a) (i b) * t x p (i a) (i c) ∈ L := by
  have ins := h.inside hL hi ht
  have n := h.t_ne hp (hi b) (hi c); have n' := h.t_ne (hi a) (hi b) (hi c)
  have m : t x p (i a) (i b) * t x p (i a) (i c) * (t x p (i b) (i c) * t x (i a) (i b) (i c)) ∈ L := by
    rw [show t x p (i a) (i b) * t x p (i a) (i c) * (t x p (i b) (i c) * t x (i a) (i b) (i c)) = g x p (i a) ^ 2 * g x p (i b) ^ 2 * g x p (i c) ^ 2 * g x (i a) (i b) ^ 2 *
        g x (i a) (i c) ^ 2 * g x (i b) (i c) ^ 2 by rw [t, t, t, t, g_comm (i b) p, g_comm (i c) p, g_comm (i c) (i a)]; ring]
    exact L.mul_mem (L.mul_mem (L.mul_mem (L.mul_mem (L.mul_mem (g_mem hL hp (hi a)) (g_mem hL hp (hi b))) (g_mem hL hp (hi c))) (g_mem hL (hi a) (hi b))) (g_mem hL (hi a) (hi c)))
      (g_mem hL (hi b) (hi c))
  have := L.div_mem m (L.mul_mem (o.1 b c hb hc) (ins a b c))
  rwa [mul_div_cancel_right₀ _ (mul_ne_zero n n')] at this

/-- **Two rays with labels that are not zero have the same label.** -/
theorem Odd.agree (h : Selection x S) (hL : partField x S ≤ L) (hi : ∀ m, i m ∈ S) (li : LinearIndependent ℝ (fun m => ‖x (i m)‖⁻¹ • x (i m))) (ht : t x (i 0) (i 1) (i 2) ∈ L)
    {p q : V} (hp : p ∈ S) (hq : q ∈ S) {a a' : Fin 3} (o : Odd L x i p a) (o' : Odd L x i q a') {b b' : Fin 3} (hb : b ≠ a) (hb' : b' ≠ a') :
    t x p (i a) (i b) * t x q (i a') (i b') ∈ L := by
  have ins := h.inside hL hi ht
  obtain ⟨β, hβ⟩ := h.basis hi li
  have hG := h.gramIn hL hi hβ ht
  have g0 : ∀ m, g x (i m) (i 0) ≠ 0 := fun m => h.g_ne (hi m) (hi 0)
  have ob : ∀ m n, ⟪β m, β n⟫_ℝ ≠ 0 := fun m n => by
    rw [hβ m, real_inner_smul_left, dot_basis hβ]
    exact mul_ne_zero (inv_ne_zero (g0 m)) (div_ne_zero (h.g_ne (hi m) (hi n)) (g0 n))
  -- the representative with inner product 1 with `β k`
  let X : V → Fin 3 → E := fun p k => (⟪‖x p‖⁻¹ • x p, β k⟫_ℝ)⁻¹ • ‖x p‖⁻¹ • x p
  have dn : ∀ p ∈ S, ∀ k, ⟪‖x p‖⁻¹ • x p, β k⟫_ℝ ≠ 0 := fun p hp k => by rw [dot_basis hβ]; exact div_ne_zero (h.g_ne hp (hi k)) (g0 k)
  have dL : ∀ p ∈ S, ∀ k, ⟪‖x p‖⁻¹ • x p, β k⟫_ℝ ^ 2 ∈ L := fun p hp k => by
    rw [dot_basis hβ, div_pow]; exact L.div_mem (g_mem hL hp (hi k)) (g_mem hL (hi k) (hi 0))
  have X1 : ∀ p ∈ S, ∀ k, ⟪X p k, β k⟫_ℝ = 1 := fun p hp k => by
    simp only [X]; rw [real_inner_smul_left, inv_mul_cancel₀ (dn p hp k)]
  have XX : ∀ p ∈ S, ∀ q ∈ S, ∀ k, ⟪X p k, X q k⟫_ℝ ^ 2 ∈ L := fun p hp q hq k => by
    simp only [X]; rw [real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, inv_pow, inv_pow]
    exact L.mul_mem (L.inv_mem (dL p hp k)) (L.mul_mem (L.inv_mem (dL q hq k)) (g_mem hL hp hq))
  have XX1 : ∀ p ∈ S, ∀ k, ⟪X p k, X p k⟫_ℝ ∈ L := fun p hp k => by
    simp only [X]; rw [real_inner_smul_left, real_inner_smul_right]
    rw [show ⟪‖x p‖⁻¹ • x p, ‖x p‖⁻¹ • x p⟫_ℝ = 1 from h.g_self hp, mul_one, ← pow_two, inv_pow]
    exact L.inv_mem (dL p hp k)
  -- the other inner products are the labels, up to factors in `L`
  have fac : ∀ m k, ∃ c ∈ L, c ≠ 0 ∧ ∀ p ∈ S, ⟪X p k, β m⟫_ℝ = c / g x p (i k) ^ 2 * t x p (i m) (i k) := fun m k => by
    refine ⟨t x (i m) (i k) (i 0) / (g x (i m) (i k) ^ 2 * g x (i m) (i 0) ^ 2), L.div_mem (ins m k 0) (L.mul_mem (g_mem hL (hi m) (hi k)) (g_mem hL (hi m) (hi 0))),
      div_ne_zero (h.t_ne (hi m) (hi k) (hi 0)) (mul_ne_zero (pow_ne_zero 2 (h.g_ne (hi m) (hi k))) (pow_ne_zero 2 (g0 m))), fun p hp => ?_⟩
    have a1 := h.g_ne hp (hi k); have a2 := h.g_ne (hi m) (hi k); have a3 := g0 m; have a4 := g0 k
    simp only [X]
    rw [real_inner_smul_left, dot_basis hβ, dot_basis hβ, t, t, g_comm (i 0) (i m), g_comm (i k) p]
    field_simp
  have mem : ∀ p ∈ S, ∀ m k, ⟪X p k, β m⟫_ℝ ∈ L ↔ t x p (i m) (i k) ∈ L := fun p hp m k => by
    obtain ⟨c, cL, c0, e⟩ := fac m k
    have q0 := pow_ne_zero 2 (h.g_ne hp (hi k))
    have qL := L.div_mem cL (g_mem hL hp (hi k))
    rw [e p hp]
    refine ⟨fun hh => ?_, fun hh => L.mul_mem qL hh⟩
    have := L.div_mem hh qL
    rwa [mul_div_cancel_left₀ _ (div_ne_zero c0 q0)] at this
  have sqm : ∀ p ∈ S, ∀ m k, ⟪X p k, β m⟫_ℝ ^ 2 ∈ L := fun p hp m k => by
    simp only [X]; rw [real_inner_smul_left, mul_pow, inv_pow]; exact L.mul_mem (L.inv_mem (dL p hp k)) (dL p hp m)
  have back : ∀ m n k, ⟪X p k, β m⟫_ℝ * ⟪X q k, β n⟫_ℝ ∈ L → t x p (i m) (i k) * t x q (i n) (i k) ∈ L := fun m n k hh => by
    obtain ⟨c, cL, c0, e⟩ := fac m k
    obtain ⟨d, dL, d0, e'⟩ := fac n k
    rw [e p hp, e' q hq] at hh
    have q0 := pow_ne_zero 2 (h.g_ne hp (hi k)); have q0' := pow_ne_zero 2 (h.g_ne hq (hi k))
    have := L.div_mem hh (L.mul_mem (L.div_mem cL (g_mem hL hp (hi k))) (L.div_mem dL (g_mem hL hq (hi k))))
    rwa [mul_mul_mul_comm, mul_div_cancel_left₀ _ (mul_ne_zero (div_ne_zero c0 q0) (div_ne_zero d0 q0'))] at this
  have key : ∃ k, k ≠ a ∧ k ≠ a' ∧ t x p (i a) (i k) * t x q (i a') (i k) ∈ L := by
    by_cases e : a = a'
    · subst e
      obtain ⟨j, k, ja, ka, jk⟩ : ∃ j k : Fin 3, a ≠ j ∧ a ≠ k ∧ j ≠ k := two_others a
      refine ⟨k, ka.symm, ka.symm, back _ _ _ (same_coordinate hG ob ja ka jk (X1 p hp k) ((mem p hp j k).2 (o.1 j k ja.symm ka.symm)) (sqm p hp a k)
        (fun hh => o.2 k ka.symm ((mem p hp a k).1 hh)) (XX1 p hp k) (X1 q hq k) ((mem q hq j k).2 (o'.1 j k ja.symm ka.symm)) (sqm q hq a k)
        (fun hh => o'.2 k ka.symm ((mem q hq a k).1 hh)) (XX1 q hq k) (XX p hp q hq k))⟩
    · obtain ⟨k, ka, ka'⟩ : ∃ k : Fin 3, a ≠ k ∧ a' ≠ k := third_other a a'
      refine ⟨k, ka.symm, ka'.symm, back _ _ _ (other_coordinate hG ob e ka ka' (X1 p hp k) ((mem p hp a' k).2 (o.1 a' k (Ne.symm e) ka.symm)) (sqm p hp a k)
        (fun hh => o.2 k ka.symm ((mem p hp a k).1 hh)) (XX1 p hp k) (X1 q hq k) ((mem q hq a k).2 (o'.1 a k e ka'.symm)) (sqm q hq a' k)
        (fun hh => o'.2 k ka'.symm ((mem q hq a' k).1 hh)) (XX1 q hq k) (XX p hp q hq k))⟩
  obtain ⟨k, ka, ka', hk⟩ := key
  have s1 := o.same h hL hi ht hp hb ka
  have s2 := o'.same h hL hi ht hq ka' hb'
  exact trans_mem (h.t_ne hp (hi a) (hi k)) (t_mem hL hp (hi a) (hi k)) s1 (trans_mem (h.t_ne hq (hi a') (hi k)) (t_mem hL hq (hi a') (hi k)) hk s2)

end Triple

/-- **Section 3**: if one label is zero then `E = L(t)` for one triangle of `S` (possibly `t ∈ L`). -/
theorem Selection.one_label (h : Selection x S) (hL : partField x S ≤ L) (hz : ZeroLabel L x S) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, signField L x S = adjoinTwo L (tri (x a) (x b) (x c)) 1 := by
  obtain ⟨a₀, ha₀, -⟩ := id hz
  have triv : (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, t x a b c ∈ L) → signField L x S = adjoinTwo L (tri (x a₀) (x a₀) (x a₀)) 1 := fun all => by
    refine le_antisymm (Subfield.closure_le.2 ?_) (Subfield.closure_le.2 ?_)
    · rintro r (hr | ⟨a, ha, b, hb, c, hc, rfl⟩)
      · exact le_adjoinTwo _ _ _ hr
      · exact le_adjoinTwo _ _ _ (by rw [tri_eq]; exact all a ha b hb c hc)
    · rintro r (hr | rfl | hr)
      · exact le_signField hr
      · rw [tri_eq]; exact t_mem_signField ha₀ ha₀ ha₀
      · rw [Set.mem_singleton_iff.1 hr]; exact Subfield.one_mem _
  rcases h.independent_zero hL hz with all | ⟨i, hi, li, ht⟩
  · exact ⟨a₀, ha₀, a₀, ha₀, a₀, ha₀, triv all⟩
  have inj : Function.Injective i := fun m n e => by
    have := li.injective (a₁ := m) (a₂ := n)
    exact this (by simp only [e])
  by_cases all : ∀ p ∈ S, ∀ m n, t x p (i m) (i n) ∈ L
  · refine ⟨a₀, ha₀, a₀, ha₀, a₀, ha₀, triv ?_⟩
    have kn := h.known hL hi li ht fun v hv m _ => all v hv 0 m
    have := signField_le_of_known (x := x) (S := S) le_rfl kn
    exact fun a ha b hb c hc => this (t_mem_signField ha hb hc)
  · push Not at all
    obtain ⟨p, hp, m, n, np⟩ := all
    obtain ⟨a, oa⟩ := (h.all_or_odd hL hi inj ht hp).resolve_left (fun k => np (k m n))
    obtain ⟨b, ba⟩ : ∃ b : Fin 3, b ≠ a := by obtain ⟨j, -, hj, -⟩ := two_others a; exact ⟨j, hj.symm⟩
    refine ⟨p, hp, i a, hi a, i b, hi b, ?_⟩
    rw [tri_eq]
    set T := t x p (i a) (i b) with hT
    have T0 : T ≠ 0 := h.t_ne hp (hi a) (hi b)
    have TK : T ∈ adjoinTwo L T 1 := Subfield.subset_closure (Or.inr (Or.inl rfl))
    refine le_antisymm (signField_le_of_known (le_adjoinTwo _ _ _) (h.known (hL.trans (le_adjoinTwo _ _ _)) hi li (le_adjoinTwo _ _ _ ht) fun q hq m hm => ?_)) (Subfield.closure_le.2 ?_)
    · rcases h.all_or_odd hL hi inj ht hq with al | ⟨a', o'⟩
      · exact le_adjoinTwo _ _ _ (al 0 m)
      · have go : ∀ b', b' ≠ a' → t x q (i a') (i b') ∈ adjoinTwo L T 1 := fun b' hb' => by
          have := Subfield.div_mem _ (le_adjoinTwo L T 1 (oa.agree h hL hi li ht hp hq o' ba hb')) TK
          rwa [mul_div_cancel_left₀ _ T0] at this
        by_cases e : 0 = a'
        · subst e; exact go m hm
        · by_cases e' : m = a'
          · subst e'; rw [t_right]; exact go 0 e
          · exact le_adjoinTwo _ _ _ (o'.1 0 m e e')
    · rintro r (hr | rfl | hr)
      · exact le_signField hr
      · exact t_mem_signField hp (hi a) (hi b)
      · rw [Set.mem_singleton_iff.1 hr]; exact Subfield.one_mem _

end SignField
