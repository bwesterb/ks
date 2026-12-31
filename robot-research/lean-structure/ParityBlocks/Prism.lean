import ParityBlocks.PrismData
import ParityBlocks.Poly
import ParityBlocks.Place

/-!
# All placements of the prism (057zzaz, section 3)

READ THIS.  `prismPlacements`.  The coordinates are those of the text with common factors divided out; each is `a^e b^f p(b²)` with a small polynomial `p`.  A dot times `1 - u - u²` is again of this form, and is
either zero or a product of the seven factors of the text (and of `P` for the rays 0, 3 only): lists of whole numbers, checked by the kernel.  `follow`: right angles determine all lines from the five seeds.
-/

open scoped InnerProductSpace
open TriangleRules
open SevenAndThree (RealRays)

namespace ParityBlocks

/-! ### The coordinates -/

noncomputable def fa (t : ℝ) (e : Bool) : ℝ := if e then t else 1
/-- The value of an entry. -/
noncomputable def val (a b : ℝ) (c : Bool × Bool × List ℤ) : ℝ := fa a c.1 * fa b c.2.1 * ev (b ^ 2) c.2.2
/-- **The rays**: 0 to 16 for the prism, 17 for the special parameter. -/
noncomputable def model (a b : ℝ) (v : Fin 18) : E := !₂[val a b (coord v 0), val a b (coord v 1), val a b (coord v 2)]

def Uu : List ℤ := [0, 1, 1]
def Vv : List ℤ := [1, -1, -1]
/-- One of the three products in `(1 - u - u²) ⟨r, s⟩`, without its `a` and `b`. -/
def term (c d : Bool × Bool × List ℤ) : List ℤ := mulP (mulP (if c.1 && d.1 then Uu else Vv) (if c.2.1 && d.2.1 then [0, 1] else [1])) (mulP c.2.2 d.2.2)
def okTerm (k : Bool × Bool) (c d : Bool × Bool × List ℤ) : Bool := (c.1 != d.1) == k.1 && (c.2.1 != d.2.1) == k.2 || (term c d).all (· == 0)
def okDot (k : Bool × Bool) (v w : Fin 18) : Bool := okTerm k (coord v 0) (coord w 0) && okTerm k (coord v 1) (coord w 1) && okTerm k (coord v 2) (coord w 2)
/-- `(1 - u - u²) ⟨v, w⟩` without its `a` and `b`. -/
def dotP (v w : Fin 18) : List ℤ := addP (term (coord v 0) (coord w 0)) (addP (term (coord v 1) (coord w 1)) (term (coord v 2) (coord w 2)))

section
variable {a b : ℝ}

theorem ev_V : ev (b ^ 2) Vv = 1 - b ^ 2 - (b ^ 2) ^ 2 := by simp [ev, Vv]; ring
theorem ev_U : ev (b ^ 2) Uu = b ^ 2 + (b ^ 2) ^ 2 := by simp [ev, Uu]; ring

theorem Curve.V_pos (h : Curve a b) : 0 < 1 - b ^ 2 - (b ^ 2) ^ 2 := by have := h.u; linarith
theorem Curve.rel (h : Curve a b) : a ^ 2 * (1 - b ^ 2 - (b ^ 2) ^ 2) = b ^ 2 + (b ^ 2) ^ 2 := by rw [h.eq, div_mul_cancel₀ _ h.V_pos.ne']

theorem term_val (h : Curve a b) {k : Bool × Bool} {c d : Bool × Bool × List ℤ} (ok : okTerm k c d = true) : (1 - b ^ 2 - (b ^ 2) ^ 2) * (val a b c * val a b d) = fa a k.1 * fa b k.2 * ev (b ^ 2) (term c d) := by
  have g : (1 - b ^ 2 - (b ^ 2) ^ 2) * (val a b c * val a b d) = fa a (c.1 != d.1) * fa b (c.2.1 != d.2.1) * ev (b ^ 2) (term c d) := by
    obtain ⟨e, f, p⟩ := c; obtain ⟨e', f', q⟩ := d
    have r := h.rel
    simp only [term, val, ev_mul]
    have o : ev (b ^ 2) [1] = 1 := by simp [ev]
    have t : ev (b ^ 2) [0, 1] = b ^ 2 := by simp [ev]
    cases e <;> cases e' <;> cases f <;> cases f' <;> simp only [fa, Bool.and_true, Bool.and_false, Bool.and_self, if_true, if_false, Bool.false_eq_true, bne_self_eq_false, Bool.true_bne, Bool.false_bne, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, o, t, ev_U, ev_V, Bool.bne_true, Bool.bne_false]
    all_goals first
      | ring1
      | linear_combination (ev (b ^ 2) p * ev (b ^ 2) q) * r
      | linear_combination (b * ev (b ^ 2) p * ev (b ^ 2) q) * r
      | linear_combination (b ^ 2 * ev (b ^ 2) p * ev (b ^ 2) q) * r
  rw [okTerm, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at ok
  rcases ok with ⟨h1, h2⟩ | h0
  · rw [g, h1, h2]
  · rw [g, ev_zero h0]; ring

/-- **The dot of two rays.** -/
theorem dot_val (h : Curve a b) {k : Bool × Bool} {v w : Fin 18} (ok : okDot k v w = true) : (1 - b ^ 2 - (b ^ 2) ^ 2) * ⟪model a b v, model a b w⟫_ℝ = fa a k.1 * fa b k.2 * ev (b ^ 2) (dotP v w) := by
  rw [okDot, Bool.and_eq_true, Bool.and_eq_true] at ok
  have e : ⟪model a b v, model a b w⟫_ℝ = val a b (coord v 0) * val a b (coord w 0) + val a b (coord v 1) * val a b (coord w 1) + val a b (coord v 2) * val a b (coord w 2) := by
    rw [inner3]; simp [model]
  rw [e, mul_add, mul_add, term_val h ok.1.1, term_val h ok.1.2, term_val h ok.2, dotP, ev_add, ev_add]; ring

theorem fa_ne {t : ℝ} (h : 0 < t) (e : Bool) : fa t e ≠ 0 := by cases e <;> simp [fa, h.ne']

theorem dot_zero_iff (h : Curve a b) {k : Bool × Bool} {v w : Fin 18} (ok : okDot k v w = true) : ⟪model a b v, model a b w⟫_ℝ = 0 ↔ ev (b ^ 2) (dotP v w) = 0 := by
  have e := dot_val h ok
  have n := mul_ne_zero (fa_ne h.pos_a k.1) (fa_ne h.pos_b k.2)
  constructor
  · intro z; rw [z, mul_zero] at e; exact (mul_eq_zero.1 e.symm).resolve_left n
  · intro z; rw [z, mul_zero] at e; exact (mul_eq_zero.1 e).resolve_left h.V_pos.ne'

/-! ### The factors -/

/-- The seven factors of the text, `1 - u - u²`, and `P`. -/
def factors : List (List ℤ) := [[0, 1], [1, 1], [2, 1], [3, 2], [-1, -2, 1, 1], [1, 4, 2], [1, 1, 2, 1], [1, -1, -1], [-1, 2, 3, 1]]
def prodP : List (List ℤ) → List ℕ → List ℤ
  | f :: fs, k :: ks => mulP (powP f k) (prodP fs ks)
  | _, _ => [1]

theorem ev_P (u : ℝ) : ev u [-1, 2, 3, 1] = P u := by simp [ev, P]; ring

theorem prod_ne {u : ℝ} : ∀ (fs : List (List ℤ)) (ks : List ℕ), (∀ f ∈ fs, ev u f ≠ 0) → ev u (prodP fs ks) ≠ 0
  | f :: fs, k :: ks, h => by
    rw [prodP, ev_mul, ev_pow]
    exact mul_ne_zero (pow_ne_zero _ (h f List.mem_cons_self)) (prod_ne fs ks fun g hg => h g (List.mem_cons_of_mem _ hg))
  | [], _, _ => by simp [prodP, ev]
  | _ :: _, [], _ => by simp [prodP, ev]

/-- All factors but `P` are not zero for the parameters. -/
theorem factors_ne (h : Curve a b) : ∀ f ∈ factors.dropLast, ev (b ^ 2) f ≠ 0 := by
  have u0 : 0 < b ^ 2 := pow_pos h.pos_b 2
  have u1 := h.u
  generalize b ^ 2 = u at *
  intro f hf
  simp only [factors, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [ev, List.foldr] <;> push_cast
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · have : u * (u + u ^ 2) < u * 1 := mul_lt_mul_of_pos_left u1 u0
    apply ne_of_lt; nlinarith
  · positivity
  · positivity
  · apply ne_of_gt; nlinarith

/-! ### The checks -/

set_option maxRecDepth 100000

theorem zeros : ∀ v w : Fin 17, near ten v w = true → ∃ k ∈ [(true, true), (true, false), (false, true), (false, false)], okDot k v.castSucc w.castSucc = true ∧ (dotP v.castSucc w.castSucc).all (· == 0) = true := by decide +kernel
theorem certs_ok : ∀ e ∈ certs, okDot e.2.2.1 e.1 e.2.1 = true ∧ sameP (dotP e.1 e.2.1) (scale e.2.2.2.2 (prodP factors e.2.2.2.1)) = true ∧ e.2.2.2.2 ≠ 0 ∧
    (e.2.2.2.1.getLast? = some 0 ∧ e.2.2.2.1.length = 9 ∨ e.1 = 0 ∧ e.2.1 = 3) := by decide +kernel
theorem certs_all : ∀ v w : Fin 17, v < w → near ten v w = true ∨ ∃ e ∈ certs, e.1 = v.castSucc ∧ e.2.1 = w.castSucc := by decide +kernel

theorem cert_ne (h : Curve a b) {e : Fin 18 × Fin 18 × (Bool × Bool) × List ℕ × ℤ} (he : e ∈ certs) (p : ¬(e.1 = 0 ∧ e.2.1 = 3) ∨ P (b ^ 2) ≠ 0) : ⟪model a b e.1, model a b e.2.1⟫_ℝ ≠ 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := certs_ok e he
  rw [Ne, dot_zero_iff h h1, ev_same h2, ev_scale]
  refine mul_ne_zero (by exact_mod_cast h3) ?_
  have all := factors_ne h
  rcases p with p | p
  · obtain ⟨g1, g2⟩ := h4.resolve_right p
    generalize e.2.2.2.1 = ks at *
    match ks, g1, g2 with
    | [k0, k1, k2, k3, k4, k5, k6, k7, k8], g1, _ =>
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at g1
      subst g1
      have q := prod_ne factors.dropLast [k0, k1, k2, k3, k4, k5, k6, k7] all
      have o : ev (b ^ 2) [1] = 1 := by simp [ev]
      simp only [factors, List.dropLast, prodP, ev_mul, ev_pow, pow_zero, o, mul_one] at q ⊢
      exact q
  · refine prod_ne _ _ fun f hf => ?_
    by_cases k : f ∈ factors.dropLast
    · exact all f k
    · have : f = [-1, 2, 3, 1] := by simp [factors] at hf k; tauto
      rw [this, ev_P]; exact p

theorem model_03 (h : Curve a b) (p : P (b ^ 2) = 0) : ⟪model a b 0, model a b 3⟫_ℝ = 0 := by
  rw [dot_zero_iff h (show okDot (false, true) 0 3 = true by decide +kernel)]
  have : ev (b ^ 2) (dotP 0 3) = ev (b ^ 2) (mulP [-1, 2, 3, 1] [-1, 1, 1]) := ev_same (by decide +kernel)
  rw [this, ev_mul, ev_P, p, zero_mul]

/-- **Exactly the listed right angles**, with one exception. -/
theorem model_iff (h : Curve a b) (v w : Fin 17) (vw : v ≠ w) :
    ⟪model a b v.castSucc, model a b w.castSucc⟫_ℝ = 0 ↔ near ten v w = true ∨ P (b ^ 2) = 0 ∧ (v = 0 ∧ w = 3 ∨ v = 3 ∧ w = 0) := by
  have sym : ∀ v w : Fin 17, near ten v w = near ten w v := by decide +kernel
  have lt : ∀ v w : Fin 17, v < w → (⟪model a b v.castSucc, model a b w.castSucc⟫_ℝ = 0 ↔ near ten v w = true ∨ P (b ^ 2) = 0 ∧ (v = 0 ∧ w = 3 ∨ v = 3 ∧ w = 0)) := fun v w l => by
    constructor
    · intro z
      refine (certs_all v w l).imp_right fun ⟨e, he, e1, e2⟩ => ?_
      by_contra k
      refine cert_ne h he ?_ (by rw [e1, e2]; exact z)
      by_contra k'; push Not at k'
      refine k ⟨k'.2, Or.inl ?_⟩
      rw [e1, e2] at k'
      exact ⟨Fin.castSucc_injective _ k'.1.1, Fin.castSucc_injective _ k'.1.2⟩
    · rintro (n | ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · obtain ⟨k, -, k1, k2⟩ := zeros v w n
        exact (dot_zero_iff h k1).2 (ev_zero k2)
      · exact model_03 h p
      · exact absurd l (by decide)
  rcases lt_or_gt_of_ne vw with l | l
  · exact lt v w l
  · rw [real_inner_comm, lt w v l, sym]; tauto

/-- A ray at a right angle to the first but not to the second. -/
theorem apart_ten : ∀ v w : Fin 17, v ≠ w → near ten v w = true ∨ ∃ s, near ten v s = true ∧ w ≠ s ∧ near ten w s = false ∧ ¬(w = 0 ∧ s = 3 ∨ w = 3 ∧ s = 0) := by decide +kernel

theorem model_seeded (h : Curve a b) : Seeded a b fun v => model a b v.castSucc where
  rays := by
    refine ⟨fun v e => ?_, fun v w vw r e => ?_⟩
    · have : ∃ w, v ≠ w ∧ near ten v w = false ∧ ¬(v = 0 ∧ w = 3 ∨ v = 3 ∧ w = 0) := by clear e; revert v; decide +kernel
      obtain ⟨w, w1, w2, w3⟩ := this
      change model a b v.castSucc = 0 at e
      have := (model_iff h v w w1).1 (by rw [e, inner_zero_left])
      rw [w2] at this; tauto
    · change model a b w.castSucc = r • model a b v.castSucc at e
      have w0 : ⟪model a b w.castSucc, model a b w.castSucc⟫_ℝ ≠ 0 := fun k => by
        have : ∃ s, w ≠ s ∧ near ten w s = false ∧ ¬(w = 0 ∧ s = 3 ∨ w = 3 ∧ s = 0) := by clear e k vw; revert w; decide +kernel
        obtain ⟨s, w1, w2, w3⟩ := this
        have := (model_iff h w s w1).1 (by rw [inner_self_eq_zero.1 k, inner_zero_left])
        rw [w2] at this; tauto
      rcases apart_ten v w vw with n | ⟨s, h1, h2, h3, h4⟩
      · have := (model_iff h v w vw).2 (Or.inl n)
        exact w0 (by nth_rw 1 [e]; rw [real_inner_smul_left, this, mul_zero])
      have vs : v ≠ s := fun k => by rw [k] at h1; simp [near] at h1
      have z := (model_iff h v s vs).2 (Or.inl h1)
      have := (model_iff h w s h2).1 (by rw [e, real_inner_smul_left, z, mul_zero])
      rw [h3] at this; tauto
  orth v w n := (model_iff h v w fun k => by rw [k] at n; simp [near] at n).2 (Or.inl n)
  x0 := ext3 (by simp [model, coord, val, fa, ev]) (by simp [model, coord, val, fa, ev]) (by simp [model, coord, val, fa, ev])
  x4 := ext3 (by simp [model, coord, val, fa, ev]) (by simp [model, coord, val, fa, ev]) (by simp [model, coord, val, fa, ev])
  x5 := ext3 (by simp [model, coord, val, fa, ev]) (by simp [model, coord, val, fa, ev]) (by simp [model, coord, val, fa, ev])
  x6 := ext3 (by simp [model, coord, val, fa, ev]) (by simp [model, coord, val, fa, ev]) (by simp [model, coord, val, fa, ev])
  x8 := ext3 (by simp [model, coord, val, fa, ev]) (by simp [model, coord, val, fa, ev]) (by simp [model, coord, val, fa, ev])

end

/-! ### Every placement -/

/-- The same line. -/
def Par (v w : E) : Prop := ∃ r : ℝ, r ≠ 0 ∧ v = r • w

theorem Par.zero {v v' w w' : E} (h : Par v v') (k : Par w w') : ⟪v, w⟫_ℝ = 0 ↔ ⟪v', w'⟫_ℝ = 0 := by
  obtain ⟨r, r0, rfl⟩ := h; obtain ⟨s, s0, rfl⟩ := k
  rw [real_inner_smul_left, real_inner_smul_right]; simp [r0, s0]
theorem Par.symm {v w : E} (h : Par v w) : Par w v := by
  obtain ⟨r, r0, rfl⟩ := h; exact ⟨r⁻¹, inv_ne_zero r0, by rw [smul_smul, inv_mul_cancel₀ r0, one_smul]⟩
theorem Par.trans {v w z : E} (h : Par v w) (k : Par w z) : Par v z := by
  obtain ⟨r, r0, rfl⟩ := h; obtain ⟨s, s0, rfl⟩ := k; exact ⟨r * s, mul_ne_zero r0 s0, smul_smul _ _ _⟩
theorem par_on {v w : E} {a b c : ℝ} (h : On v a b c) (k : On w a b c) : Par v w :=
  Par.trans (show Par v !₂[a, b, c] from on_iff.1 h) (Par.symm (show Par w !₂[a, b, c] from on_iff.1 k))

/-- One step: two common lines and right angles to them. -/
theorem par_step {ι : Type} {x y : ι → E} (hx : RealRays x) (hy : RealRays y) {p q r : ι} (hq : Par (x q) (y q)) (hr : Par (x r) (y r)) (qr : q ≠ r) (h1 : ⟪x p, x q⟫_ℝ = 0) (h2 : ⟪x p, x r⟫_ℝ = 0)
    (k1 : ⟪y p, y q⟫_ℝ = 0) (k2 : ⟪y p, y r⟫_ℝ = 0) : Par (x p) (y p) := by
  have o : ∀ v : E, On v (v 0) (v 1) (v 2) := fun v => ⟨1, one_ne_zero, by ring, by ring, by ring⟩
  have on : ∀ {v w : E}, Par v w → On v (w 0) (w 1) (w 2) := fun {v w} ⟨r, r0, e⟩ => ⟨r, r0, by rw [e]; rfl, by rw [e]; rfl, by rw [e]; rfl⟩
  exact par_on (step hx (on hq) (on hr) qr h1 h2 _ _ _ 1 (one_mul _).symm (one_mul _).symm (one_mul _).symm).1
    (step hy (o (y q)) (o (y r)) qr k1 k2 _ _ _ 1 (one_mul _).symm (one_mul _).symm (one_mul _).symm).1

/-- **The seeds determine all lines.** -/
theorem follow {x y : Fin 17 → E} (hx : Placed ten x) (hy : Placed ten y) (h0 : Par (x 0) (y 0)) (h4 : Par (x 4) (y 4)) (h5 : Par (x 5) (y 5)) (h6 : Par (x 6) (y 6)) (h8 : Par (x 8) (y 8)) : ∀ v, Par (x v) (y v) := by
  have S := fun {p q r : Fin 17} (hq : Par (x q) (y q)) (hr : Par (x r) (y r)) (c : q ≠ r ∧ near ten p q = true ∧ near ten p r = true) =>
    par_step hx.rays hy.rays hq hr c.1 (hx.orth _ _ c.2.1) (hx.orth _ _ c.2.2) (hy.orth _ _ c.2.1) (hy.orth _ _ c.2.2)
  have h16 : Par (x 16) (y 16) := S h4 h6 (by decide +kernel)
  have h9 : Par (x 9) (y 9) := S h5 h8 (by decide +kernel)
  have h7 : Par (x 7) (y 7) := S h6 h8 (by decide +kernel) |> fun h => h
  have h12 : Par (x 12) (y 12) := S h7 h8 (by decide +kernel)
  have h1 : Par (x 1) (y 1) := S h6 h7 (by decide +kernel)
  have h14 : Par (x 14) (y 14) := S h12 h16 (by decide +kernel)
  have h13 : Par (x 13) (y 13) := S h12 h14 (by decide +kernel)
  have h15 : Par (x 15) (y 15) := S h14 h16 (by decide +kernel)
  have h10 : Par (x 10) (y 10) := S h9 h13 (by decide +kernel)
  have h11 : Par (x 11) (y 11) := S h9 h10 (by decide +kernel)
  have h2 : Par (x 2) (y 2) := S h10 h13 (by decide +kernel)
  have h3 : Par (x 3) (y 3) := S h11 h15 (by decide +kernel)
  intro v; fin_cases v <;> assumption

/-- **The last right angle gives the curve.** -/
theorem curve_of {x : Fin 17 → E} {a b : ℝ} (hx : Placed ten x) (a0 : 0 < a) (b0 : 0 < b) (h0 : On (x 0) 1 0 0) (h4 : On (x 4) 0 1 0) (h5 : On (x 5) 0 0 1) (h6 : On (x 6) 1 0 a) (h8 : On (x 8) 1 b 0) : Curve a b := by
  obtain ⟨h16, -⟩ := step hx.rays (p := 16) (q := 4) (r := 6) h4 h6 (by decide) (hx.orth _ _ (by decide +kernel)) (hx.orth _ _ (by decide +kernel)) (a) (0) (-1) (1) (by ring) (by ring) (by ring)
  obtain ⟨h9, -⟩ := step hx.rays (p := 9) (q := 5) (r := 8) h5 h8 (by decide) (hx.orth _ _ (by decide +kernel)) (hx.orth _ _ (by decide +kernel)) (-b) (1) (0) (1) (by ring) (by ring) (by ring)
  obtain ⟨h7, -⟩ := step hx.rays (p := 7) (q := 6) (r := 8) h6 h8 (by decide) (hx.orth _ _ (by decide +kernel)) (hx.orth _ _ (by decide +kernel)) (-a * b) (a) (b) (1) (by ring) (by ring) (by ring)
  obtain ⟨h12, -⟩ := step hx.rays (p := 12) (q := 7) (r := 8) h7 h8 (by decide) (hx.orth _ _ (by decide +kernel)) (hx.orth _ _ (by decide +kernel)) (-b ^ 2) (b) (-a * b ^ 2 - a) (1) (by ring) (by ring) (by ring)
  obtain ⟨h14, -⟩ := step hx.rays (p := 14) (q := 12) (r := 16) h12 h16 (by decide) (hx.orth _ _ (by decide +kernel)) (hx.orth _ _ (by decide +kernel)) (-b) (-a ^ 2 * b ^ 2 - b ^ 2 - a ^ 2) (-a * b) (1) (by ring) (by ring) (by ring)
  obtain ⟨h13, -⟩ := step hx.rays (p := 13) (q := 12) (r := 14) h12 h14 (by decide) (hx.orth _ _ (by decide +kernel)) (hx.orth _ _ (by decide +kernel)) (-a ^ 3 * b ^ 4 - a * b ^ 4 - 2 * a ^ 3 * b ^ 2 - 2 * a * b ^ 2 - a ^ 3) (a * b) (a ^ 2 * b ^ 4 + b ^ 4 + a ^ 2 * b ^ 2 + b ^ 2) (1) (by ring) (by ring) (by ring)
  obtain ⟨h15, -⟩ := step hx.rays (p := 15) (q := 14) (r := 16) h14 h16 (by decide) (hx.orth _ _ (by decide +kernel)) (hx.orth _ _ (by decide +kernel)) (a ^ 2 * b ^ 2 + b ^ 2 + a ^ 2) (-a ^ 2 * b - b) (a ^ 3 * b ^ 2 + a * b ^ 2 + a ^ 3) (1) (by ring) (by ring) (by ring)
  obtain ⟨h10, -⟩ := step hx.rays (p := 10) (q := 9) (r := 13) h9 h13 (by decide) (hx.orth _ _ (by decide +kernel)) (hx.orth _ _ (by decide +kernel)) (a ^ 2 * b ^ 2 + b ^ 2) (a ^ 2 * b ^ 3 + b ^ 3) (a ^ 3 * b ^ 2 + a * b ^ 2 + a ^ 3) (b ^ 2 + 1) (by ring) (by ring) (by ring)
  obtain ⟨h11, -⟩ := step hx.rays (p := 11) (q := 9) (r := 10) h9 h10 (by decide) (hx.orth _ _ (by decide +kernel)) (hx.orth _ _ (by decide +kernel)) (a ^ 3 * b ^ 2 + a * b ^ 2 + a ^ 3) (a ^ 3 * b ^ 3 + a * b ^ 3 + a ^ 3 * b) (-a ^ 2 * b ^ 4 - b ^ 4 - a ^ 2 * b ^ 2 - b ^ 2) (1) (by ring) (by ring) (by ring)
  have last := h11.zero h15 (hx.orth _ _ (by decide +kernel))
  have k : 0 < a ^ 3 * b ^ 2 + a * b ^ 2 + a ^ 3 := by positivity
  have r : a ^ 2 * (1 - b ^ 2 - (b ^ 2) ^ 2) - (b ^ 2 + (b ^ 2) ^ 2) = 0 := (mul_eq_zero.1 (by linear_combination last : (a ^ 3 * b ^ 2 + a * b ^ 2 + a ^ 3) * (a ^ 2 * (1 - b ^ 2 - (b ^ 2) ^ 2) - (b ^ 2 + (b ^ 2) ^ 2)) = 0)).resolve_left k.ne'
  have v : 0 < 1 - b ^ 2 - (b ^ 2) ^ 2 := by
    have : 0 < a ^ 2 * (1 - b ^ 2 - (b ^ 2) ^ 2) := by rw [sub_eq_zero.1 r]; positivity
    exact (pos_iff_pos_of_mul_pos this).1 (by positivity)
  exact ⟨a0, b0, by linarith, by rw [eq_div_iff v.ne']; linarith⟩

theorem seeded_on {a b : ℝ} {x : Fin 17 → E} (h : Seeded a b x) : On (x 0) 1 0 0 ∧ On (x 4) 0 1 0 ∧ On (x 5) 0 0 1 ∧ On (x 6) 1 0 a ∧ On (x 8) 1 b 0 := by
  rw [h.x0, h.x4, h.x5, h.x6, h.x8]
  exact ⟨on_iff.2 ⟨1, one_ne_zero, (one_smul _ _).symm⟩, on_iff.2 ⟨1, one_ne_zero, (one_smul _ _).symm⟩, on_iff.2 ⟨1, one_ne_zero, (one_smul _ _).symm⟩, on_iff.2 ⟨1, one_ne_zero, (one_smul _ _).symm⟩, on_iff.2 ⟨1, one_ne_zero, (one_smul _ _).symm⟩⟩

theorem follow_model {a b : ℝ} {x : Fin 17 → E} (hx : Placed ten x) (a0 : 0 < a) (b0 : 0 < b) (h0 : On (x 0) 1 0 0) (h4 : On (x 4) 0 1 0) (h5 : On (x 5) 0 0 1) (h6 : On (x 6) 1 0 a) (h8 : On (x 8) 1 b 0) :
    Curve a b ∧ ∀ v, Par (x v) (model a b v.castSucc) := by
  have c := curve_of hx a0 b0 h0 h4 h5 h6 h8
  have m := model_seeded c
  obtain ⟨m0, m4, m5, m6, m8⟩ := seeded_on m
  exact ⟨c, follow hx m.toPlaced (par_on h0 m0) (par_on h4 m4) (par_on h5 m5) (par_on h6 m6) (par_on h8 m8)⟩

theorem Placed.map {n : ℕ} {l : List (List (Fin n))} {x : Fin n → E} (h : Placed l x) (φ : E ≃ₗᵢ[ℝ] E) : Placed l fun v => φ (x v) :=
  ⟨RealRays.map h.rays φ, fun v w k => by rw [φ.inner_map_map]; exact h.orth v w k⟩

/-- **Every placement is one of the family.** -/
theorem to_model {y : Fin 17 → E} (hy : Placed ten y) : ∃ (a b : ℝ) (φ : E ≃ₗᵢ[ℝ] E), Curve a b ∧ ∀ v, Par (φ (y v)) (model a b v.castSucc) := by
  obtain ⟨φ, a, b, a0, b0, h0, h4, h5, h6, h8⟩ := normal hy.rays (i := 0) (j := 4) (k := 5) (p := 6) (q := 8) (hy.orth _ _ (by decide +kernel)) (hy.orth _ _ (by decide +kernel)) (hy.orth _ _ (by decide +kernel))
    (hy.orth _ _ (by decide +kernel)) (hy.orth _ _ (by decide +kernel)) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨c, h⟩ := follow_model (hy.map φ) a0 b0 h0 h4 h5 h6 h8
  exact ⟨a, b, φ, c, h⟩

/-- **057zzaz, section 3.** -/
theorem prismPlacements : PrismPlacements := by
  refine ⟨fun a b c => ⟨_, model_seeded c⟩, fun a b x a0 b0 h => ?_, fun y hy => ?_⟩
  · obtain ⟨h0, h4, h5, h6, h8⟩ := seeded_on h
    obtain ⟨c, p⟩ := follow_model h.toPlaced a0 b0 h0 h4 h5 h6 h8
    exact ⟨c, fun v w vw => ((p v).zero (p w)).trans (model_iff c v w vw)⟩
  · obtain ⟨a, b, φ, c, p⟩ := to_model hy
    refine ⟨a, b, _, c, model_seeded c, ⟨φ, p⟩, ?_⟩
    obtain ⟨r, -, e⟩ := p 0; obtain ⟨s, -, e'⟩ := p 8
    have m0 := (model_seeded c).x0; have m8 := (model_seeded c).x8
    rw [m0] at e; rw [m8] at e'
    rw [← φ.inner_map_map, ← φ.norm_map (y 0), ← φ.norm_map (y 8), ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, e, e', inner3, inner3, inner3]
    simp; ring

end ParityBlocks
