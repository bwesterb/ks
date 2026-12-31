import Dodecahedral.Linear
import LinearRelations.KRay

/-!
# The angles of a placement are forced (057zzal, section 2)

READ THIS.  `forced`: in every placement of the arrangement by unit vectors, further right angles allowed, two edges at distance two at a vertex have a squared dot of `(3 - √5)/2`.
`planar`: the two pairs of mates of a ray give the same number at both ends; `pentagon`: `c_e² = (1 - c_f²)(1 - c_g²)` for the two edges `f, g` at distance two; then `Linear.all_equal`.
-/

open scoped InnerProductSpace
open TriangleRules
open EvenBases.Dodecahedron

namespace Dodecahedral

/-! ### Frames -/

theorem expand {a b c : E} (na : ⟪a, a⟫_ℝ = 1) (nb : ⟪b, b⟫_ℝ = 1) (nc : ⟪c, c⟫_ℝ = 1) (ab : ⟪a, b⟫_ℝ = 0) (ac : ⟪a, c⟫_ℝ = 0) (bc : ⟪b, c⟫_ℝ = 0) (p : E) :
    p = ⟪a, p⟫_ℝ • a + ⟪b, p⟫_ℝ • b + ⟪c, p⟫_ℝ • c := by
  have on : Orthonormal ℝ ![a, b, c] := by
    rw [orthonormal_iff_ite]; intro i j
    
    fin_cases i <;> fin_cases j <;> first | exact na | exact nb | exact nc | exact ab | exact ac | exact bc | exact (real_inner_comm _ _).trans ab | exact (real_inner_comm _ _).trans ac | exact (real_inner_comm _ _).trans bc
  let B := (basisOfOrthonormalOfCardEqFinrank on (by simp)).toOrthonormalBasis (by simpa using on)
  have := B.sum_repr' p
  rw [Fin.sum_univ_three] at this
  simpa [B] using this.symm

theorem split {a b c : E} (na : ⟪a, a⟫_ℝ = 1) (nb : ⟪b, b⟫_ℝ = 1) (nc : ⟪c, c⟫_ℝ = 1) (ab : ⟪a, b⟫_ℝ = 0) (ac : ⟪a, c⟫_ℝ = 0) (bc : ⟪b, c⟫_ℝ = 0) (p q : E) :
    ⟪p, q⟫_ℝ = ⟪a, p⟫_ℝ * ⟪a, q⟫_ℝ + ⟪b, p⟫_ℝ * ⟪b, q⟫_ℝ + ⟪c, p⟫_ℝ * ⟪c, q⟫_ℝ := by
  conv_lhs => rw [expand na nb nc ab ac bc p]
  simp only [inner_add_left, real_inner_smul_left]

/-! ### The labels -/

/-- The five edges at each vertex of the icosahedron in cyclic order. -/
def cyc : Fin 12 → Fin 5 → Fin 30 := ![![0, 1, 3, 4, 2], ![5, 6, 8, 9, 7], ![0, 10, 12, 13, 11], ![5, 14, 16, 17, 15], ![1, 10, 20, 18, 19], ![2, 11, 23, 21, 22], ![6, 14, 25, 18, 24], ![7, 15, 27, 21, 26], ![3, 19, 24, 8, 28], ![12, 20, 25, 16, 29], ![4, 22, 26, 9, 28], ![13, 23, 27, 17, 29]]
/-- The two neighbours of an edge at one of its ends. -/
def pair : Fin 30 → Fin 2 → Fin 30 := ![![2, 1], ![0, 3], ![4, 0], ![1, 4], ![3, 2], ![7, 6], ![5, 8], ![9, 5], ![6, 9], ![8, 7], ![0, 12], ![13, 0], ![10, 13], ![12, 11], ![5, 16], ![17, 5], ![14, 17], ![16, 15], ![20, 19], ![18, 1], ![10, 18], ![23, 22], ![21, 2], ![11, 21], ![18, 6], ![14, 18], ![21, 7], ![15, 21], ![8, 3], ![16, 12]]

/-- Joined: in a common base. -/
def J (v w : Fin 30) : Prop := ∃ n, mates v n = w
instance : DecidableRel J := fun v w => inferInstanceAs (Decidable (∃ n, mates v n = w))

theorem walk : ∀ v i, J (cyc v i) (cyc v (i + 1)) ∧ ∃ n, J (cyc v i) n ∧ J (cyc v (i + 1)) n := by decide +kernel
theorem ends_pair : ∀ v i, (pair (cyc v i) 0 = cyc v (i + 4) ∧ pair (cyc v i) 1 = cyc v (i + 1)) ∨ (pair (cyc v i) 0 = cyc v (i + 1) ∧ pair (cyc v i) 1 = cyc v (i + 4)) ∨
    ∃ a b : Fin 2, (a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) ∧ J (cyc v i) (cyc v (i + 4)) ∧ J (cyc v i) (pair (cyc v i) a) ∧ J (cyc v (i + 4)) (pair (cyc v i) a) ∧
      J (cyc v i) (cyc v (i + 1)) ∧ J (cyc v i) (pair (cyc v i) b) ∧ J (cyc v (i + 1)) (pair (cyc v i) b) := by decide +kernel
theorem pair_ok : ∀ e, J e (pair e 0) ∧ J e (pair e 1) ∧ pair e 0 ≠ pair e 1 ∧ e ≠ pair e 0 ∧ ∃ n, J e n ∧ J (pair e 0) n ∧ n ≠ pair e 1 ∧ e ≠ n := by decide +kernel
theorem far_ok : ∀ e, (∃ v i, cyc v i = e ∧ far e 0 = cyc v (i + 2) ∧ far e 1 = cyc v (i + 3)) ∧ ∃ v i, cyc v i = e ∧ far e 2 = cyc v (i + 2) ∧ far e 3 = cyc v (i + 3) := by decide +kernel
theorem five : ∀ i : Fin 5, i + 1 + 1 = i + 2 ∧ i + 2 + 1 = i + 3 ∧ i + 3 + 1 = i + 4 ∧ i + 2 + 4 = i + 1 ∧ i + 3 + 4 = i + 2 := by decide

/-! ### The angles -/

/-- A placement by unit vectors. -/
structure Un (u : Fin 30 → E) : Prop where
  one : ∀ v, ⟪u v, u v⟫_ℝ = 1
  lines : ∀ v w, v ≠ w → ∀ r : ℝ, u w ≠ r • u v
  orth : ∀ v w, J v w → ⟪u v, u w⟫_ℝ = 0

variable {u : Fin 30 → E} (h : Un u)
include h

theorem Un.ne (v : Fin 30) : u v ≠ 0 := fun e => by have := h.one v; rw [e, inner_zero_left] at this; exact zero_ne_one this
theorem Un.orth' (v w : Fin 30) (j : J v w) : ⟪u w, u v⟫_ℝ = 0 := (real_inner_comm _ _).trans (h.orth v w j)

/-- Two rays at right angles to two different rays are equal. -/
theorem Un.meet {a b v w : Fin 30} (ab : a ≠ b) (h1 : ⟪u v, u a⟫_ℝ = 0) (h2 : ⟪u v, u b⟫_ℝ = 0) (h3 : ⟪u w, u a⟫_ℝ = 0) (h4 : ⟪u w, u b⟫_ℝ = 0) : v = w := by
  by_contra vw
  obtain ⟨r, hr⟩ := LinearRelations.parallel (h.ne a) (h.lines a b ab) (h.ne v) h3 h4 h1 h2
  exact h.lines v w vw r hr

omit h in
/-- **The same number at both ends**: two bases `e, a, b` and `e, c, d` have `(a c)² = (b d)²`. -/
theorem planar {e a b c d : E} (ne : ⟪e, e⟫_ℝ = 1) (na : ⟪a, a⟫_ℝ = 1) (nb : ⟪b, b⟫_ℝ = 1) (nc : ⟪c, c⟫_ℝ = 1) (nd : ⟪d, d⟫_ℝ = 1) (ea : ⟪e, a⟫_ℝ = 0) (eb : ⟪e, b⟫_ℝ = 0) (ab : ⟪a, b⟫_ℝ = 0)
    (ec : ⟪e, c⟫_ℝ = 0) (ed : ⟪e, d⟫_ℝ = 0) (cd : ⟪c, d⟫_ℝ = 0) : ⟪a, c⟫_ℝ ^ 2 = ⟪b, d⟫_ℝ ^ 2 := by
  have p := split ne na nb ea eb ab c c
  have q := split ne nc nd ec ed cd b b
  rw [nc, ec] at p; rw [nb, eb, real_inner_comm b c, real_inner_comm b d] at q
  linear_combination q - p

/-- The square of the number `c_e` of the text. -/
noncomputable def cc (u : Fin 30 → E) (e : Fin 30) : ℝ := ⟪u (pair e 0), u (pair e 1)⟫_ℝ ^ 2

theorem Un.corner (v : Fin 12) (i : Fin 5) : ⟪u (cyc v (i + 4)), u (cyc v (i + 1))⟫_ℝ ^ 2 = cc u (cyc v i) := by
  rcases ends_pair v i with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, ab, h1, h2, h3, h4, h5, h6⟩
  · rw [cc, a, b]
  · rw [cc, a, b, real_inner_comm]
  · rw [planar (h.one _) (h.one _) (h.one _) (h.one _) (h.one _) (h.orth _ _ h1) (h.orth _ _ h2) (h.orth _ _ h3) (h.orth _ _ h4) (h.orth _ _ h5) (h.orth _ _ h6), cc]
    rcases ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [real_inner_comm]

/-- **The pentagon equation** (2). -/
theorem Un.pentagon (v : Fin 12) (i : Fin 5) : cc u (cyc v i) = (1 - cc u (cyc v (i + 2))) * (1 - cc u (cyc v (i + 3))) := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := five i
  obtain ⟨j23, n, n2, n3⟩ := walk v (i + 2)
  have j12 := (walk v (i + 1)).1; have j34 := (walk v (i + 3)).1
  rw [f1] at j12; rw [f2] at j23 n3; rw [f3] at j34
  have c2 := h.corner v (i + 2); have c3 := h.corner v (i + 3)
  rw [f4, f2] at c2; rw [f5, f3] at c3
  rw [← h.corner v i, ← c2, ← c3]
  have S := split (h.one _) (h.one _) (h.one _) (h.orth _ _ j23) (h.orth _ _ n2) (h.orth _ _ n3)
  have p := S (u (cyc v (i + 4))) (u (cyc v (i + 1)))
  have q := S (u (cyc v (i + 4))) (u (cyc v (i + 4)))
  have r := S (u (cyc v (i + 1))) (u (cyc v (i + 1)))
  rw [h.orth _ _ j34, h.orth' _ _ j12] at p
  rw [h.orth _ _ j34, h.one] at q
  rw [h.orth' _ _ j12, h.one, real_inner_comm (u (cyc v (i + 1)))  (u (cyc v (i + 3)))] at r
  have q' : 1 - ⟪u (cyc v (i + 2)), u (cyc v (i + 4))⟫_ℝ ^ 2 = ⟪u n, u (cyc v (i + 4))⟫_ℝ ^ 2 := by linear_combination q
  have r' : 1 - ⟪u (cyc v (i + 1)), u (cyc v (i + 3))⟫_ℝ ^ 2 = ⟪u n, u (cyc v (i + 1))⟫_ℝ ^ 2 := by linear_combination r
  rw [p, q', r']; ring

theorem Un.between (e : Fin 30) : 0 < cc u e ∧ cc u e < 1 := by
  obtain ⟨j0, j1, ne, e0, n, jn, j0n, n1, en⟩ := pair_ok e
  have p := split (h.one _) (h.one _) (h.one _) (h.orth _ _ j0) (h.orth _ _ jn) (h.orth _ _ j0n) (u (pair e 1)) (u (pair e 1))
  rw [h.one, h.orth _ _ j1] at p
  constructor
  · refine lt_of_le_of_ne (sq_nonneg _) fun z => n1 ?_
    have z' := pow_eq_zero_iff two_ne_zero |>.1 z.symm
    exact h.meet e0 (h.orth' _ _ jn) (h.orth' _ _ j0n) (h.orth' _ _ j1) ((real_inner_comm _ _).trans z')
  · have s : cc u e = 1 - ⟪u n, u (pair e 1)⟫_ℝ ^ 2 := by rw [cc]; linear_combination -p
    have : 0 < ⟪u n, u (pair e 1)⟫_ℝ ^ 2 := lt_of_le_of_ne (sq_nonneg _) fun z => ne (by
      have z' := pow_eq_zero_iff two_ne_zero |>.1 z.symm
      exact h.meet en (h.orth' _ _ j0) (h.orth _ _ j0n) (h.orth' _ _ j1) ((real_inner_comm _ _).trans z'))
    linarith

/-- **All the angles are forced.** -/
theorem Un.forced (e : Fin 30) : cc u e = (3 - √5) / 2 := by
  refine all_equal (fun e => (h.between e).1) (fun e => (h.between e).2) (fun e => ?_) (fun e => ?_) e
  · obtain ⟨⟨v, i, a, b, c⟩, -⟩ := far_ok e; have := h.pentagon v i; rwa [a, ← b, ← c] at this
  · obtain ⟨-, v, i, a, b, c⟩ := far_ok e; have := h.pentagon v i; rwa [a, ← b, ← c] at this

end Dodecahedral
