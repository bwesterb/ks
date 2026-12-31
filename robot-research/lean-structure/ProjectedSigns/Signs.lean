import ProjectedSigns.Rules

/-! The same rules as statements about signs; rays turned towards the pole. -/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies

namespace ProjectedSigns

variable {p a a' b b' c d h i j t s u z : E}

theorem ne_of_height (h : 0 < ⟪p, a⟫_ℝ) : a ≠ 0 := by rintro rfl; rw [inner_zero_right] at h; exact lt_irrefl _ h
theorem pole_ne (h : 0 < ⟪p, a⟫_ℝ) : p ≠ 0 := by rintro rfl; rw [inner_zero_left] at h; exact lt_irrefl _ h

/-- Perpendicular rays, both turned towards the pole: the projections are more than 90 degrees apart. -/
theorem pl_neg (ha : 0 < ⟪p, a⟫_ℝ) (hb : 0 < ⟪p, b⟫_ℝ) (o : ⟪a, b⟫_ℝ = 0) : pl p a b < 0 := by
  unfold pl; rw [o]; have := mul_pos ha hb; linarith

theorem pl_self_pos (ha : 0 < ⟪p, a⟫_ℝ) (hb : 0 < ⟪p, b⟫_ℝ) (o : ⟪a, b⟫_ℝ = 0) : 0 < pl p a a := by
  have h1 := plane_pl p a b b
  have h2 := pl_neg ha hb o
  have h3 := inner_self_pos (pole_ne ha)
  have h4 : 0 < pl p a a * pl p b b := by rw [h1]; nlinarith [mul_self_nonneg (br p a b), mul_pos_of_neg_of_neg h2 h2]
  exact lt_of_le_of_ne (pl_nonneg p a) fun e => by rw [← e, zero_mul] at h4; exact lt_irrefl _ h4

/-! ### Formula (2) -/

/-- **Formula (2), three edges.**  On a walk `a ⊥ i ⊥ j ⊥ b` with `i`, `j` turned towards the pole the sign of `⟪a, b⟫` is the
product of the signs of `[a, j]` and `[i, b]`.  The case of a zero is included: `⟪a, b⟫ = 0` exactly if a bracket is zero. -/
theorem walk_sign (hi : 0 < ⟪p, i⟫_ℝ) (hj : 0 < ⟪p, j⟫_ℝ) (ai : ⟪a, i⟫_ℝ = 0) (ij : ⟪i, j⟫_ℝ = 0) (jb : ⟪j, b⟫_ℝ = 0) :
    SignType.sign ⟪a, b⟫_ℝ = SignType.sign (br p a j) * SignType.sign (br p i b) := by
  rw [← sign_mul, walk_identity p ai ij jb, sign_mul, sign_pos (mul_pos hi hj), mul_one]

/-- With `a ≠ j` and `b ≠ i` as rays, the inner product is not zero. -/
theorem walk_ne (hi : 0 < ⟪p, i⟫_ℝ) (hj : 0 < ⟪p, j⟫_ℝ) (ai : ⟪a, i⟫_ℝ = 0) (ij : ⟪i, j⟫_ℝ = 0) (jb : ⟪j, b⟫_ℝ = 0)
    (aj : Off j a) (bi : Off i b) : ⟪a, b⟫_ℝ ≠ 0 := by
  intro e
  have h := walk_identity p ai ij jb
  rw [e, zero_mul] at h
  rcases mul_eq_zero.1 h with h | h
  · exact neighbours_ne hi.ne' (ne_of_height hj) aj ij (sym0 ai) (by rw [br_anti, h, neg_zero])
  · exact neighbours_ne hj.ne' (ne_of_height hi) bi (sym0 ij) jb h

/-! ### Binary contexts and rule (1) -/

/-- **A binary context**: two perpendicular rays, turned towards the pole, whose plane contains the pole. -/
structure IsPair (p t s : E) : Prop where
  left : 0 < ⟪p, t⟫_ℝ
  right : 0 < ⟪p, s⟫_ℝ
  orth : ⟪t, s⟫_ℝ = 0
  span : br p t s = 0

theorem IsPair.symm (h : IsPair p t s) : IsPair p s t :=
  ⟨h.right, h.left, sym0 h.orth, by rw [br_anti, h.span, neg_zero]⟩

/-- A base `h, t, s` with a horizontal ray `h` leaves a binary context. -/
theorem IsPair.of_base (hh : h ≠ 0) (ph : ⟪p, h⟫_ℝ = 0) (ht : ⟪h, t⟫_ℝ = 0) (hs : ⟪h, s⟫_ℝ = 0) (o : ⟪t, s⟫_ℝ = 0)
    (t0 : 0 < ⟪p, t⟫_ℝ) (s0 : 0 < ⟪p, s⟫_ℝ) : IsPair p t s := by
  refine ⟨t0, s0, o, ?_⟩
  have := det_sq (p := p) h t s ht hs
  rw [ph, mul_zero] at this
  exact (mul_eq_zero.1 this).resolve_left (inner_self_pos hh).ne'

/-- **The two projections are opposite**: brackets with any `z` have opposite signs, `[z, s] = [t, z]`, up to a positive factor. -/
theorem IsPair.opposite (h : IsPair p t s) : ∃ r : ℝ, 0 < r ∧ ∀ z, br p s z = -(r * br p t z) ∧ pl p s z = -(r * pl p t z) := by
  have n := pl_neg h.left h.right h.orth
  have q := pl_self_pos h.left h.right h.orth
  refine ⟨-pl p t s / pl p t t, div_pos (neg_pos.2 n) q, fun z => ⟨?_, ?_⟩⟩
  · have := plane_br p t s z
    rw [h.span] at this
    field_simp; linarith
  · have := plane_pl p t s z
    rw [h.span] at this
    field_simp; linarith

theorem IsPair.sign (h : IsPair p t s) (z : E) : SignType.sign (br p z s) = SignType.sign (br p t z) := by
  obtain ⟨r, r0, H⟩ := h.opposite
  rw [br_anti, (H z).1, neg_neg, sign_mul, sign_pos r0, one_mul]

/-- **Rule (1), the two-sided blockers.**  `a` blocks `t`, `b` blocks `s`: the sign of `⟪a, b⟫` is `[a, s] [t, b]` and `[t, a] [t, b]`. -/
theorem blockers (h : IsPair p t s) (ta : ⟪t, a⟫_ℝ = 0) (sb : ⟪s, b⟫_ℝ = 0) :
    SignType.sign ⟪a, b⟫_ℝ = SignType.sign (br p a s) * SignType.sign (br p t b) ∧
    SignType.sign ⟪a, b⟫_ℝ = SignType.sign (br p t a) * SignType.sign (br p t b) := by
  have := walk_sign h.left h.right (sym0 ta) h.orth sb
  exact ⟨this, by rw [this, h.sign]⟩

/-- **A blocker never lies in the plane of the pair**, if it is not the partner. -/
theorem blocker_ne (h : IsPair p t s) (ta : ⟪t, a⟫_ℝ = 0) (as : Off s a) : br p t a ≠ 0 := by
  intro e
  have h1 := neighbours_ne h.left.ne' (ne_of_height h.right) as h.orth ta
  obtain ⟨r, -, H⟩ := h.opposite
  exact h1 (by rw [(H a).1, e, mul_zero, neg_zero])

/-- **Rank one**: the matrix of the inner products between the two lists of blockers has rank one, so every row of signs is the first row or its
negative.  (Exact; the pole is not needed.) -/
theorem blocker_rank {a₁ a₂ b₁ b₂ : E} (t0 : t ≠ 0) (s0 : s ≠ 0) (ts : ⟪t, s⟫_ℝ = 0) (h1 : ⟪a₁, t⟫_ℝ = 0) (h2 : ⟪a₂, t⟫_ℝ = 0) (h3 : ⟪s, b₁⟫_ℝ = 0)
    (h4 : ⟪s, b₂⟫_ℝ = 0) : ⟪a₁, b₁⟫_ℝ * ⟪a₂, b₂⟫_ℝ = ⟪a₁, b₂⟫_ℝ * ⟪a₂, b₁⟫_ℝ := by
  have pt : ⟪t + s, t⟫_ℝ ≠ 0 := by rw [inner_add_left, sym0 ts, add_zero]; exact (inner_self_pos t0).ne'
  have ps : ⟪t + s, s⟫_ℝ ≠ 0 := by rw [inner_add_left, ts, zero_add]; exact (inner_self_pos s0).ne'
  have w := fun {a b : E} (ha : ⟪a, t⟫_ℝ = 0) (hb : ⟪s, b⟫_ℝ = 0) => walk_identity (t + s) ha ts hb
  have n := mul_ne_zero pt ps
  apply mul_right_cancel₀ (mul_ne_zero n n)
  linear_combination -(⟪a₂, b₂⟫_ℝ * (⟪t + s, t⟫_ℝ * ⟪t + s, s⟫_ℝ)) * w h1 h3 - (br (t + s) a₁ s * br (t + s) t b₁) * w h2 h4
    + (⟪a₂, b₁⟫_ℝ * (⟪t + s, t⟫_ℝ * ⟪t + s, s⟫_ℝ)) * w h1 h4 + (br (t + s) a₁ s * br (t + s) t b₂) * w h2 h3

/-- **If the slot `s` has blockers `b₁`, `b₂` on both sides, every row has both signs.** -/
theorem row_both_signs {b₁ b₂ : E} (h : IsPair p t s) (ta : ⟪t, a⟫_ℝ = 0) (as : Off s a) (h1 : ⟪s, b₁⟫_ℝ = 0) (h2 : ⟪s, b₂⟫_ℝ = 0)
    (o : OppSign (br p t b₁) (br p t b₂)) : OppSign ⟪a, b₁⟫_ℝ ⟪a, b₂⟫_ℝ := by
  have n := blocker_ne h ta as
  have e1 := (blockers h ta h1).2
  have e2 := (blockers h ta h2).2
  unfold OppSign at o ⊢
  rw [← sign_eq_neg_one_iff, sign_mul] at o ⊢
  rw [e1, e2]
  have : SignType.sign (br p t a) * SignType.sign (br p t a) = 1 := by
    rcases lt_or_gt_of_ne n with n | n
    · rw [sign_neg n]; rfl
    · rw [sign_pos n]; rfl
  calc _ = (SignType.sign (br p t a) * SignType.sign (br p t a)) * (SignType.sign (br p t b₁) * SignType.sign (br p t b₂)) := by ac_rfl
    _ = -1 := by rw [this, o]; rfl

/-! ### Triangles and quarters -/

/-- **The quarter rule, opposite sides**: neighbours `a`, `b` of `i` on different sides of `i`: `[a, b]` has the sign of `[i, a]`. -/
theorem quarter_opposite (hi : 0 < ⟪p, i⟫_ℝ) (ha : 0 < ⟪p, a⟫_ℝ) (hb : 0 < ⟪p, b⟫_ℝ) (ia : ⟪i, a⟫_ℝ = 0) (ib : ⟪i, b⟫_ℝ = 0)
    (o : OppSign (br p i a) (br p i b)) : SameSign (br p a b) (br p i a) := by
  have q := pl_self_pos hi ha ia
  have n1 := pl_neg hi ha ia
  have n2 := pl_neg hi hb ib
  have k := plane_br p i a b
  unfold OppSign at o; unfold SameSign
  have : 0 < pl p i i * (br p a b * br p i a) := by
    have : pl p i i * (br p a b * br p i a) = -pl p i a * -(br p i a * br p i b) + br p i a ^ 2 * -pl p i b := by
      rw [← mul_assoc, k]; ring
    rw [this]
    have h1 := mul_pos (neg_pos.2 n1) (neg_pos.2 o)
    have h2 := mul_nonneg (sq_nonneg (br p i a)) (neg_pos.2 n2).le
    linarith
  exact (pos_iff_pos_of_mul_pos this).1 q

/-- **The quarter rule, one side**: neighbours `a`, `b` of `i` that are not on different sides of `i` (zero allowed) have `⟪a, b⟫ > 0`. -/
theorem quarter_same (hi : 0 < ⟪p, i⟫_ℝ) (ha : 0 < ⟪p, a⟫_ℝ) (hb : 0 < ⟪p, b⟫_ℝ) (ia : ⟪i, a⟫_ℝ = 0) (ib : ⟪i, b⟫_ℝ = 0)
    (o : 0 ≤ br p i a * br p i b) : 0 < ⟪a, b⟫_ℝ := by
  have q := pl_self_pos hi ha ia
  have n1 := pl_neg hi ha ia
  have n2 := pl_neg hi hb ib
  have P := inner_self_pos (pole_ne hi)
  have k := plane_pl p i a b
  have h1 : 0 < pl p a b := by
    have : 0 < pl p i i * pl p a b := by rw [k]; have := mul_pos_of_neg_of_neg n1 n2; positivity
    exact (pos_iff_pos_of_mul_pos this).1 q
  have h2 : 0 < ⟪p, p⟫_ℝ * ⟪a, b⟫_ℝ := by unfold pl at h1; have := mul_pos ha hb; linarith
  exact (pos_iff_pos_of_mul_pos h2).1 P

/-- **The triangle rule**: in an orthogonal triple turned towards the pole `[a, b]`, `[b, c]`, `[c, a]` have one sign, not zero. -/
theorem triangle (ha : 0 < ⟪p, a⟫_ℝ) (hb : 0 < ⟪p, b⟫_ℝ) (hc : 0 < ⟪p, c⟫_ℝ) (ab : ⟪a, b⟫_ℝ = 0) (ac : ⟪a, c⟫_ℝ = 0)
    (bc : ⟪b, c⟫_ℝ = 0) : SameSign (br p a b) (br p b c) ∧ SameSign (br p b c) (br p c a) ∧ SameSign (br p c a) (br p a b) := by
  have A := inner_self_pos (ne_of_height ha)
  have B := inner_self_pos (ne_of_height hb)
  have C := inner_self_pos (ne_of_height hc)
  have e1 := triple_bracket p ac bc
  have e2 := triple_bracket p (sym0 ab) (sym0 ac)
  have e3 := triple_bracket p (sym0 bc) ab
  have r1 : br b c a = br a b c := by simp only [br_coord]; ring
  have r2 : br c a b = br a b c := by simp only [br_coord]; ring
  rw [r1] at e2; rw [r2] at e3
  have D : 0 < br a b c ^ 2 := by
    have : br a b c ^ 2 = ⟪a, a⟫_ℝ * ⟪b, b⟫_ℝ * ⟪c, c⟫_ℝ - ⟪a, a⟫_ℝ * ⟪b, c⟫_ℝ ^ 2 - ⟪b, b⟫_ℝ * ⟪a, c⟫_ℝ ^ 2 - ⟪c, c⟫_ℝ * ⟪a, b⟫_ℝ ^ 2
        + 2 * ⟪a, b⟫_ℝ * ⟪a, c⟫_ℝ * ⟪b, c⟫_ℝ := by simp only [br_coord, inner_coord]; ring
    rw [this, ab, ac, bc]; have := mul_pos (mul_pos A B) C; nlinarith
  have go : ∀ {P Q x y X Y : ℝ}, 0 < P → 0 < Q → 0 < X → 0 < Y → P * x = br a b c * X → Q * y = br a b c * Y → SameSign x y := by
    intro P Q x y X Y hP hQ hX hY h1 h2
    have : 0 < (P * Q) * (x * y) := by
      have : (P * Q) * (x * y) = br a b c ^ 2 * (X * Y) := by linear_combination (Q * y) * h1 + (br a b c * X) * h2
      rw [this]; positivity
    exact (pos_iff_pos_of_mul_pos this).1 (mul_pos hP hQ)
  exact ⟨go C A hc ha e1 e2, go A B ha hb e2 e3, go B C hb hc e3 e1⟩

/-! ### Three neighbours and four directions: if two terms have one sign, the third has the other -/

theorem third_opposite {x y z : ℝ} (h : x + y + z = 0) (s : SameSign x y) : OppSign z x := by
  unfold SameSign at s; unfold OppSign
  have : z * x = -(x ^ 2 + x * y) := by linear_combination x * h
  rw [this]; nlinarith [sq_nonneg x]

/-- **The three-neighbour rule** in the form of 057zd: `⟪c, z⟫ = λ ⟪a, z⟫ + μ ⟪b, z⟫`, with `λ` of the sign `[c, b] [a, b]` and `μ` of the sign
`[a, c] [a, b]`. -/
theorem three_coefficients (hi : i ≠ 0) (ia : ⟪i, a⟫_ℝ = 0) (ib : ⟪i, b⟫_ℝ = 0) (ic : ⟪i, c⟫_ℝ = 0) (n : br p a b ≠ 0) (z : E) :
    ⟪c, z⟫_ℝ = (br p c b * br p a b / br p a b ^ 2) * ⟪a, z⟫_ℝ + (br p a c * br p a b / br p a b ^ 2) * ⟪b, z⟫_ℝ := by
  have h := three_neighbours p z hi ia ib ic
  rw [br_anti p b c, br_anti p c a]
  field_simp
  linear_combination h

/-! ### The initial signs -/

/-- Projections at most 90 degrees apart: the inner product is positive. -/
theorem initial_active (ha : 0 < ⟪p, a⟫_ℝ) (hb : 0 < ⟪p, b⟫_ℝ) (h : 0 ≤ pl p a b) : 0 < ⟪a, b⟫_ℝ := by
  have P := inner_self_pos (pole_ne ha)
  have h2 : 0 < ⟪p, p⟫_ℝ * ⟪a, b⟫_ℝ := by unfold pl at h; have := mul_pos ha hb; linarith
  exact (pos_iff_pos_of_mul_pos h2).1 P

/-- With a horizontal ray the sign is that of the projections, zero included. -/
theorem initial_horizontal (hp : p ≠ 0) (hh : ⟪p, h⟫_ℝ = 0) (a : E) : SignType.sign ⟪h, a⟫_ℝ = SignType.sign (pl p h a) := by
  have : pl p h a = ⟪p, p⟫_ℝ * ⟪h, a⟫_ℝ := by unfold pl; rw [hh]; ring
  rw [this, sign_mul, sign_pos (inner_self_pos hp), one_mul]

/-- The expansion of the pole in an orthogonal triple. -/
theorem expansion (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (ab : ⟪a, b⟫_ℝ = 0) (ac : ⟪a, c⟫_ℝ = 0) (bc : ⟪b, c⟫_ℝ = 0) (p z : E) :
    ⟪p, z⟫_ℝ = ⟪p, a⟫_ℝ / ⟪a, a⟫_ℝ * ⟪a, z⟫_ℝ + ⟪p, b⟫_ℝ / ⟪b, b⟫_ℝ * ⟪b, z⟫_ℝ + ⟪p, c⟫_ℝ / ⟪c, c⟫_ℝ * ⟪c, z⟫_ℝ := by
  have A := (inner_self_pos ha).ne'
  have B := (inner_self_pos hb).ne'
  have C := (inner_self_pos hc).ne'
  have e1 := triple_bracket p ac bc
  have e2 := triple_bracket p (sym0 ab) (sym0 ac)
  have e3 := triple_bracket p (sym0 bc) ab
  have r1 : br b c a = br a b c := by simp only [br_coord]; ring
  have r2 : br c a b = br a b c := by simp only [br_coord]; ring
  rw [r1] at e2; rw [r2] at e3
  have D : br a b c ≠ 0 := by
    have : br a b c ^ 2 = ⟪a, a⟫_ℝ * ⟪b, b⟫_ℝ * ⟪c, c⟫_ℝ := by
      have : br a b c ^ 2 = ⟪a, a⟫_ℝ * ⟪b, b⟫_ℝ * ⟪c, c⟫_ℝ - ⟪a, a⟫_ℝ * ⟪b, c⟫_ℝ ^ 2 - ⟪b, b⟫_ℝ * ⟪a, c⟫_ℝ ^ 2 - ⟪c, c⟫_ℝ * ⟪a, b⟫_ℝ ^ 2
          + 2 * ⟪a, b⟫_ℝ * ⟪a, c⟫_ℝ * ⟪b, c⟫_ℝ := by simp only [br_coord, inner_coord]; ring
      rw [this, ab, ac, bc]; ring
    intro e; rw [e] at this
    exact mul_ne_zero (mul_ne_zero A B) C (by rw [← this]; ring)
  have h := three_general p a b c z
  apply mul_left_cancel₀ D
  rw [← h]
  have f1 : br p a b = br a b c * ⟪p, c⟫_ℝ / ⟪c, c⟫_ℝ := by rw [eq_div_iff C, mul_comm, e1]
  have f2 : br p b c = br a b c * ⟪p, a⟫_ℝ / ⟪a, a⟫_ℝ := by rw [eq_div_iff A, mul_comm, e2]
  have f3 : br p c a = br a b c * ⟪p, b⟫_ℝ / ⟪b, b⟫_ℝ := by rw [eq_div_iff B, mul_comm, e3]
  rw [f1, f2, f3]; ring

/-- **A full context**: if `⟪a, z⟫` and `⟪b, z⟫` are not positive, then `⟪c, z⟫` is. -/
theorem full_positive (ha : 0 < ⟪p, a⟫_ℝ) (hb : 0 < ⟪p, b⟫_ℝ) (hc : 0 < ⟪p, c⟫_ℝ) (ab : ⟪a, b⟫_ℝ = 0) (ac : ⟪a, c⟫_ℝ = 0)
    (bc : ⟪b, c⟫_ℝ = 0) (hz : 0 < ⟪p, z⟫_ℝ) (az : ⟪a, z⟫_ℝ ≤ 0) (bz : ⟪b, z⟫_ℝ ≤ 0) : 0 < ⟪c, z⟫_ℝ := by
  have h := expansion (ne_of_height ha) (ne_of_height hb) (ne_of_height hc) ab ac bc p z
  have A := div_pos ha (inner_self_pos (ne_of_height ha))
  have B := div_pos hb (inner_self_pos (ne_of_height hb))
  have C := div_pos hc (inner_self_pos (ne_of_height hc))
  have h1 := mul_nonneg A.le (neg_nonneg.2 az)
  have h2 := mul_nonneg B.le (neg_nonneg.2 bz)
  exact (pos_iff_pos_of_mul_pos (by linarith : 0 < ⟪p, c⟫_ℝ / ⟪c, c⟫_ℝ * ⟪c, z⟫_ℝ)).1 C

theorem IsPair.expansion (h : IsPair p t s) (z : E) :
    ⟪p, z⟫_ℝ = ⟪p, t⟫_ℝ / ⟪t, t⟫_ℝ * ⟪t, z⟫_ℝ + ⟪p, s⟫_ℝ / ⟪s, s⟫_ℝ * ⟪s, z⟫_ℝ := by
  have t0 := ne_of_height h.left
  have s0 := ne_of_height h.right
  have off : Off t s := fun r e => by
    have := h.orth; rw [e, real_inner_smul_right] at this
    have r0 := (mul_eq_zero.1 this).resolve_right (inner_self_pos t0).ne'
    rw [r0, zero_smul] at e; exact s0 e
  have := ProjectedSigns.expansion t0 s0 (cross_ne t0 off) h.orth (sym0 (cross_orth_left t s)) (sym0 (cross_orth_right t s)) p z
  have e : ⟪p, cross t s⟫_ℝ = 0 := h.span
  rw [this, e]; ring

/-- **A binary context**: if `⟪t, z⟫` is not positive, then `⟪s, z⟫` is. -/
theorem IsPair.positive (h : IsPair p t s) (hz : 0 < ⟪p, z⟫_ℝ) (tz : ⟪t, z⟫_ℝ ≤ 0) : 0 < ⟪s, z⟫_ℝ := by
  have e := h.expansion z
  have A := div_pos h.left (inner_self_pos (ne_of_height h.left))
  have B := div_pos h.right (inner_self_pos (ne_of_height h.right))
  have h1 := mul_nonneg A.le (neg_nonneg.2 tz)
  exact (pos_iff_pos_of_mul_pos (by linarith : 0 < ⟪p, s⟫_ℝ / ⟪s, s⟫_ℝ * ⟪s, z⟫_ℝ)).1 B

/-- The squared heights of a pair add up to one. -/
theorem IsPair.heights (h : IsPair p t s) : ⟪p, t⟫_ℝ ^ 2 * ⟪s, s⟫_ℝ + ⟪p, s⟫_ℝ ^ 2 * ⟪t, t⟫_ℝ = ⟪p, p⟫_ℝ * ⟪t, t⟫_ℝ * ⟪s, s⟫_ℝ := by
  have A := (inner_self_pos (ne_of_height h.left)).ne'
  have B := (inner_self_pos (ne_of_height h.right)).ne'
  have e := h.expansion p
  rw [real_inner_comm p t, real_inner_comm p s] at e
  field_simp at e
  linarith

/-- **A contact between two binary contexts**: the product of the two opposite slots is positive too.  Only `a' ≠ b` as rays is used. -/
theorem contact_opposite (h : IsPair p a a') (k : IsPair p b b') (ab : ⟪a, b⟫_ℝ = 0) (n : Off a' b) : 0 < ⟪a', b'⟫_ℝ := by
  have A := inner_self_pos (ne_of_height h.left)
  have A' := inner_self_pos (ne_of_height h.right)
  have B := inner_self_pos (ne_of_height k.left)
  have B' := inner_self_pos (ne_of_height k.right)
  have n0 : br p a b ≠ 0 := blocker_ne h ab n
  have sq : br p a b ^ 2 = ⟪p, p⟫_ℝ * ⟪a, a⟫_ℝ * ⟪b, b⟫_ℝ - ⟪p, a⟫_ℝ ^ 2 * ⟪b, b⟫_ℝ - ⟪p, b⟫_ℝ ^ 2 * ⟪a, a⟫_ℝ
      - ⟪p, p⟫_ℝ * ⟪a, b⟫_ℝ ^ 2 + 2 * ⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ * ⟪a, b⟫_ℝ := by
    simp only [br_coord, inner_coord]; ring
  rw [ab] at sq
  have pos : 0 < br p a b ^ 2 := by positivity
  have e1 := h.expansion b'
  have e2 := k.expansion a
  rw [real_inner_comm a b, ab, mul_zero, zero_add, real_inner_comm a b'] at e2
  have hh := k.heights
  have pa := h.left; have pa' := h.right; have pb := k.left; have pb' := k.right
  have e3 : ⟪a, b'⟫_ℝ = ⟪p, a⟫_ℝ * ⟪b', b'⟫_ℝ / ⟪p, b'⟫_ℝ := by
    rw [e2]; field_simp
  rw [e3] at e1
  have key : ⟪b, b⟫_ℝ * ⟪p, b'⟫_ℝ * ⟪a, a⟫_ℝ * ⟪p, a'⟫_ℝ * ⟪a', b'⟫_ℝ = ⟪a', a'⟫_ℝ * ⟪b', b'⟫_ℝ * br p a b ^ 2 := by
    field_simp at e1
    rw [sq]
    linear_combination -⟪b, b⟫_ℝ * e1 + ⟪a, a⟫_ℝ * ⟪a', a'⟫_ℝ * hh
  have : 0 < (⟪b, b⟫_ℝ * ⟪p, b'⟫_ℝ * ⟪a, a⟫_ℝ * ⟪p, a'⟫_ℝ) * ⟪a', b'⟫_ℝ := by rw [key]; positivity
  exact (pos_iff_pos_of_mul_pos this).1 (by positivity)

/-- **At most 45 degrees from the pole** (squared height at least one half). -/
def Short (p t : E) : Prop := ⟪p, p⟫_ℝ * ⟪t, t⟫_ℝ ≤ 2 * ⟪p, t⟫_ℝ ^ 2

/-- One slot of a pair is short. -/
theorem IsPair.short (h : IsPair p t s) : Short p t ∨ Short p s := by
  by_contra! c
  obtain ⟨c1, c2⟩ := c
  unfold Short at c1 c2; push Not at c1 c2
  have A := inner_self_pos (ne_of_height h.left)
  have B := inner_self_pos (ne_of_height h.right)
  have e := h.heights
  nlinarith [mul_lt_mul_of_pos_right c1 B, mul_lt_mul_of_pos_right c2 A]

/-- **Two short rays that are not over one line have a positive product**; no pair is needed. -/
theorem short_general (ht : 0 < ⟪p, t⟫_ℝ) (hu : 0 < ⟪p, u⟫_ℝ) (st : Short p t) (su : Short p u) (n : br p t u ≠ 0) :
    0 < ⟪t, u⟫_ℝ := by
  have P := inner_self_pos (pole_ne ht)
  have k := plane_pl p t u u
  have h1 : pl p t t ≤ ⟪p, t⟫_ℝ ^ 2 := by unfold Short at st; unfold pl; nlinarith
  have h2 : pl p u u ≤ ⟪p, u⟫_ℝ ^ 2 := by unfold Short at su; unfold pl; nlinarith
  have h3 : pl p t t * pl p u u ≤ ⟪p, t⟫_ℝ ^ 2 * ⟪p, u⟫_ℝ ^ 2 := mul_le_mul h1 h2 (pl_nonneg _ _) (sq_nonneg _)
  have h4 : 0 < br p t u ^ 2 := by positivity
  have h5 : pl p t u ^ 2 < (⟪p, t⟫_ℝ * ⟪p, u⟫_ℝ) ^ 2 := by nlinarith [mul_pos P h4]
  have h6 := (abs_lt_of_sq_lt_sq h5 (mul_pos ht hu).le)
  have h7 : 0 < ⟪p, p⟫_ℝ * ⟪t, u⟫_ℝ := by
    have := (abs_lt.1 (by simpa using h6)).1
    unfold pl at this; linarith
  exact (pos_iff_pos_of_mul_pos h7).1 P

/-- **Two short slots in different pairs have a positive product.**  Only `u ≠ t'` as rays is used for the second one. -/
theorem short_positive (h : IsPair p t s) (hu : 0 < ⟪p, u⟫_ℝ) (st : Short p t) (su : Short p u) (n : Off s u) : 0 < ⟪t, u⟫_ℝ := by
  by_cases e : br p t u = 0
  · by_cases o : ⟪t, u⟫_ℝ = 0
    · exact absurd e (blocker_ne h o n)
    · by_contra c
      have c' : ⟪t, u⟫_ℝ < 0 := lt_of_le_of_ne (not_lt.1 c) o
      have P := inner_self_pos (pole_ne hu)
      have k := plane_pl p t u u
      have h1 : pl p t t ≤ ⟪p, t⟫_ℝ ^ 2 := by unfold Short at st; unfold pl; nlinarith
      have h2 : pl p u u ≤ ⟪p, u⟫_ℝ ^ 2 := by unfold Short at su; unfold pl; nlinarith
      have h3 : pl p t t * pl p u u ≤ ⟪p, t⟫_ℝ ^ 2 * ⟪p, u⟫_ℝ ^ 2 := mul_le_mul h1 h2 (pl_nonneg _ _) (sq_nonneg _)
      rw [e] at k
      have h4 : pl p t u < -(⟪p, t⟫_ℝ * ⟪p, u⟫_ℝ) := by unfold pl; nlinarith
      nlinarith [mul_pos h.left hu]
  · exact short_general h.left hu st su e

end ProjectedSigns
