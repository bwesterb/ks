import QuarticMaximum.Statement

/-!
# The maximum step in degree four

At a maximiser `(x, a, b)` of `Re Q(m,m,m,m)`, `m = a + i b`, over orthonormal triples:

* `maximum_step` : `Re Q(x,m,m,m) = 0` and `Im Q(x,m,m,m) = 0`  (the two real identities);
* `maximiser_im4` : `Im Q(m,m,m,m) = 0`;  `maximiser_nonneg` : `0 ≤ Re Q(m,m,m,m)`;
* `exists_maximiser` : a maximiser exists, for every symmetric four-linear form.

Also the law for a turn in the plane of `a, b` (`re4_turn`), the sum of the quartic over the bases
through `x` (`pencil`), and `invisible`: the part `|s|² H(s,s)` of a quartic contributes nothing to
any of the four expressions.
-/

open scoped InnerProductSpace
open TriangleRules (E)
open Real

namespace QuarticMaximum

variable {Q : E → E → E → E → ℝ}

namespace IsQuartic

theorem add2 (h : IsQuartic Q) (x y y' z w : E) : Q x (y + y') z w = Q x y z w + Q x y' z w := by
  rw [h.swap12, h.add, h.swap12 y, h.swap12 y']
theorem add3 (h : IsQuartic Q) (x y z z' w : E) : Q x y (z + z') w = Q x y z w + Q x y z' w := by
  rw [h.swap23, h.add2, h.swap23 x z, h.swap23 x z']
theorem add4 (h : IsQuartic Q) (x y z w w' : E) : Q x y z (w + w') = Q x y z w + Q x y z w' := by
  rw [h.swap34, h.add3, h.swap34 x y w, h.swap34 x y w']
theorem smul2 (h : IsQuartic Q) (r : ℝ) (x y z w : E) : Q x (r • y) z w = r * Q x y z w := by
  rw [h.swap12, h.smul, h.swap12 y]
theorem smul3 (h : IsQuartic Q) (r : ℝ) (x y z w : E) : Q x y (r • z) w = r * Q x y z w := by
  rw [h.swap23, h.smul2, h.swap23 x z]
theorem smul4 (h : IsQuartic Q) (r : ℝ) (x y z w : E) : Q x y z (r • w) = r * Q x y z w := by
  rw [h.swap34, h.smul3, h.swap34 x y w]

/-! Words in two letters, brought to one order. -/
theorem w31a (h : IsQuartic Q) (p q : E) : Q q p q q = Q p q q q := h.swap12 _ _ _ _
theorem w31b (h : IsQuartic Q) (p q : E) : Q q q p q = Q p q q q := by rw [h.swap23, h.swap12]
theorem w31c (h : IsQuartic Q) (p q : E) : Q q q q p = Q p q q q := by rw [h.swap34, h.w31b]
theorem w22a (h : IsQuartic Q) (p q : E) : Q p q p q = Q p p q q := h.swap23 _ _ _ _
theorem w22b (h : IsQuartic Q) (p q : E) : Q p q q p = Q p p q q := by rw [h.swap34, h.swap23]
theorem w22c (h : IsQuartic Q) (p q : E) : Q q p p q = Q p p q q := by rw [h.swap12, h.swap23]
theorem w22d (h : IsQuartic Q) (p q : E) : Q q p q p = Q p p q q := by rw [h.swap12, h.w22b]
theorem w22e (h : IsQuartic Q) (p q : E) : Q q q p p = Q p p q q := by rw [h.swap23, h.w22d]

end IsQuartic

/-! ### Turned triples -/

theorem IsTriple.turn_ab {x a b : E} (h : IsTriple x a b) {c s : ℝ} (k : c * c + s * s = 1) :
    IsTriple x (c • a + s • b) (c • b + (-s) • a) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have h6' : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h6
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h2, h3, h4, h5, h6, h6',
      conj_trivial] <;>
    first | ring1 | linear_combination k

theorem IsTriple.turn_xa {x a b : E} (h : IsTriple x a b) {c s : ℝ} (k : c * c + s * s = 1) :
    IsTriple (c • x + s • a) (c • a + (-s) • x) b := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have h4' : ⟪a, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact h4
  refine ⟨?_, ?_, h3, ?_, ?_, ?_⟩ <;>
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h1, h2, h4, h4', h5, h6,
      conj_trivial] <;>
    first | ring1 | linear_combination k

theorem IsTriple.turn_xb {x a b : E} (h : IsTriple x a b) {c s : ℝ} (k : c * c + s * s = 1) :
    IsTriple (c • x + s • b) a (c • b + (-s) • x) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have h4' : ⟪a, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact h4
  have h5' : ⟪b, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact h5
  have h6' : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h6
  refine ⟨?_, h2, ?_, ?_, ?_, ?_⟩ <;>
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h1, h3, h4, h4', h5, h5',
      h6, h6', conj_trivial] <;>
    first | ring1 | linear_combination k

theorem cs (θ : ℝ) : cos θ * cos θ + sin θ * sin θ = 1 := by
  have := sin_sq_add_cos_sq θ
  linear_combination this

/-- A maximiser over all triples is a maximiser on the two turns. -/
theorem IsMaximiser.onTurns {x a b : E} (h : IsMaximiser Q x a b) : IsMaximiserOnTurns Q x a b :=
  ⟨fun θ => h.2 _ _ _ (h.1.turn_xa (cs θ)), fun θ => h.2 _ _ _ (h.1.turn_xb (cs θ))⟩

/-! ### The three turns as polynomials in the cosine and the sine -/

/-- Turn in the plane of `x, a`. -/
theorem re4_turn_xa (hQ : IsQuartic Q) (x a b : E) (c s : ℝ) :
    re4 Q (c • a + (-s) • x) b =
      Q a a a a * (c ^ 4 * s ^ 0) + (-4 * Q x a a a) * (c ^ 3 * s ^ 1) + (6 * Q x x a a) * (c ^ 2 * s ^ 2)
        + (-4 * Q a x x x) * (c ^ 1 * s ^ 3) + Q x x x x * (c ^ 0 * s ^ 4) + (-6 * Q a a b b) * (c ^ 2 * s ^ 0)
        + (12 * Q x a b b) * (c ^ 1 * s ^ 1) + (-6 * Q x x b b) * (c ^ 0 * s ^ 2) + Q b b b b * (c ^ 0 * s ^ 0) := by
  simp only [re4, hQ.add, hQ.add2, hQ.add3, hQ.add4, hQ.smul, hQ.smul2, hQ.smul3, hQ.smul4,
    hQ.w31a x a, hQ.w31b x a, hQ.w31c x a, hQ.w31a a x, hQ.w31b a x, hQ.w31c a x,
    hQ.w22a x a, hQ.w22b x a, hQ.w22c x a, hQ.w22d x a, hQ.w22e x a, hQ.swap12 a x b b]
  ring

/-- Turn in the plane of `x, b`. -/
theorem re4_turn_xb (hQ : IsQuartic Q) (x a b : E) (c s : ℝ) :
    re4 Q a (c • b + (-s) • x) =
      Q b b b b * (c ^ 4 * s ^ 0) + (-4 * Q x b b b) * (c ^ 3 * s ^ 1) + (6 * Q x x b b) * (c ^ 2 * s ^ 2)
        + (-4 * Q b x x x) * (c ^ 1 * s ^ 3) + Q x x x x * (c ^ 0 * s ^ 4) + (-6 * Q a a b b) * (c ^ 2 * s ^ 0)
        + (12 * Q x a a b) * (c ^ 1 * s ^ 1) + (-6 * Q x x a a) * (c ^ 0 * s ^ 2) + Q a a a a * (c ^ 0 * s ^ 0) := by
  have e1 : Q a a x b = Q x a a b := by rw [hQ.swap23, hQ.swap12]
  have e2 : Q a a b x = Q x a a b := by rw [hQ.swap34, e1]
  simp only [re4, hQ.add, hQ.add2, hQ.add3, hQ.add4, hQ.smul, hQ.smul2, hQ.smul3, hQ.smul4,
    hQ.w31a x b, hQ.w31b x b, hQ.w31c x b, hQ.w31a b x, hQ.w31b b x, hQ.w31c b x,
    hQ.w22a x b, hQ.w22b x b, hQ.w22c x b, hQ.w22d x b, hQ.w22e x b, hQ.w22e x a, e1, e2]
  ring

/-- **Turn in the plane of `a, b`**: `m` becomes `(c - i s) m`, so `Q(m,m,m,m)` is multiplied by
`(c - i s)⁴`.  For `c = cos θ`, `s = sin θ` the right side is `cos 4θ · re4 + sin 4θ · im4`.  No relation
between `c` and `s` is needed. -/
theorem re4_turn (hQ : IsQuartic Q) (a b : E) (c s : ℝ) :
    re4 Q (c • a + s • b) (c • b + (-s) • a) =
      (c ^ 4 - 6 * c ^ 2 * s ^ 2 + s ^ 4) * re4 Q a b + (4 * c ^ 3 * s - 4 * c * s ^ 3) * im4 Q a b := by
  simp only [re4, im4, hQ.add, hQ.add2, hQ.add3, hQ.add4, hQ.smul, hQ.smul2, hQ.smul3, hQ.smul4,
    hQ.w31a a b, hQ.w31b a b, hQ.w31c a b, hQ.w31a b a, hQ.w31b b a, hQ.w31c b a,
    hQ.w22a a b, hQ.w22b a b, hQ.w22c a b, hQ.w22d a b, hQ.w22e a b]
  ring

/-- **The quartic summed over a base through `x`**: for the base `x, c a + s b, c b - s a` the sum of
`q` over the two turning members is a constant plus a quarter of the turning part.  So the sum of `q`
over the bases through `x` is `q(x) + ¾ mid + ¼ (cos 4θ · re4 + sin 4θ · im4)`. -/
theorem pencil (hQ : IsQuartic Q) (a b : E) {c s : ℝ} (k : c * c + s * s = 1) :
    Q (c • a + s • b) (c • a + s • b) (c • a + s • b) (c • a + s • b)
      + Q (c • b + (-s) • a) (c • b + (-s) • a) (c • b + (-s) • a) (c • b + (-s) • a) =
      3 / 4 * mid Q a b
        + 1 / 4 * ((c ^ 4 - 6 * c ^ 2 * s ^ 2 + s ^ 4) * re4 Q a b + (4 * c ^ 3 * s - 4 * c * s ^ 3) * im4 Q a b) := by
  simp only [re4, im4, mid, hQ.add, hQ.add2, hQ.add3, hQ.add4, hQ.smul, hQ.smul2, hQ.smul3, hQ.smul4,
    hQ.w31a a b, hQ.w31b a b, hQ.w31c a b, hQ.w31a b a, hQ.w31b b a, hQ.w31c b a,
    hQ.w22a a b, hQ.w22b a b, hQ.w22c a b, hQ.w22d a b, hQ.w22e a b]
  linear_combination ((3 / 4 * (Q a a a a + Q b b b b) + 3 / 2 * Q a a b b) * (c * c + s * s + 1)) * k

/-! ### Derivatives at angle zero -/

theorem mono (K : ℝ) (i j : ℕ) :
    HasDerivAt (fun θ : ℝ => K * (cos θ ^ i * sin θ ^ j)) (if j = 1 then K else 0) 0 := by
  have dc : HasDerivAt cos 0 0 := by simpa using hasDerivAt_cos 0
  have ds : HasDerivAt sin 1 0 := by simpa using hasDerivAt_sin 0
  have d := ((dc.fun_pow i).fun_mul (ds.fun_pow j)).const_mul K
  refine d.congr_deriv ?_
  rcases j with _ | _ | j <;> simp

/-- Nine terms; the derivative at 0 is the sum of the coefficients of the terms with `sin` to the first
power. -/
theorem crit9 {f : ℝ → ℝ} {K : Fin 9 → ℝ} (i j : Fin 9 → ℕ)
    (e : ∀ θ, f θ = ∑ t, K t * (cos θ ^ i t * sin θ ^ j t)) (m : ∀ θ, f θ ≤ f 0) :
    ∑ t, (if j t = 1 then K t else 0) = 0 := by
  have d : HasDerivAt (fun θ : ℝ => ∑ t, K t * (cos θ ^ i t * sin θ ^ j t)) (∑ t, if j t = 1 then K t else 0) 0 :=
    HasDerivAt.fun_sum fun t _ => mono (K t) (i t) (j t)
  have fe : f = fun θ : ℝ => ∑ t, K t * (cos θ ^ i t * sin θ ^ j t) := funext e
  have lm : IsLocalMax f 0 := Filter.Eventually.of_forall m
  rw [fe] at lm
  exact lm.hasDerivAt_eq_zero d

/-! ### The main theorems -/

/-- **The maximum step in degree four** (problem 33 of 076; note 10, section 1).  Let `Q` be a symmetric
four-linear form on ℝ³ and `x, a, b` vectors such that `Re Q(m,m,m,m) = Q(a,a,a,a) - 6 Q(a,a,b,b) + Q(b,b,b,b)`
does not increase when `a` or `b` turns towards `x`.  Then `Q(x,m,m,m) = 0`:

    Q(x,a,a,a) - 3 Q(x,a,b,b) = 0      and      3 Q(x,a,a,b) - Q(x,b,b,b) = 0.

Nothing is assumed about the Laplacian of the quartic, and orthogonality of `x, a, b` is not used
either. -/
theorem maximum_step_onTurns (hQ : IsQuartic Q) {x a b : E} (h : IsMaximiserOnTurns Q x a b) :
    re3 Q x a b = 0 ∧ im3 Q x a b = 0 := by
  have z : ∀ y : E, cos 0 • y + (-sin 0) • x = y := fun y => by simp
  constructor
  · have k := crit9 (f := fun θ => re4 Q (cos θ • a + (-sin θ) • x) b)
      (K := ![Q a a a a, -4 * Q x a a a, 6 * Q x x a a, -4 * Q a x x x, Q x x x x, -6 * Q a a b b,
        12 * Q x a b b, -6 * Q x x b b, Q b b b b])
      ![4, 3, 2, 1, 0, 2, 1, 0, 0] ![0, 1, 2, 3, 4, 0, 1, 2, 0]
      (fun θ => by rw [re4_turn_xa hQ]; simp [Fin.sum_univ_succ]; ring)
      (fun θ => by simp only [z]; exact h.1 θ)
    simp [Fin.sum_univ_succ] at k
    simp only [re3]; linarith
  · have k := crit9 (f := fun θ => re4 Q a (cos θ • b + (-sin θ) • x))
      (K := ![Q b b b b, -4 * Q x b b b, 6 * Q x x b b, -4 * Q b x x x, Q x x x x, -6 * Q a a b b,
        12 * Q x a a b, -6 * Q x x a a, Q a a a a])
      ![4, 3, 2, 1, 0, 2, 1, 0, 0] ![0, 1, 2, 3, 4, 0, 1, 2, 0]
      (fun θ => by rw [re4_turn_xb hQ]; simp [Fin.sum_univ_succ]; ring)
      (fun θ => by simp only [z]; exact h.2 θ)
    simp [Fin.sum_univ_succ] at k
    simp only [im3]; linarith

/-- **The maximum step in degree four**, at a maximiser over all orthonormal triples: the two real
identities `Re Q(x,m,m,m) = 0` and `Im Q(x,m,m,m) = 0` for the third axis `x`. -/
theorem maximum_step (hQ : IsQuartic Q) {x a b : E} (h : IsMaximiser Q x a b) :
    Q x a a a - 3 * Q x a b b = 0 ∧ 3 * Q x a a b - Q x b b b = 0 :=
  maximum_step_onTurns hQ h.onTurns

/-- At a maximiser `Q(m,m,m,m)` is real: `Q(a,a,a,b) = Q(a,b,b,b)`. -/
theorem maximiser_im4 (hQ : IsQuartic Q) {x a b : E} (h : IsMaximiser Q x a b) : im4 Q a b = 0 := by
  have k := crit9 (f := fun θ => re4 Q (cos θ • a + sin θ • b) (cos θ • b + (-sin θ) • a))
    (K := ![re4 Q a b, -6 * re4 Q a b, re4 Q a b, 4 * im4 Q a b, -4 * im4 Q a b, 0, 0, 0, 0])
    ![4, 2, 0, 3, 1, 0, 0, 0, 0] ![0, 2, 4, 1, 3, 0, 0, 0, 0]
    (fun θ => by rw [re4_turn hQ]; simp [Fin.sum_univ_succ]; ring)
    (fun θ => by
      have := h.2 _ _ _ (h.1.turn_ab (cs θ))
      simpa using this)
  simp [Fin.sum_univ_succ] at k
  linarith

/-- At a maximiser `Q(m,m,m,m)` is not negative (a turn by 45 degrees changes its sign). -/
theorem maximiser_nonneg (hQ : IsQuartic Q) {x a b : E} (h : IsMaximiser Q x a b) : 0 ≤ re4 Q a b := by
  have s2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have k : (√2 / 2) * (√2 / 2) + (√2 / 2) * (√2 / 2) = 1 := by linear_combination (1 / 2 : ℝ) * s2
  have m := h.2 _ _ _ (h.1.turn_ab k)
  rw [re4_turn hQ] at m
  have p2 : (√2 / 2) ^ 2 = 1 / 2 := by linear_combination (1 / 4 : ℝ) * s2
  have e1 : (√2 / 2) ^ 4 - 6 * (√2 / 2) ^ 2 * (√2 / 2) ^ 2 + (√2 / 2) ^ 4 = -1 := by
    have : (√2 / 2) ^ 4 = ((√2 / 2) ^ 2) ^ 2 := by ring
    rw [this, p2]; norm_num
  have e2 : 4 * (√2 / 2) ^ 3 * (√2 / 2) - 4 * (√2 / 2) * (√2 / 2) ^ 3 = 0 := by ring
  rw [e1, e2] at m
  linarith

/-! ### Existence of a maximiser -/

theorem quartic_continuous (hQ : IsQuartic Q) : Continuous fun p : E × E => Q p.1 p.1 p.2 p.2 := by
  set u : OrthonormalBasis (Fin 3) ℝ E := EuclideanSpace.basisFun (Fin 3) ℝ
  have : (fun p : E × E => Q p.1 p.1 p.2 p.2) = fun p => ∑ i, ∑ j, ∑ k, ∑ l,
      ⟪u i, p.1⟫_ℝ * ⟪u j, p.1⟫_ℝ * ⟪u k, p.2⟫_ℝ * ⟪u l, p.2⟫_ℝ * Q (u i) (u j) (u k) (u l) := by
    funext p
    conv_lhs => rw [FrameCubics.exp3 u p.1, FrameCubics.exp3 u p.2]
    simp only [hQ.add, hQ.add2, hQ.add3, hQ.add4, hQ.smul, hQ.smul2, hQ.smul3, hQ.smul4, Fin.sum_univ_three]
    ring
  rw [this]
  fun_prop

theorem isTriple_iff (x a b : E) : IsTriple x a b ↔ (x, a, b) ∈ CubicSelections.triples := Iff.rfl

/-- **A maximiser exists**, for every symmetric four-linear form. -/
theorem exists_maximiser (hQ : IsQuartic Q) : ∃ x a b, IsMaximiser Q x a b := by
  have hc := quartic_continuous hQ
  have gc : Continuous fun q : E × E × E => re4 Q q.2.1 q.2.2 := by
    have c1 : Continuous fun q : E × E × E => Q q.2.1 q.2.1 q.2.1 q.2.1 :=
      hc.comp (f := fun q : E × E × E => (q.2.1, q.2.1)) (by fun_prop)
    have c2 : Continuous fun q : E × E × E => Q q.2.1 q.2.1 q.2.2 q.2.2 :=
      hc.comp (f := fun q : E × E × E => (q.2.1, q.2.2)) (by fun_prop)
    have c3 : Continuous fun q : E × E × E => Q q.2.2 q.2.2 q.2.2 q.2.2 :=
      hc.comp (f := fun q : E × E × E => (q.2.2, q.2.2)) (by fun_prop)
    exact (c1.sub (continuous_const.mul c2)).add c3
  have ne : CubicSelections.triples.Nonempty := by
    set u : OrthonormalBasis (Fin 3) ℝ E := EuclideanSpace.basisFun (Fin 3) ℝ
    exact ⟨(u 0, u 1, u 2), FrameCubics.onb_self u 0, FrameCubics.onb_self u 1, FrameCubics.onb_self u 2,
      FrameCubics.onb_ne u (by decide), FrameCubics.onb_ne u (by decide), FrameCubics.onb_ne u (by decide)⟩
  obtain ⟨⟨x, a, b⟩, hq, hmax⟩ := CubicSelections.triples_compact.exists_isMaxOn ne gc.continuousOn
  exact ⟨x, a, b, hq, fun x' a' b' h' => hmax (a := (x', a', b')) h'⟩

/-- **The third axis exists** (the statement of note 10 for degree four): for every symmetric
four-linear form there is an orthonormal triple `(x, a, b)` with `Q(x,m,m,m) = 0`, `Q(m,m,m,m)` real and
not negative, `m = a + i b`. -/
theorem exists_axis (hQ : IsQuartic Q) : ∃ x a b, IsTriple x a b ∧
    Q x a a a - 3 * Q x a b b = 0 ∧ 3 * Q x a a b - Q x b b b = 0 ∧ Q a a a b = Q a b b b ∧
      0 ≤ Q a a a a - 6 * Q a a b b + Q b b b b := by
  obtain ⟨x, a, b, h⟩ := exists_maximiser hQ
  have i := maximiser_im4 hQ h
  simp only [im4] at i
  exact ⟨x, a, b, h.1, (maximum_step hQ h).1, (maximum_step hQ h).2, by linarith, maximiser_nonneg hQ h⟩

/-! ### The part that is not harmonic plays no role -/

set_option linter.unusedSimpArgs false in
/-- **Why no harmonicity is needed**: on every orthonormal triple the four expressions vanish for the
quartic `|s|² H(s,s)` (any function `H` of two vectors).  So `Q(m,m,m,m)` and `Q(x,m,m,m)` depend only on the harmonic part of `Q`. -/
theorem invisible {H : E → E → ℝ} {x a b : E} (h : IsTriple x a b) :
    re4 (traceForm H) a b = 0 ∧ im4 (traceForm H) a b = 0 ∧ re3 (traceForm H) x a b = 0 ∧
      im3 (traceForm H) x a b = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have h4' : ⟪a, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact h4
  have h5' : ⟪b, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact h5
  have h6' : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h6
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [re4, im4, re3, im3, traceForm, h1, h2, h3, h4, h5, h6, h4', h5', h6'] <;>
    ring

end QuarticMaximum
