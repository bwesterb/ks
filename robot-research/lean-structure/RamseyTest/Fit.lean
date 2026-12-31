import RamseyTest.Weights

/-! # Sections 1, 2 and 5: what a common fit says on one base -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares

namespace RamseyTest

variable {D : Derivation ℚ ℝ ℝ} {H : Matrix (Fin 3) (Fin 3) ℝ} {b : E}

/-- The corrected velocity `Dp − b × p`. -/
noncomputable def vel (D : Derivation ℚ ℝ ℝ) (b p : E) : E := dv D p - cr b p

/-- `pᵀCq` with `C = H + |b|²I − bbᵀ`. -/
noncomputable def bil (H : Matrix (Fin 3) (Fin 3) ℝ) (b p q : E) : ℝ := ∑ i, ∑ j, H i j * p i * q j + ⟪b, b⟫_ℝ * ⟪p, q⟫_ℝ - ⟪b, p⟫_ℝ * ⟪b, q⟫_ℝ

/-- **(1) and (2) are equivalent.** -/
theorem fit_iff (p : E) : Fit D H b p ↔ ⟪vel D b p, vel D b p⟫_ℝ = bil H b p p := by
  have e : ⟪vel D b p, vel D b p⟫_ℝ = ⟪dv D p, dv D p⟫_ℝ - 2 * ⟪b, cr p (dv D p)⟫_ℝ + (⟪b, b⟫_ℝ * ⟪p, p⟫_ℝ - ⟪b, p⟫_ℝ * ⟪b, p⟫_ℝ) := by
    simp only [vel, inner_eq]; simp [cr]; ring
  rw [e, Fit, bil]
  constructor <;> intro h <;> linarith

theorem D_inner (p q : E) : D ⟪p, q⟫_ℝ = ⟪dv D p, q⟫_ℝ + ⟪p, dv D q⟫_ℝ := by
  simp only [inner_eq, map_add, D_mul]; simp [dv]; ring

/-- The rotation `b × p` does not count. -/
theorem D_inner_vel (p q : E) : D ⟪p, q⟫_ℝ = ⟪vel D b p, q⟫_ℝ + ⟪p, vel D b q⟫_ℝ := by
  rw [D_inner]; simp only [vel, inner_eq]; simp [cr]; ring

theorem vel_comb {s t : ℝ} (hs : D s = 0) (ht : D t = 0) (p q : E) : vel D b (s • p + t • q) = s • vel D b p + t • vel D b q := by
  ext i; fin_cases i <;> simp [vel, dv, cr, D_mul, hs, ht] <;> ring

theorem bil_comb (hH : H.IsSymm) (s t : ℝ) (p q : E) : bil H b (s • p + t • q) (s • p + t • q) = s ^ 2 * bil H b p p + 2 * s * t * bil H b p q + t ^ 2 * bil H b q q := by
  have h1 := hH.apply 0 1; have h2 := hH.apply 0 2; have h3 := hH.apply 1 2
  simp only [bil, inner_eq, Fin.sum_univ_three]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1, h2, h3]; ring

theorem bil_symm (hH : H.IsSymm) (p q : E) : bil H b p q = bil H b q p := by
  have h1 := hH.apply 0 1; have h2 := hH.apply 0 2; have h3 := hH.apply 1 2
  simp only [bil, inner_eq, Fin.sum_univ_three, h1, h2, h3]; ring

/-! ### Three orthogonal unit vectors -/

/-- Three unit vectors at right angles. -/
structure Frame (x y z : E) : Prop where
  unit : ⟪x, x⟫_ℝ = 1 ∧ ⟪y, y⟫_ℝ = 1 ∧ ⟪z, z⟫_ℝ = 1
  orth : ⟪x, y⟫_ℝ = 0 ∧ ⟪x, z⟫_ℝ = 0 ∧ ⟪y, z⟫_ℝ = 0

theorem norm_one_of {x : E} (h : ⟪x, x⟫_ℝ = 1) : ‖x‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero).1 h

theorem Frame.rot {x y z : E} (h : Frame x y z) : Frame y z x :=
  ⟨⟨h.unit.2.1, h.unit.2.2, h.unit.1⟩, h.orth.2.2, by rw [real_inner_comm]; exact h.orth.1, by rw [real_inner_comm]; exact h.orth.2.1⟩

theorem Frame.expand {x y z : E} (h : Frame x y z) (p : E) : p = ⟪x, p⟫_ℝ • x + ⟪y, p⟫_ℝ • y + ⟪z, p⟫_ℝ • z := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := h
  have on : Orthonormal ℝ ![x, y, z] := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;> simp <;> first | assumption | (rw [real_inner_comm]; assumption) | skip
    exacts [Or.inl (norm_one_of h1), Or.inl (norm_one_of h2), Or.inl (norm_one_of h3)]
  let B := (basisOfOrthonormalOfCardEqFinrank on (by simp)).toOrthonormalBasis (by simpa using on)
  have := B.sum_repr' p
  rw [Fin.sum_univ_three] at this
  simpa [B] using this.symm

theorem Frame.inner {x y z : E} (h : Frame x y z) (p q : E) : ⟪p, q⟫_ℝ = ⟪x, p⟫_ℝ * ⟪x, q⟫_ℝ + ⟪y, p⟫_ℝ * ⟪y, q⟫_ℝ + ⟪z, p⟫_ℝ * ⟪z, q⟫_ℝ := by
  conv_lhs => rw [h.expand p]
  simp only [inner_add_left, real_inner_smul_left]

/-- The trace in any frame. -/
theorem Frame.trace {x y z : E} (h : Frame x y z) : bil H b x x + bil H b y y + bil H b z z = H 0 0 + H 1 1 + H 2 2 + 2 * ⟪b, b⟫_ℝ := by
  have e : ∀ i j : Fin 3, x i * x j + y i * y j + z i * z j = if i = j then 1 else 0 := fun i j => by
    have k := h.inner (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    simp only [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left] at k
    simp at k
    rw [← k]; simp [eq_comm]
  have hb := h.inner b b
  obtain ⟨u1, u2, u3⟩ := h.unit
  have k : bil H b x x + bil H b y y + bil H b z z = ∑ i, ∑ j, H i j * (x i * x j + y i * y j + z i * z j) + 2 * ⟪b, b⟫_ℝ := by
    simp only [bil, u1, u2, u3, Fin.sum_univ_three]
    rw [real_inner_comm b x, real_inner_comm b y, real_inner_comm b z] at hb
    simp only [real_inner_comm x b, real_inner_comm y b, real_inner_comm z b] at hb ⊢
    linear_combination (1 : ℝ) * hb
  rw [k]
  simp only [e, Fin.sum_univ_three]; simp

/-- **The corrected velocities of a frame are a rotation** `a × ·`. -/
theorem Frame.rotation (D : Derivation ℚ ℝ ℝ) (b : E) {x y z : E} (h : Frame x y z) : ∃ a : E, vel D b x = cr a x ∧ vel D b y = cr a y ∧ vel D b z = cr a z := by
  have d : ∀ {p q : E} {c : ℚ}, ⟪p, q⟫_ℝ = c → ⟪vel D b p, q⟫_ℝ + ⟪p, vel D b q⟫_ℝ = 0 := fun {p q c} e => by
    rw [← D_inner_vel, e]; exact D.map_algebraMap c
  have key : ∀ {x y z : E}, Frame x y z → vel D b x = cr ((1 / 2 : ℝ) • (cr x (vel D b x) + cr y (vel D b y) + cr z (vel D b z))) x := fun {x y z} h => by
    obtain ⟨u1, u2, u3⟩ := h.unit
    obtain ⟨o1, o2, o3⟩ := h.orth
    have xx := d (c := 1) (by rw [u1]; simp)
    have xy := d (c := 0) (by rw [o1]; simp)
    have xz := d (c := 0) (by rw [o2]; simp)
    have triple : ∀ p q r : E, cr (cr p q) r = ⟪p, r⟫_ℝ • q - ⟪q, r⟫_ℝ • p := fun p q r => by
      simp only [inner_eq]; ext i; fin_cases i <;> simp [cr] <;> ring
    have lin : ∀ p q r s : E, cr ((1 / 2 : ℝ) • (p + q + r)) s = (1 / 2 : ℝ) • (cr p s + cr q s + cr r s) := fun p q r s => by
      ext i; fin_cases i <;> simp [cr] <;> ring
    rw [lin, triple, triple, triple, u1, real_inner_comm x y, real_inner_comm x z, o1, o2]
    have x0 : ⟪vel D b x, x⟫_ℝ = 0 := by rw [real_inner_comm] at xx; rw [real_inner_comm]; linarith
    have ex := h.expand (vel D b x)
    rw [real_inner_comm] at x0
    rw [x0] at ex
    have y0 : ⟪vel D b y, x⟫_ℝ = -⟪y, vel D b x⟫_ℝ := by rw [real_inner_comm, real_inner_comm (vel D b x) y]; linarith
    have z0 : ⟪vel D b z, x⟫_ℝ = -⟪z, vel D b x⟫_ℝ := by rw [real_inner_comm, real_inner_comm (vel D b x) z]; linarith
    rw [y0, z0, real_inner_comm x (vel D b x), x0]
    generalize vel D b x = w at *
    have e2 : ⟪y, w⟫_ℝ • y + ⟪z, w⟫_ℝ • z = w := by rw [zero_smul, zero_add] at ex; exact ex.symm
    rw [show (1 / 2 : ℝ) • ((1 : ℝ) • w - (0 : ℝ) • x + ((0 : ℝ) • vel D b y - -⟪y, w⟫_ℝ • y) + ((0 : ℝ) • vel D b z - -⟪z, w⟫_ℝ • z)) =
      (1 / 2 : ℝ) • (w + (⟪y, w⟫_ℝ • y + ⟪z, w⟫_ℝ • z)) by module, e2]
    module
  refine ⟨_, key h, ?_, ?_⟩
  · convert key h.rot using 3; abel
  · convert key h.rot.rot using 3; abel

theorem inner_rot (a p q : E) : ⟪cr a p, cr a q⟫_ℝ = ⟪a, a⟫_ℝ * ⟪p, q⟫_ℝ - ⟪a, p⟫_ℝ * ⟪a, q⟫_ℝ := by
  rw [inner_cr_cr, real_inner_comm a p]; ring

/-! ### Equation (4) -/

/-- **Equation (4)**, in terms of `C`: `C = |a|² I − a aᵀ`. -/
def Whole (H : Matrix (Fin 3) (Fin 3) ℝ) (b a : E) : Prop := ∀ p q, bil H b p q = ⟪a, a⟫_ℝ * ⟪p, q⟫_ℝ - ⟪a, p⟫_ℝ * ⟪a, q⟫_ℝ

/-- It is enough to know the six entries in one frame. -/
theorem Frame.whole {x y z a : E} (hH : H.IsSymm) (h : Frame x y z) (hx : bil H b x x = ⟪a, a⟫_ℝ - ⟪a, x⟫_ℝ ^ 2) (hy : bil H b y y = ⟪a, a⟫_ℝ - ⟪a, y⟫_ℝ ^ 2)
    (hz : bil H b z z = ⟪a, a⟫_ℝ - ⟪a, z⟫_ℝ ^ 2) (xy : bil H b x y = -(⟪a, x⟫_ℝ * ⟪a, y⟫_ℝ)) (xz : bil H b x z = -(⟪a, x⟫_ℝ * ⟪a, z⟫_ℝ))
    (yz : bil H b y z = -(⟪a, y⟫_ℝ * ⟪a, z⟫_ℝ)) : Whole H b a := fun p q => by
  have ex : ∀ p q : E, ∀ r s t r' s' t' : ℝ, p = r • x + s • y + t • z → q = r' • x + s' • y + t' • z → bil H b p q = r * r' * bil H b x x + s * s' * bil H b y y +
      t * t' * bil H b z z + (r * s' + s * r') * bil H b x y + (r * t' + t * r') * bil H b x z + (s * t' + t * s') * bil H b y z := by
    rintro _ _ r s t r' s' t' rfl rfl
    have h1 := hH.apply 0 1; have h2 := hH.apply 0 2; have h3 := hH.apply 1 2
    simp only [bil, inner_eq, Fin.sum_univ_three]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1, h2, h3]; ring
  rw [ex p q _ _ _ _ _ _ (h.expand p) (h.expand q), hx, hy, hz, xy, xz, yz, h.inner p q]
  have ap := h.inner a p; have aq := h.inner a q
  rw [real_inner_comm x a, real_inner_comm y a, real_inner_comm z a] at *
  rw [ap, aq]; ring

/-- Two such vectors agree up to the sign. -/
theorem Whole.unique {a a' : E} (h : Whole H b a) (h' : Whole H b a') : a' = a ∨ a' = -a := by
  have fr : Frame (!₂[1, 0, 0] : E) !₂[0, 1, 0] !₂[0, 0, 1] := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> rw [inner_eq] <;> simp
  have tr : ∀ {a : E}, Whole H b a → 2 * ⟪a, a⟫_ℝ = H 0 0 + H 1 1 + H 2 2 + 2 * ⟪b, b⟫_ℝ := fun {a} h => by
    obtain ⟨u1, u2, u3⟩ := fr.unit
    have n := fr.inner a a
    simp only [real_inner_comm a] at n
    rw [← fr.trace, h, h, h, u1, u2, u3]; linear_combination (-1 : ℝ) * n
  have n : ⟪a, a⟫_ℝ = ⟪a', a'⟫_ℝ := by linarith [tr h, tr h']
  have e := (h a a).symm.trans (h' a a)
  rw [← n] at e
  have p : ⟪a' - a, a' - a⟫_ℝ * ⟪a' + a, a' + a⟫_ℝ = 0 := by
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_comm a' a, ← n]
    linear_combination (-4 : ℝ) * e
  rcases mul_eq_zero.1 p with k | k
  · exact Or.inl (sub_eq_zero.1 (inner_self_eq_zero.1 k))
  · exact Or.inr (eq_neg_of_add_eq_zero_left (inner_self_eq_zero.1 k))

/-- `C` on the rays of a frame with a common fit. -/
theorem diag_of_fit {a x : E} (ux : ⟪x, x⟫_ℝ = 1) (hf : Fit D H b x) (hv : vel D b x = cr a x) : bil H b x x = ⟪a, a⟫_ℝ - ⟪a, x⟫_ℝ ^ 2 := by
  rw [← (fit_iff x).1 hf, hv, inner_rot, ux]; ring

/-! ### Section 2: a second frame at every ray -/

/-- `y'` belongs to a second frame that contains `x`. -/
def SecondFrame (D : Derivation ℚ ℝ ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) (b x y z : E) : Prop :=
  ∃ y' z', Frame x y' z' ∧ Fit D H b y' ∧ Fit D H b z' ∧ ⟪y, y'⟫_ℝ ≠ 0 ∧ ⟪z, y'⟫_ℝ ≠ 0

/-- **The off-diagonal entry**: a binary quadratic with three zeros vanishes. -/
theorem off_of_second {x y z a : E} (hH : H.IsSymm) (h : Frame x y z) (fx : Fit D H b x) (fy : Fit D H b y) (fz : Fit D H b z) (vx : vel D b x = cr a x) (vy : vel D b y = cr a y)
    (vz : vel D b z = cr a z) (h2 : SecondFrame D H b x y z) : bil H b y z = -(⟪a, y⟫_ℝ * ⟪a, z⟫_ℝ) := by
  obtain ⟨y', z', h', fy', fz', n1, n2⟩ := h2
  obtain ⟨a', vx', vy', vz'⟩ := h'.rotation D b
  have bx := diag_of_fit h.unit.1 fx vx; have by' := diag_of_fit h.unit.2.1 fy vy; have bz := diag_of_fit h.unit.2.2 fz vz
  have cx := diag_of_fit h'.unit.1 fx vx'; have cy := diag_of_fit h'.unit.2.1 fy' vy'; have cz := diag_of_fit h'.unit.2.2 fz' vz'
  have t := (h.trace (H := H) (b := b)).trans (h'.trace (H := H) (b := b)).symm
  have na := h.inner a a; have na' := h'.inner a' a'
  simp only [real_inner_comm a, real_inner_comm a'] at na na'
  have nn : ⟪a, a⟫_ℝ = ⟪a', a'⟫_ℝ := by
    linarith
  -- the two vectors agree at right angles to `x`
  have par : a' - a = ⟪x, a' - a⟫_ℝ • x := by
    have z0 : cr (a' - a) x = 0 := by
      have : cr (a' - a) x = cr a' x - cr a x := by ext i; fin_cases i <;> simp [cr] <;> ring
      rw [this, ← vx, ← vx', sub_self]
    have k : cr x (cr (a' - a) x) = ⟪x, x⟫_ℝ • (a' - a) - ⟪x, a' - a⟫_ℝ • x := by
      simp only [inner_eq]; ext i; fin_cases i <;> simp [cr] <;> ring
    rw [z0, h.unit.1, one_smul] at k
    have : cr x (0 : E) = 0 := by ext i; fin_cases i <;> simp [cr]
    rw [this] at k
    exact sub_eq_zero.1 k.symm
  have ay : ⟪a', y'⟫_ℝ = ⟪a, y'⟫_ℝ := by
    rw [← sub_eq_zero, ← inner_sub_left, par, real_inner_smul_left, h'.orth.1, mul_zero]
  have ex := h.expand y'
  rw [h'.orth.1, zero_smul, zero_add] at ex
  have q := cy
  have ny := h.inner y' y'
  rw [h'.orth.1, h'.unit.2.1] at ny
  have ly : ⟪a, y'⟫_ℝ = ⟪y, y'⟫_ℝ * ⟪a, y⟫_ℝ + ⟪z, y'⟫_ℝ * ⟪a, z⟫_ℝ := by
    conv_lhs => rw [ex]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [ay, ← nn, ly] at q
  have q' := bil_comb (b := b) hH ⟪y, y'⟫_ℝ ⟪z, y'⟫_ℝ y z
  rw [← ex, q, by', bz] at q'
  exact mul_left_cancel₀ (mul_ne_zero n1 n2) (by linear_combination (-1 / 2 : ℝ) * q' + (⟪a, a⟫_ℝ / 2) * ny)

/-- **(4) from second frames.** -/
theorem whole_of_second {x y z : E} (hH : H.IsSymm) (h : Frame x y z) (fx : Fit D H b x) (fy : Fit D H b y) (fz : Fit D H b z) (h1 : SecondFrame D H b x y z)
    (h2 : SecondFrame D H b y z x) (h3 : SecondFrame D H b z x y) : ∃ a, Whole H b a ∧ vel D b x = cr a x ∧ vel D b y = cr a y ∧ vel D b z = cr a z := by
  obtain ⟨a, vx, vy, vz⟩ := h.rotation D b
  refine ⟨a, h.whole hH (diag_of_fit h.unit.1 fx vx) (diag_of_fit h.unit.2.1 fy vy) (diag_of_fit h.unit.2.2 fz vz) (off_of_second hH h.rot.rot fz fx fy vz vx vy h3) ?_
    (off_of_second hH h fx fy fz vx vy vz h1), vx, vy, vz⟩
  rw [bil_symm hH, off_of_second hH h.rot fy fz fx vy vz vx h2]; ring

/-! ### Section 5: a bisector on every right angle -/

theorem D_root : D (√2)⁻¹ = 0 := by
  have h : (√2)⁻¹ * (√2)⁻¹ = ((1 / 2 : ℚ) : ℝ) := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have k := congrArg D h
  rw [D_mul, show D ((1 / 2 : ℚ) : ℝ) = 0 from D.map_algebraMap _] at k
  have n : (√2)⁻¹ ≠ 0 := by positivity
  exact (mul_eq_zero.1 (by linarith : (√2)⁻¹ * D (√2)⁻¹ = 0)).resolve_left n

/-- **The bisector test**: the inner product of the corrected velocities is `xᵀCy`. -/
theorem bisector {x y : E} {s : ℝ} (hH : H.IsSymm) (hs : s = 1 ∨ s = -1) (fx : Fit D H b x) (fy : Fit D H b y) (fp : Fit D H b ((√2)⁻¹ • (x + s • y))) :
    ⟪vel D b x, vel D b y⟫_ℝ = bil H b x y := by
  have Ds : D ((√2)⁻¹ * s) = 0 := by
    rcases hs with rfl | rfl
    · rw [mul_one]; exact D_root
    · rw [mul_neg_one, map_neg, D_root, neg_zero]
  have h : ((√2)⁻¹) ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have s2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have s0 : s ≠ 0 := by rintro rfl; norm_num at s2
  rw [smul_add, smul_smul] at fp
  have k := (fit_iff _).1 fp
  rw [vel_comb D_root Ds, bil_comb hH, ← (fit_iff x).1 fx, ← (fit_iff y).1 fy] at k
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm (vel D b x) (vel D b y)] at k
  refine mul_left_cancel₀ s0 ?_
  linear_combination k - 2 * s * (⟪vel D b x, vel D b y⟫_ℝ - bil H b x y) * h

/-- **(4) from three bisectors.** -/
theorem whole_of_bisectors {x y z : E} (hH : H.IsSymm) (h : Frame x y z) (fx : Fit D H b x) (fy : Fit D H b y) (fz : Fit D H b z) (h1 : ⟪vel D b x, vel D b y⟫_ℝ = bil H b x y)
    (h2 : ⟪vel D b x, vel D b z⟫_ℝ = bil H b x z) (h3 : ⟪vel D b y, vel D b z⟫_ℝ = bil H b y z) :
    ∃ a, Whole H b a ∧ vel D b x = cr a x ∧ vel D b y = cr a y ∧ vel D b z = cr a z := by
  obtain ⟨a, vx, vy, vz⟩ := h.rotation D b
  refine ⟨a, h.whole hH (diag_of_fit h.unit.1 fx vx) (diag_of_fit h.unit.2.1 fy vy) (diag_of_fit h.unit.2.2 fz vz) ?_ ?_ ?_, vx, vy, vz⟩
  · rw [← h1, vx, vy, inner_rot, h.orth.1]; ring
  · rw [← h2, vx, vz, inner_rot, h.orth.2.1]; ring
  · rw [← h3, vy, vz, inner_rot, h.orth.2.2]; ring

end RamseyTest
