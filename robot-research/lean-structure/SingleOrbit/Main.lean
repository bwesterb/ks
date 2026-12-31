import SingleOrbit.Eight
import ExceptionalProducts.Examples

/-!
# Main theorems (math-model 061)

`b`: any orthonormal frame of Euclidean 3-space; its axes need not be rays of the system.  `sq b p i`: the square of
the `i`-th coordinate of the ray of `p`, after normalising.  Rays are nonzero vectors `x v`, `v : V`; `V` may be
infinite and rays may be repeated, except where `IsKS x` is written.
-/

open scoped InnerProductSpace
open TriangleRules EqualProducts ExceptionalProducts

namespace SingleOrbit

variable {V : Type} {x : V → E} (b : OrthonormalBasis (Fin 3) ℝ E)

/-! ### The moves are the side edges of 033 -/

/-- Along a side edge with label `i` (033) the squared coordinates change by the side move `Fᵢ`. -/
theorem flip_sq {i : Fin 3} {u w : E} (h : FrameForest.Flip ℝ b i u w) : sq b w = move i (sq b u) := by
  obtain ⟨h1, h2⟩ := h.parts b.orthonormal
  ext j
  by_cases hj : j = i
  · subst hj; rw [move_same]; exact h1
  · rw [move_ne hj]; exact (h2 j hj).trans (by ring)

/-! ### Rays at a right angle to a central ray -/

/-- `u` central, `v` in its orbit, at a right angle: the squares at some index add up to one. -/
theorem sum_one {u v : E} (cu : Central b u) (iv : Interior b v) (ho : Orbit (sq b u) (sq b v))
    (e : ⟪u, v⟫_ℝ = 0) : ∃ i, sq b u i + sq b v i = 1 := by
  have tu := sq_triple b cu.1
  have u0 := int_ne b cu.1; have v0 := int_ne b iv
  rcases ho.inv tu cu.2 with q | ⟨i, I⟩
  · -- the same squares: signs
    have n : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.2 u0) (norm_pos_iff.2 v0)
    have key : ∀ i, co b u i * co b v i = sq b u i * (‖u‖ * ‖v‖) ∨ co b u i * co b v i = -(sq b u i * (‖u‖ * ‖v‖)) := by
      intro i
      apply sq_eq_sq_iff_eq_or_eq_neg.1
      rw [mul_pow, sq_mul b u0, sq_mul b v0, q]; ring
    have s := (orth_iff b u v).1 e
    unfold dot at s
    have t := tu.2
    have p0 := tu.1 0; have p1 := tu.1 1; have p2 := tu.1 2
    have c : ∀ i, sq b u i = 1 / 2 → ∃ i, sq b u i + sq b v i = 1 := fun i h => ⟨i, by rw [q, h]; norm_num⟩
    have m : ∀ {a}, a * (‖u‖ * ‖v‖) = 0 → a = 0 := fun h => (mul_eq_zero.1 h).resolve_right n.ne'
    rcases key 0 with k0 | k0 <;> rcases key 1 with k1 | k1 <;> rcases key 2 with k2 | k2 <;> rw [k0, k1, k2] at s
    · have := m (a := sq b u 0 + sq b u 1 + sq b u 2) (by linarith); linarith
    · have := m (a := sq b u 0 + sq b u 1 - sq b u 2) (by linarith); exact c 2 (by linarith)
    · have := m (a := sq b u 0 - sq b u 1 + sq b u 2) (by linarith); exact c 1 (by linarith)
    · have := m (a := sq b u 0 - sq b u 1 - sq b u 2) (by linarith); exact c 0 (by linarith)
    · have := m (a := sq b u 0 - sq b u 1 - sq b u 2) (by linarith); exact c 0 (by linarith)
    · have := m (a := sq b u 0 - sq b u 1 + sq b u 2) (by linarith); exact c 1 (by linarith)
    · have := m (a := sq b u 0 + sq b u 1 - sq b u 2) (by linarith); exact c 2 (by linarith)
    · have := m (a := sq b u 0 + sq b u 1 + sq b u 2) (by linarith); linarith
  · have := I.big; have := sq_two b u0 v0 e i
    exact ⟨i, by linarith⟩

/-- **Section 1**: an interior ray at a right angle to a central ray of its orbit is a side neighbour of it. -/
theorem central_neighbour {u v : E} (cu : Central b u) (iv : Interior b v) (ho : Orbit (sq b u) (sq b v))
    (e : ⟪u, v⟫_ℝ = 0) : ∃ i, FrameForest.Side ℝ b i u v ∧ sq b v = move i (sq b u) := by
  obtain ⟨i, hi⟩ := sum_one b cu iv ho e
  have u0 := int_ne b cu.1; have v0 := int_ne b iv
  obtain ⟨h, h0, h1, h2⟩ := ex_third b u0 v0 e
  have := sq_three b u0 v0 h0 e h1 h2 i
  have z := (sq_zero b h0 i).1 (by linarith)
  have s : FrameForest.Side ℝ b i u v :=
    ⟨cu.1, iv, e, h, h0, (real_inner_comm _ _).trans h1, (real_inner_comm _ _).trans h2, (real_inner_comm _ _).trans z⟩
  exact ⟨i, s, flip_sq b ((FrameForest.side_iff_flip (by simp) b.orthonormal).1 s)⟩

/-- **Section 1**: no base of three interior rays of one orbit has a central member. -/
theorem no_triple {u v w : E} (cu : Central b u) (iv : Interior b v) (iw : Interior b w) (ho : Orbit (sq b u) (sq b v))
    (e1 : ⟪u, v⟫_ℝ = 0) (e2 : ⟪u, w⟫_ℝ = 0) (e3 : ⟪v, w⟫_ℝ = 0) : False := by
  obtain ⟨i, hi⟩ := sum_one b cu iv ho e1
  have := sq_three b (int_ne b cu.1) (int_ne b iv) (int_ne b iw) e1 e2 e3 i
  have := sq_pos b iw i; linarith

/-! ### The choice of the trial axis -/

/-- Section 2: if `p k < 1/2` and `p k` differs from both other squares of the central triple `p`, a set whose interior
rays lie in the orbit of `p` has no obstruction for `k`. -/
theorem no_obstruction {p : Fin 3 → ℝ} (hp : Triple p) (hc : ∀ i, p i ≤ 1 / 2) (h0 : ∀ v, x v ≠ 0)
    (hx : ∀ v, Interior b (x v) → Orbit p (sq b (x v))) {k : Fin 3} (hk : p k < 1 / 2) (hn : ∀ i, i ≠ k → p i ≠ p k) :
    ¬Obstruction b x k := by
  have eq : ∀ {u}, Central b (x u) → sq b (x u) = p := fun c => central_unique hp hc (hx _ c.1) c.2
  -- `h` in the plane `i` at a right angle to `u`
  have pl : ∀ {i l u h}, D i k l → ⟪b i, x h⟫_ℝ = 0 → ⟪x u, x h⟫_ℝ = 0 →
      co b (x u) k * co b (x h) k + co b (x u) l * co b (x h) l = 0 := by
    intro i l u h d z e
    have := orth_D b d e
    rw [show co b (x h) i = 0 from z, mul_zero, zero_add] at this; exact this
  have hne : ∀ {i l u h}, D i k l → ⟪b i, x h⟫_ℝ = 0 → Interior b (x u) → ⟪x u, x h⟫_ℝ = 0 →
      co b (x h) k ≠ 0 ∧ co b (x h) l ≠ 0 := by
    intro i l u h d z iu e
    have r := pl d z e
    have h1 : co b (x h) k ≠ 0 := fun q => by
      rw [q, mul_zero, zero_add] at r
      have q' := (mul_eq_zero.1 r).resolve_left (iu l)
      exact co_ne b (h0 h) (by ext j; rcases d.cov j with a | a | a <;> rw [a]; exacts [z, q, q'])
    refine ⟨h1, fun q => ?_⟩
    rw [q, mul_zero, add_zero] at r
    exact (mul_eq_zero.1 r).elim (iu k) h1
  intro ob
  cases ob with
  | triple u v w cu iv iw e1 e2 e3 _ _ => exact no_triple b cu iv iw (by rw [eq cu]; exact hx v iv) e1 e2 e3
  | tie u w h cu _ q _ => rw [eq cu] at q; linarith
  | mates i u w h u' w' h' hi cu o o' e =>
    obtain ⟨l, d⟩ := ex_D2 hi
    have r1 := pl d o.plane o.uh
    have r2 := pl d o'.plane o'.uh
    have r3 := orth_D b d e
    rw [show co b (x h) i = 0 from o.plane, zero_mul, zero_add] at r3
    obtain ⟨n1, n2⟩ := hne d o.plane o.iu o.uh
    obtain ⟨n3, n4⟩ := hne d o'.plane o'.iu o'.uh
    have key : co b (x u) k * co b (x u') k + co b (x u) l * co b (x u') l = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero n1 n3)
      linear_combination (co b (x u') k * co b (x h') k) * r1 - (co b (x u) l * co b (x h) l) * r2 +
        (co b (x u) l * co b (x u') l) * r3
    have key2 : co b (x u) k ^ 2 * co b (x u') k ^ 2 = co b (x u) l ^ 2 * co b (x u') l ^ 2 := by
      linear_combination (co b (x u) k * co b (x u') k - co b (x u) l * co b (x u') l) * key
    rw [sq_mul b (h0 u), sq_mul b (h0 u), sq_mul b (h0 u'), sq_mul b (h0 u'), eq cu] at key2
    refine no_inverse hp hc (hx u' o'.iu) d.2.2 (hn l d.2.2.symm).symm ?_
    have a1 := norm_ne_zero_iff.2 (h0 u); have a2 := norm_ne_zero_iff.2 (h0 u')
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 a1) (pow_ne_zero 2 a2))
    linear_combination key2
  | contact i u w h y hi cu o iy dy e =>
    obtain ⟨l, d⟩ := ex_D2 hi
    have r1 := pl d o.plane o.uh
    have r2 := pl d o.plane e
    obtain ⟨n1, n2⟩ := hne d o.plane o.iu o.uh
    have key : co b (x u) k * co b (x y) l = co b (x u) l * co b (x y) k := by
      apply mul_left_cancel₀ (mul_ne_zero n1 n2)
      linear_combination (co b (x h) l * co b (x y) l) * r1 - (co b (x u) l * co b (x h) l) * r2
    have key2 : co b (x u) k ^ 2 * co b (x y) l ^ 2 = co b (x u) l ^ 2 * co b (x y) k ^ 2 := by
      linear_combination (co b (x u) k * co b (x y) l + co b (x u) l * co b (x y) k) * key
    rw [sq_mul b (h0 u), sq_mul b (h0 u), sq_mul b (h0 y), sq_mul b (h0 y), eq cu] at key2
    refine no_ratio hp hc (hx y iy) d.2.2 hk dy ?_
    have a1 := norm_ne_zero_iff.2 (h0 u); have a2 := norm_ne_zero_iff.2 (h0 y)
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 a1) (pow_ne_zero 2 a2))
    linear_combination key2

/-- A central triple without such an index `k` is `(1/3,1/3,1/3)` or `(1/2,1/4,1/4)` in some order. -/
theorem exceptional {p : Fin 3 → ℝ} (hp : Triple p) (hc : ∀ i, p i ≤ 1 / 2)
    (h : ∀ k, p k < 1 / 2 → ∃ i, i ≠ k ∧ p i = p k) : p = third ∨ ∃ m, p = half m := by
  by_cases q : ∃ m, p m = 1 / 2
  · obtain ⟨m, hm⟩ := q
    right; refine ⟨m, ?_⟩
    obtain ⟨j, l, d⟩ := ex_D m
    have s := hp.sum d; have pj := hp.1 j; have pl := hp.1 l
    obtain ⟨i, h1, h2⟩ := h j (by linarith)
    have jl : p l = p j := by
      rcases d.cov i with e | e | e
      · rw [e] at h2; linarith
      · exact absurd e h1
      · rw [e] at h2; exact h2
    ext i
    rcases d.cov i with e | e | e <;> rw [e]
    · simp [half, hm]
    · simp only [half, d.1.symm, ite_false]; linarith
    · simp only [half, d.2.1.symm, ite_false]; linarith
  · push Not at q
    left
    have lt : ∀ i, p i < 1 / 2 := fun i => lt_of_le_of_ne (hc i) (q i)
    have s := hp.2
    obtain ⟨i, h1, h2⟩ := h 0 (lt 0)
    obtain ⟨j, h3, h4⟩ := h 1 (lt 1)
    obtain ⟨l, h5, h6⟩ := h 2 (lt 2)
    have all : p 0 = p 1 ∧ p 1 = p 2 := by
      fin_cases i <;> fin_cases j <;> fin_cases l <;> simp at h1 h2 h3 h4 h5 h6 <;> constructor <;> linarith
    ext m; unfold third
    fin_cases m <;> simp <;> linarith [all.1, all.2]

/-! ### The theorem -/

/-- **The theorem** (math-model 061).  `x` uncolourable, `b` any orthonormal frame.  If the squared coordinates of any
two interior rays lie in one orbit of the three side moves, then some interior ray of the system has the squared
coordinates `(1/3, 1/3, 1/3)`, and all others lie in the orbit of this triple. -/
theorem single_orbit (h0 : ∀ v, x v ≠ 0) (hu : Uncolourable x)
    (h1 : ∀ v w, Interior b (x v) → Interior b (x w) → Orbit (sq b (x v)) (sq b (x w))) :
    (∃ r, Interior b (x r) ∧ sq b (x r) = third) ∧ ∀ v, Interior b (x v) → Orbit third (sq b (x v)) := by
  obtain ⟨r, cr⟩ := central_exists b h0 hu
  have tp := sq_triple b cr.1
  have hx := fun v iv => h1 r v cr.1 iv
  have e : sq b (x r) = third := by
    rcases exceptional tp cr.2 fun k hk => by
        by_contra n; push Not at n
        exact no_obstruction b tp cr.2 h0 hx hk n (local_test b h0 hu k) with e | ⟨m, e⟩
    · exact e
    · rw [e] at hx; exact absurd (half_colourable b h0 m hx) hu
  exact ⟨⟨r, cr.1, e⟩, fun v iv => e ▸ hx v iv⟩

/-- The same with a starting triple `p` that need not belong to a ray of the system. -/
theorem single_orbit_from {p : Fin 3 → ℝ} (hp : Triple p) (h0 : ∀ v, x v ≠ 0) (hu : Uncolourable x)
    (h1 : ∀ v, Interior b (x v) → Orbit p (sq b (x v))) :
    Orbit p third ∧ ∃ r, Interior b (x r) ∧ sq b (x r) = third := by
  obtain ⟨⟨r, ir, e⟩, -⟩ := single_orbit b h0 hu fun v w iv iw => ((h1 v iv).symm hp).trans (h1 w iw)
  exact ⟨e ▸ h1 r ir, r, ir, e⟩

/-- `(1/3, 1/3, 1/3)` at one ray: the three coordinates have the same absolute value. -/
theorem third_iff {p : E} (h : p ≠ 0) : sq b p = third ↔ |⟪b 0, p⟫_ℝ| = |⟪b 1, p⟫_ℝ| ∧ |⟪b 1, p⟫_ℝ| = |⟪b 2, p⟫_ℝ| := by
  have n : 0 < ‖p‖ ^ 2 := by have := norm_pos_iff.2 h; positivity
  have s := sq_sum b h (show D 0 1 2 by unfold D; decide)
  have e : ∀ i j, |⟪b i, p⟫_ℝ| = |⟪b j, p⟫_ℝ| ↔ sq b p i = sq b p j := fun i j => by
    rw [← sq_eq_sq_iff_abs_eq_abs, sq_eq, sq_eq, div_left_inj' n.ne']; rfl
  rw [e, e]
  constructor
  · intro q; rw [q]; exact ⟨rfl, rfl⟩
  · rintro ⟨q, q'⟩; ext i; unfold third; fin_cases i <;> simp <;> linarith

/-! ### The Markov tree -/

theorem Markov.eq {m : Fin 3 → ℤ} (h : Markov m) : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 3 * m 0 * m 1 * m 2 := by
  induction h with
  | root => norm_num
  | @move i m _ ih => fin_cases i <;> simp <;> linear_combination ih

/-- **The orbit of `(1/3,1/3,1/3)` is the Markov tree**: its triples are `mᵢ² / (m₀² + m₁² + m₂²)`. -/
theorem third_orbit {q : Fin 3 → ℝ} (h : Orbit third q) :
    ∃ m : Fin 3 → ℤ, Markov m ∧ (∀ i, 0 < m i) ∧ ∀ i, q i = m i ^ 2 / (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2) := by
  have ht : Triple third := ⟨fun i => by unfold third; norm_num, by unfold third; norm_num⟩
  suffices s : ∃ m : Fin 3 → ℤ, Markov m ∧ (∀ i, 0 < m i) ∧ q 0 = m 0 / (3 * m 1 * m 2) ∧ q 1 = m 1 / (3 * m 0 * m 2) ∧
      q 2 = m 2 / (3 * m 0 * m 1) by
    obtain ⟨m, M, p, h1, h2, h3⟩ := s
    have e : (m 0 : ℝ) ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 3 * m 0 * m 1 * m 2 := by exact_mod_cast M.eq
    have p0 : (0 : ℝ) < m 0 := by exact_mod_cast p 0
    have p1 : (0 : ℝ) < m 1 := by exact_mod_cast p 1
    have p2 : (0 : ℝ) < m 2 := by exact_mod_cast p 2
    refine ⟨m, M, p, fun i => ?_⟩
    rw [e]; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [h1]; field_simp
    · rw [h2]; field_simp
    · rw [h3]; field_simp
  induction h with
  | refl => exact ⟨fun _ => 1, .root, by simp, by simp [third]⟩
  | @move i q h ih =>
    obtain ⟨m, M, p, h1, h2, h3⟩ := ih
    have T := h.triple ht
    have p0 : (0 : ℝ) < m 0 := by exact_mod_cast p 0
    have p1 : (0 : ℝ) < m 1 := by exact_mod_cast p 1
    have p2 : (0 : ℝ) < m 2 := by exact_mod_cast p 2
    refine ⟨_, M.move i, ?_⟩
    have lt := T.lt i
    fin_cases i
    · simp only [Fin.zero_eta] at lt ⊢
      have k : 1 - q 0 = ((3 * m 1 * m 2 - m 0 : ℤ) : ℝ) / (3 * m 1 * m 2) := by rw [h1]; push_cast; field_simp
      have pp : 0 < 3 * m 1 * m 2 - m 0 := by
        have h : 0 < 1 - q 0 := by linarith
        rw [k, div_pos_iff_of_pos_right (by positivity)] at h; exact_mod_cast h
      have pp' : (0 : ℝ) < ((3 * m 1 * m 2 - m 0 : ℤ) : ℝ) := by exact_mod_cast pp
      refine ⟨fun j => by fin_cases j <;> simp <;> first | exact p _ | linarith, ?_, ?_, ?_⟩
      · rw [move_same, k]; simp
      · rw [move_ne (by decide), k, h1, h2]; simp; push_cast at pp'; field_simp
      · rw [move_ne (by decide), k, h1, h3]; simp; push_cast at pp'; field_simp
    · simp only [Fin.mk_one] at lt ⊢
      have k : 1 - q 1 = ((3 * m 2 * m 0 - m 1 : ℤ) : ℝ) / (3 * m 0 * m 2) := by rw [h2]; push_cast; field_simp
      have pp : 0 < 3 * m 2 * m 0 - m 1 := by
        have h : 0 < 1 - q 1 := by linarith
        rw [k, div_pos_iff_of_pos_right (by positivity)] at h; exact_mod_cast h
      have pp' : (0 : ℝ) < ((3 * m 2 * m 0 - m 1 : ℤ) : ℝ) := by exact_mod_cast pp
      refine ⟨fun j => by fin_cases j <;> simp <;> first | exact p _ | linarith, ?_, ?_, ?_⟩
      · rw [move_ne (by decide), k, h1, h2]; simp; push_cast at pp'; field_simp
      · rw [move_same, k]; simp
      · rw [move_ne (by decide), k, h2, h3]; simp; push_cast at pp'; field_simp
    · simp only [Fin.reduceFinMk] at lt ⊢
      have k : 1 - q 2 = ((3 * m 0 * m 1 - m 2 : ℤ) : ℝ) / (3 * m 0 * m 1) := by rw [h3]; push_cast; field_simp
      have pp : 0 < 3 * m 0 * m 1 - m 2 := by
        have h : 0 < 1 - q 2 := by linarith
        rw [k, div_pos_iff_of_pos_right (by positivity)] at h; exact_mod_cast h
      have pp' : (0 : ℝ) < ((3 * m 0 * m 1 - m 2 : ℤ) : ℝ) := by exact_mod_cast pp
      refine ⟨fun j => by fin_cases j <;> simp <;> first | exact p _ | linarith, ?_, ?_, ?_⟩
      · rw [move_ne (by decide), k, h1, h3]; simp; push_cast at pp'; field_simp
      · rw [move_ne (by decide), k, h2, h3]; simp; push_cast at pp'; field_simp
      · rw [move_same, k]; simp

/-- **The theorem, Markov form**: every interior ray of such a system has absolute coordinates proportional to a triple
of the Markov tree that starts at `(1,1,1)`, and `(1,1,1)` occurs. -/
theorem single_orbit_markov (h0 : ∀ v, x v ≠ 0) (hu : Uncolourable x)
    (h1 : ∀ v w, Interior b (x v) → Interior b (x w) → Orbit (sq b (x v)) (sq b (x w))) :
    (∃ r, Interior b (x r) ∧ |⟪b 0, x r⟫_ℝ| = |⟪b 1, x r⟫_ℝ| ∧ |⟪b 1, x r⟫_ℝ| = |⟪b 2, x r⟫_ℝ|) ∧
    ∀ v, Interior b (x v) → ∃ (m : Fin 3 → ℤ) (t : ℝ), Markov m ∧ 0 < t ∧ ∀ i, |⟪b i, x v⟫_ℝ| = t * m i := by
  obtain ⟨⟨r, ir, e⟩, h⟩ := single_orbit b h0 hu h1
  refine ⟨⟨r, ir, (third_iff b (h0 r)).1 e⟩, fun v iv => ?_⟩
  obtain ⟨m, M, p, q⟩ := third_orbit (h v iv)
  have p0 : (0 : ℝ) < m 0 := by exact_mod_cast p 0
  have n : 0 < ‖x v‖ := norm_pos_iff.2 (h0 v)
  have N : (0 : ℝ) < m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 := by positivity
  refine ⟨m, ‖x v‖ / √(m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2), M, by positivity, fun i => ?_⟩
  have pi : (0 : ℝ) < m i := by exact_mod_cast p i
  rw [← abs_of_pos (show 0 < ‖x v‖ / √((m 0 : ℝ) ^ 2 + m 1 ^ 2 + m 2 ^ 2) * m i by positivity), ← sq_eq_sq_iff_abs_eq_abs]
  show co b (x v) i ^ 2 = _
  rw [sq_mul b (h0 v), q, mul_pow, div_pow, Real.sq_sqrt N.le]; field_simp

/-! ### Conway and Kochen: the remaining orbit occurs -/

/-- The interior rays of the 31 rays of Conway and Kochen, in the given frame, are sign versions of `(1,1,1)` and of the
permutations of `(2,1,1)`; their squares lie in the orbit of `(1/3,1/3,1/3)`. -/
theorem ck_orbit (k : Fin 31) (h : Interior b (ckRays b k)) : Orbit third (sq b (ckRays b k)) := by
  have co' := co_ckRays b k
  have z : ∀ i, ck31 k i ≠ 0 := fun i e => h i (by
    have := co' i; rw [e] at this; exact this.trans (by simp))
  have sh : (∀ i, |ck31 k i| = 1) ∨ ∃ i, |ck31 k i| = 2 ∧ ∀ j, j ≠ i → |ck31 k j| = 1 := by
    clear h co'; revert k; decide +kernel
  have N : ‖ckRays b k‖ ^ 2 = (ck31 k 0 : ℝ) ^ 2 + ck31 k 1 ^ 2 + ck31 k 2 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← co_dot b]; unfold dot; rw [co', co', co']; ring
  have sqr : ∀ {a : ℤ} {n : ℤ}, |a| = n → (a : ℝ) ^ 2 = n ^ 2 := fun {a n} e => by
    have : a ^ 2 = n ^ 2 := by rw [← e, sq_abs]
    exact_mod_cast this
  rcases sh with s | ⟨i, s, s'⟩
  · have : sq b (ckRays b k) = third := by
      ext i; rw [sq_eq, co', N, sqr (s _), sqr (s _), sqr (s _), sqr (s _)]; unfold third; norm_num
    rw [this]; exact .refl
  · have : sq b (ckRays b k) = move i third := by
      obtain ⟨j, l, d⟩ := ex_D i
      have N' : ‖ckRays b k‖ ^ 2 = 6 := by
        rw [← real_inner_self_eq_norm_sq, ← co_dot b, d.dot, co', co', co']
        have a := sqr s; have a' := sqr (s' j d.1.symm); have a'' := sqr (s' l d.2.1.symm)
        push_cast at a a' a''; linarith
      ext m
      by_cases hm : m = i
      · rw [hm, move_same, sq_eq, co', N', sqr s]; unfold third; norm_num
      · rw [move_ne hm, sq_eq, co', N', sqr (s' m hm)]; unfold third; norm_num
    rw [this]; exact .move i .refl

/-- **Which single orbits can support a Kochen-Specker system**: the orbit of the triple `p` does if and only if it
contains `(1/3, 1/3, 1/3)`. -/
theorem orbit_supports_iff {p : Fin 3 → ℝ} (hp : Triple p) :
    (∃ (V : Type) (x : V → E), IsKS x ∧ ∀ v, Interior b (x v) → Orbit p (sq b (x v))) ↔ Orbit p third := by
  constructor
  · rintro ⟨V, x, hx, h⟩
    exact (single_orbit_from b hp hx.ne_zero (uncolourable_of_ks hx) h).1
  · intro h
    exact ⟨Fin 31, ckRays b, ck_ks b, fun v iv => h.trans (ck_orbit b v iv)⟩

/-! ### The local test in the words of the text -/

/-- **Section 4 in the form of the text**: `x` uncolourable, `b` any frame, `k` any trial axis.  For some central ray
`u` of the system one of these occurs: (1) `u` lies in a base of three interior rays; (2) `u` lies in a side base over
the plane `k` without `k`-dominant end; or, for some `i ≠ k` and the normal `n ≠ 0` of `u` in the plane `i`, (3) `n` is
at a right angle to a `k`-dominant interior ray, or (4) a side base over the plane `i` uses the mate of `n`, a ray `h` at
a right angle to `n`.  (The text also lists: `n` is at a right angle to the normal `n'` of another central ray.  This
case is not needed.) -/
theorem local_test_text (h0 : ∀ v, x v ≠ 0) (hu : Uncolourable x) (k : Fin 3) : ∃ u, Central b (x u) ∧
    ((∃ v w, Interior b (x v) ∧ Interior b (x w) ∧ ⟪x u, x v⟫_ℝ = 0 ∧ ⟪x u, x w⟫_ℝ = 0 ∧ ⟪x v, x w⟫_ℝ = 0) ∨
      (∃ w h, OpenSide b x k k u w h) ∨
      ∃ i n, i ≠ k ∧ n ≠ 0 ∧ ⟪b i, n⟫_ℝ = 0 ∧ ⟪x u, n⟫_ℝ = 0 ∧
        ((∃ y, Interior b (x y) ∧ Dom b k (x y) ∧ ⟪x y, n⟫_ℝ = 0) ∨
          ∃ u' w' h, OpenSide b x k i u' w' h ∧ ⟪n, x h⟫_ℝ = 0)) := by
  cases local_test b h0 hu k with
  | triple u v w cu iv iw e1 e2 e3 _ _ => exact ⟨u, cu, .inl ⟨v, w, iv, iw, e1, e2, e3⟩⟩
  | tie u w h cu o _ _ => exact ⟨u, cu, .inr (.inl ⟨w, h, o⟩)⟩
  | mates i u w h u' w' h' hi cu o o' e =>
    exact ⟨u, cu, .inr (.inr ⟨i, x h, hi, h0 h, o.plane, o.uh, .inr ⟨u', w', h', o', e⟩⟩)⟩
  | contact i u w h y hi cu o iy dy e =>
    exact ⟨u, cu, .inr (.inr ⟨i, x h, hi, h0 h, o.plane, o.uh, .inl ⟨y, iy, dy, e⟩⟩)⟩

end SingleOrbit
