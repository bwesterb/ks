import RepairPaths.Basic

/-! # The equation of a path, and shortest paths (075, section 2) -/

open scoped InnerProductSpace
open TriangleRules Cutting

namespace RepairPaths

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {S : Set V} {a : V}

/-! ### One step as a projection -/

/-- `z` is a normal of `a` and `y`; `w ⟂ Q`.  Then `P` is parallel to the projection of `w` on the plane of `a` and `z`. -/
lemma IsStep.turn {b : Finset V} {y P Q : V} (h : IsStep x T S a b y P Q) (hx : IsRays x) (hT : Realizes x T) {z w : E} (z0 : z ≠ 0)
    (az : ⟪x a, z⟫_ℝ = 0) (yz : ⟪x y, z⟫_ℝ = 0) (hw : ⟪w, x Q⟫_ℝ = 0) : ⟪z, x P⟫_ℝ * ⟪x a, w⟫_ℝ = ⟪x a, x P⟫_ℝ * ⟪z, w⟫_ℝ := by
  have t := h.tri hT
  have f : Tri (x a) (x y) z := ⟨hx.ne_zero a, t.u0, z0, h.blocker.2, az, yz⟩
  have e1 := f.parseval w (x Q)
  have e2 := f.parseval (x P) (x Q)
  have aa := ip_pos f.u0; have zz := ip_pos z0
  have q := h.ne_Q hx hT; have p := h.ne_P hx hT
  rw [hw, t.uw] at e1
  rw [t.vw, t.uw] at e2
  have zQ : ⟪z, x Q⟫_ℝ ≠ 0 := by
    intro e
    rw [e] at e2
    simp only [mul_zero, zero_div, add_zero] at e2
    exact (div_ne_zero (mul_ne_zero p q) aa.ne') e2.symm
  field_simp at e1 e2
  refine mul_left_cancel₀ (mul_ne_zero aa.ne' zQ) ?_
  linear_combination ⟪x a, x P⟫_ℝ * e1 - ⟪x a, w⟫_ℝ * e2

/-- **Equation (1).**  `z i` is a unit normal to `a` and to the blocker of step `i` (the sign does not matter).  If `x a` is a unit vector
the first term is `(s·a)(a·t)`. -/
theorem Path.equation (p : Path x T S a) (hx : IsRays x) (hT : Realizes x T) (z : ℕ → E)
    (hz : ∀ i < p.len, ‖z i‖ = 1 ∧ ⟪x a, z i⟫_ℝ = 0 ∧ ⟪x (p.y i), z i⟫_ℝ = 0) :
    ⟪x p.s, x a⟫_ℝ * ⟪x a, x p.t⟫_ℝ / ⟪x a, x a⟫_ℝ +
      ⟪x p.s, z 0⟫_ℝ * (∏ i ∈ Finset.range (p.len - 1), ⟪z i, z (i + 1)⟫_ℝ) * ⟪z (p.len - 1), x p.t⟫_ℝ = 0 := by
  have z1 : ∀ i < p.len, ⟪z i, z i⟫_ℝ = 1 := fun i hi => by rw [real_inner_self_eq_norm_sq, (hz i hi).1, one_pow]
  have z0 : ∀ i < p.len, z i ≠ 0 := fun i hi e => by have := z1 i hi; rw [e, inner_zero_left] at this; norm_num at this
  have f : ∀ i < p.len, Tri (x a) (x (p.y i)) (z i) := fun i hi =>
    ⟨hx.ne_zero a, hx.ne_zero _, z0 i hi, (p.step i hi).blocker.2, (hz i hi).2.1, (hz i hi).2.2⟩
  have key : ∀ i, i < p.len → ⟪z i, x (p.P i)⟫_ℝ * ⟪x a, x p.s⟫_ℝ =
      ⟪x a, x (p.P i)⟫_ℝ * (⟪x p.s, z 0⟫_ℝ * ∏ j ∈ Finset.range i, ⟪z j, z (j + 1)⟫_ℝ) := by
    intro i
    induction i with
    | zero =>
      intro hi
      rw [Finset.prod_range_zero, mul_one, ip_comm (x p.s)]
      exact (p.step 0 hi).turn hx hT (z0 0 hi) (hz 0 hi).2.1 (hz 0 hi).2.2 p.first
    | succ i ih =>
      intro hi
      have hi' : i < p.len := by omega
      have h0 := ih hi'
      have h1 := (p.step (i + 1) hi).turn hx hT (z0 _ hi) (hz _ hi).2.1 (hz _ hi).2.2 (p.link i hi)
      have h2 := (f i hi').parseval (z (i + 1)) (x (p.P i))
      rw [(hz _ hi).2.1, ((p.step i hi').tri hT).uv, z1 i hi'] at h2
      simp only [zero_mul, mul_zero, zero_div, zero_add, div_one] at h2
      rw [h2] at h1
      have np := (p.step i hi').ne_P hx hT
      rw [Finset.prod_range_succ]
      refine mul_right_cancel₀ np ?_
      linear_combination ⟪x a, x p.s⟫_ℝ * h1 + ⟪x a, x (p.P (i + 1))⟫_ℝ * ⟪z i, z (i + 1)⟫_ℝ * h0
  have hl : p.len - 1 < p.len := Nat.sub_lt p.pos one_pos
  have h0 := key _ hl
  have h1 := (f _ hl).parseval (x (p.P (p.len - 1))) (x p.t)
  rw [p.last, ((p.step _ hl).tri hT).uv, z1 _ hl] at h1
  simp only [zero_mul, zero_div, add_zero, div_one] at h1
  have np := (p.step _ hl).ne_P hx hT
  refine mul_left_cancel₀ np ?_
  rw [mul_zero, ip_comm (x p.s) (x a)]
  linear_combination (-⟪x a, x p.s⟫_ℝ) * h1 - ⟪z (p.len - 1), x p.t⟫_ℝ * h0

/-- **One step**: `s·t = (s·y)(y·t)` for a unit vector `y`. -/
theorem Path.equation_one (p : Path x T S a) (hT : Realizes x T) (h1 : p.len = 1) :
    ⟪x p.s, x p.t⟫_ℝ = ⟪x p.s, x (p.y 0)⟫_ℝ * ⟪x (p.y 0), x p.t⟫_ℝ / ⟪x (p.y 0), x (p.y 0)⟫_ℝ := by
  have h := (p.step 0 p.pos).tri hT
  have l := p.last
  rw [h1] at l
  rw [h.parseval, ip_zero_comm p.first, l, ip_comm (x p.s) (x (p.y 0))]
  simp

/-- The ends of a path of one step are different. -/
theorem Path.ends_ne (p : Path x T S a) (hx : IsRays x) (hT : Realizes x T) (h1 : p.len = 1) : p.s ≠ p.t := by
  intro e
  have st := p.step 0 p.pos
  have l := p.last
  rw [h1] at l
  have : p.s = p.y 0 := (st.tri hT).rot.third hx (by rw [e]; exact l) (ip_zero_comm p.first)
  exact p.start.2 (by rw [this]; exact st.blocker.2)

/-! ### Shortest paths -/

/-- Leave out the steps `i + 1, …, j`. -/
def Path.cut (p : Path x T S a) {i j : ℕ} (hij : i < j) (hj : j < p.len) (e : p.P i = p.P j) : Path x T S a where
  len := p.len - (j - i)
  s := p.s
  t := p.t
  b n := if n ≤ i then p.b n else p.b (n + (j - i))
  y n := if n ≤ i then p.y n else p.y (n + (j - i))
  P n := if n ≤ i then p.P n else p.P (n + (j - i))
  Q n := if n ≤ i then p.Q n else p.Q (n + (j - i))
  pos := by omega
  start := p.start
  finish := p.finish
  step n hn := by
    by_cases h : n ≤ i
    · simp only [h, if_true]; exact p.step n (by omega)
    · simp only [h, if_false]; exact p.step _ (by omega)
  first := by simp only [Nat.zero_le, if_true]; exact p.first
  link n hn := by
    by_cases h : n + 1 ≤ i
    · simp only [h, Nat.le_of_succ_le h, if_true]; exact p.link n (by omega)
    · by_cases h' : n ≤ i
      · obtain rfl : n = i := by omega
        simp only [h', h, if_true, if_false]
        rw [e, show n + 1 + (j - n) = j + 1 by omega]
        exact p.link j (by omega)
      · simp only [h', h, if_false]
        rw [show n + 1 + (j - i) = n + (j - i) + 1 by omega]
        exact p.link _ (by omega)
  last := by
    by_cases h : p.len - (j - i) - 1 ≤ i
    · simp only [h, if_true]
      rw [show p.len - (j - i) - 1 = i by omega, e, show j = p.len - 1 by omega]
      exact p.last
    · simp only [h, if_false]
      rw [show p.len - (j - i) - 1 + (j - i) = p.len - 1 by omega]
      exact p.last

/-- The first `i + 1` steps, with another end. -/
def Path.take (p : Path x T S a) {i : ℕ} (hi : i < p.len) {t : V} (ht : t ∈ kept x S a) (h : ⟪x (p.P i), x t⟫_ℝ = 0) : Path x T S a where
  len := i + 1
  s := p.s
  t := t
  b := p.b
  y := p.y
  P := p.P
  Q := p.Q
  pos := by omega
  start := p.start
  finish := ht
  step n hn := p.step n (by omega)
  first := p.first
  link n hn := p.link n (by omega)
  last := h

/-- The steps from `i` on, with another start. -/
def Path.drop (p : Path x T S a) {i : ℕ} (hi : i < p.len) {s : V} (hs : s ∈ kept x S a) (h : ⟪x s, x (p.Q i)⟫_ℝ = 0) : Path x T S a where
  len := p.len - i
  s := s
  t := p.t
  b n := p.b (n + i)
  y n := p.y (n + i)
  P n := p.P (n + i)
  Q n := p.Q (n + i)
  pos := by omega
  start := hs
  finish := p.finish
  step n hn := p.step _ (by omega)
  first := by simpa using h
  link n hn := by
    rw [show n + 1 + i = n + i + 1 by omega]; exact p.link _ (by omega)
  last := by
    rw [show p.len - i - 1 + i = p.len - 1 by omega]; exact p.last

theorem exists_shortest (h : Nonempty (Path x T S a)) : ∃ p : Path x T S a, p.Shortest := by
  classical
  have h' : ∃ n, ∃ p : Path x T S a, p.len = n := h.elim fun p => ⟨_, p, rfl⟩
  obtain ⟨p, hp⟩ := Nat.find_spec h'
  exact ⟨p, fun q => by rw [hp]; exact Nat.find_min' h' ⟨q, rfl⟩⟩

variable {p : Path x T S a}

/-- A shortest path forces no option twice. -/
theorem Path.Shortest.option_once (h : p.Shortest) {i j : ℕ} (hi : i < p.len) (hj : j < p.len) (e : p.P i = p.P j) : i = j := by
  rcases lt_trichotomy i j with l | l | l
  · have := h (p.cut l hj e); simp only [Path.cut] at this; omega
  · exact l
  · have := h (p.cut l hi e.symm); simp only [Path.cut] at this; omega

/-- Before the end no kept ray is at a right angle to the forced option. -/
lemma Path.Shortest.not_end (h : p.Shortest) {i : ℕ} (hi : i + 1 < p.len) {t : V} (ht : t ∈ kept x S a) : ⟪x (p.P i), x t⟫_ℝ ≠ 0 := by
  intro e
  have := h (p.take (by omega) ht e)
  simp only [Path.take] at this; omega

/-- After the start no kept ray is at a right angle to the blocked option. -/
lemma Path.Shortest.not_start (h : p.Shortest) {i : ℕ} (hi : i + 1 < p.len) {s : V} (hs : s ∈ kept x S a) :
    ⟪x s, x (p.Q (i + 1))⟫_ℝ ≠ 0 := by
  intro e
  have := h (p.drop hi hs e)
  simp only [Path.drop] at this; omega

/-! ### A normal that turns with `y` -/

/-- The cross product. -/
noncomputable def cr (u v : E) : E := !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

lemma ip_coord (u v : E) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, RCLike.conj_to_real]; ring

lemma cr_left (u v : E) : ⟪u, cr u v⟫_ℝ = 0 := by
  rw [ip_coord]; simp only [cr, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
lemma cr_right (u v : E) : ⟪v, cr u v⟫_ℝ = 0 := by
  rw [ip_coord]; simp only [cr, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
lemma cr_cr (u v w : E) : ⟪cr u v, cr u w⟫_ℝ = ⟪u, u⟫_ℝ * ⟪v, w⟫_ℝ - ⟪u, v⟫_ℝ * ⟪u, w⟫_ℝ := by
  simp only [ip_coord]; simp only [cr, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- If the blockers can be oriented positively, all forced options lie on the same side of `a`, seen along the turning normals. -/
lemma Path.signs (p : Path x T S a) (hx : IsRays x) (hT : Realizes x T) (hC : Positive x (blockers x S a)) :
    ∃ z : V → E, (∀ y ∈ blockers x S a, z y ≠ 0 ∧ ⟪x a, z y⟫_ℝ = 0 ∧ ⟪x y, z y⟫_ℝ = 0) ∧
      ∀ i < p.len, 0 < (⟪x a, x (p.P 0)⟫_ℝ * ⟪z (p.y 0), x (p.P 0)⟫_ℝ) * (⟪x a, x (p.P i)⟫_ℝ * ⟪z (p.y i), x (p.P i)⟫_ℝ) := by
  obtain ⟨o, ho⟩ := hC
  have aa := ip_pos (hx.ne_zero a)
  let z : V → E := fun y => o y • cr (x a) (x y)
  have az : ∀ y, ⟪x a, z y⟫_ℝ = 0 := fun y => by simp only [z, inner_smul_right, cr_left, mul_zero]
  have yz : ∀ y, ⟪x y, z y⟫_ℝ = 0 := fun y => by simp only [z, inner_smul_right, cr_right, mul_zero]
  have zz : ∀ y ∈ blockers x S a, ∀ y' ∈ blockers x S a, 0 < ⟪z y, z y'⟫_ℝ := fun y hy y' hy' => by
    have : ⟪z y, z y'⟫_ℝ = ⟪x a, x a⟫_ℝ * (o y * o y' * ⟪x y, x y'⟫_ℝ) := by
      simp only [z, inner_smul_left, inner_smul_right, cr_cr, hy.2, RCLike.conj_to_real]; ring
    rw [this]; exact mul_pos aa (ho y hy y' hy')
  have z0 : ∀ y ∈ blockers x S a, z y ≠ 0 := fun y hy e => by
    have := zz y hy y hy; rw [e, inner_zero_left] at this; exact lt_irrefl _ this
  refine ⟨z, fun y hy => ⟨z0 y hy, az y, yz y⟩, fun i => ?_⟩
  have fr : ∀ i < p.len, Tri (x a) (x (p.y i)) (z (p.y i)) := fun i hi =>
    ⟨hx.ne_zero a, hx.ne_zero _, z0 _ (p.step i hi).blocker, (p.step i hi).blocker.2, az _, yz _⟩
  have zP : ∀ i < p.len, ⟪z (p.y i), x (p.P i)⟫_ℝ ≠ 0 := fun i hi e => by
    -- otherwise `P` is parallel to `a`
    have st := p.step i hi
    have h := (st.tri hT)
    have q := (fr i hi).parseval (x (p.P i)) (x (p.Q i))
    rw [h.vw, h.uv, e] at q
    simp only [zero_mul, zero_div, add_zero] at q
    exact div_ne_zero (mul_ne_zero (st.ne_P hx hT) (st.ne_Q hx hT)) aa.ne' q.symm
  induction i with
  | zero =>
    intro hi
    exact mul_self_pos.2 (mul_ne_zero ((p.step 0 hi).ne_P hx hT) (zP 0 hi))
  | succ i ih =>
    intro hi
    have hi' : i < p.len := by omega
    have h0 := ih hi'
    have st := p.step i hi'
    have st' := p.step (i + 1) hi
    have h1 := st'.turn hx hT (z0 _ st'.blocker) (az _) (yz _) (p.link i hi)
    have h2 := (fr i hi').parseval (z (p.y (i + 1))) (x (p.P i))
    rw [az, (st.tri hT).uv] at h2
    simp only [zero_mul, mul_zero, zero_div, zero_add] at h2
    rw [h2] at h1
    have w := zz _ st.blocker _ st'.blocker
    have w' := zz _ st.blocker _ st.blocker
    set A := ⟪x a, x (p.P 0)⟫_ℝ * ⟪z (p.y 0), x (p.P 0)⟫_ℝ
    set P := ⟪x a, x (p.P i)⟫_ℝ
    set P' := ⟪x a, x (p.P (i + 1))⟫_ℝ
    set Z := ⟪z (p.y i), x (p.P i)⟫_ℝ
    set Z' := ⟪z (p.y (i + 1)), x (p.P (i + 1))⟫_ℝ
    set c := ⟪z (p.y i), z (p.y (i + 1))⟫_ℝ
    set n := ⟪z (p.y i), z (p.y i)⟫_ℝ
    have np : P ≠ 0 := st.ne_P hx hT
    have np' : P' ≠ 0 := st'.ne_P hx hT
    have e : A * (P' * Z') = (A * (P * Z)) * (c / n * (P' ^ 2 / P ^ 2)) := by
      field_simp
      field_simp at h1
      linear_combination A * h1
    rw [e]
    exact mul_pos h0 (mul_pos (div_pos w w') (by positivity))

/-- **No base twice** (section 2): if the blockers of `a` can be oriented with positive products, a shortest path uses different bases. -/
theorem Path.Shortest.base_once (h : p.Shortest) (hx : IsRays x) (hT : Realizes x T) (hS : Indep x S)
    (hC : Positive x (blockers x S a)) {i j : ℕ} (hi : i < p.len) (hj : j < p.len) (e : p.b i = p.b j) : i = j := by
  have st := p.step i hi
  have st' := p.step j hj
  rw [← e] at st'
  obtain ⟨ey, ⟨e1, -⟩ | ⟨e1, -⟩⟩ := st.other hT st' hS
  · exact h.option_once hi hj e1.symm
  exfalso
  obtain ⟨z, hz, hs⟩ := p.signs hx hT hC
  have h1 := hs i hi; have h2 := hs j hj
  rw [ey, e1] at h2
  obtain ⟨z0, az, yz⟩ := hz _ st.blocker
  have fr : Tri (x a) (x (p.y i)) (z (p.y i)) := ⟨hx.ne_zero a, hx.ne_zero _, z0, st.blocker.2, az, yz⟩
  have q := fr.parseval (x (p.P i)) (x (p.Q i))
  rw [(st.tri hT).vw, (st.tri hT).uv] at q
  have aa := ip_pos fr.u0; have zz := ip_pos z0
  field_simp at q
  simp only [mul_zero, zero_mul, add_zero] at q
  have h3 := mul_pos h1 h2
  set A := ⟪x a, x (p.P 0)⟫_ℝ * ⟪z (p.y 0), x (p.P 0)⟫_ℝ
  set P := ⟪x a, x (p.P i)⟫_ℝ
  set Q := ⟪x a, x (p.Q i)⟫_ℝ
  set Z := ⟪z (p.y i), x (p.P i)⟫_ℝ
  set W := ⟪z (p.y i), x (p.Q i)⟫_ℝ
  set m := ⟪x a, x a⟫_ℝ
  set n := ⟪z (p.y i), z (p.y i)⟫_ℝ
  have q' : P * Q * n = - (m * (Z * W)) := by linear_combination -q
  have : A * (P * Z) * (A * (Q * W)) * n = - (m * (A * (Z * W)) ^ 2) := by linear_combination A ^ 2 * Z * W * q'
  have l : 0 < A * (P * Z) * (A * (Q * W)) * n := mul_pos h3 zz
  have : 0 ≤ m * (A * (Z * W)) ^ 2 := by positivity
  linarith

/-- In general a shortest path has at most two steps for each base with a blocker of `a` and without `a`. -/
theorem Path.Shortest.len_le (h : p.Shortest) (hT : Realizes x T) (hS : Indep x S) {B : Finset (Finset V)}
    (hB : ∀ i < p.len, p.b i ∈ B) : p.len ≤ 2 * B.card := by
  classical
  rw [← Finset.card_range p.len]
  refine Finset.card_le_mul_card_image_of_maps_to (f := p.b) (fun i hi => hB i (Finset.mem_range.1 hi)) 2 fun b _ => ?_
  by_contra hn
  push Not at hn
  obtain ⟨i, j, k, hi, hj, hk, ij, ik, jk⟩ := Finset.two_lt_card_iff.1 hn
  simp only [Finset.mem_filter, Finset.mem_range] at hi hj hk
  have s := p.step i hi.1
  have s1 := p.step j hj.1
  have s2 := p.step k hk.1
  rw [hi.2] at s; rw [hj.2] at s1; rw [hk.2] at s2
  rcases (s.other hT s1 hS).2 with ⟨e, -⟩ | ⟨e, -⟩
  · exact ij (h.option_once hi.1 hj.1 e.symm)
  rcases (s.other hT s2 hS).2 with ⟨e', -⟩ | ⟨e', -⟩
  · exact ik (h.option_once hi.1 hk.1 e'.symm)
  · exact jk (h.option_once hj.1 hk.1 (e.trans e'.symm))

end RepairPaths
