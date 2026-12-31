import SelectionCode.Statement

/-!
# The equality of seventeen rays with eight bases (054e, sections 2 and 3)

Rays are vectors `x : Fin n → E`; `Has x L` says that the pairs of the list `L` are at right angles; further right angles are allowed.  Labels as in the text; in `list14`, `list16` the rays
`S, U, R, L, M` are `11, 12, 13, 14, 15`.
-/

open scoped InnerProductSpace

namespace SelectionCode.Equal

open TriangleRules

/-- The listed pairs are at right angles. -/
def Has {n : ℕ} (x : Fin n → E) (L : List (Fin n × Fin n)) : Prop := ∀ p ∈ L, ⟪x p.1, x p.2⟫_ℝ = 0

/-! ### Coordinates -/

abbrev C := ℝ × ℝ × ℝ
def dot (u v : C) : ℝ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2
def crs (u v : C) : C := (u.2.1 * v.2.2 - u.2.2 * v.2.1, u.2.2 * v.1 - u.1 * v.2.2, u.1 * v.2.1 - u.2.1 * v.1)
/-- `z` is a nonzero multiple of `t`. -/
def Par (z t : C) : Prop := ∃ r : ℝ, r ≠ 0 ∧ z = r • t

lemma par_dot {z t z' t' : C} (h : Par z t) (h' : Par z' t') (h0 : dot z z' = 0) : dot t t' = 0 := by
  obtain ⟨r, hr, rfl⟩ := h
  obtain ⟨s, hs, rfl⟩ := h'
  have : r * s * dot t t' = 0 := by rw [← h0]; simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hr hs)

/-- A nonzero vector orthogonal to `u` and `v` is a multiple of the cross product, or of any nonzero multiple `t` of it. -/
lemma par_of {z u v u' v' t : C} (hz : z ≠ 0) (hu : Par u u') (hv : Par v v') (h1 : dot z u = 0) (h2 : dot z v = 0) (ht : t ≠ 0) (e : ∃ m : ℝ, m ≠ 0 ∧ crs u' v' = m • t) : Par z t := by
  have pz : Par z z := ⟨1, one_ne_zero, by simp⟩
  have a1 := par_dot pz hu h1
  have a2 := par_dot pz hv h2
  obtain ⟨m, hm, e⟩ := e
  obtain ⟨z1, z2, z3⟩ := z
  obtain ⟨u1, u2, u3⟩ := u'
  obtain ⟨v1, v2, v3⟩ := v'
  obtain ⟨t1, t2, t3⟩ := t
  simp only [dot, crs, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at a1 a2 e
  obtain ⟨e1, e2, e3⟩ := e
  -- `z × t = 0`
  have c1 : z2 * t3 = z3 * t2 := mul_left_cancel₀ hm (by linear_combination -z2 * e3 + z3 * e2 + u1 * a2 - v1 * a1)
  have c2 : z3 * t1 = z1 * t3 := mul_left_cancel₀ hm (by linear_combination -z3 * e1 + z1 * e3 + u2 * a2 - v2 * a1)
  have c3 : z1 * t2 = z2 * t1 := mul_left_cancel₀ hm (by linear_combination -z1 * e2 + z2 * e1 + u3 * a2 - v3 * a1)
  have key : ∀ r : ℝ, z1 = r * t1 → z2 = r * t2 → z3 = r * t3 → Par (z1, z2, z3) (t1, t2, t3) := fun r h1 h2 h3 =>
    ⟨r, fun h => hz (by rw [h1, h2, h3, h]; simp [Prod.ext_iff]), by rw [h1, h2, h3]; rfl⟩
  by_cases k1 : t1 = 0
  · by_cases k2 : t2 = 0
    · have k3 : t3 ≠ 0 := fun k => ht (by rw [k1, k2, k]; rfl)
      exact key (z3 / t3) (by field_simp; linarith) (by field_simp; linarith) (by field_simp)
    · exact key (z2 / t2) (by field_simp; linarith) (by field_simp) (by field_simp; linarith)
  · exact key (z1 / t1) (by field_simp) (by field_simp; linarith) (by field_simp; linarith)

/-- The two other rays of a base whose first ray is on an axis (stated for the first axis; `s` permutes). -/
lemma plane_pair {y z : ℝ} (hy : y ≠ 0) (hz : z ≠ 0) : ∃ a : ℝ, a ≠ 0 ∧ z = y * a := ⟨z / y, div_ne_zero hz hy, by field_simp⟩

/-- **The start**: coordinates of the rays 0 to 10. -/
structure Start (p : ℕ → C) (a b c : ℝ) : Prop where
  a0 : a ≠ 0
  b0 : b ≠ 0
  c0 : c ≠ 0
  p0 : Par (p 0) (1, 0, 0)
  p1 : Par (p 1) (0, 1, 0)
  p2 : Par (p 2) (0, 0, 1)
  p3 : Par (p 3) (0, 1, a)
  p4 : Par (p 4) (0, -a, 1)
  p5 : Par (p 5) (1, 0, b)
  p6 : Par (p 6) (-b, 0, 1)
  p7 : Par (p 7) (1, c, 0)
  p8 : Par (p 8) (-c, 1, 0)
  p9 : Par (p 9) (b, a, -1)
  p10 : Par (p 10) (-1 - a ^ 2, a * b, -b)
  one : a * b * c = 1 + a ^ 2

/-- The bases 012, 034, 156, 278, (3, 9, 10) and the pairs 5-9, 7-10. -/
def startPairs : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4), (1, 5), (1, 6), (5, 6), (2, 7), (2, 8), (7, 8), (3, 9), (3, 10), (9, 10), (5, 9), (7, 10)]

theorem start_of {p : ℕ → C} (ne : ∀ i ≤ 10, p i ≠ 0) (np : ∀ i ≤ 10, ∀ j ≤ 10, i ≠ j → ¬∃ t, Par (p i) t ∧ Par (p j) t) (h0 : Par (p 0) (1, 0, 0)) (h1 : Par (p 1) (0, 1, 0))
    (h2 : Par (p 2) (0, 0, 1)) (h : ∀ q ∈ startPairs, dot (p q.1) (p q.2) = 0) : ∃ a b c, Start p a b c := by
  have o : ∀ i j, (i, j) ∈ startPairs → dot (p i) (p j) = 0 := fun i j k => h _ k
  have sym : ∀ {u v : C}, dot u v = 0 → dot v u = 0 := fun {u v} k => by rw [← k]; unfold dot; ring
  have self : ∀ i, Par (p i) (p i) := fun i => ⟨1, one_ne_zero, by simp⟩
  have oneness : ∀ i ≤ 10, ∀ u : C, ∀ j ≤ 10, i ≠ j → Par (p j) u → ∀ r : ℝ, p i = r • u → False := by
    intro i hi u j hj n k r e
    exact np i hi j hj n ⟨u, ⟨r, fun z => ne i hi (by rw [e, z, zero_smul]), e⟩, k⟩
  -- ray 3
  obtain ⟨a, a0, h3⟩ : ∃ a : ℝ, a ≠ 0 ∧ Par (p 3) (0, 1, a) := by
    have e := par_dot h0 (self 3) (o 0 3 (by decide))
    have n1 := oneness 3 (by norm_num) _ 1 (by norm_num) (by norm_num) h1
    have n2 := oneness 3 (by norm_num) _ 2 (by norm_num) (by norm_num) h2
    revert e n1 n2; generalize p 3 = q; obtain ⟨q1, q2, q3⟩ := q
    intro e n1 n2
    simp only [dot, one_mul, zero_mul, add_zero] at e
    subst e
    have k2 : q2 ≠ 0 := fun k => n2 q3 (by simp [k])
    have k3 : q3 ≠ 0 := fun k => n1 q2 (by simp [k])
    exact ⟨q3 / q2, div_ne_zero k3 k2, q2, k2, by ext <;> simp; field_simp⟩
  obtain ⟨b, b0, h5⟩ : ∃ b : ℝ, b ≠ 0 ∧ Par (p 5) (1, 0, b) := by
    have e := par_dot h1 (self 5) (o 1 5 (by decide))
    have n1 := oneness 5 (by norm_num) _ 0 (by norm_num) (by norm_num) h0
    have n2 := oneness 5 (by norm_num) _ 2 (by norm_num) (by norm_num) h2
    revert e n1 n2; generalize p 5 = q; obtain ⟨q1, q2, q3⟩ := q
    intro e n1 n2
    simp only [dot, one_mul, zero_mul, add_zero, zero_add] at e
    subst e
    have k2 : q1 ≠ 0 := fun k => n2 q3 (by simp [k])
    have k3 : q3 ≠ 0 := fun k => n1 q1 (by simp [k])
    exact ⟨q3 / q1, div_ne_zero k3 k2, q1, k2, by ext <;> simp; field_simp⟩
  obtain ⟨c, c0, h7⟩ : ∃ c : ℝ, c ≠ 0 ∧ Par (p 7) (1, c, 0) := by
    have e := par_dot h2 (self 7) (o 2 7 (by decide))
    have n1 := oneness 7 (by norm_num) _ 0 (by norm_num) (by norm_num) h0
    have n2 := oneness 7 (by norm_num) _ 1 (by norm_num) (by norm_num) h1
    revert e n1 n2; generalize p 7 = q; obtain ⟨q1, q2, q3⟩ := q
    intro e n1 n2
    simp only [dot, one_mul, zero_mul, add_zero, zero_add] at e
    subst e
    have k2 : q1 ≠ 0 := fun k => n2 q2 (by simp [k])
    have k3 : q2 ≠ 0 := fun k => n1 q1 (by simp [k])
    exact ⟨q2 / q1, div_ne_zero k3 k2, q1, k2, by ext <;> simp; field_simp⟩
  have h4 : Par (p 4) (0, -a, 1) := par_of (ne 4 (by norm_num)) h0 h3 (sym (o 0 4 (by decide))) (sym (o 3 4 (by decide))) (by simp) ⟨1, one_ne_zero, by simp [crs]⟩
  have h6 : Par (p 6) (-b, 0, 1) := par_of (ne 6 (by norm_num)) h1 h5 (sym (o 1 6 (by decide))) (sym (o 5 6 (by decide))) (by simp) ⟨-1, by norm_num, by simp [crs]⟩
  have h8 : Par (p 8) (-c, 1, 0) := par_of (ne 8 (by norm_num)) h2 h7 (sym (o 2 8 (by decide))) (sym (o 7 8 (by decide))) (by simp) ⟨1, one_ne_zero, by simp [crs]⟩
  have h9 : Par (p 9) (b, a, -1) := par_of (ne 9 (by norm_num)) h3 h5 (sym (o 3 9 (by decide))) (sym (o 5 9 (by decide))) (by simp) ⟨1, one_ne_zero, by simp [crs]⟩
  have h10 : Par (p 10) (-1 - a ^ 2, a * b, -b) := par_of (ne 10 (by norm_num)) h3 h9 (sym (o 3 10 (by decide))) (sym (o 9 10 (by decide))) (by simp [b0])
    ⟨1, one_ne_zero, by simp only [crs, one_smul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩⟩
  have e := par_dot h7 h10 (o 7 10 (by decide))
  simp only [dot] at e
  exact ⟨a, b, c, a0, b0, c0, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, by linarith⟩

/-! ### Section 2: two impossible configurations -/

/-- The first fourteen-ray configuration: the start, the bases (7, 10, S), (6, U, R), and the pairs U-8, R-S, U-4; `S, U, R` are 11, 12, 13. -/
def pairs14 : List (ℕ × ℕ) := startPairs ++ [(7, 11), (10, 11), (6, 12), (6, 13), (12, 13), (8, 12), (11, 13), (4, 12)]
/-- The second: instead of U-4 the bases (5, 9, L), (8, U, M) and the pair L-M; `L, M` are 14, 15. -/
def pairs16 : List (ℕ × ℕ) := startPairs ++ [(7, 11), (10, 11), (6, 12), (6, 13), (12, 13), (8, 12), (11, 13), (5, 14), (9, 14), (8, 15), (12, 15), (14, 15)]

/-- `S`, `U`, `R` and equation (2). -/
lemma sur {p : ℕ → C} {a b c : ℝ} (h : Start p a b c) (n11 : p 11 ≠ 0) (n12 : p 12 ≠ 0) (n13 : p 13 ≠ 0) (o1 : dot (p 11) (p 7) = 0) (o2 : dot (p 11) (p 10) = 0) (o3 : dot (p 12) (p 6) = 0)
    (o4 : dot (p 12) (p 8) = 0) (o5 : dot (p 13) (p 6) = 0) (o6 : dot (p 13) (p 12) = 0) (o7 : dot (p 13) (p 11) = 0) : Par (p 12) (1, c, b) ∧ b ^ 2 - a ^ 2 * (1 + c ^ 2) = 0 := by
  have hU : Par (p 12) (1, c, b) := par_of n12 h.p6 h.p8 o3 o4 (by simp) ⟨-1, by norm_num, by simp [crs]⟩
  have hR : Par (p 13) (-c, 1 + b ^ 2, -b * c) := par_of n13 h.p6 hU o5 o6 (by simp [h.c0]) ⟨1, one_ne_zero, by simp only [crs, one_smul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩⟩
  have hS : Par (p 11) (-c, 1, a * (1 + c ^ 2)) := par_of n11 h.p7 h.p10 o1 o2 (by simp) ⟨b, h.b0, by
    simp only [crs, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; exact ⟨by ring, by ring, by linear_combination -c * h.one⟩⟩
  have e := par_dot hR hS o7
  simp only [dot] at e
  exact ⟨hU, by linear_combination e + (1 + c ^ 2) * h.one⟩

/-- **First exclusion.** -/
theorem first_exclusion {p : ℕ → C} {a b c : ℝ} (h : Start p a b c) (ne : ∀ i < 14, p i ≠ 0) (o : ∀ q ∈ pairs14, dot (p q.1) (p q.2) = 0) : False := by
  have o' : ∀ i j, (i, j) ∈ pairs14 → dot (p j) (p i) = 0 := fun i j k => by rw [← o _ k]; unfold dot; ring
  obtain ⟨hU, e⟩ := sur h (ne 11 (by norm_num)) (ne 12 (by norm_num)) (ne 13 (by norm_num)) (o' 7 11 (by decide)) (o' 10 11 (by decide)) (o' 6 12 (by decide)) (o' 8 12 (by decide)) (o' 6 13 (by decide))
    (o' 12 13 (by decide)) (o' 11 13 (by decide))
  have k := par_dot hU h.p4 (o' 4 12 (by decide))
  simp only [dot] at k
  have k' : b = a * c := by linarith
  exact h.a0 (pow_eq_zero_iff (two_ne_zero) |>.1 (by rw [k'] at e; linarith : a ^ 2 = 0))

/-- **Second exclusion.** -/
theorem second_exclusion {p : ℕ → C} {a b c : ℝ} (h : Start p a b c) (ne : ∀ i < 16, p i ≠ 0) (o : ∀ q ∈ pairs16, dot (p q.1) (p q.2) = 0) : False := by
  have o' : ∀ i j, (i, j) ∈ pairs16 → dot (p j) (p i) = 0 := fun i j k => by rw [← o _ k]; unfold dot; ring
  obtain ⟨hU, e⟩ := sur h (ne 11 (by norm_num)) (ne 12 (by norm_num)) (ne 13 (by norm_num)) (o' 7 11 (by decide)) (o' 10 11 (by decide)) (o' 6 12 (by decide)) (o' 8 12 (by decide)) (o' 6 13 (by decide))
    (o' 12 13 (by decide)) (o' 11 13 (by decide))
  have hL : Par (p 14) (a * b, -1 - b ^ 2, -a) := par_of (ne 14 (by norm_num)) h.p5 h.p9 (o' 5 14 (by decide)) (o' 9 14 (by decide)) (by simp [h.a0])
    ⟨-1, by norm_num, by simp only [crs, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩⟩
  have hM : Par (p 15) (b, b * c, -1 - c ^ 2) := par_of (ne 15 (by norm_num)) h.p8 hU (o' 8 15 (by decide)) (o' 12 15 (by decide)) (by simp [h.b0])
    ⟨1, one_ne_zero, by simp only [crs, one_smul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩⟩
  have k := par_dot hM hL (o' 14 15 (by decide))
  simp only [dot] at k
  have k2 : a ^ 2 * c ^ 2 - (1 + b ^ 2) = 0 := by linear_combination a * k + (1 + b ^ 2) * h.one
  have := sq_nonneg a
  nlinarith

/-! ### Section 3: the placement -/

/-- The seventeen rays: the start, the bases (4, 11, 12), (5, 13, 14), (6, 15, 16) and the pairs 11-6, 12-7, 13-4, 14-8, 15-3, 16-8. -/
def pairs17 : List (ℕ × ℕ) := startPairs ++ [(4, 11), (4, 12), (11, 12), (5, 13), (5, 14), (13, 14), (6, 15), (6, 16), (15, 16), (6, 11), (7, 12), (4, 13), (8, 14), (3, 15), (8, 16)]

/-- The whole-number representatives of the text. -/
def table : ℕ → ℤ × ℤ × ℤ
  | 0 => (1, 0, 0) | 1 => (0, 1, 0) | 2 => (0, 0, 1) | 3 => (0, 1, 1) | 4 => (0, -1, 1) | 5 => (1, 0, 1) | 6 => (-1, 0, 1) | 7 => (1, 2, 0) | 8 => (-2, 1, 0)
  | 9 => (1, 1, -1) | 10 => (-2, 1, -1) | 11 => (-1, -1, -1) | 12 => (2, -1, -1) | 13 => (1, -1, -1) | 14 => (1, 2, -1) | 15 => (-1, 1, -1) | _ => (-1, -2, -1)

/-- The table as real vectors, with the axes reversed by `s, t`. -/
def tab (s t : ℝ) (i : ℕ) : C := (s * (table i).1, t * (table i).2.1, (table i).2.2)

/-- **The placement is unique** up to reversing axes: `a² = b² = 1`, `c = 2 a b`, and the rays are those of the table. -/
theorem placement {p : ℕ → C} {a b c : ℝ} (h : Start p a b c) (ne : ∀ i < 17, p i ≠ 0) (o : ∀ q ∈ pairs17, dot (p q.1) (p q.2) = 0) :
    ∃ s t : ℝ, s ^ 2 = 1 ∧ t ^ 2 = 1 ∧ ∀ i < 17, Par (p i) (tab s t i) := by
  have o' : ∀ i j, (i, j) ∈ pairs17 → dot (p j) (p i) = 0 := fun i j k => by rw [← o _ k]; unfold dot; ring
  have r3 : ∀ {x y z x' y' z' : ℝ}, x = x' → y = y' → z = z' → ((x, y, z) : C) = (x', y', z') := fun h1 h2 h3 => by rw [h1, h2, h3]
  have h11 : Par (p 11) (-a, -b, -a * b) := par_of (ne 11 (by norm_num)) h.p4 h.p6 (o' 4 11 (by decide)) (o' 6 11 (by decide)) (by simp [h.a0]) ⟨1, one_ne_zero, by
    simp only [crs, one_smul]; exact r3 (by ring) (by ring) (by ring)⟩
  have h12 : Par (p 12) (b * (1 + a ^ 2), -a, -a ^ 2) := par_of (ne 12 (by norm_num)) h.p4 h11 (o' 4 12 (by decide)) (o' 11 12 (by decide)) (by simp [h.a0]) ⟨1, one_ne_zero, by
    simp only [crs, one_smul]; exact r3 (by ring) (by ring) (by ring)⟩
  have h13 : Par (p 13) (a * b, -1, -a) := par_of (ne 13 (by norm_num)) h.p5 h.p4 (o' 5 13 (by decide)) (o' 4 13 (by decide)) (by simp) ⟨1, one_ne_zero, by
    simp only [crs, one_smul]; exact r3 (by ring) (by ring) (by ring)⟩
  have h14 : Par (p 14) (b, a * (1 + b ^ 2), -1) := par_of (ne 14 (by norm_num)) h.p5 h13 (o' 5 14 (by decide)) (o' 13 14 (by decide)) (by simp) ⟨1, one_ne_zero, by
    simp only [crs, one_smul]; exact r3 (by ring) (by ring) (by ring)⟩
  have h15 : Par (p 15) (-1, a * b, -b) := par_of (ne 15 (by norm_num)) h.p6 h.p3 (o' 6 15 (by decide)) (o' 3 15 (by decide)) (by simp) ⟨1, one_ne_zero, by
    simp only [crs, one_smul]; exact r3 (by ring) (by ring) (by ring)⟩
  have h16 : Par (p 16) (-a * b, -1 - b ^ 2, -a * b ^ 2) := par_of (ne 16 (by norm_num)) h.p6 h15 (o' 6 16 (by decide)) (o' 15 16 (by decide)) (by simp [h.a0, h.b0]) ⟨1, one_ne_zero, by
    simp only [crs, one_smul]; exact r3 (by ring) (by ring) (by ring)⟩
  have e1 := par_dot h12 h.p7 (o' 7 12 (by decide))
  have e3 := par_dot h16 h.p8 (o' 8 16 (by decide))
  simp only [dot] at e1 e3
  have b2 : b ^ 2 = 1 := by
    have k : (1 + a ^ 2) * (b ^ 2 - 1) = 0 := by linear_combination b * e1 + h.one
    rcases mul_eq_zero.1 k with k | k
    · nlinarith [sq_nonneg a]
    · linarith
  have a2 : a ^ 2 = 1 := by linear_combination e3 - h.one + b2
  have hc : c = 2 * (a * b) := by linear_combination (a * b) * h.one - c * (b ^ 2) * a2 - c * b2 + (a * b) * a2
  have ab : a * a = 1 := by rw [← sq]; exact a2
  have bb : b * b = 1 := by rw [← sq]; exact b2
  have go : ∀ {i : ℕ} {t : C} (m : ℝ), Par (p i) t → m ≠ 0 → t = m • tab b a i → Par (p i) (tab b a i) := fun {i t} m k hm e => by
    obtain ⟨r, hr, k⟩ := k
    exact ⟨r * m, mul_ne_zero hr hm, by rw [k, e, smul_smul]⟩
  have a0 := h.a0
  have b0 := h.b0
  have ab0 := mul_ne_zero a0 b0
  refine ⟨b, a, b2, a2, fun i hi => ?_⟩
  interval_cases i
  · exact go b h.p0 b0 (by simp only [tab, table, Prod.smul_mk, smul_eq_mul]; push_cast; exact r3 (by linear_combination -b2) (by ring) (by ring))
  · exact go a h.p1 a0 (by simp only [tab, table, Prod.smul_mk, smul_eq_mul]; push_cast; exact r3 (by ring) (by linear_combination -a2) (by ring))
  · exact go 1 h.p2 one_ne_zero (by simp only [tab, table, Prod.smul_mk, smul_eq_mul]; push_cast; exact r3 (by ring) (by ring) (by ring))
  · exact go a h.p3 a0 (by simp only [tab, table, Prod.smul_mk, smul_eq_mul]; push_cast; exact r3 (by ring) (by linear_combination -a2) (by ring))
  · exact go 1 h.p4 one_ne_zero (by simp only [tab, table, Prod.smul_mk, smul_eq_mul]; push_cast; exact r3 (by ring) (by ring) (by ring))
  · exact go b h.p5 b0 (by simp only [tab, table, Prod.smul_mk, smul_eq_mul]; push_cast; exact r3 (by linear_combination -b2) (by ring) (by ring))
  · exact go 1 h.p6 one_ne_zero (by simp only [tab, table, Prod.smul_mk, smul_eq_mul]; push_cast; exact r3 (by ring) (by ring) (by ring))
  · exact go b h.p7 b0 (by simp only [tab, table, Prod.smul_mk, smul_eq_mul]; push_cast; exact r3 (by linear_combination -b2) (by linear_combination hc) (by ring))
  · exact go a h.p8 a0 (by simp only [tab, table, Prod.smul_mk, smul_eq_mul]; push_cast; exact r3 (by linear_combination -hc) (by linear_combination -a2) (by ring))
  · exact go 1 h.p9 one_ne_zero (by simp only [tab, table, Prod.smul_mk, smul_eq_mul]; push_cast; exact r3 (by ring) (by ring) (by ring))
  · exact go b h.p10 b0 (by simp only [tab, table, Prod.smul_mk, smul_eq_mul]; push_cast; exact r3 (by linear_combination -a2 + 2 * b2) (by ring) (by ring))
  · exact go (a * b) h11 ab0 (by simp only [tab, table, Prod.smul_mk, smul_eq_mul]; push_cast; exact r3 (by linear_combination a * b2) (by linear_combination b * a2) (by ring))
  · exact go 1 h12 one_ne_zero (by simp only [tab, table, Prod.smul_mk, smul_eq_mul]; push_cast; exact r3 (by linear_combination b * a2) (by ring) (by linear_combination -a2))
  · exact go a h13 a0 (by simp only [tab, table, Prod.smul_mk, smul_eq_mul]; push_cast; exact r3 (by ring) (by linear_combination a2) (by ring))
  · exact go 1 h14 one_ne_zero (by simp only [tab, table, Prod.smul_mk, smul_eq_mul]; push_cast; exact r3 (by ring) (by linear_combination a * b2) (by ring))
  · exact go b h15 b0 (by simp only [tab, table, Prod.smul_mk, smul_eq_mul]; push_cast; exact r3 (by linear_combination b2) (by ring) (by ring))
  · exact go a h16 a0 (by simp only [tab, table, Prod.smul_mk, smul_eq_mul]; push_cast; exact r3 (by ring) (by linear_combination -b2 + 2 * a2) (by linear_combination -a * b2))

/-! ### In space -/

/-- The vectors `x` have the right angles of the list. -/
def Realises (n : ℕ) (x : ℕ → E) (L : List (ℕ × ℕ)) : Prop := (∀ i < n, x i ≠ 0) ∧ (∀ i < n, ∀ j < n, i ≠ j → ∀ r : ℝ, x j ≠ r • x i) ∧ ∀ q ∈ L, ⟪x q.1, x q.2⟫_ℝ = 0

/-- Coordinates along the first three rays. -/
theorem start_space {n : ℕ} (hn : 11 ≤ n) {x : ℕ → E} {L : List (ℕ × ℕ)} (h : Realises n x L) (hL : ∀ q ∈ startPairs, q ∈ L) :
    ∃ (e : OrthonormalBasis (Fin 3) ℝ E) (a b c : ℝ), Start (fun i => (⟪x i, e 0⟫_ℝ, ⟪x i, e 1⟫_ℝ, ⟪x i, e 2⟫_ℝ)) a b c := by
  obtain ⟨ne, np, o⟩ := h
  have nn : ∀ i < 3, ‖x i‖ ≠ 0 := fun i hi => norm_ne_zero_iff.2 (ne i (by omega))
  have o01 := o _ (hL (0, 1) (by decide))
  have o02 := o _ (hL (0, 2) (by decide))
  have o12 := o _ (hL (1, 2) (by decide))
  have ho : Orthonormal ℝ fun i : Fin 3 => (‖x i‖)⁻¹ • x i := by
    refine ⟨fun i => by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (nn i i.2)], fun i j n => ?_⟩
    simp only [real_inner_smul_left, real_inner_smul_right]
    have : ⟪x i, x j⟫_ℝ = 0 := by
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl n
        | exact o01 | exact o02 | exact o12
        | (rw [real_inner_comm]; first | exact o01 | exact o02 | exact o12)
    rw [this]; ring
  obtain ⟨e, he⟩ : ∃ e : OrthonormalBasis (Fin 3) ℝ E, ∀ i : Fin 3, e i = (‖x i‖)⁻¹ • x i := by
    have c : Fintype.card (Fin 3) = Module.finrank ℝ E := by simp
    refine ⟨(basisOfOrthonormalOfCardEqFinrank ho c).toOrthonormalBasis (by simpa using ho), fun i => by simp⟩
  have ip : ∀ u v : E, ⟪u, v⟫_ℝ = dot (⟪u, e 0⟫_ℝ, ⟪u, e 1⟫_ℝ, ⟪u, e 2⟫_ℝ) (⟪v, e 0⟫_ℝ, ⟪v, e 1⟫_ℝ, ⟪v, e 2⟫_ℝ) := fun u v => by
    rw [← e.sum_inner_mul_inner u v, Fin.sum_univ_three]; simp only [dot, real_inner_comm v]
  have rep : ∀ u : E, u = ⟪u, e 0⟫_ℝ • e 0 + ⟪u, e 1⟫_ℝ • e 1 + ⟪u, e 2⟫_ℝ • e 2 := fun u => by
    conv_lhs => rw [← e.sum_repr u, Fin.sum_univ_three]
    simp only [e.repr_apply_apply, real_inner_comm u]
  have ax : ∀ i j : Fin 3, ⟪x i, e j⟫_ℝ = if i = j then ‖x i‖ else 0 := fun i j => by
    have : x i = ‖x i‖ • e i := by rw [he, smul_smul, mul_inv_cancel₀ (nn i i.2), one_smul]
    rw [this, real_inner_smul_left, e.inner_eq_ite]; split_ifs <;> simp [norm_smul]
  refine ⟨e, start_of (fun i hi h0 => ne i (by omega) ?_) (fun i hi j hj n => ?_) ⟨‖x 0‖, nn 0 (by norm_num), ?_⟩ ⟨‖x 1‖, nn 1 (by norm_num), ?_⟩ ⟨‖x 2‖, nn 2 (by norm_num), ?_⟩ fun q hq => ?_⟩
  · simp only [Prod.mk_eq_zero] at h0
    rw [rep (x i), h0.1, h0.2.1, h0.2.2]; simp
  · rintro ⟨t, ⟨r, hr, k⟩, s, hs, k'⟩
    simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at k k'
    refine np i (by omega) j (by omega) n (s / r) ?_
    rw [rep (x i), rep (x j), k.1, k.2.1, k.2.2, k'.1, k'.2.1, k'.2.2]
    have m : ∀ u : ℝ, s / r * (r * u) = s * u := fun u => by field_simp
    simp only [smul_add, smul_smul, m]
  · have := ax 0; ext <;> simp [show (x 0) = x ((0 : Fin 3) : ℕ) from rfl, this]
  · have := ax 1; ext <;> simp [show (x 1) = x ((1 : Fin 3) : ℕ) from rfl, this]
  · have := ax 2; ext <;> simp [show (x 2) = x ((2 : Fin 3) : ℕ) from rfl, this]
  · rw [← ip]; exact o q (hL q hq)

lemma sq_eq_one_iff_of_side {s : ℝ} (h : s ^ 2 = 1) : |s| = 1 := by
  rw [← sq_abs] at h
  nlinarith [abs_nonneg s, sq_nonneg (|s| - 1)]

lemma space_rep (e : OrthonormalBasis (Fin 3) ℝ E) (u : E) : u = ⟪u, e 0⟫_ℝ • e 0 + ⟪u, e 1⟫_ℝ • e 1 + ⟪u, e 2⟫_ℝ • e 2 := by
  conv_lhs => rw [← e.sum_repr u, Fin.sum_univ_three]
  simp only [e.repr_apply_apply, real_inner_comm u]

lemma coord_ne (e : OrthonormalBasis (Fin 3) ℝ E) {n : ℕ} {x : ℕ → E} {L : List (ℕ × ℕ)} (h : Realises n x L) : ∀ i < n, ((⟪x i, e 0⟫_ℝ, ⟪x i, e 1⟫_ℝ, ⟪x i, e 2⟫_ℝ) : C) ≠ 0 := fun i hi h0 => by
  simp only [Prod.mk_eq_zero] at h0
  exact h.1 i hi (by rw [space_rep e (x i), h0.1, h0.2.1, h0.2.2]; simp)

lemma coord_dot (e : OrthonormalBasis (Fin 3) ℝ E) {n : ℕ} {x : ℕ → E} {L : List (ℕ × ℕ)} (h : Realises n x L) :
    ∀ q ∈ L, dot (⟪x q.1, e 0⟫_ℝ, ⟪x q.1, e 1⟫_ℝ, ⟪x q.1, e 2⟫_ℝ) (⟪x q.2, e 0⟫_ℝ, ⟪x q.2, e 1⟫_ℝ, ⟪x q.2, e 2⟫_ℝ) = 0 := fun q hq => by
  have k := e.sum_inner_mul_inner (x q.1) (x q.2)
  rw [h.2.2 q hq, Fin.sum_univ_three] at k
  rw [← k]; simp only [dot]
  rw [real_inner_comm (e 0) (x q.2), real_inner_comm (e 1) (x q.2), real_inner_comm (e 2) (x q.2)]

/-- **Sections 2 and 3 in space**: the two configurations do not exist, and seventeen rays with the third list are, in some orthonormal basis, the rays of the table up to lengths. -/
theorem no_first {x : ℕ → E} : ¬Realises 14 x pairs14 := fun h => by
  obtain ⟨e, a, b, c, s⟩ := start_space (by norm_num) h (by decide)
  exact first_exclusion s (coord_ne e h) (coord_dot e h)
theorem no_second {x : ℕ → E} : ¬Realises 16 x pairs16 := fun h => by
  obtain ⟨e, a, b, c, s⟩ := start_space (by norm_num) h (by decide)
  exact second_exclusion s (coord_ne e h) (coord_dot e h)

theorem unique_placement {x : ℕ → E} (h : Realises 17 x pairs17) :
    ∃ f : OrthonormalBasis (Fin 3) ℝ E, ∀ i < 17, ∃ r : ℝ, r ≠ 0 ∧ x i = r • (((table i).1 : ℝ) • f 0 + ((table i).2.1 : ℝ) • f 1 + ((table i).2.2 : ℝ) • f 2) := by
  obtain ⟨e, a, b, c, st⟩ := start_space (by norm_num) h (by decide)
  obtain ⟨s, t, s2, t2, k⟩ := placement st (coord_ne e h) (coord_dot e h)
  have ns : ‖s‖ = 1 := by rw [Real.norm_eq_abs]; exact (sq_eq_one_iff_of_side s2)
  have nt : ‖t‖ = 1 := by rw [Real.norm_eq_abs]; exact (sq_eq_one_iff_of_side t2)
  have ho : Orthonormal ℝ ![s • e 0, t • e 1, e 2] := by
    refine ⟨fun i => ?_, fun i j n => ?_⟩
    · fin_cases i <;> simp [norm_smul, ns, nt]
    · fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl n
        | simp [real_inner_smul_left, real_inner_smul_right, e.inner_eq_ite]
  have cd : Fintype.card (Fin 3) = Module.finrank ℝ E := by simp
  refine ⟨(basisOfOrthonormalOfCardEqFinrank ho cd).toOrthonormalBasis (by simpa using ho), fun i hi => ?_⟩
  obtain ⟨r, hr, k⟩ := k i hi
  refine ⟨r, hr, ?_⟩
  simp only [Prod.ext_iff, tab, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at k
  rw [space_rep e (x i), k.1, k.2.1, k.2.2]
  simp only [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_add, smul_smul]
  congr 2 <;> congr 1 <;> ring

/-- `cos²` of the angle between two rays. -/
noncomputable def cosSq (u v : E) : ℝ := ⟪u, v⟫_ℝ ^ 2 / (‖u‖ ^ 2 * ‖v‖ ^ 2)

/-- **The two pairs have the absolute normalised dot product `2 / √5`.** -/
theorem two_over_sqrt_five {x : ℕ → E} (h : Realises 17 x pairs17) :
    |⟪x 0, x 8⟫_ℝ| / (‖x 0‖ * ‖x 8‖) = 2 / Real.sqrt 5 ∧ |⟪x 1, x 7⟫_ℝ| / (‖x 1‖ * ‖x 7‖) = 2 / Real.sqrt 5 := by
  obtain ⟨f, k⟩ := unique_placement h
  have ip : ∀ (a b c a' b' c' : ℝ), ⟪a • f 0 + b • f 1 + c • f 2, a' • f 0 + b' • f 1 + c' • f 2⟫_ℝ = a * a' + b * b' + c * c' := fun a b c a' b' c' => by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, f.inner_eq_ite]
    simp
    ring
  have nr : ∀ (a b c : ℝ), ‖a • f 0 + b • f 1 + c • f 2‖ = Real.sqrt (a * a + b * b + c * c) := fun a b c => by
    rw [← ip, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have fin : ∀ i < 17, ∀ j < 17, ∀ r s : ℝ, r ≠ 0 → s ≠ 0 → ∀ (u v : E), |⟪r • u, s • v⟫_ℝ| / (‖r • u‖ * ‖s • v‖) = |⟪u, v⟫_ℝ| / (‖u‖ * ‖v‖) := by
    intro _ _ _ _ r s hr hs u v
    rw [real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul, abs_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have := abs_ne_zero.2 hr
    have := abs_ne_zero.2 hs
    rw [show |r| * (|s| * |⟪u, v⟫_ℝ|) = (|r| * |s|) * |⟪u, v⟫_ℝ| by ring, show |r| * ‖u‖ * (|s| * ‖v‖) = (|r| * |s|) * (‖u‖ * ‖v‖) by ring, mul_div_mul_left _ _ (by positivity)]
  constructor
  · obtain ⟨r, hr, e⟩ := k 0 (by norm_num)
    obtain ⟨s, hs, e'⟩ := k 8 (by norm_num)
    rw [e, e', fin 0 (by norm_num) 8 (by norm_num) r s hr hs, ip, nr, nr]
    norm_num [table]
  · obtain ⟨r, hr, e⟩ := k 1 (by norm_num)
    obtain ⟨s, hs, e'⟩ := k 7 (by norm_num)
    rw [e, e', fin 1 (by norm_num) 7 (by norm_num) r s hr hs, ip, nr, nr]
    norm_num [table]

/-! ### Colourings of the seventeen rays -/

/-- The eight bases. -/
def bases17 : List (List ℕ) := [[0, 1, 2], [0, 3, 4], [1, 5, 6], [2, 7, 8], [3, 9, 10], [4, 11, 12], [5, 13, 14], [6, 15, 16]]

/-- `c` selects one ray of each base and no two with a listed right angle. -/
def Col (c : ℕ → Prop) : Prop := (∀ q ∈ pairs17, ¬(c q.1 ∧ c q.2)) ∧ ∀ t ∈ bases17, ∃ v ∈ t, c v

/-- **The pairs 0, 8 and 1, 7 are equal in every colouring.** -/
theorem equal_pairs {c : ℕ → Prop} (h : Col c) : (c 0 ↔ c 8) ∧ (c 1 ↔ c 7) := by
  obtain ⟨h1, h2⟩ := h
  have n : ∀ i j, (i, j) ∈ pairs17 → c i → ¬c j := fun i j k a b => h1 _ k ⟨a, b⟩
  have b : ∀ i j k, [i, j, k] ∈ bases17 → c i ∨ c j ∨ c k := fun i j k m => by simpa using h2 _ m
  have p07 : c 0 → ¬c 7 := by
    intro a0 a7
    have a9 : c 9 := ((b 3 9 10 (by decide)).resolve_left (n 0 3 (by decide) a0)).resolve_right (n 7 10 (by decide) a7)
    have a11 : c 11 := ((b 4 11 12 (by decide)).resolve_left (n 0 4 (by decide) a0)).resolve_right (n 7 12 (by decide) a7)
    rcases b 1 5 6 (by decide) with h | h | h
    exacts [n 0 1 (by decide) a0 h, n 5 9 (by decide) h a9, n 6 11 (by decide) h a11]
  have p18 : c 1 → ¬c 8 := by
    intro a1 a8
    have a13 : c 13 := ((b 5 13 14 (by decide)).resolve_left (n 1 5 (by decide) a1)).resolve_right (n 8 14 (by decide) a8)
    have a15 : c 15 := ((b 6 15 16 (by decide)).resolve_left (n 1 6 (by decide) a1)).resolve_right (n 8 16 (by decide) a8)
    rcases b 0 3 4 (by decide) with h | h | h
    exacts [n 0 1 (by decide) h a1, n 3 15 (by decide) h a15, n 4 13 (by decide) h a13]
  have h012 := b 0 1 2 (by decide)
  have h278 := b 2 7 8 (by decide)
  have := n 0 2 (by decide)
  have := n 1 2 (by decide)
  have := n 2 7 (by decide)
  have := n 2 8 (by decide)
  have := n 0 1 (by decide)
  have := n 7 8 (by decide)
  tauto

end SelectionCode.Equal
