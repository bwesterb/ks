import MarkovOrbit.Statement
/-! Sections 1 and 2, numbers only: signed Markov triples, the neighbour bound `b ≤ 10`. -/
open EqualProducts
namespace MarkovOrbit

/-- The product with whole numbers. -/
def zdot (p m : Fin 3 → ℤ) : ℤ := p 0 * m 0 + p 1 * m 1 + p 2 * m 2

theorem zdot_D {i j k : Fin 3} (d : D i j k) (p m : Fin 3 → ℤ) : zdot p m = p i * m i + p j * m j + p k * m k := by
  revert d; unfold D zdot; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> ring

theorem MT.eqD {m : Fin 3 → ℤ} (h : MT m) {i j k : Fin 3} (d : D i j k) :
    |m i| ^ 2 + |m j| ^ 2 + |m k| ^ 2 = 3 * (|m i| * |m j| * |m k|) := by
  have e := h.eq
  simp only [sq_abs]
  revert d; unfold D; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> linarith

/-! ### Section 1 -/

/-- **No entry is divisible by three.** -/
theorem MT.not_three {m : Fin 3 → ℤ} (h : MT m) (i : Fin 3) : ¬(3 : ℤ) ∣ m i := by
  obtain ⟨j, k, d⟩ := ex_D i
  intro hi
  have e := h.eqD d
  simp only [sq_abs] at e
  have h3 : (3 : ℤ) ∣ m j ^ 2 + m k ^ 2 := by
    have a : (3 : ℤ) ∣ m i ^ 2 := dvd_pow hi (by norm_num)
    have b : (3 : ℤ) ∣ 3 * (|m i| * |m j| * |m k|) := ⟨_, rfl⟩
    have := (Int.dvd_sub b a); rwa [← e, show m i ^ 2 + m j ^ 2 + m k ^ 2 - m i ^ 2 = m j ^ 2 + m k ^ 2 by ring] at this
  have hj : (3 : ℤ) ∣ m j := by
    generalize m j = a at *; generalize m k = b at *
    have : ∀ a b : ZMod 3, a ^ 2 + b ^ 2 = 0 → a = 0 := by decide
    have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + b ^ 2) 3).2 (by exact_mod_cast h3)
    push_cast at h4
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).1 (this _ _ h4)
  have := h.cop i j d.1
  exact absurd (this.isUnit_of_dvd' hi hj) (by decide)

/-- The square of the length is `3 |a b c|`, and `|a b c|` is not divisible by three. -/
theorem MT.length {m : Fin 3 → ℤ} (h : MT m) : ∃ q : ℤ, zdot m m = 3 * q ∧ ¬(3 : ℤ) ∣ q := by
  refine ⟨|m 0| * |m 1| * |m 2|, by have := h.eq; unfold zdot; linarith, ?_⟩
  rw [Int.prime_three.dvd_mul, Int.prime_three.dvd_mul]
  simp only [dvd_abs]
  rintro ((h' | h') | h') <;> exact h.not_three _ h'

/-- **No three interior rays form a base.** -/
theorem no_interior_base {u v w : Fin 3 → ℤ} (hu : MT u) (hv : MT v) (hw : MT w) (a : zdot u v = 0) (b : zdot u w = 0)
    (c : zdot v w = 0) : False := by
  obtain ⟨p, p1, p2⟩ := hu.length; obtain ⟨q, q1, q2⟩ := hv.length; obtain ⟨r, r1, r2⟩ := hw.length
  let D : ℤ := u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)
  have gram : D ^ 2 = zdot u u * zdot v v * zdot w w := by
    have : D ^ 2 = zdot u u * zdot v v * zdot w w + 2 * zdot u v * zdot u w * zdot v w - zdot u u * zdot v w ^ 2
        - zdot v v * zdot u w ^ 2 - zdot w w * zdot u v ^ 2 := by simp only [D, zdot]; ring
    rw [this, a, b, c]; ring
  rw [p1, q1, r1] at gram
  have P := Int.prime_three
  have d1 : (3 : ℤ) ∣ D := P.dvd_of_dvd_pow (n := 2) ⟨9 * (p * q * r), by rw [gram]; ring⟩
  obtain ⟨d, hd⟩ := d1
  rw [hd] at gram
  have g2 : d ^ 2 = 3 * (p * q * r) := by linarith
  obtain ⟨e, he⟩ := P.dvd_of_dvd_pow (n := 2) ⟨_, g2⟩
  rw [he] at g2
  have : (3 : ℤ) ∣ p * q * r := ⟨e ^ 2, by linarith⟩
  rw [P.dvd_mul, P.dvd_mul] at this
  tauto

/-! ### Section 2: how far a neighbour can lie -/

/-- The absolute coordinates of the interior rays of `V` and `Z`, in all orders. -/
def small : List (ℤ × ℤ × ℤ) :=
  [(1, 1, 1), (2, 1, 1), (1, 2, 1), (1, 1, 2), (5, 2, 1), (5, 1, 2), (2, 5, 1), (2, 1, 5), (1, 5, 2), (1, 2, 5)]

/-- **The neighbour bound**, sorted form: `a ≤ b ≤ c`.  Only the equation is used (not the coprimality, and not the text's
`b ≥ (5/2) a d`). -/
theorem bound {a b c t s u : ℤ} (ha : 0 < a) (ab : a ≤ b) (bc : b ≤ c) (e : a ^ 2 + b ^ 2 + c ^ 2 = 3 * (a * b * c))
    (hl : (t, s, u) ∈ small) (h1 : t * c ≤ s * b + u * a) (h2 : s * b ≤ t * c + u * a) : b ≤ 10 := by
  by_contra hb
  push Not at hb
  have cb : 0 ≤ c - b := by linarith
  rcases (show a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with rfl | rfl | a3
  · have c3 : c < 3 * b := by nlinarith
    have far : ¬c ≤ 2 * b + 5 := fun h => by nlinarith [mul_nonneg cb (sub_nonneg.2 h)]
    simp only [small, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hl
    rcases hl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> try (exfalso; apply far; linarith)
    · obtain ⟨x, hx⟩ : ∃ x, x = 2 * c - 5 * b := ⟨_, rfl⟩
      have x1 : -1 ≤ x := by linarith
      have x2 : x ≤ 1 := by linarith
      have : b ^ 2 = 4 * b * x + x ^ 2 + 4 := by rw [hx]; linarith
      nlinarith
  · have far : ¬c ≤ 5 * b + 4 := fun h => by nlinarith [mul_nonneg cb (sub_nonneg.2 h)]
    simp only [small, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hl
    rcases hl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (apply far; linarith)
  · have far : 8 * b ≤ c := by
      by_contra h
      push Not at h
      have k := mul_nonneg cb (sub_nonneg.2 h.le)
      have : 9 * (b * c) ≤ 3 * (a * b * c) := by
        have : 0 ≤ (a - 3) * (b * c) := mul_nonneg (by linarith) (by nlinarith)
        linarith
      nlinarith
    simp only [small, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hl
    rcases hl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> linarith

theorem sorted (m : Fin 3 → ℤ) : ∃ i j k, D i j k ∧ |m i| ≤ |m j| ∧ |m j| ≤ |m k| := by
  rcases le_total |m 0| |m 1| with a | a <;> rcases le_total |m 1| |m 2| with b | b <;> rcases le_total |m 0| |m 2| with c | c
  · exact ⟨0, 1, 2, by unfold D; decide, a, b⟩
  · exact ⟨0, 1, 2, by unfold D; decide, a, b⟩
  · exact ⟨0, 2, 1, by unfold D; decide, c, b⟩
  · exact ⟨2, 0, 1, by unfold D; decide, c, a⟩
  · exact ⟨1, 0, 2, by unfold D; decide, a, c⟩
  · exact ⟨1, 2, 0, by unfold D; decide, b, c⟩
  · exact ⟨2, 1, 0, by unfold D; decide, b, a⟩
  · exact ⟨2, 1, 0, by unfold D; decide, b, a⟩

/-- **The neighbour bound**: an interior ray at a right angle to an interior ray of `V` or `Z` has two entries of absolute value
at most 10. -/
theorem MT.neighbour {m p : Fin 3 → ℤ} (h : MT m) (hp : (|p 0|, |p 1|, |p 2|) ∈ small) (e : zdot p m = 0) :
    ∃ i j, i ≠ j ∧ |m i| ≤ 10 ∧ |m j| ≤ 10 := by
  obtain ⟨i, j, k, d, h1, h2⟩ := sorted m
  refine ⟨i, j, d.1, ?_⟩
  suffices h : |m j| ≤ 10 from ⟨h1.trans h, h⟩
  have hs : (|p k|, |p j|, |p i|) ∈ small := by
    have key : ∀ x ∈ small, (x.2.2, x.2.1, x.1) ∈ small ∧ (x.2.1, x.2.2, x.1) ∈ small ∧ (x.2.2, x.1, x.2.1) ∈ small ∧
      (x.1, x.2.2, x.2.1) ∈ small ∧ (x.2.1, x.1, x.2.2) ∈ small := by decide
    have := key _ hp
    revert d; unfold D
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> tauto
  rw [zdot_D d] at e
  have a1 : |p k| * |m k| ≤ |p j| * |m j| + |p i| * |m i| := by
    rw [← abs_mul, ← abs_mul, ← abs_mul, show p k * m k = -(p j * m j + p i * m i) by linarith, abs_neg]; exact abs_add_le _ _
  have a2 : |p j| * |m j| ≤ |p k| * |m k| + |p i| * |m i| := by
    rw [← abs_mul, ← abs_mul, ← abs_mul, show p j * m j = -(p k * m k + p i * m i) by linarith, abs_neg]; exact abs_add_le _ _
  exact bound (abs_pos.2 (h.ne i)) h1 h2 (h.eqD d) hs a1 a2

/-- **Neighbours of plane rays**: by coprimality the reduced ratio of the two entries identifies both. -/
theorem MT.plane_neighbour {m p : Fin 3 → ℤ} (h : MT m) {i j k : Fin 3} (d : D i j k) (p0 : p i = 0) (pj : p j ≠ 0) (pk : p k ≠ 0)
    (bj : |p j| ≤ 10) (bk : |p k| ≤ 10) (e : zdot p m = 0) : ∃ i j, i ≠ j ∧ |m i| ≤ 10 ∧ |m j| ≤ 10 := by
  rw [zdot_D d, p0] at e
  have c := h.cop j k d.2.2
  have a1 : m j ∣ p k := c.dvd_of_dvd_mul_right ⟨-p j, by linarith⟩
  have a2 : m k ∣ p j := c.symm.dvd_of_dvd_mul_right ⟨-p k, by linarith⟩
  exact ⟨j, k, d.2.2, (Int.le_of_dvd (abs_pos.2 pk) ((abs_dvd_abs _ _).2 a1)).trans bk,
    (Int.le_of_dvd (abs_pos.2 pj) ((abs_dvd_abs _ _).2 a2)).trans bj⟩

/-- All Markov triples with two entries at most 10, in all orders. -/
def low : List (ℕ × ℕ × ℕ) :=
  small.map (fun t => (t.1.natAbs, t.2.1.natAbs, t.2.2.natAbs)) ++
  [(1, 5, 13), (1, 13, 5), (5, 1, 13), (5, 13, 1), (13, 1, 5), (13, 5, 1), (2, 5, 29), (2, 29, 5), (5, 2, 29), (5, 29, 2), (29, 2, 5), (29, 5, 2)]

theorem low_table : ∀ a ∈ List.range 11, ∀ b ∈ List.range 11, ∀ c ∈ List.range 201,
    (a = 0 ∨ b = 0 ∨ c = 0 ∨ a * a + b * b + c * c ≠ 3 * (a * b * c)) ∨ ((a, b, c) ∈ low ∧ (a, c, b) ∈ low ∧ (c, a, b) ∈ low) := by
  decide +kernel

/-- **The five triples with middle entry at most 10.** -/
theorem MT.low {m : Fin 3 → ℤ} (h : MT m) (hs : ∃ i j, i ≠ j ∧ |m i| ≤ 10 ∧ |m j| ≤ 10) :
    ((m 0).natAbs, (m 1).natAbs, (m 2).natAbs) ∈ low := by
  obtain ⟨i, j, ij, hi, hj⟩ := hs
  obtain ⟨k, d⟩ := ex_D2 ij
  have e := h.eqD d
  have nk : |m k| ≤ 200 := by
    have d1 : |m k| ∣ |m i| ^ 2 + |m j| ^ 2 := ⟨3 * (|m i| * |m j|) - |m k|, by linarith⟩
    have p := abs_pos.2 (h.ne i); have q := abs_pos.2 (h.ne j)
    have := Int.le_of_dvd (by positivity) d1
    nlinarith
  have ei : (((m i).natAbs * (m i).natAbs + (m j).natAbs * (m j).natAbs + (m k).natAbs * (m k).natAbs : ℕ) : ℤ) =
      ((3 * ((m i).natAbs * (m j).natAbs * (m k).natAbs) : ℕ) : ℤ) := by
    push_cast; linarith
  rw [Int.abs_eq_natAbs] at hi hj nk
  have t := low_table (m i).natAbs (List.mem_range.2 (by omega)) (m j).natAbs (List.mem_range.2 (by omega)) (m k).natAbs
    (List.mem_range.2 (by omega))
  have n1 := h.ne i; have n2 := h.ne j; have n3 := h.ne k
  have t := t.resolve_left (by
    rintro (q | q | q | q)
    · omega
    · omega
    · omega
    · exact q (by exact_mod_cast ei))
  have sw : ∀ x ∈ MarkovOrbit.low, (x.2.1, x.1, x.2.2) ∈ MarkovOrbit.low := by decide
  have t1 := sw _ t.1; have t2 := sw _ t.2.1; have t3 := sw _ t.2.2
  have sw' : ∀ x ∈ MarkovOrbit.low, (x.1, x.2.2, x.2.1) ∈ MarkovOrbit.low := by decide
  have t4 := sw' _ t.2.2; have t5 := sw' _ t1; have t6 := sw' _ t2
  revert d t t1 t2 t3 t4 t5 t6; clear e ei nk hi hj ij; unfold D
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> tauto

/-! ### The dominant coordinate -/

/-- **Besides the root every triple has a dominant entry**: its square is more than the sum of the two others. -/
theorem MT.dominant {m : Fin 3 → ℤ} (h : MT m) : (∀ i, |m i| = 1) ∨ ∃ i j k, D i j k ∧ m i ^ 2 + m j ^ 2 < m k ^ 2 := by
  obtain ⟨i, j, k, d, h1, h2⟩ := sorted m
  have e := h.eqD d
  have p := abs_pos.2 (h.ne i)
  rw [or_iff_not_imp_right]
  intro no
  have no : |m k| ^ 2 ≤ |m i| ^ 2 + |m j| ^ 2 := by
    simp only [sq_abs]; by_contra q; push Not at q; exact no ⟨i, j, k, d, q⟩
  generalize ha : |m i| = a at *; generalize hb' : |m j| = b at *; generalize hc : |m k| = c at *
  have b1 : b ≤ 1 := by
    by_contra hb
    push Not at hb
    -- `c` and `3ab - c` have the product `a² + b²`; `b` lies strictly between them
    have : 0 ≤ (c - b) * (3 * a * b - c - b) + b ^ 2 * (3 * a - 2) - a ^ 2 := by nlinarith
    have k1 : c * (3 * a * b - c) = a ^ 2 + b ^ 2 := by linarith
    have k2 : 3 * a * b - c ≥ c := by
      by_contra q; push Not at q; nlinarith
    have k3 : c * (3 * a * b - c) ≥ b * (3 * a * b - b) := by nlinarith
    nlinarith
  have b' : b = 1 := by omega
  have a' : a = 1 := by omega
  subst a' b'
  have c' : c = 1 := by nlinarith
  intro l
  rcases d.cov l with r | r | r <;> rw [r]
  · exact ha
  · exact hb'
  · rw [hc, c']

end MarkovOrbit
