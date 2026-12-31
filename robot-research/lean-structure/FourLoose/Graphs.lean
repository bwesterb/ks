import FourLoose.Space

/-!
# The graphs 1, 2, 3 of the classification do not occur (math-model 022, obstructions B, C, D)

Written by `num/graphs.py`; nothing in that program is trusted.  The first three rays are taken as axes, the next two have one parameter each, every further
ray is the normal of two earlier ones, and the last right angle would make a product of nonzero numbers zero.
-/

namespace FourLoose

lemma off_x {z x y w : V3} (z0 : z ≠ 0) (hx : Par x (1, 0, 0)) (hy : Par y (0, 1, 0)) (hw : Par w (0, 0, 1)) (o : dot3 z x = 0)
    (ny : ∀ r : ℝ, z ≠ r • y) (nw : ∀ r : ℝ, z ≠ r • w) : ∃ a : ℝ, a ≠ 0 ∧ Par z (0, 1, a) := by
  obtain ⟨p, q, s⟩ := z
  obtain ⟨c, c0, rfl⟩ := hx; obtain ⟨d, d0, rfl⟩ := hy; obtain ⟨e, e0, rfl⟩ := hw
  have hp : p = 0 := by simpa [dot3, c0] using o
  have hq : q ≠ 0 := fun h => nw (s / e) (by simp [hp, h, e0])
  have hs : s ≠ 0 := fun h => ny (q / d) (by simp [hp, h, d0])
  exact ⟨s / q, div_ne_zero hs hq, q, hq, by simp [hp]; field_simp⟩

lemma off_y {z x y w : V3} (z0 : z ≠ 0) (hx : Par x (1, 0, 0)) (hy : Par y (0, 1, 0)) (hw : Par w (0, 0, 1)) (o : dot3 z y = 0)
    (ny : ∀ r : ℝ, z ≠ r • x) (nw : ∀ r : ℝ, z ≠ r • w) : ∃ a : ℝ, a ≠ 0 ∧ Par z (1, 0, a) := by
  obtain ⟨p, q, s⟩ := z
  obtain ⟨c, c0, rfl⟩ := hx; obtain ⟨d, d0, rfl⟩ := hy; obtain ⟨e, e0, rfl⟩ := hw
  have hp : q = 0 := by simpa [dot3, d0] using o
  have hq : p ≠ 0 := fun h => nw (s / e) (by simp [hp, h, e0])
  have hs : s ≠ 0 := fun h => ny (p / c) (by simp [hp, h, c0])
  exact ⟨s / p, div_ne_zero hs hq, p, hq, by simp [hp]; field_simp⟩

lemma off_z {z x y w : V3} (z0 : z ≠ 0) (hx : Par x (1, 0, 0)) (hy : Par y (0, 1, 0)) (hw : Par w (0, 0, 1)) (o : dot3 z w = 0)
    (ny : ∀ r : ℝ, z ≠ r • x) (nw : ∀ r : ℝ, z ≠ r • y) : ∃ a : ℝ, a ≠ 0 ∧ Par z (1, a, 0) := by
  obtain ⟨p, q, s⟩ := z
  obtain ⟨c, c0, rfl⟩ := hx; obtain ⟨d, d0, rfl⟩ := hy; obtain ⟨e, e0, rfl⟩ := hw
  have hp : s = 0 := by simpa [dot3, e0] using o
  have hq : p ≠ 0 := fun h => nw (q / d) (by simp [hp, h, d0])
  have hs : q ≠ 0 := fun h => ny (p / c) (by simp [hp, h, c0])
  exact ⟨q / p, div_ne_zero hs hq, p, hq, by simp [hp]; field_simp⟩

/-- The pairs of edges with a common end in graph 1. -/
def L1 : List (Fin 13 × Fin 13) := [(0, 1), (0, 5), (0, 9), (0, 11), (1, 0), (1, 2), (1, 7), (1, 11), (2, 1), (2, 3), (2, 6), (2, 7), (3, 2), (3, 4), (3, 6), (3, 12), (4, 3), (4, 8), (4, 10), (4, 12), (5, 0), (5, 6), (5, 9), (6, 2), (6, 3), (6, 5), (7, 1), (7, 2), (7, 8), (8, 4), (8, 7), (8, 10), (9, 0), (9, 5), (9, 10), (10, 4), (10, 8), (10, 9), (11, 0), (11, 1), (11, 12), (12, 3), (12, 4), (12, 11)]

/-- Graph 1: no placement. -/
theorem no_graph_1 (e : Fin 13 → V3) (e0 : ∀ i, e i ≠ 0) (ne : ∀ i j, i ≠ j → ∀ r : ℝ, e j ≠ r • e i)
    (o : ∀ i j : Fin 13, (i, j) ∈ L1 → dot3 (e i) (e j) = 0)
    (h9 : Par (e 9) (1, 0, 0)) (h5 : Par (e 5) (0, 1, 0)) (h0 : Par (e 0) (0, 0, 1)) : False := by
  obtain ⟨a, a0, h6⟩ := off_y (e0 6) h9 h5 h0 (o 6 5 (by decide)) (ne 9 6 (by decide)) (ne 0 6 (by decide))
  obtain ⟨b, b0, h11⟩ := off_z (e0 11) h9 h5 h0 (o 11 0 (by decide)) (ne 9 11 (by decide)) (ne 5 11 (by decide))
  have h1 : Par (e 1) (-b, 1, 0) := by
    refine (par_cross (e0 1) (e0 0) (ne 0 11 (by decide)) h0 h11 (o 1 0 (by decide)) (o 1 11 (by decide))).change (1) (by positivity) ?_
    simp only [cross3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  have h2 : Par (e 2) (-a, -a*b, 1) := by
    refine (par_cross (e0 2) (e0 6) (ne 6 1 (by decide)) h6 h1 (o 2 6 (by decide)) (o 2 1 (by decide))).change (1) (by positivity) ?_
    simp only [cross3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  have h7 : Par (e 7) (1, b, a*(b^2 + 1)) := by
    refine (par_cross (e0 7) (e0 1) (ne 1 2 (by decide)) h1 h2 (o 7 1 (by decide)) (o 7 2 (by decide))).change (1) (by positivity) ?_
    simp only [cross3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  have h3 : Par (e 3) (a^2*b, -a^2 - 1, -a*b) := by
    refine (par_cross (e0 3) (e0 6) (ne 6 2 (by decide)) h6 h2 (o 3 6 (by decide)) (o 3 2 (by decide))).change (1) (by positivity) ?_
    simp only [cross3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  have h12 : Par (e 12) (-a*b^2, a*b, -a^2*b^2 - a^2 - 1) := by
    refine (par_cross (e0 12) (e0 11) (ne 11 3 (by decide)) h11 h3 (o 12 11 (by decide)) (o 12 3 (by decide))).change (1) (by positivity) ?_
    simp only [cross3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  have h4 : Par (e 4) (a^4*b^2 + a^4 + 2*a^2*b^2 + 2*a^2 + 1, a^2*b*(a^2 + 1)*(b^2 + 1), -a*b^2) := by
    refine (par_cross (e0 4) (e0 3) (ne 3 12 (by decide)) h3 h12 (o 4 3 (by decide)) (o 4 12 (by decide))).change (1) (by positivity) ?_
    simp only [cross3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  have h10 : Par (e 10) (0, b, a*(a^2 + 1)*(b^2 + 1)) := by
    refine (par_cross (e0 10) (e0 9) (ne 9 4 (by decide)) h9 h4 (o 10 9 (by decide)) (o 10 4 (by decide))).change (a*b) (by positivity) ?_
    simp only [cross3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  have h8 : Par (e 8) (-a*b*(a^2*b^2 + a^2 + b^2), a*(a^2*b^2 + a^2 + 2*b^2 + 1), -b) := by
    refine (par_cross (e0 8) (e0 7) (ne 7 4 (by decide)) h7 h4 (o 8 7 (by decide)) (o 8 4 (by decide))).change (a^2*b^2 + a^2 + 1) (by positivity) ?_
    simp only [cross3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  have last := (h8.dot h10).1 (o 8 10 (by decide))
  have val : dot3 (-a*b*(a^2*b^2 + a^2 + b^2), a*(a^2*b^2 + a^2 + 2*b^2 + 1), -b) (0, b, a*(a^2 + 1)*(b^2 + 1)) = a*b^3 := by simp only [dot3]; ring
  rw [val] at last
  have : a*b^3 ≠ 0 := by positivity
  exact this (by linarith)

/-- The pairs of edges with a common end in graph 2. -/
def L2 : List (Fin 13 × Fin 13) := [(0, 1), (0, 3), (0, 9), (0, 11), (1, 0), (1, 2), (1, 3), (1, 5), (2, 1), (2, 5), (2, 7), (2, 10), (3, 0), (3, 1), (3, 4), (3, 8), (4, 3), (4, 6), (4, 8), (4, 12), (5, 1), (5, 2), (5, 6), (6, 4), (6, 5), (6, 12), (7, 2), (7, 8), (7, 10), (8, 3), (8, 4), (8, 7), (9, 0), (9, 10), (9, 11), (10, 2), (10, 7), (10, 9), (11, 0), (11, 9), (11, 12), (12, 4), (12, 6), (12, 11)]

/-- Graph 2: no placement. -/
theorem no_graph_2 (e : Fin 13 → V3) (e0 : ∀ i, e i ≠ 0) (ne : ∀ i j, i ≠ j → ∀ r : ℝ, e j ≠ r • e i)
    (o : ∀ i j : Fin 13, (i, j) ∈ L2 → dot3 (e i) (e j) = 0)
    (h10 : Par (e 10) (1, 0, 0)) (h7 : Par (e 7) (0, 1, 0)) (h2 : Par (e 2) (0, 0, 1)) : False := by
  obtain ⟨a, a0, h9⟩ := off_x (e0 9) h10 h7 h2 (o 9 10 (by decide)) (ne 7 9 (by decide)) (ne 2 9 (by decide))
  obtain ⟨b, b0, h5⟩ := off_z (e0 5) h10 h7 h2 (o 5 2 (by decide)) (ne 10 5 (by decide)) (ne 7 5 (by decide))
  have h1 : Par (e 1) (-b, 1, 0) := by
    refine (par_cross (e0 1) (e0 2) (ne 2 5 (by decide)) h2 h5 (o 1 2 (by decide)) (o 1 5 (by decide))).change (1) (by positivity) ?_
    simp only [cross3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  have h0 : Par (e 0) (-a, -a*b, b) := by
    refine (par_cross (e0 0) (e0 9) (ne 9 1 (by decide)) h9 h1 (o 0 9 (by decide)) (o 0 1 (by decide))).change (1) (by positivity) ?_
    simp only [cross3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  have h11 : Par (e 11) (b*(a^2 + 1), -a^2, a) := by
    refine (par_cross (e0 11) (e0 9) (ne 9 0 (by decide)) h9 h0 (o 11 9 (by decide)) (o 11 0 (by decide))).change (1) (by positivity) ?_
    simp only [cross3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  have h3 : Par (e 3) (b, b^2, a*(b^2 + 1)) := by
    refine (par_cross (e0 3) (e0 1) (ne 1 0 (by decide)) h1 h0 (o 3 1 (by decide)) (o 3 0 (by decide))).change (1) (by positivity) ?_
    simp only [cross3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  have h8 : Par (e 8) (a*(b^2 + 1), 0, -b) := by
    refine (par_cross (e0 8) (e0 7) (ne 7 3 (by decide)) h7 h3 (o 8 7 (by decide)) (o 8 3 (by decide))).change (1) (by positivity) ?_
    simp only [cross3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  have h4 : Par (e 4) (-b^3, a^2*b^4 + 2*a^2*b^2 + a^2 + b^2, -a*b^2*(b^2 + 1)) := by
    refine (par_cross (e0 4) (e0 3) (ne 3 8 (by decide)) h3 h8 (o 4 3 (by decide)) (o 4 8 (by decide))).change (1) (by positivity) ?_
    simp only [cross3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  have h12 : Par (e 12) (-a, a*b^3, b*(a^2*b^2 + a^2 + 1)) := by
    refine (par_cross (e0 12) (e0 11) (ne 11 4 (by decide)) h11 h4 (o 12 11 (by decide)) (o 12 4 (by decide))).change (a^2*b^2 + a^2 + b^2) (by positivity) ?_
    simp only [cross3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  have h6 : Par (e 6) (-a*b^3, a*b^2, a^2*b^2 + a^2 + b^2) := by
    refine (par_cross (e0 6) (e0 5) (ne 5 4 (by decide)) h5 h4 (o 6 5 (by decide)) (o 6 4 (by decide))).change (b^2 + 1) (by positivity) ?_
    simp only [cross3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  have last := (h6.dot h12).1 (o 6 12 (by decide))
  have val : dot3 (-a*b^3, a*b^2, a^2*b^2 + a^2 + b^2) (-a, a*b^3, b*(a^2*b^2 + a^2 + 1)) = b*(a^4*b^4 + 2*a^4*b^2 + a^4 + 2*a^2*b^4 + 3*a^2*b^2 + a^2 + b^2) := by simp only [dot3]; ring
  rw [val] at last
  have : b*(a^4*b^4 + 2*a^4*b^2 + a^4 + 2*a^2*b^4 + 3*a^2*b^2 + a^2 + b^2) ≠ 0 := by positivity
  exact this (by linarith)

/-- The pairs of edges with a common end in graph 3. -/
def L3 : List (Fin 13 × Fin 13) := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 2), (1, 5), (1, 7), (2, 0), (2, 1), (2, 9), (2, 11), (3, 0), (3, 4), (3, 6), (3, 10), (4, 0), (4, 3), (4, 8), (4, 12), (5, 1), (5, 6), (5, 7), (6, 3), (6, 5), (6, 10), (7, 1), (7, 5), (7, 8), (8, 4), (8, 7), (8, 12), (9, 2), (9, 10), (9, 11), (10, 3), (10, 6), (10, 9), (11, 2), (11, 9), (11, 12), (12, 4), (12, 8), (12, 11)]

/-- Graph 3: no placement. -/
theorem no_graph_3 (e : Fin 13 → V3) (e0 : ∀ i, e i ≠ 0) (ne : ∀ i j, i ≠ j → ∀ r : ℝ, e j ≠ r • e i)
    (o : ∀ i j : Fin 13, (i, j) ∈ L3 → dot3 (e i) (e j) = 0)
    (h11 : Par (e 11) (1, 0, 0)) (h9 : Par (e 9) (0, 1, 0)) (h2 : Par (e 2) (0, 0, 1)) : False := by
  obtain ⟨a, a0, h12⟩ := off_x (e0 12) h11 h9 h2 (o 12 11 (by decide)) (ne 9 12 (by decide)) (ne 2 12 (by decide))
  obtain ⟨b, b0, h0⟩ := off_z (e0 0) h11 h9 h2 (o 0 2 (by decide)) (ne 11 0 (by decide)) (ne 9 0 (by decide))
  have h1 : Par (e 1) (-b, 1, 0) := by
    refine (par_cross (e0 1) (e0 2) (ne 2 0 (by decide)) h2 h0 (o 1 2 (by decide)) (o 1 0 (by decide))).change (1) (by positivity) ?_
    simp only [cross3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  have h4 : Par (e 4) (-a*b, a, -1) := by
    refine (par_cross (e0 4) (e0 12) (ne 12 0 (by decide)) h12 h0 (o 4 12 (by decide)) (o 4 0 (by decide))).change (1) (by positivity) ?_
    simp only [cross3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  have h8 : Par (e 8) (-a^2 - 1, -a^2*b, a*b) := by
    refine (par_cross (e0 8) (e0 12) (ne 12 4 (by decide)) h12 h4 (o 8 12 (by decide)) (o 8 4 (by decide))).change (1) (by positivity) ?_
    simp only [cross3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  have h7 : Par (e 7) (a*b, a*b^2, a^2*b^2 + a^2 + 1) := by
    refine (par_cross (e0 7) (e0 1) (ne 1 8 (by decide)) h1 h8 (o 7 1 (by decide)) (o 7 8 (by decide))).change (1) (by positivity) ?_
    simp only [cross3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  have h5 : Par (e 5) (a^2*b^2 + a^2 + 1, b*(a^2*b^2 + a^2 + 1), -a*b*(b^2 + 1)) := by
    refine (par_cross (e0 5) (e0 1) (ne 1 7 (by decide)) h1 h7 (o 5 1 (by decide)) (o 5 7 (by decide))).change (1) (by positivity) ?_
    simp only [cross3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  have h3 : Par (e 3) (-b, 1, a*(b^2 + 1)) := by
    refine (par_cross (e0 3) (e0 0) (ne 0 4 (by decide)) h0 h4 (o 3 0 (by decide)) (o 3 4 (by decide))).change (1) (by positivity) ?_
    simp only [cross3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  have h10 : Par (e 10) (a*(b^2 + 1), 0, b) := by
    refine (par_cross (e0 10) (e0 9) (ne 9 3 (by decide)) h9 h3 (o 10 9 (by decide)) (o 10 3 (by decide))).change (1) (by positivity) ?_
    simp only [cross3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  have h6 : Par (e 6) (a*b*(a^2*b^2 + a^2 + 2), -a*(a^2*b^2 + a^2 - b^2 + 1), a^2*b^2 + a^2 + 1) := by
    refine (par_cross (e0 6) (e0 5) (ne 5 3 (by decide)) h5 h3 (o 6 5 (by decide)) (o 6 3 (by decide))).change (b^2 + 1) (by positivity) ?_
    simp only [cross3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  have last := (h6.dot h10).1 (o 6 10 (by decide))
  have val : dot3 (a*b*(a^2*b^2 + a^2 + 2), -a*(a^2*b^2 + a^2 - b^2 + 1), a^2*b^2 + a^2 + 1) (a*(b^2 + 1), 0, b) = b*(a^4*b^4 + 2*a^4*b^2 + a^4 + 3*a^2*b^2 + 3*a^2 + 1) := by simp only [dot3]; ring
  rw [val] at last
  have : b*(a^4*b^4 + 2*a^4*b^2 + a^4 + 3*a^2*b^2 + 3*a^2 + 1) ≠ 0 := by positivity
  exact this (by linarith)

end FourLoose
