import Interval.Forced
import Interval.Untouched
import Interval.Halves

/-!
# Controls

* `ninth_sharp`, `fifth_sharp`: the bounds 1/9 and 1/5 are attained by integer rays.
* `three_needs_more`: with three moves the bound 1/9 is false.
* `ck_passes`: no certificate whatever makes the checker reject Conway-Kochen.
* `broken`: a certificate that uses a pair that is not joined is not accepted.
-/

open scoped InnerProductSpace

namespace Interval

open TriangleRules

def dotZ (p q : ℤ × ℤ × ℤ) : ℤ := p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2

def toE (p : ℤ × ℤ × ℤ) : E := !₂[(p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)]

theorem inner_toE (p q : ℤ × ℤ × ℤ) : ⟪toE p, toE q⟫_ℝ = (dotZ p q : ℝ) := by
  rw [inner_eq]; simp [toE, dotZ]

theorem csq_toE (p q : ℤ × ℤ × ℤ) :
    csq (toE p) (toE q) = (dotZ p q : ℝ) ^ 2 / (dotZ p p * dotZ q q) := by
  rw [csq, inner_toE, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_toE,
    inner_toE]

/-- The graph of all right angles of a list of integer rays. -/
def graphZ {n : ℕ} (z : Fin n → ℤ × ℤ × ℤ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ dotZ (z i) (z j) = 0
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [← h.2]; unfold dotZ; ring⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance {n : ℕ} (z : Fin n → ℤ × ℤ × ℤ) : DecidableRel (graphZ z).Adj := fun i j => by
  unfold graphZ; infer_instance

theorem orthogonalZ {n : ℕ} {z : Fin n → ℤ × ℤ × ℤ} (h : ∀ i, dotZ (z i) (z i) ≠ 0) :
    Orthogonal (graphZ z) fun i => toE (z i) := by
  refine ⟨fun i h0 => h i ?_, fun i j hij => by rw [inner_toE, hij.2]; norm_num⟩
  have := inner_toE (z i) (z i)
  rw [h0, inner_zero_left] at this
  exact_mod_cast this.symm

/-- The 8-ray gadget: `v`, `w`, two forced rays, four lines. -/
def eight : Fin 8 → ℤ × ℤ × ℤ :=
  ![(1, 1, 1), (1, 1, -1), (1, 0, 0), (0, 1, 0), (0, 1, -1), (0, 1, 1), (1, 0, -1), (1, 0, 1)]

theorem eight_refuted : Refuted (graphZ eight) 2 {0, 1} := by
  refine .move (a := 4) (b := 5) (c := 2) (by decide) (by decide) (by decide)
    ⟨0, by simp, by decide⟩ ⟨1, by simp, by decide⟩ ?_
  refine .move (a := 6) (b := 7) (c := 3) (by decide) (by decide) (by decide)
    ⟨0, by simp, by decide⟩ ⟨1, by simp, by decide⟩ ?_
  exact .orth (u := 3) (w := 2) (by simp) (by simp) (by decide)

/-- **1/9 is attained.** -/
theorem ninth_sharp : ∃ (V : Type) (G : SimpleGraph V) (x : V → E) (v w : V),
    Orthogonal G x ∧ Refuted G 2 {v, w} ∧ csq (x v) (x w) = 1 / 9 :=
  ⟨_, _, _, 0, 1, orthogonalZ (z := eight) (by decide), eight_refuted, by
    rw [csq_toE, show dotZ (eight 0) (eight 1) = 1 by decide,
      show dotZ (eight 0) (eight 0) = 3 by decide, show dotZ (eight 1) (eight 1) = 3 by decide]
    norm_num⟩

/-- `v`, `w`, three forced rays, six lines. -/
def eleven : Fin 11 → ℤ × ℤ × ℤ :=
  ![(1, 0, 0), (1, 2, 0), (1, 1, 1), (1, 1, -1), (1, 0, 1), (0, 1, -1), (2, -1, -1), (0, 1, 1),
    (2, -1, 1), (0, 1, 0), (1, 0, -1)]

theorem eleven_refuted : Refuted (graphZ eleven) 3 {0, 1} := by
  refine .move (a := 5) (b := 6) (c := 2) (by decide) (by decide) (by decide)
    ⟨0, by simp, by decide⟩ ⟨1, by simp, by decide⟩ ?_
  refine .move (a := 7) (b := 8) (c := 3) (by decide) (by decide) (by decide)
    ⟨0, by simp, by decide⟩ ⟨1, by simp, by decide⟩ ?_
  refine .move (a := 9) (b := 10) (c := 4) (by decide) (by decide) (by decide)
    ⟨0, by simp, by decide⟩ ⟨2, by simp, by decide⟩ ?_
  exact .orth (u := 4) (w := 3) (by simp) (by simp) (by decide)

/-- **1/5 is attained.** -/
theorem fifth_sharp : ∃ (V : Type) (G : SimpleGraph V) (x : V → E) (v w : V),
    Orthogonal G x ∧ Refuted G 3 {v, w} ∧ csq (x v) (x w) = 1 / 5 :=
  ⟨_, _, _, 0, 1, orthogonalZ (z := eleven) (by decide), eleven_refuted, by
    rw [csq_toE, show dotZ (eleven 0) (eleven 1) = 1 by decide,
      show dotZ (eleven 0) (eleven 0) = 1 by decide, show dotZ (eleven 1) (eleven 1) = 5 by decide]
    norm_num⟩

/-- With three moves 1/9 is false. -/
theorem three_needs_more : ¬∀ (V : Type) (G : SimpleGraph V) (x : V → E), Orthogonal G x →
    ∀ v w, Refuted G 3 {v, w} → csq (x v) (x w) ≤ 1 / 9 := by
  intro h
  obtain ⟨V, G, x, v, w, h1, h2, h3⟩ := fifth_sharp
  have := h V G x h1 v w h2
  rw [h3] at this
  norm_num at this

/-! ### Conway-Kochen passes the checker -/

/-- Distinct integer rays embed a graph. -/
theorem embeddableZ {G : Ring.Graph} {z : List (ℤ × ℤ × ℤ)}
    (h1 : ∀ i < G.n, ∀ j < G.n, i ≠ j →
      dotZ (z.getD i (0, 0, 0)) (z.getD i (0, 0, 0)) * dotZ (z.getD j (0, 0, 0)) (z.getD j (0, 0, 0)) ≠
        dotZ (z.getD i (0, 0, 0)) (z.getD j (0, 0, 0)) ^ 2)
    (h2 : ∀ i < G.n, dotZ (z.getD i (0, 0, 0)) (z.getD i (0, 0, 0)) ≠ 0)
    (h3 : ∀ e ∈ G.edges, dotZ (z.getD e.1 (0, 0, 0)) (z.getD e.2 (0, 0, 0)) = 0) :
    Ring.Embeddable G := by
  let y : ℕ → Ring.V := fun i =>
    ![((z.getD i (0, 0, 0)).1 : ℝ), ((z.getD i (0, 0, 0)).2.1 : ℝ), ((z.getD i (0, 0, 0)).2.2 : ℝ)]
  have hy : ∀ i j, y i ⬝ᵥ y j = (dotZ (z.getD i (0, 0, 0)) (z.getD j (0, 0, 0)) : ℝ) := by
    intro i j; simp [y, dotProduct, Fin.sum_univ_three, dotZ]
  refine ⟨y, fun i hi h0 => h2 i hi ?_, fun i hi j hj hij t ht => h1 i hi j hj hij ?_, fun e he => ?_⟩
  · have := hy i i
    rw [h0, zero_dotProduct] at this
    exact_mod_cast this.symm
  · have a := hy i j
    have b := hy j j
    have c := hy i i
    rw [ht, dotProduct_smul, smul_eq_mul, c] at a
    rw [ht, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, c] at b
    have : (dotZ (z.getD i (0, 0, 0)) (z.getD i (0, 0, 0)) : ℝ) *
        dotZ (z.getD j (0, 0, 0)) (z.getD j (0, 0, 0)) =
        (dotZ (z.getD i (0, 0, 0)) (z.getD j (0, 0, 0)) : ℝ) ^ 2 := by rw [← a, ← b]; ring
    exact_mod_cast this
  · rw [hy, h3 e he]; norm_num

/-- Conway-Kochen, 31 rays (list of `lean-rules/TriangleRules/Examples.lean`). -/
def ckRays : List (ℤ × ℤ × ℤ) :=
  [(0, 0, 1), (0, 1, -2), (0, 1, -1), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 2, -1), (0, 2, 1), (1, -1, -2), (1, -1, -1), (1, -1, 0), (1, -1, 1), (1, -1, 2), (1, 0, -2), (1, 0, -1), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, -2), (1, 1, -1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 2, -1), (1, 2, 0), (1, 2, 1), (2, -1, -1), (2, -1, 0), (2, -1, 1), (2, 0, -1), (2, 0, 1)]

def ck : Ring.Graph := ⟨31, [(0, 3), (2, 4), (5, 6), (1, 7), (6, 8), (2, 9), (0, 10), (4, 11), (8, 11), (7, 12), (9, 12), (3, 13), (3, 14), (11, 14), (0, 15), (1, 15), (2, 15), (3, 15), (4, 15), (5, 15), (6, 15), (7, 15), (3, 16), (9, 16), (14, 16), (3, 17), (7, 18), (10, 18), (4, 19), (10, 19), (16, 19), (0, 20), (8, 20), (9, 20), (10, 20), (11, 20), (12, 20), (2, 21), (10, 21), (14, 21), (18, 21), (6, 22), (10, 22), (19, 22), (5, 23), (9, 23), (16, 23), (0, 24), (1, 25), (11, 25), (14, 25), (2, 26), (17, 26), (21, 26), (24, 26), (0, 27), (23, 27), (24, 27), (25, 27), (4, 28), (13, 28), (19, 28), (24, 28), (3, 29), (12, 29), (17, 29), (22, 29), (3, 30), (8, 30), (13, 30), (18, 30)]⟩

theorem ck_embeddable : Ring.Embeddable ck :=
  embeddableZ (z := ckRays) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **No certificate is accepted for Conway-Kochen.** -/
theorem ck_passes (C : Cert) : check ck C = false := by
  by_contra h
  exact halvesSound ck C (by simpa using h) ck_embeddable

/-- A ring of four, and the same certificate with a pair that is not joined. -/
theorem ring_ok : check ⟨4, [(0, 1), (1, 2), (2, 3), (0, 3)]⟩ (.square 0 1 2 3) = true := by decide
theorem broken : check ⟨4, [(0, 1), (1, 2), (2, 3)]⟩ (.square 0 1 2 3) = false := by decide

end Interval
