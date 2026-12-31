import ThreeCentres.Main
import ThreeCentres.Pictures

/-!
# The example of 056bs, section 5

Fifteen rays with coordinates in ℚ(d), `3d⁴ - 37d³ + 102d² - 180d + 450 = 0`, `3.2748 < d < 3.2749`.  A coordinate is a list of whole numbers, the coefficients of
a polynomial in `d`.  An inner product is 0 if the polynomial is 0 or the quartic; otherwise interval arithmetic with rational numbers shows that it is not 0.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting ThreeTerminals

namespace ThreeCentres.Example

/-- `d` is the root of the text. -/
structure IsRoot (d : ℝ) : Prop where
  root : 3 * d ^ 4 - 37 * d ^ 3 + 102 * d ^ 2 - 180 * d + 450 = 0
  lo : 32748 / 10000 < d
  hi : d < 32749 / 10000

theorem exists_root : ∃ d : ℝ, IsRoot d := by
  have h := intermediate_value_Ioo' (a := (32748 / 10000 : ℝ)) (b := 32749 / 10000) (by norm_num)
    (f := fun d => 3 * d ^ 4 - 37 * d ^ 3 + 102 * d ^ 2 - 180 * d + 450) (by fun_prop)
  obtain ⟨d, h1, h2⟩ := h (show (0 : ℝ) ∈ _ from ⟨by norm_num, by norm_num⟩)
  exact ⟨d, h2, h1.1, h1.2⟩

/-- The coordinates: `x = 10 + d + 2d²`, `y = 5 - 2d + d²`; labels 0–11 the leaves, 12, 13, 14 the centres `X`, `Y`, `Z`. -/
def c : Fin 15 → Fin 3 → List ℤ :=
  ![![[50, -20, 14, -4, 1], [-50, 15, -18, 3, -2], [-50, -5, -10]], ![[], [5], [-5, 2, -1]], ![[2, -1], [1, 2], [-5]], ![[-1], [2], [0, 1]],
    ![[13], [5], [-1]], ![[], [1], [5]], ![[2], [1], [1]], ![[1], [], [-2]], ![[1], [], []], ![[], [1], []], ![[2], [1], []], ![[-1], [2], []],
    ![[10, 1, 2], [5, -2, 1], [5]], ![[-2], [5], [-1]], ![[], [], [1]]]

/-- The value of a polynomial. -/
noncomputable def ev (d : ℝ) : List ℤ → ℝ
  | [] => 0
  | a :: p => a + d * ev d p

/-- **The fifteen rays.** -/
noncomputable def ray (d : ℝ) (i : Fin 15) : E := !₂[ev d (c i 0), ev d (c i 1), ev d (c i 2)]

/-- The coordinates in the notation of the text. -/
theorem ray_text (d : ℝ) :
    let x := 10 + 2 * d ^ 2 + d
    let y := 5 + d ^ 2 - 2 * d
    ray d = ![!₂[y ^ 2 + 25, -(x * y), -(5 * x)], !₂[0, 5, -y], !₂[2 - d, 2 * d + 1, -5], !₂[-1, 2, d], !₂[13, 5, -1], !₂[0, 1, 5], !₂[2, 1, 1],
      !₂[1, 0, -2], !₂[1, 0, 0], !₂[0, 1, 0], !₂[2, 1, 0], !₂[-1, 2, 0], !₂[x, y, 5], !₂[-2, 5, -1], !₂[0, 0, 1]] := by
  intro x y
  funext i
  fin_cases i <;> (ext j; fin_cases j) <;> simp [ray, c, ev, x, y] <;> ring

def add : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => add (q.map (a * ·)) (0 :: mul p q)

theorem ev_add (d : ℝ) : ∀ p q, ev d (add p q) = ev d p + ev d q
  | [], q => by simp [add, ev]
  | a :: p, [] => by simp [add, ev]
  | a :: p, b :: q => by
    have := ev_add d p q
    simp only [ev, add, Int.cast_add] at this ⊢
    rw [this]; ring

theorem ev_map (d : ℝ) (a : ℤ) : ∀ q, ev d (q.map (a * ·)) = a * ev d q
  | [] => by simp [ev]
  | b :: q => by
    have := ev_map d a q
    simp only [ev, List.map_cons, Int.cast_mul] at this ⊢
    rw [this]; ring

theorem ev_mul (d : ℝ) : ∀ p q, ev d (mul p q) = ev d p * ev d q
  | [], q => by simp [mul, ev]
  | a :: p, q => by
    rw [mul, ev_add, ev_map]
    have := ev_mul d p q
    simp only [ev, Int.cast_zero] at this ⊢
    rw [this]; ring

def dot (u v : Fin 3 → List ℤ) : List ℤ := add (mul (u 0) (v 0)) (add (mul (u 1) (v 1)) (mul (u 2) (v 2)))

theorem inner_ray (d : ℝ) (i j : Fin 15) : ⟪ray d i, ray d j⟫_ℝ = ev d (dot (c i) (c j)) := by
  rw [inner_coord, dot, ev_add, ev_add, ev_mul, ev_mul, ev_mul]; simp [ray]; ring

/-- Surely 0: the polynomial 0, or the quartic. -/
def isZero (p : List ℤ) : Bool := p.all (· == 0) || p == [450, -180, 102, -37, 3]

/-- Bounds for the value on the interval. -/
def rng : List ℤ → ℚ × ℚ
  | [] => (0, 0)
  | a :: p => let r := rng p
    (a + (if 0 ≤ r.1 then 32748 / 10000 else 32749 / 10000) * r.1, a + (if 0 ≤ r.2 then 32749 / 10000 else 32748 / 10000) * r.2)

theorem rng_sound {d : ℝ} (h : IsRoot d) : ∀ p, ((rng p).1 : ℝ) ≤ ev d p ∧ ev d p ≤ ((rng p).2 : ℝ)
  | [] => by simp [rng, ev]
  | a :: p => by
    obtain ⟨h1, h2⟩ := rng_sound h p
    have hlo := h.lo
    have hhi := h.hi
    have e : ev d (a :: p) = a + d * ev d p := rfl
    rw [e, rng]
    dsimp only
    constructor
    · split_ifs with k
      · have k' : (0 : ℝ) ≤ ((rng p).1 : ℝ) := by exact_mod_cast k
        push_cast; nlinarith
      · have k' : ((rng p).1 : ℝ) < 0 := by exact_mod_cast not_le.1 k
        push_cast; nlinarith
    · split_ifs with k
      · have k' : (0 : ℝ) ≤ ((rng p).2 : ℝ) := by exact_mod_cast k
        push_cast; nlinarith
      · have k' : ((rng p).2 : ℝ) < 0 := by exact_mod_cast not_le.1 k
        push_cast; nlinarith

/-- The table of right angles. -/
def rows : List ℕ := [4114, 4353, 4168, 5124, 8225, 8464, 10372, 8768, 16930, 16768, 18440, 17472, 15, 240, 3840]

theorem table {d : ℝ} (h : IsRoot d) : IsTable rows (ray d) := fun i j => by
  have k : ∀ i j : Fin 15, (bif bit rows i j then isZero (dot (c i) (c j)) else decide (0 < (rng (dot (c i) (c j))).1) || decide ((rng (dot (c i) (c j))).2 < 0)) = true := by
    decide +kernel
  have k' := k i j
  rw [inner_ray]
  have r := rng_sound h (dot (c i) (c j))
  cases hb : bit rows i j <;> rw [hb] at k'
  · rw [Bool.cond_false, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at k'
    simp only [Bool.false_eq_true, iff_false]
    rcases k' with k' | k'
    · have : (0 : ℝ) < ((rng (dot (c i) (c j))).1 : ℝ) := by exact_mod_cast k'
      linarith
    · have : ((rng (dot (c i) (c j))).2 : ℝ) < 0 := by exact_mod_cast k'
      linarith
  · rw [Bool.cond_true, isZero, Bool.or_eq_true] at k'
    simp only [iff_true]
    rcases k' with k' | k'
    · have : ∀ p : List ℤ, p.all (· == 0) = true → ev d p = 0 := by
        intro p
        induction p with
        | nil => intro _; rfl
        | cons a p ih =>
          intro h
          simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
          have := ih h.2
          simp only [ev]
          rw [this, h.1]; simp
      exact this _ k'
    · rw [eq_of_beq k']
      have := h.root
      simp only [ev]; push_cast; linear_combination this

def B : List (ℕ × ℕ × ℕ) := [(0, 1, 12), (2, 3, 12), (4, 5, 13), (6, 7, 13), (8, 9, 14), (10, 11, 14)]
def P : List (ℕ × ℕ) := [(0, 4), (2, 6), (1, 8), (3, 10), (5, 8), (6, 11), (7, 9)]

/-- **The example**: fifteen different rays, exactly six bases and seven extra right angles as in the table of the text, and the type of the three centres is
everything but 000. -/
theorem picture {d : ℝ} (h : IsRoot d) : IsRays (ray d) ∧ HasPicture (ray d) B P ∧ typ (ray d) ![12, 13, 14] = {s | s ≠ s000} := by
  have t := table h
  have hr : IsRays (ray d) := t.rays (by decide +kernel)
  refine ⟨hr, hasPicture_of t (by decide +kernel), ?_⟩
  rw [typ_of t hr _ [1, 2, 3, 4, 5, 6, 7] (by decide +kernel) (enum rows 15) (by decide +kernel)]
  ext s; revert s; decide

/-- **All three bounds are attained together**, and nothing can be left out: the six bases are all bases of the fifteen rays; without any one of them, or if any one of the
seven extra right angles may be violated, 000 is possible. -/
theorem sharp {d : ℝ} (h : IsRoot d) :
    Centred (ray d) 12 13 14 (bases (ray d)) ∧ ¬AllZero (ray d) (bases (ray d)) 12 13 14 ∧ (bases (ray d)).card = 6 ∧
      (allRays (bases (ray d)) (12 : Fin 15) 13 14).card = 15 ∧ (extras (ray d) (bases (ray d)) {12, 13, 14}).ncard = 7 ∧
      (∀ t ∈ bases (ray d), AllZero (ray d) ((bases (ray d)).erase t) 12 13 14) ∧
      ∀ p ∈ P, ∃ c : Set (Fin 15), (∀ i j : Fin 15, i ∈ c → j ∈ c → i < j → ⟪ray d i, ray d j⟫_ℝ = 0 → ((i : ℕ), (j : ℕ)) = p) ∧
        (∀ i : Fin 3, (![12, 13, 14] : Fin 3 → Fin 15) i ∉ c) ∧ ∀ t ∈ bases (ray d), ∃ a ∈ t, a ∈ c := by
  obtain ⟨hr, hp, ht⟩ := picture h
  have t := table h
  have C : Centred (ray d) 12 13 14 (bases (ray d)) := by
    have no : ∀ i j : Fin 15, bit rows i j = false → ⟪ray d i, ray d j⟫_ℝ ≠ 0 := fun i j k o => by rw [(t i j).1 o] at k; cases k
    refine ⟨⟨hr, by decide, by decide, by decide, no _ _ (by decide), no _ _ (by decide), no _ _ (by decide)⟩, fun t ht => mem_bases.1 ht, fun t ht => ?_⟩
    obtain ⟨i, j, k, rfl, hb⟩ := base_triple hp (mem_bases.1 ht)
    have key : ∀ i j k : Fin 15, ((i : ℕ), (j : ℕ), (k : ℕ)) ∈ B → k = 12 ∨ k = 13 ∨ k = 14 := by decide +kernel
    rcases key i j k hb with rfl | rfl | rfl
    exacts [Or.inl (by simp), Or.inr (Or.inl (by simp)), Or.inr (Or.inr (by simp))]
  have nz : ¬AllZero (ray d) (bases (ray d)) 12 13 14 := not_allZero (m := ![12, 13, 14]) (by rw [ht]; simp)
  have c6 : (bases (ray d)).card = 6 := hp.2.2.1
  obtain ⟨a, -, -, b⟩ := six_bases C nz c6
  have need := need_of (m := ![12, 13, 14]) (ws := [618, 1634, 1638, 1642, 2218, 2441, 2456, 2457, 2458, 2473, 2602, 2666, 2730]) t hp (by decide +kernel)
  exact ⟨C, nz, c6, a, le_antisymm (extras_le hp (by decide) _) b, need.1, need.2⟩

end ThreeCentres.Example
