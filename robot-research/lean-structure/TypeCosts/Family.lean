import TypeCosts.Graph17

/-!
# Section 4 of 057: the family of sharp examples
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace TypeCosts

variable {a b k a' b' k' t : ℝ}

/-- A vector of ℝ³ from its coordinates. -/
noncomputable def toE (v : ℝ × ℝ × ℝ) : E := !₂[v.1, v.2.1, v.2.2]

theorem toE_inner (u v : ℝ × ℝ × ℝ) : ⟪toE u, toE v⟫_ℝ = dot u v := by
  simp only [toE, dot, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp
  ring

theorem toE_smul_inner (r : ℝ) (u v : ℝ × ℝ × ℝ) : ⟪toE u, r • toE v⟫_ℝ = r * dot u v := by rw [real_inner_smul_right, toE_inner]

/-- The 17 rays. -/
noncomputable def ray (a b k a' b' k' t : ℝ) (i : Fin 17) : E := toE (vec a b k a' b' k' t i)

theorem table_all (h : T a b k a' b' k' t) (e1 e2 e3 e4 : Bool) (h1 : e1 = true ↔ b' = a) (h2 : e2 = true ↔ b = a')
    (h3 : e3 = true ↔ k = a' + t * b') (h4 : e4 = true ↔ k' = a + t * b) (i j : Fin 17) (hij : i ≠ j) :
    ⟪ray a b k a' b' k' t i, ray a b k a' b' k' t j⟫_ℝ = 0 ↔ (G17 e1 e2 e3 e4).Adj i j := by
  unfold ray
  rcases lt_or_gt_of_ne hij with l | l
  · rw [toE_inner, table_lt h e1 e2 e3 e4 h1 h2 h3 h4 i j l]
    exact ⟨fun k => Or.inl ⟨l, k⟩, fun k => by rcases k with k | k; exacts [k.2, absurd l (lt_asymm k.1)]⟩
  · rw [real_inner_comm, toE_inner, table_lt h e1 e2 e3 e4 h1 h2 h3 h4 j i l]
    exact ⟨fun k => Or.inr ⟨l, k⟩, fun k => by rcases k with k | k; exacts [absurd l (lt_asymm k.1), k.2]⟩

/-- Any two of the rays are joined, or a third one is joined to just one of them. -/
theorem separated : ∀ e1 e2 e3 e4 : Bool, ∀ i j : Fin 17, i ≠ j → (G17 e1 e2 e3 e4).Adj i j ∨
    ∃ m, m ≠ i ∧ m ≠ j ∧ ((G17 e1 e2 e3 e4).Adj m i ∧ ¬(G17 e1 e2 e3 e4).Adj m j ∨ ¬(G17 e1 e2 e3 e4).Adj m i ∧ (G17 e1 e2 e3 e4).Adj m j) := by
  decide +kernel

theorem ray_ne_zero (i : Fin 17) : ray a b k a' b' k' t i ≠ 0 := by
  intro h
  have h' : dot (vec a b k a' b' k' t i) (vec a b k a' b' k' t i) = 0 := by rw [← toE_inner]; unfold ray at h; rw [h, inner_zero_left]
  have : ∀ v : ℝ × ℝ × ℝ, dot v v = 0 → v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2 = 0 := fun v hv => by
    unfold dot at hv
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2.1, mul_self_nonneg v.2.2]
  obtain ⟨k1, k2, k3⟩ := this _ h'
  fin_cases i <;> simp [vec] at k1 k2 k3

/-- The 17 vectors are different rays and their graph is known. -/
theorem family_graph (h : Par a b k t) (h' : Par a' b' k' t) (e1 e2 e3 e4 : Bool) (h1 : e1 = true ↔ b' = a) (h2 : e2 = true ↔ b = a')
    (h3 : e3 = true ↔ k = a' + t * b') (h4 : e4 = true ↔ k' = a + t * b) :
    IsRays (ray a b k a' b' k' t) ∧ orthGraph (ray a b k a' b' k' t) = G17 e1 e2 e3 e4 := by
  have tab := table_all (h.table h') e1 e2 e3 e4 h1 h2 h3 h4
  constructor
  · refine ⟨ray_ne_zero, fun i j hij r hr => ?_⟩
    have r0 : r ≠ 0 := by rintro rfl; rw [zero_smul] at hr; exact ray_ne_zero j hr
    rcases separated e1 e2 e3 e4 i j hij with sep | ⟨m, mi, mj, sep⟩
    · have := (tab i j hij).2 sep
      rw [hr, real_inner_smul_right] at this
      exact ray_ne_zero i (inner_self_eq_zero.1 ((mul_eq_zero.1 this).resolve_left r0))
    · have e : ⟪ray a b k a' b' k' t m, ray a b k a' b' k' t j⟫_ℝ = 0 ↔ ⟪ray a b k a' b' k' t m, ray a b k a' b' k' t i⟫_ℝ = 0 := by
        rw [hr, real_inner_smul_right, mul_eq_zero, or_iff_right r0]
      rw [tab m j mj, tab m i mi] at e
      tauto
  · ext i j
    constructor
    · exact fun k => (tab i j k.1).1 k.2
    · exact fun k => ⟨k.ne, (tab i j k.ne).2 k⟩

/-! ### The three nested examples -/

/-- `F₊G₊H₊` and `F₋G₋H₋`. -/
def L2 : List (ℕ × ℕ × ℕ) := [(5, 7, 9), (6, 8, 10)]
/-- With `ADE`. -/
def L3 : List (ℕ × ℕ × ℕ) := (0, 3, 4) :: L2
/-- With `ABC`, `L₊M₊N₊`, `L₋M₋N₋`. -/
def L6 : List (ℕ × ℕ × ℕ) := [(0, 1, 2), (11, 13, 15), (12, 14, 16)] ++ L3

/-- The neighbours that are there for all parameters. -/
def N17 (i : ℕ) : ℕ :=
  ((List.range 17).filter fun j => (edges false false false false).contains (i, j) || (edges false false false false).contains (j, i)).foldl
    (fun s j => s ||| 2 ^ j) 0

theorem N17_ok : ∀ e1 e2 e3 e4 : Bool, NOK (G17 e1 e2 e3 e4) N17 := by decide +kernel

/-- A colouring for every pair of values that occurs, as in the text. -/
def w2 (p q : Bool) : Finset (Fin 17) := if p then {1, 7, 8} else if q then {4, 5, 6} else {5, 6}
def w3 (p q : Bool) : Finset (Fin 17) := if p then {1, 3, 7, 8} else if q then {3, 5, 6} else {4, 5, 6}
def w6 (p _q : Bool) : Finset (Fin 17) := if p then {1, 3, 7, 8, 11, 12} else {2, 4, 5, 6, 13, 14}

theorem type2 (e1 e2 e3 e4 : Bool) : HasType (G17 e1 e2 e3 e4) (tri 17 L2) 1 4 {(false, false), (false, true), (true, false)} :=
  hasType_of (N17_ok _ _ _ _) (by decide) 20 w2 (by revert e1 e2 e3 e4; decide +kernel)

theorem type3 (e1 e2 e3 e4 : Bool) : HasType (G17 e1 e2 e3 e4) (tri 17 L3) 1 3 {(false, false), (false, true), (true, true)} :=
  hasType_of (N17_ok _ _ _ _) (by decide) 20 w3 (by revert e1 e2 e3 e4; decide +kernel)

theorem type6 (e1 e2 e3 e4 : Bool) : HasType (G17 e1 e2 e3 e4) (tri 17 L6) 1 3 {(false, false), (true, true)} :=
  hasType_of (N17_ok _ _ _ _) (by decide) 20 w6 (by revert e1 e2 e3 e4; decide +kernel)

/-- Every triangle of the graph is one of the six triples. -/
theorem triangles : ∀ e1 e2 e3 e4 : Bool, ∀ i j l : Fin 17, (G17 e1 e2 e3 e4).Adj i j → (G17 e1 e2 e3 e4).Adj i l → (G17 e1 e2 e3 e4).Adj j l →
    ({i, j, l} : Finset (Fin 17)) ∈ tri 17 L6 := by decide +kernel

theorem triples_ok : ∀ e1 e2 e3 e4 : Bool, ∀ i j l : Fin 17, ({i, j, l} : Finset (Fin 17)) ∈ tri 17 L6 → i ≠ j → i ≠ l → j ≠ l →
    (G17 e1 e2 e3 e4).Adj i j := by decide +kernel

end TypeCosts
