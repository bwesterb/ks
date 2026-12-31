import ThreeZeros.Main
import ThreeCentres.Pictures
import ThreeTerminals.Examples

/-!
# The two examples of 056bt (sections 5 and 6), and controls
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting ThreeTerminals ThreeCentres

namespace ThreeZeros.Example

section
variable {n : ℕ} {x : Fin n → E} {rows : List ℕ} {B : List (ℕ × ℕ × ℕ)} {P : List (ℕ × ℕ)}

/-- If every label is in a listed triple, the bases cover all rays. -/
theorem covered_univ (h : HasPicture x B P) (hB : ∀ t ∈ B, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < n)
    (hn : ∀ v < n, ∃ t ∈ B, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) : covered (bases x) = Finset.univ := by
  classical
  refine Finset.eq_univ_of_forall fun v => ?_
  obtain ⟨⟨i, j, k⟩, ht, hv⟩ := hn v v.2
  obtain ⟨h1, h2, h3⟩ := hB _ ht
  simp only at h1 h2 h3 hv
  obtain ⟨o1, o2, o3⟩ := (h.2.1 ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, h3⟩ h1 h2).2 ht
  refine mem_covered.2 ⟨{⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, h3⟩}, ThreeCentres.mem_bases.2 (SimpleGraph.is3Clique_iff.2 ⟨_, _, _, ⟨fun e => ?_, o1⟩, ⟨fun e => ?_, o2⟩, ⟨fun e => ?_, o3⟩, rfl⟩), ?_⟩
  · have := congrArg Fin.val e; simp only at this; omega
  · have := congrArg Fin.val e; simp only at this; omega
  · have := congrArg Fin.val e; simp only at this; omega
  · simpa [Fin.ext_iff] using hv

/-- What both examples share. -/
theorem sharp_of (hx : IsTable rows x) (hr : IsRays x) (h : HasPicture x B P) (hB : ∀ t ∈ B, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < n)
    (hn : ∀ v < n, ∃ t ∈ B, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) (hl : B.length = 5) (hp : (n = 14 ∧ P.length = 8) ∨ (n = 15 ∧ P.length = 9)) {m : Fin 3 → Fin n}
    (hm : m 0 ≠ m 1 ∧ m 0 ≠ m 2 ∧ m 1 ≠ m 2) (ho : bit rows (m 0) (m 1) = false ∧ bit rows (m 0) (m 2) = false ∧ bit rows (m 1) (m 2) = false)
    (ht : typ x m = {s | s ≠ s000}) :
    Terminals x (m 0) (m 1) (m 2) ∧ ¬AllZero x (bases x) (m 0) (m 1) (m 2) ∧ (bases x).card = 5 ∧ (covered (bases x)).card = n ∧
      (extras x (bases x) {m 0, m 1, m 2}).ncard = P.length := by
  have no : ∀ i j : Fin n, bit rows i j = false → ⟪x i, x j⟫_ℝ ≠ 0 := fun i j k o => by rw [(hx i j).1 o] at k; cases k
  have C : Terminals x (m 0) (m 1) (m 2) := ⟨hr, hm.1, hm.2.1, hm.2.2, no _ _ ho.1, no _ _ ho.2.1, no _ _ ho.2.2⟩
  have nz : ¬AllZero x (bases x) (m 0) (m 1) (m 2) := not_allZero (by rw [ht]; simp)
  have c5 : (bases x).card = 5 := h.2.2.1.trans hl
  have cn : (covered (bases x)).card = n := by rw [covered_univ h hB hn, Finset.card_univ, Fintype.card_fin]
  refine ⟨C, nz, c5, cn, le_antisymm (extras_le h hB _) ?_⟩
  have := (five_structure C (fun t ht => ThreeCentres.mem_bases.1 ht) nz c5).2.1
  rcases this with ⟨k, -, e⟩ | ⟨k, -, e⟩ <;> rcases hp with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;> omega
end

/-! ### Section 5: whole coordinates, fourteen rays -/

def c14 : Fin 14 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![-1, 1, 0], ![0, 1, 3], ![-3, 3, -1], ![-10, -9, 3], ![1, 0, 3], ![3, 3, -1], ![-9, 10, 3], ![0, 1, -1],
    ![-2, -3, -3], ![-3, 1, 1]]

/-- **The fourteen rays**; the terminals are 2, 7, 10. -/
noncomputable def x14 (i : Fin 14) : E := ofInt (c14 i)

def r14 : List ℕ := [2086, 261, 27, 84, 524, 705, 4264, 96, 9730, 1328, 768, 12289, 10304, 6400]
def B14 : List (ℕ × ℕ × ℕ) := [(0, 1, 2), (2, 3, 4), (5, 6, 7), (8, 9, 10), (11, 12, 13)]
def P14 : List (ℕ × ℕ) := [(0, 5), (1, 8), (3, 6), (4, 9), (5, 9), (0, 11), (6, 12), (8, 13)]

theorem table14 : IsTable r14 x14 := isTable_int c14 (by decide +kernel)

/-- Exactly the bases and extra pairs of the text; the type is everything but 000. -/
theorem picture14 : IsRays x14 ∧ HasPicture x14 B14 P14 ∧ typ x14 ![2, 7, 10] = {s | s ≠ s000} := by
  have hr : IsRays x14 := table14.rays (by decide +kernel)
  refine ⟨hr, hasPicture_of table14 (by decide +kernel), ?_⟩
  rw [typ_of table14 hr _ [1, 2, 3, 4, 5, 6, 7] (by decide +kernel) (enum r14 14) (by decide +kernel)]
  ext s; revert s; decide

/-- **The three bounds are attained together**: five bases, fourteen rays, eight extra pairs. -/
theorem sharp14 : Terminals x14 2 7 10 ∧ ¬AllZero x14 (bases x14) 2 7 10 ∧ (bases x14).card = 5 ∧ (covered (bases x14)).card = 14 ∧
    (extras x14 (bases x14) {2, 7, 10}).ncard = 8 :=
  sharp_of (m := ![2, 7, 10]) table14 picture14.1 picture14.2.1 (by decide) (by decide) rfl (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide +kernel) picture14.2.2

/-- **Every base and every extra pair is needed.** -/
theorem need14 : (∀ t ∈ bases x14, AllZero x14 ((bases x14).erase t) 2 7 10) ∧
    ∀ p ∈ P14, ∃ c : Set (Fin 14), (∀ i j : Fin 14, i ∈ c → j ∈ c → i < j → ⟪x14 i, x14 j⟫_ℝ = 0 → ((i : ℕ), (j : ℕ)) = p) ∧
      (∀ i : Fin 3, (![2, 7, 10] : Fin 3 → Fin 14) i ∉ c) ∧ ∀ t ∈ bases x14, ∃ a ∈ t, a ∈ c :=
  need_of (m := ![2, 7, 10]) (ws := [337, 2384, 2385, 2386, 4401, 4433, 8274, 8529, 8714, 8746, 8770, 8778, 8786]) table14 picture14.2.1 (by decide +kernel)

/-! ### The example of 054 is a different one -/

/-- Number of right angles at `v`, and the sum of these numbers over the rays at a right angle to `v`. -/
def deg (rows : List ℕ) (v : Fin 14) : ℕ := (Finset.univ.filter fun w : Fin 14 => bit rows v w = true).card
def deg2 (rows : List ℕ) (v : Fin 14) : ℕ := ∑ w ∈ Finset.univ.filter (fun w : Fin 14 => bit rows v w = true), deg rows w

/-- **The fourteen rays here and those of 054 (`x000`) have different graphs of right angles**: no renaming turns one into the other. -/
theorem differs : ¬∃ σ : Fin 14 ≃ Fin 14, ∀ i j, ⟪x000 i, x000 j⟫_ℝ = 0 ↔ ⟪x14 (σ i), x14 (σ j)⟫_ℝ = 0 := by
  rintro ⟨σ, h⟩
  have hb : ∀ i j : Fin 14, bit r000 i j = true ↔ bit r14 (σ i) (σ j) = true := fun i j => by rw [← t000 i j, h, table14]
  have d : ∀ v, deg r000 v = deg r14 (σ v) := fun v =>
    Finset.card_equiv σ fun w => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hb v w
  have d2 : ∀ v, deg2 r000 v = deg2 r14 (σ v) := fun v =>
    Finset.sum_equiv σ (fun w => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hb v w) fun w _ => d w
  have e : deg2 r000 13 = 7 := by decide +kernel
  have n : ∀ v, deg2 r14 v ≠ 7 := by decide +kernel
  exact n _ ((d2 13).symm.trans e)

/-! ### Section 6: five disjoint bases, fifteen rays over ℚ(√5) -/

/-- The positive root of `t² + t - 1 = 0`. -/
noncomputable def t : ℝ := (√5 - 1) / 2

theorem t_root : t ^ 2 + t - 1 = 0 := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold t; linear_combination this / 4

theorem t_pos : 0 < t := by
  have : (1 : ℝ) < √5 := by rw [Real.lt_sqrt] <;> norm_num
  unfold t; linarith

/-- `(a, b)` stands for `a + b t`.  Labels: 0–2 `p`, 3–5 `q`, 6–8 `X`, 9–11 `e`, 12–14 `f`. -/
def c15 : Fin 15 → Fin 3 → ℤ × ℤ :=
  ![![(0, 0), (1, 0), (1, 0)], ![(1, 0), (0, 0), (1, 0)], ![(1, 0), (1, 0), (0, 0)], ![(1, 0), (-1, 0), (1, 0)], ![(1, 0), (1, 0), (-1, 0)], ![(-1, 0), (1, 0), (1, 0)],
    ![(2, 0), (1, 0), (-1, 0)], ![(-1, 0), (2, 0), (1, 0)], ![(1, 0), (-1, 0), (2, 0)], ![(1, 0), (0, 0), (0, 0)], ![(0, 0), (1, 0), (0, 0)], ![(0, 0), (0, 0), (1, 0)],
    ![(0, 1), (-1, 1), (1, 0)], ![(1, 0), (0, 1), (-1, 1)], ![(-1, 1), (1, 0), (0, 1)]]

noncomputable def ev (p : ℤ × ℤ) : ℝ := p.1 + p.2 * t

/-- **The fifteen rays**; the terminals are 6, 7, 8. -/
noncomputable def x15 (i : Fin 15) : E := !₂[ev (c15 i 0), ev (c15 i 1), ev (c15 i 2)]

/-- The coordinates in the notation of the text. -/
theorem x15_text : x15 = ![!₂[0, 1, 1], !₂[1, 0, 1], !₂[1, 1, 0], !₂[1, -1, 1], !₂[1, 1, -1], !₂[-1, 1, 1], !₂[2, 1, -1], !₂[-1, 2, 1], !₂[1, -1, 2],
    !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[t, t - 1, 1], !₂[1, t, t - 1], !₂[t - 1, 1, t]] := by
  funext i
  fin_cases i <;> (ext j; fin_cases j) <;> simp [x15, c15, ev] <;> ring

def mul (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1 - p.2 * q.2)

theorem ev_mul (p q : ℤ × ℤ) : ev (mul p q) = ev p * ev q := by
  simp only [ev, mul]; push_cast; linear_combination (-(p.2 : ℝ) * q.2) * t_root

def dot (u v : Fin 3 → ℤ × ℤ) : ℤ × ℤ := mul (u 0) (v 0) + mul (u 1) (v 1) + mul (u 2) (v 2)

theorem ev_add (p q : ℤ × ℤ) : ev (p + q) = ev p + ev q := by simp only [ev, Prod.fst_add, Prod.snd_add]; push_cast; ring

/-- `a + b t` is not 0 if its norm `a² - a b - b²` is not 0. -/
theorem ev_ne {p : ℤ × ℤ} (h : p.1 ^ 2 - p.1 * p.2 - p.2 ^ 2 ≠ 0) : ev p ≠ 0 := by
  intro e
  refine h ?_
  have : ((p.1 ^ 2 - p.1 * p.2 - p.2 ^ 2 : ℤ) : ℝ) = 0 := by
    simp only [ev] at e; push_cast
    linear_combination (p.1 - p.2 - p.2 * t) * e + (p.2 : ℝ) ^ 2 * t_root
  exact_mod_cast this

def r15 : List ℕ := [600, 1200, 2344, 8261, 16515, 4358, 9, 18, 36, 3073, 2562, 1540, 24608, 20488, 12304]
def B15 : List (ℕ × ℕ × ℕ) := [(0, 3, 6), (1, 4, 7), (2, 5, 8), (9, 10, 11), (12, 13, 14)]
def P15 : List (ℕ × ℕ) := [(0, 4), (0, 9), (1, 5), (1, 10), (2, 3), (2, 11), (3, 13), (4, 14), (5, 12)]

theorem table15 : IsTable r15 x15 := fun i j => by
  have k : ∀ i j : Fin 15, if bit r15 i j = true then dot (c15 i) (c15 j) = (0, 0) else
      (dot (c15 i) (c15 j)).1 ^ 2 - (dot (c15 i) (c15 j)).1 * (dot (c15 i) (c15 j)).2 - (dot (c15 i) (c15 j)).2 ^ 2 ≠ 0 := by decide +kernel
  have k' := k i j
  have e : ⟪x15 i, x15 j⟫_ℝ = ev (dot (c15 i) (c15 j)) := by
    rw [inner_coord, dot, ev_add, ev_add, ev_mul, ev_mul, ev_mul]; simp [x15]
  rw [e]
  split_ifs at k' with h
  · simp [h, k', ev]
  · exact iff_of_false (ev_ne k') h

theorem picture15 : IsRays x15 ∧ HasPicture x15 B15 P15 ∧ typ x15 ![6, 7, 8] = {s | s ≠ s000} := by
  have hr : IsRays x15 := table15.rays (by decide +kernel)
  refine ⟨hr, hasPicture_of table15 (by decide +kernel), ?_⟩
  rw [typ_of table15 hr _ [1, 2, 3, 4, 5, 6, 7] (by decide +kernel) (enum r15 15) (by decide +kernel)]
  ext s; revert s; decide

/-- **The second line of the table is attained**: five disjoint bases, fifteen rays, nine extra pairs. -/
theorem sharp15 : Terminals x15 6 7 8 ∧ ¬AllZero x15 (bases x15) 6 7 8 ∧ (bases x15).card = 5 ∧ (covered (bases x15)).card = 15 ∧
    (extras x15 (bases x15) {6, 7, 8}).ncard = 9 :=
  sharp_of (m := ![6, 7, 8]) table15 picture15.1 picture15.2.1 (by decide) (by decide) rfl (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide +kernel) picture15.2.2

/-- **Every base and every extra pair is needed.** -/
theorem need15 : (∀ t ∈ bases x15, AllZero x15 ((bases x15).erase t) 6 7 8) ∧
    ∀ p ∈ P15, ∃ c : Set (Fin 15), (∀ i j : Fin 15, i ∈ c → j ∈ c → i < j → ⟪x15 i, x15 j⟫_ℝ = 0 → ((i : ℕ), (j : ℕ)) = p) ∧
      (∀ i : Fin 3, (![6, 7, 8] : Fin 3 → Fin 15) i ∉ c) ∧ ∀ t ∈ bases x15, ∃ a ∈ t, a ∈ c :=
  need_of (m := ![6, 7, 8]) (ws := [2104, 5148, 6168, 6200, 10288, 10289, 10296, 16391, 16903, 17415, 18439, 18472, 18474, 18488]) table15 picture15.2.1 (by decide +kernel)

/-! ### Control: the terminals must not be at right angles -/

/-- **If right angles between the terminals are allowed, one base suffices**: the three rays of a base cannot all be 0. -/
theorem right_angles : IsRays (fun i => ofInt (c3 i)) ∧ ¬AllZero (fun i => ofInt (c3 i)) (bases fun i => ofInt (c3 i)) 0 1 2 ∧ (bases fun i => ofInt (c3 i)).card = 1 :=
  ⟨pairs_needed.1, not_allZero (m := id) pairs_needed.2.1, pairs_needed.2.2.2⟩

end ThreeZeros.Example
