import SmallCuts.Main
import SmallCuts.Angle
import OneCut.Examples

/-! # Controls

No system with at most 31 rays and a cut as in 054b or in `four_edges` is known, and none is claimed.  What is checked here: the hypotheses can be met, the
shapes are shapes of real rays, the two bounds for the angle are attained, and criticality is needed. -/

open Classical
open scoped InnerProductSpace
open TriangleRules BowTies OneCut TwoTerminals ThreeSquares

namespace SmallCuts.Examples

/-- Whole-number rays with their whole picture. -/
theorem picture_int {n : ℕ} (c : Fin n → Fin 3 → ℤ) (L : List (Finset (Fin n))) (h : ∀ i j : Fin n, i ≠ j → ∃ a b, c i a * c j b ≠ c i b * c j a)
    (h0 : ∀ i, ∃ a, c i a ≠ 0) (hL : ∀ i j, ThreeTerminals.dotZ (c i) (c j) = 0 ↔ joined L i j) :
    IsRays (fun i => ThreeTerminals.ofInt (c i)) ∧ Picture (fun i => ThreeTerminals.ofInt (c i)) Set.univ L id := by
  have hr := ThreeTerminals.rays_int c h h0
  refine ⟨⟨hr.ne_zero, hr.not_parallel⟩, Function.injective_id, by simp, fun i j => ?_⟩
  rw [← hL]
  unfold Orth
  rw [id, id, ThreeTerminals.inner_ofInt]
  exact_mod_cast Iff.rfl

theorem absCos_int (u v : Fin 3 → ℤ) (a b c : ℤ) (h1 : ThreeTerminals.dotZ u v = a) (h2 : ThreeTerminals.dotZ u u = b) (h3 : ThreeTerminals.dotZ v v = c) :
    absCos (ThreeTerminals.ofInt u) (ThreeTerminals.ofInt v) = √((a : ℝ) ^ 2 / (b * c)) := by
  rw [absCos, cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ThreeTerminals.inner_ofInt, ThreeTerminals.inner_ofInt,
    ThreeTerminals.inner_ofInt, h1, h2, h3]

/-- The eight rays of examples.py. -/
def cClifton : Fin 8 → Fin 3 → ℤ :=
  ![![1, 1, 1], ![-1, 1, 1], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![-1, 0, -1], ![1, -1, 0], ![-1, 0, 1]]

/-- The ten rays of examples.py. -/
def cImplies : Fin 10 → Fin 3 → ℤ :=
  ![![2, 1, 1], ![1, 1, 1], ![-1, 0, -1], ![1, 1, 0], ![0, 0, 1], ![0, 1, 0], ![1, -1, 0], ![-1, 0, 1], ![0, -1, 1], ![-1, 1, 1]]

/-- **The eight-ray side is real**, has the type of the table, and `|cos| = 1/3`. -/
theorem clifton_real : ∃ x : Fin 8 → E, IsRays x ∧ IsClifton x Set.univ 0 1 ∧ typ2 x Set.univ 0 1 = {(false, false), (false, true), (true, false)} ∧
    absCos (x 0) (x 1) = 1 / 3 := by
  obtain ⟨hr, hp⟩ := picture_int cClifton clifton (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h : IsClifton _ Set.univ (0 : Fin 8) 1 := ⟨id, hp, rfl, rfl⟩
  refine ⟨_, hr, h, ?_, ?_⟩
  · rw [h.typ]; ext ⟨a, b⟩; cases a <;> cases b <;> simp
  · rw [absCos_int _ _ 1 3 3 (by decide +kernel) (by decide +kernel) (by decide +kernel),
      show ((1 : ℤ) : ℝ) ^ 2 / (((3 : ℤ) : ℝ) * ((3 : ℤ) : ℝ)) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **The ten-ray side is real**, has the type of the table, and `|cos| = √8/3`. -/
theorem implies_real : ∃ x : Fin 10 → E, IsRays x ∧ IsImplies x Set.univ 1 0 ∧ typ2 x Set.univ 1 0 = {(false, false), (false, true), (true, true)} ∧
    absCos (x 1) (x 0) = √8 / 3 := by
  obtain ⟨hr, hp⟩ := picture_int cImplies implies (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h : IsImplies _ Set.univ (1 : Fin 10) 0 := ⟨id, hp, rfl, rfl⟩
  refine ⟨_, hr, h, ?_, ?_⟩
  · rw [h.typ]; ext ⟨a, b⟩; cases a <;> cases b <;> simp
  · rw [absCos_int _ _ 4 3 6 (by decide +kernel) (by decide +kernel) (by decide +kernel),
      show ((4 : ℤ) : ℝ) ^ 2 / (((3 : ℤ) : ℝ) * ((6 : ℤ) : ℝ)) = 8 / 3 ^ 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]

/-- **The six-ray and the eight-ray shape of 054c are shapes of real rays** (found by num/shapes.py). -/
theorem shapes_real : (∃ x : Fin 6 → E, IsRays x ∧ Picture x Set.univ joinedPair id) ∧ ∃ x : Fin 8 → E, IsRays x ∧ Picture x Set.univ fork id :=
  ⟨⟨_, picture_int ![![1, -1, 0], ![1, 1, 0], ![1, 0, -1], ![1, 0, 1], ![0, 0, 1], ![0, 1, 0]] joinedPair (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
    ⟨_, picture_int ![![1, 0, 0], ![1, 1, 0], ![1, -2, 1], ![1, -1, 0], ![0, 1, 0], ![1, 0, -1], ![1, 1, 1], ![0, 0, 1]] fork (by decide +kernel) (by decide +kernel)
      (by decide +kernel)⟩⟩

/-- **The hypotheses can be met**: there is a critical system with at most 31 rays.  Every single ray of it gives a cut; if that has at most three right angles
it has exactly three, so the case "a ray" of `three_edges` is about something. -/
theorem system : ∃ (V : Type) (_ : Fintype V) (x : V → E), RayCritical x ∧ Fintype.card V ≤ 31 := by
  obtain ⟨V, i, x, h1, h2, -⟩ := OneCut.Examples.exists_critical
  exact ⟨V, i, x, h1, h2⟩

/-- **Being a critical Kochen-Specker system is needed**: two rays that are not at a right angle have an empty cut. -/
theorem critical_needed : ∃ x : Fin 2 → E, IsRays x ∧ (across x {0}).ncard = 0 := by
  have hr := ThreeTerminals.rays_int ![![1, 0, 0], ![1, 1, 0]] (by decide +kernel) (by decide +kernel)
  refine ⟨_, ⟨hr.ne_zero, hr.not_parallel⟩, ?_⟩
  rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  rintro ⟨a, b⟩ ⟨h1, h2, o⟩
  have e1 : a = 0 := h1
  have e2 : b = 1 := by have : b ≠ 0 := h2; omega
  subst e1 e2
  unfold Orth at o
  rw [ThreeTerminals.inner_ofInt] at o
  have : ThreeTerminals.dotZ (![![1, 0, 0], ![1, 1, 0]] (0 : Fin 2)) (![![1, 0, 0], ![1, 1, 0]] (1 : Fin 2)) = 1 := by decide +kernel
  rw [this] at o
  norm_num at o

/-- The two rows of the table exclude each other. -/
theorem not_both {V : Type} {x : V → E} {S : Set V} {p q : V} (h : IsClifton x S p q) : ¬IsImplies x S p q := fun h' => by
  have := h.card; have := h'.card; omega

end SmallCuts.Examples
