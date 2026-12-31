import BalancedCuts.Main
import OneCut.Examples

/-!
# Controls

* `cut_exists`: a Kochen–Specker system with at most 31 rays has balanced cuts; so `seven_across` speaks about something.
* `exception`: seventeen covered rays for which the exception of the four-mark theorem occurs.
* `equal_seventeen`: seventeen rays with two rays that are always equal (054e, section 3); so the number 17 in `EqualBits` is exact.
-/

open TriangleRules BowTies Interval
open scoped InnerProductSpace

namespace BalancedCuts.Examples

/-- **Balanced cuts exist.** -/
theorem cut_exists : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (x : V → E) (S : Finset V), IsKS x ∧ Fintype.card V ≤ 31 ∧ S.card ≤ 16 ∧ Sᶜ.card ≤ 16 := by
  classical
  obtain ⟨V, i, x, h, h31, -⟩ := OneCut.Examples.exists_critical
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (n := Fintype.card V / 2) (by rw [Finset.card_univ]; omega)
  have := Finset.card_add_card_compl S
  exact ⟨V, i, inferInstance, x, S, h.ks, h31, by omega, by omega⟩

/-! ### Whole-number rays -/

/-- The rays with whole-number coordinates `z`. -/
noncomputable def ray {n : ℕ} (z : Fin n → ℤ × ℤ × ℤ) : Fin n → E := fun i => toE (z i)

theorem orth_iff {n : ℕ} {z : Fin n → ℤ × ℤ × ℤ} {i j : Fin n} : Orth (ray z) i j ↔ dotZ (z i) (z j) = 0 := by
  rw [Orth, ray, ray, inner_toE]; exact Int.cast_eq_zero

theorem ray_rays {n : ℕ} {z : Fin n → ℤ × ℤ × ℤ} (h0 : ∀ i, dotZ (z i) (z i) ≠ 0) (h : ∀ i j, i ≠ j → dotZ (z i) (z j) ^ 2 < dotZ (z i) (z i) * dotZ (z j) (z j)) : IsRays (ray z) := by
  refine ⟨fun i e => h0 i (orth_iff.1 (by rw [Orth, e, inner_zero_left])), fun i j ij r e => ?_⟩
  have h3 := h i j ij
  have a : ((dotZ (z i) (z j) : ℤ) : ℝ) = r * dotZ (z i) (z i) := by
    rw [← inner_toE, ← inner_toE]; exact (congrArg (fun u => ⟪ray z i, u⟫_ℝ) e).trans (real_inner_smul_right _ _ _)
  have b : ((dotZ (z j) (z j) : ℤ) : ℝ) = r * (r * dotZ (z i) (z i)) := by
    rw [← inner_toE, ← inner_toE]
    refine (congrArg (fun u => ⟪u, u⟫_ℝ) e).trans ?_
    rw [real_inner_smul_left, real_inner_smul_right]; rfl
  have h3' : ((dotZ (z i) (z j) : ℤ) : ℝ) ^ 2 < dotZ (z i) (z i) * dotZ (z j) (z j) := by exact_mod_cast h3
  rw [a, b] at h3'
  linarith

/-! ### The exception of the four-mark theorem -/

/-- The thirteen rays of Yu and Oh and, for each body diagonal, one more ray. -/
def yo : Fin 17 → ℤ × ℤ × ℤ :=
  ![(1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 1), (0, 1, -1), (1, 0, 1), (1, 0, -1), (1, 1, 0), (1, -1, 0), (1, 1, 1), (-1, 1, 1), (1, -1, 1), (1, 1, -1), (-2, 1, 1), (2, 1, 1), (-2, -1, 1), (-2, 1, -1)]

theorem yo_rays : IsRays (ray yo) := ray_rays (by decide +kernel) (by decide +kernel)

/-- **The exception occurs**: seventeen covered rays, and the four body diagonals 9, 10, 11, 12 cannot each be selected exactly once by three KS colourings. -/
theorem exception : IsRays (ray yo) ∧ AllCovered (ray yo) Finset.univ ∧ BodyDiagonals (ray yo) Finset.univ {9, 10, 11, 12} ∧ ¬Thrice (ray yo) Finset.univ {9, 10, 11, 12} ∅ := by
  have hb : BodyDiagonals (ray yo) Finset.univ {9, 10, 11, 12} := by
    let f : Fin 13 → (Finset.univ : Finset (Fin 17)) := fun i => ⟨i.castLE (by norm_num), Finset.mem_univ _⟩
    refine ⟨_, _, ⟨f, .refl ℝ E, fun i => ⟨1, ?_⟩, rfl, rfl⟩, ?_⟩
    · have : yo (i.castLE (by norm_num)) = YuOh.cube i := by revert i; decide
      simp [f, only, ray, this]
    · ext v
      have : (∃ i : Fin 4, (YuOh.diag i).castLE (by norm_num) = v) ↔ v ∈ ({9, 10, 11, 12} : Finset (Fin 17)) := by revert v; decide +kernel
      rw [Finset.mem_coe, ← this]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩
  refine ⟨yo_rays, fun v _ => ?_, hb, not_thrice_of_diagonals yo_rays hb (by decide) rfl⟩
  have : ∀ v, ∃ a b, dotZ (yo v) (yo a) = 0 ∧ dotZ (yo v) (yo b) = 0 ∧ dotZ (yo a) (yo b) = 0 := by decide +kernel
  obtain ⟨a, b, h1, h2, h3⟩ := this v
  exact ⟨a, Finset.mem_univ _, b, Finset.mem_univ _, orth_iff.2 h1, orth_iff.2 h2, orth_iff.2 h3⟩

/-! ### Two rays that are always equal -/

/-- The seventeen rays of 054e, section 3. -/
def eqs : Fin 17 → ℤ × ℤ × ℤ :=
  ![(1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 1), (0, -1, 1), (1, 0, 1), (-1, 0, 1), (1, 2, 0), (-2, 1, 0), (1, 1, -1), (-2, 1, -1), (-1, -1, -1), (2, -1, -1), (1, -1, -1), (1, 2, -1), (-1, 1, -1), (-1, -2, -1)]

theorem eqs_rays : IsRays (ray eqs) := ray_rays (by decide +kernel) (by decide +kernel)

/-- **Two rays that are equal in every KS colouring of seventeen rays**: the rays 0 and 8, with squared cosine 4/5. -/
theorem equal_seventeen {c : Set (Fin 17)} (hc : IsColouring (ray eqs) (Finset.univ : Finset (Fin 17)) c) : (0 : Fin 17) ∈ c ↔ (8 : Fin 17) ∈ c := by
  have n : ∀ i j, dotZ (eqs i) (eqs j) = 0 → i ∈ c → j ∉ c := fun i j h hi hj => apart eqs_rays hc hi hj (orth_iff.2 h)
  have m : ∀ i j k, dotZ (eqs i) (eqs j) = 0 ∧ dotZ (eqs i) (eqs k) = 0 ∧ dotZ (eqs j) (eqs k) = 0 → i ∉ c → j ∉ c → k ∈ c := fun i j k h hi hj =>
    ((meet hc (Finset.mem_univ i) (Finset.mem_univ j) (Finset.mem_univ k) ⟨orth_iff.2 h.1, orth_iff.2 h.2.1, orth_iff.2 h.2.2⟩).resolve_left hi).resolve_left hj
  have a : (0 : Fin 17) ∈ c → (7 : Fin 17) ∉ c := fun h0 h7 => by
    have h9 := m 3 10 9 (by decide) (n 0 3 (by decide) h0) (n 7 10 (by decide) h7)
    have h11 := m 4 12 11 (by decide) (n 0 4 (by decide) h0) (n 7 12 (by decide) h7)
    exact n 0 1 (by decide) h0 (m 5 6 1 (by decide) (n 9 5 (by decide) h9) (n 11 6 (by decide) h11))
  have b : (8 : Fin 17) ∈ c → (1 : Fin 17) ∉ c := fun h8 h1 => by
    have h13 := m 5 14 13 (by decide) (n 1 5 (by decide) h1) (n 8 14 (by decide) h8)
    have h15 := m 6 16 15 (by decide) (n 1 6 (by decide) h1) (n 8 16 (by decide) h8)
    exact n 1 0 (by decide) h1 (m 3 4 0 (by decide) (n 15 3 (by decide) h15) (n 13 4 (by decide) h13))
  exact ⟨fun h => m 2 7 8 (by decide) (n 0 2 (by decide) h) (a h), fun h => m 1 2 0 (by decide) (b h) (n 8 2 (by decide) h)⟩

end BalancedCuts.Examples
