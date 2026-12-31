import SevenPairs.Main
import RealEmbeddings.Examples

/-! # Controls: the hypotheses can be met, and what fails without them -/

open scoped InnerProductSpace
open TriangleRules BowTies Exchange.Examples LinearRelations

namespace SevenPairs.Examples

/-- **Ray-critical systems exist** (a smallest one, at most 31 rays); so `any_nine` speaks about something.  No system with at most
thirty rays is known. -/
theorem critical_exists : ∃ (V : Type) (_ : Fintype V) (x : V → E), OneCut.RayCritical x ∧ Fintype.card V ≤ 31 := by
  obtain ⟨V, i, x, -, h, hn⟩ := RealEmbeddings.Examples.smallest_exists
  exact ⟨V, i, x, h, hn⟩

/-- **None of the three graphs is superfluous**: in each, among any six vertices two are joined. -/
theorem no_six : ∀ t ∈ graphs, ∀ s ∈ (List.range 14).sublistsLen 6, s.any fun a => s.any fun b => bit (row t a) b := by
  decide +kernel

/-! ### The process needs "ray-critical" -/

/-- The three axes. -/
noncomputable def axes (i : Fin 3) : E := vec (([(1, 0, 0), (0, 1, 0), (0, 0, 1)] : List (ℤ × ℤ × ℤ)).getD i (0, 0, 0))

theorem axes_orth : ∀ i j : Fin 3, i ≠ j → ⟪axes i, axes j⟫_ℝ = 0 := fun i j h => by
  rw [axes, axes, inner_vec, Int.cast_eq_zero]; revert i j; decide

/-- **Without "ray-critical" the theorem is false**: in a single base, one ray meets every base and the process stops at once, with a component of
two rays outside. -/
theorem needs_critical : MeetsBases axes {0} ∧ reached axes {0} = {0} := by
  refine ⟨fun a b c h1 h2 h3 => ?_, subset_antisymm (reached_least subset_rfl ?_) subset_reached⟩
  · have := h1.ne; have := h2.ne; have := h3.ne
    simp only [Set.mem_singleton_iff]; omega
  · rintro v a rfl b rfl hab; exact absurd rfl hab

/-! ### The hypotheses of `NoPlacement` -/

/-- The thirteen rays of Yu and Oh. -/
def yo : List (ℤ × ℤ × ℤ) :=
  [(1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 1), (0, 1, -1), (1, 0, 1), (1, 0, -1), (1, 1, 0), (1, -1, 0),
    (1, 1, 1), (-1, 1, 1), (1, -1, 1), (1, 1, -1)]

noncomputable def yoRay (i : Fin 13) : E := vec (yo.getD i (0, 0, 0))

theorem yo_orth (i j : Fin 13) : Orth yoRay i j ↔ dot (yo.getD i (0, 0, 0)) (yo.getD j (0, 0, 0)) = 0 := by
  rw [Orth, yoRay, yoRay, inner_vec, Int.cast_eq_zero]

/-- For each ray the set of the 1s of a colouring in which it is 1 (bits). -/
def yoCol : List ℕ :=
  [2 ^ 0 + 2 ^ 5 + 2 ^ 7, 2 ^ 1 + 2 ^ 3 + 2 ^ 7, 2 ^ 2 + 2 ^ 3 + 2 ^ 5, 2 ^ 1 + 2 ^ 3 + 2 ^ 7, 2 ^ 1 + 2 ^ 4 + 2 ^ 7, 2 ^ 0 + 2 ^ 5 + 2 ^ 7, 2 ^ 0 + 2 ^ 6 + 2 ^ 7,
    2 ^ 0 + 2 ^ 5 + 2 ^ 7, 2 ^ 0 + 2 ^ 5 + 2 ^ 8, 2 ^ 0 + 2 ^ 5 + 2 ^ 7 + 2 ^ 9, 2 ^ 0 + 2 ^ 6 + 2 ^ 8 + 2 ^ 10, 2 ^ 0 + 2 ^ 5 + 2 ^ 8 + 2 ^ 11, 2 ^ 0 + 2 ^ 6 + 2 ^ 7 + 2 ^ 12]

/-- **The hypotheses of `NoPlacement` can be met**: the thirteen rays of Yu and Oh, with four bases, each of them 1 in some colouring. -/
theorem noPlacement_applies : IsRays yoRay ∧ Fintype.card (Fin 13) ≤ 16 ∧ 4 ≤ baseCount yoRay ∧
    ∀ v, ∃ c, IsColouring yoRay Set.univ c ∧ v ∈ c := by
  classical
  refine ⟨?_, by simp, ?_, fun v => ⟨{i | (yoCol.getD v 0).testBit i = true}, ⟨fun _ _ => trivial, ?_, ?_⟩, ?_⟩⟩
  · have n0 : ∀ i : Fin 13, dot (yo.getD i (0, 0, 0)) (yo.getD i (0, 0, 0)) ≠ 0 := by decide +kernel
    have np : ∀ i j : Fin 13, i ≠ j → dot (yo.getD i (0, 0, 0)) (yo.getD j (0, 0, 0)) ^ 2 ≠
        dot (yo.getD i (0, 0, 0)) (yo.getD i (0, 0, 0)) * dot (yo.getD j (0, 0, 0)) (yo.getD j (0, 0, 0)) := by decide +kernel
    refine ⟨fun i h => n0 i ?_, fun i j hij r h => np i j hij ?_⟩
    · have : ⟪yoRay i, yoRay i⟫_ℝ = 0 := by rw [h]; simp
      rwa [yoRay, inner_vec, Int.cast_eq_zero] at this
    · have e1 : ⟪yoRay i, yoRay j⟫_ℝ = r * ⟪yoRay i, yoRay i⟫_ℝ := by rw [h, real_inner_smul_right]
      have e2 : ⟪yoRay j, yoRay j⟫_ℝ = r * (r * ⟪yoRay i, yoRay i⟫_ℝ) := by rw [h, real_inner_smul_right, real_inner_smul_left]
      simp only [yoRay, inner_vec] at e1 e2
      have : ((dot (yo.getD i (0, 0, 0)) (yo.getD j (0, 0, 0)) : ℤ) : ℝ) ^ 2 =
          (dot (yo.getD i (0, 0, 0)) (yo.getD i (0, 0, 0)) : ℤ) * (dot (yo.getD j (0, 0, 0)) (yo.getD j (0, 0, 0)) : ℤ) := by
        rw [e1, e2]; ring
      exact_mod_cast this
  · have adj : ∀ i j : Fin 13, (orthGraph yoRay).Adj i j ↔ i ≠ j ∧ dot (yo.getD i (0, 0, 0)) (yo.getD j (0, 0, 0)) = 0 :=
      fun i j => and_congr_right fun _ => yo_orth i j
    have sub : ({{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {2, 7, 8}} : Finset (Finset (Fin 13))) ⊆ (orthGraph yoRay).cliqueFinset 3 := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff]
      rcases ht with rfl | rfl | rfl | rfl
      exacts [⟨0, 1, 2, by rw [adj]; decide, by rw [adj]; decide, by rw [adj]; decide, rfl⟩,
        ⟨0, 3, 4, by rw [adj]; decide, by rw [adj]; decide, by rw [adj]; decide, rfl⟩,
        ⟨1, 5, 6, by rw [adj]; decide, by rw [adj]; decide, by rw [adj]; decide, rfl⟩,
        ⟨2, 7, 8, by rw [adj]; decide, by rw [adj]; decide, by rw [adj]; decide, rfl⟩]
    rw [baseCount_eq]
    exact (show 4 = _ by decide +kernel).le.trans (Finset.card_le_card sub)
  · have : ∀ v i j : Fin 13, (yoCol.getD v 0).testBit i = true → (yoCol.getD v 0).testBit j = true → i ≠ j →
        dot (yo.getD i (0, 0, 0)) (yo.getD j (0, 0, 0)) ≠ 0 := by decide +kernel
    exact fun i hi j hj hij o => this v i j hi hj hij ((yo_orth i j).1 o)
  · have : ∀ v a b c : Fin 13, dot (yo.getD a (0, 0, 0)) (yo.getD b (0, 0, 0)) = 0 → dot (yo.getD a (0, 0, 0)) (yo.getD c (0, 0, 0)) = 0 →
        dot (yo.getD b (0, 0, 0)) (yo.getD c (0, 0, 0)) = 0 →
        (yoCol.getD v 0).testBit a = true ∨ (yoCol.getD v 0).testBit b = true ∨ (yoCol.getD v 0).testBit c = true := by decide +kernel
    intro T hT _
    rcases this v (T 0) (T 1) (T 2) ((yo_orth _ _).1 (hT 0 1 (by decide))) ((yo_orth _ _).1 (hT 0 2 (by decide)))
      ((yo_orth _ _).1 (hT 1 2 (by decide))) with h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  · show (yoCol.getD v 0).testBit v = true
    revert v; decide +kernel

/-- **The conditions in `NoPlacement` are needed**: the 31 rays of Conway and Kochen have no colouring at all, and contain five terminals with
the first pattern (five rays, no two at a right angle). -/
theorem bound_needed : ∃ P ∈ patterns, Placed ck P := by
  refine ⟨_, List.mem_cons_self, ![0, 1, 2, 5, 8], ?_, fun i j hij _ h => ?_, fun i j _ ⟨c, hc, _⟩ => ?_⟩
  · decide +kernel
  · have : ∀ i j : Fin 5, i ≠ j → dot (z ((![0, 1, 2, 5, 8] : Fin 5 → Fin 31) i)) (z ((![0, 1, 2, 5, 8] : Fin 5 → Fin 31) j)) ≠ 0 := by decide +kernel
    exact this i j hij (ck_orth.1 h)
  · obtain ⟨u, v, w, -, -, -, h1, h2, h3, nu, nv, nw⟩ := ck_isKS.uncolourable c fun v hv w hw h => hc.not_orth v hv w hw h
    obtain ⟨k, hk⟩ := hc.meets ![u, v, w] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | exact h1
        | exact h2
        | exact h3
        | exact (real_inner_comm _ _).trans h1
        | exact (real_inner_comm _ _).trans h2
        | exact (real_inner_comm _ _).trans h3) fun _ => trivial
    fin_cases k
    exacts [absurd hk nu, absurd hk nv, absurd hk nw]

end SevenPairs.Examples
