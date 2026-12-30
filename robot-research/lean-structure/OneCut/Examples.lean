import OneCut.Main
import Exchange.Examples
import FlatFits.Generic
import ForcedOne.Examples

/-! # Controls -/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace OneCut.Examples

/-! ### The hypotheses can be met -/

/-- **There is a ray-critical system with at most 31 rays**: a smallest one, by the 31 rays of Conway and Kochen.
So `connected_41` and `connected_31` speak about something (their hypotheses `ZeroNeeds 20` and `OneNeeds 23` are
results of searches; `from_one_search` needs one search only). -/
theorem exists_critical : ∃ (V : Type) (_ : Fintype V) (x : V → E), RayCritical x ∧ Fintype.card V ≤ 31 ∧
    ∀ v, (without x v).Connected := by
  have h31 : HasKS 31 := ⟨Fin 31, inferInstance, _, by simp, Exchange.Examples.ck_isKS⟩
  obtain ⟨n, hn, hmin⟩ : ∃ n, HasKS n ∧ ∀ m < n, ¬HasKS m := by
    classical
    exact ⟨Nat.find ⟨31, h31⟩, Nat.find_spec ⟨31, h31⟩, fun m hm => Nat.find_min ⟨31, h31⟩ hm⟩
  have hle : n ≤ 31 := by
    by_contra h
    exact hmin 31 (by omega) h31
  obtain ⟨W, i, y, hc, hy⟩ := hn
  subst hc
  exact ⟨W, i, y, rayCritical_of_smallest ⟨hy, hmin⟩, hle, connected_of_smallest ⟨hy, hmin⟩⟩

/-! ### Without "critical" the statement is false -/

/-- **A system with 32 rays in which deleting a ray leaves a graph that is not connected**: 31 rays and one ray at a
right angle to none of them.  So "every ray is needed" cannot be left out. -/
theorem critical_needed : ∃ x : Option (Fin 31) → E, IsKS x ∧ ∀ v ≠ none, ¬(without x v).Connected := by
  obtain ⟨y, hk⟩ : ∃ y : Fin 31 → E, IsKS y := ⟨_, Exchange.Examples.ck_isKS⟩
  obtain ⟨a, a0, ha⟩ := FlatFits.exists_generic (Set.range y) (Set.finite_range y)
    (by rintro _ ⟨i, rfl⟩; exact hk.ne_zero i)
  let x : Option (Fin 31) → E := fun o => o.elim a y
  refine ⟨x, ⟨fun o => ?_, fun o o' hne r => ?_, fun c hc => ?_⟩, fun v hv h => ?_⟩
  · cases o
    exacts [a0, hk.ne_zero _]
  · cases o <;> cases o'
    · exact absurd rfl hne
    · exact (ha _ ⟨_, rfl⟩).2 r
    · rename_i j
      intro e
      have e : a = r • y j := e
      have r0 : r ≠ 0 := by rintro rfl; exact a0 (by rw [e, zero_smul])
      exact (ha _ ⟨j, rfl⟩).2 r⁻¹ (by rw [e, smul_smul, inv_mul_cancel₀ r0, one_smul])
    · exact hk.not_parallel _ _ (fun e => hne (congrArg some e)) r
  · obtain ⟨u, v, w, h1, h2, h3, h⟩ := hk.uncolourable (some ⁻¹' c) fun v hv w hw hvw =>
      hc (some v) hv (some w) hw (by simpa using hvw)
    exact ⟨some u, some v, some w, by simpa using h1, by simpa using h2, by simpa using h3, h⟩
  · obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 hv
    obtain ⟨j, hj⟩ : ∃ j : Fin 31, j ≠ i := exists_ne i
    have hj' : (some j : Option (Fin 31)) ≠ some i := by simpa using hj
    have : Nontrivial {w : Option (Fin 31) // w ≠ some i} :=
      ⟨⟨none, by simp⟩, ⟨some j, hj'⟩, by simp⟩
    obtain ⟨⟨w, hw⟩, hw1, hw2⟩ := h.preconnected.exists_adj_of_nontrivial ⟨none, by simp⟩
    cases w with
    | none => exact hw1 rfl
    | some k => exact (ha _ ⟨k, rfl⟩).1 hw2

/-! ### Item 4 is sharp: ten rays with "10 is forbidden" -/

/-- The ten rays in whole numbers: 0 is the ray `u`, 9 the ray `w`. -/
def ten : Fin 10 → Fin 3 → ℤ :=
  ![![1, 1, 1], ![1, -1, 0], ![1, 0, -1], ![0, 0, 1], ![0, 1, 0], ![1, 1, 0], ![1, 0, 1], ![-1, 1, 1], ![0, 1, -1], ![2, 1, 1]]

/-- The same in Euclidean space. -/
noncomputable def tenE (i : Fin 10) : E := !₂[(ten i 0 : ℝ), (ten i 1 : ℝ), (ten i 2 : ℝ)]

theorem tenE_inner (i j : Fin 10) : ⟪tenE i, tenE j⟫_ℝ =
    ((ten i 0 * ten j 0 + ten i 1 * ten j 1 + ten i 2 * ten j 2 : ℤ) : ℝ) := by
  rw [inner_coord]; simp [tenE]

theorem ten_orth {i j : Fin 10} (h : ten i 0 * ten j 0 + ten i 1 * ten j 1 + ten i 2 * ten j 2 = 0) :
    Orth tenE i j := by rw [Orth, tenE_inner, h]; simp

theorem ten_rays : IsRays tenE := by
  constructor
  · intro i h
    have h1 := congrArg (fun z : E => ⟪z, z⟫_ℝ) h
    simp only [tenE_inner, inner_zero_left] at h1
    have h2 : ∀ i : Fin 10, ten i 0 * ten i 0 + ten i 1 * ten i 1 + ten i 2 * ten i 2 ≠ 0 := by decide
    exact h2 i (by exact_mod_cast h1)
  · intro i j hij r h
    have e0 : (ten j 0 : ℝ) = r * ten i 0 := by simpa [tenE] using congrArg (fun z : E => z 0) h
    have e1 : (ten j 1 : ℝ) = r * ten i 1 := by simpa [tenE] using congrArg (fun z : E => z 1) h
    have e2 : (ten j 2 : ℝ) = r * ten i 2 := by simpa [tenE] using congrArg (fun z : E => z 2) h
    have m : ∀ i j : Fin 10, i ≠ j → ten i 0 * ten j 1 ≠ ten i 1 * ten j 0 ∨ ten i 0 * ten j 2 ≠ ten i 2 * ten j 0 ∨
        ten i 1 * ten j 2 ≠ ten i 2 * ten j 1 := by decide
    rcases m i j hij with k | k | k
    · exact k (by exact_mod_cast (by rw [e0, e1]; ring : (ten i 0 : ℝ) * ten j 1 = ten i 1 * ten j 0))
    · exact k (by exact_mod_cast (by rw [e0, e2]; ring : (ten i 0 : ℝ) * ten j 2 = ten i 2 * ten j 0))
    · exact k (by exact_mod_cast (by rw [e1, e2]; ring : (ten i 1 : ℝ) * ten j 2 = ten i 2 * ten j 1))

theorem ten_forbids : ForbidsOneZero tenE 0 9 := by
  intro c hc h0
  have no : ∀ i j : Fin 10, i ≠ j → ten i 0 * ten j 0 + ten i 1 * ten j 1 + ten i 2 * ten j 2 = 0 → i ∈ c → j ∉ c :=
    fun i j hij h hi hj => hc.not_orth i hi j hj hij (ten_orth h)
  have base : ∀ i j k : Fin 10, ten i 0 * ten j 0 + ten i 1 * ten j 1 + ten i 2 * ten j 2 = 0 →
      ten i 0 * ten k 0 + ten i 1 * ten k 1 + ten i 2 * ten k 2 = 0 →
      ten j 0 * ten k 0 + ten j 1 * ten k 1 + ten j 2 * ten k 2 = 0 → i ∈ c ∨ j ∈ c ∨ k ∈ c := by
    intro i j k h1 h2 h3
    obtain ⟨l, hl⟩ := hc.meets ![i, j, k] (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | skip
      exacts [ten_orth h1, ten_orth h2, sym0 (ten_orth h1), ten_orth h3, sym0 (ten_orth h2), sym0 (ten_orth h3)])
      fun _ => trivial
    fin_cases l
    exacts [Or.inl hl, Or.inr (Or.inl hl), Or.inr (Or.inr hl)]
  have n1 := no 0 1 (by decide) (by decide) h0
  have n2 := no 0 2 (by decide) (by decide) h0
  have n8 := no 0 8 (by decide) (by decide) h0
  have b1 := base 1 3 5 (by decide) (by decide) (by decide)
  have b2 := base 2 4 6 (by decide) (by decide) (by decide)
  have b3 := base 8 7 9 (by decide) (by decide) (by decide)
  have a1 := no 3 4 (by decide) (by decide)
  have a2 := no 5 7 (by decide) (by decide)
  have a3 := no 6 7 (by decide) (by decide)
  tauto

/-- **Ten rays can forbid 10**, so `OneZeroNeeds 10` cannot be improved. -/
theorem not_oneZeroNeeds_11 : ¬OneZeroNeeds 11 := fun h => by
  have := h (Fin 10) tenE 0 9 ten_rays (by decide) ten_forbids
  simp at this

/-- Forbidding 00 is possible with 31 rays (no colouring at all), so `ZeroZeroNeeds N` is false from 32 on. -/
theorem not_zeroZeroNeeds_32 : ¬ZeroZeroNeeds 32 := by
  intro h
  have hk := Exchange.Examples.ck_isKS
  have := h (Fin 31) _ 0 1 hk.isRays (by decide) fun c hc => absurd ⟨c, hc⟩ (isKS_iff.1 hk).2
  simp at this

/-- The graph statement needs "no four-cycle": it fails for the complete graph on four points. -/
theorem noSquare_needed : ¬∃ S : Set (Fin 4), (∀ a ∈ S, ∀ b ∈ S, ¬(⊤ : SimpleGraph (Fin 4)).Adj a b) ∧
    (∀ q, Tri (⊤ : SimpleGraph (Fin 4)) q → ∃ a ∈ q, a ∈ S) ∧ (0 : Fin 4) ∈ S ∧ (1 : Fin 4) ∉ S := by
  rintro ⟨S, h1, h2, h0, -⟩
  obtain ⟨a, ha, haS⟩ := h2 {1, 2, 3} (SimpleGraph.is3Clique_iff.2 ⟨1, 2, 3, by simp, by simp, by simp, rfl⟩)
  refine h1 0 h0 a haS ?_
  rw [SimpleGraph.top_adj]
  rintro rfl
  simp at ha

end OneCut.Examples
