import FrameCubics.Main

/-! # Forcing a one (067j) -/

open scoped InnerProductSpace
open TriangleRules (E)

namespace FrameCubics

variable {V : Type*} {x : V → E} {T : Set (Finset V)}

/-- Without full rank there are three colourings without a common 1; each is a set of rays. -/
theorem three_colourings (H : ThreeSelections) (hB : Bases x T) (hr : ¬FullRank x T) :
    ∃ S : Fin 3 → Set E, (∀ i, IsColouring x T {v | x v ∈ S i}) ∧
      (∀ i, ∀ (r : ℝ) y, r ≠ 0 → (r • y ∈ S i ↔ y ∈ S i)) ∧ ∀ y, ∃ i, y ∉ S i := by
  by_contra hn
  refine hr (fullRank_of_no_cubic hB fun C hC hh hv => ?_)
  by_contra h0
  push Not at h0
  obtain ⟨S₁, S₂, S₃, h1, h2, h3, h⟩ := H C hC hh h0
  refine hn ⟨![S₁, S₂, S₃], fun i => ?_, fun i => ?_, fun y => ?_⟩
  · fin_cases i; exacts [h1.colouring hB hv, h2.colouring hB hv, h3.colouring hB hv]
  · fin_cases i; exacts [h1.ray, h2.ray, h3.ray]
  · by_contra hy
    push Not at hy
    exact h y ⟨hy 0, hy 1, hy 2⟩

/-- **067j, the reduction.**  If every nonzero harmonic cubic has three selections without a common
ray, then a family of listed bases, colourable or not, that forces some `v` to be 1 has full rank. -/
theorem forced_one (H : ThreeSelections) (hB : Bases x T) {v : V} (hv : ForcesOne x T v) : FullRank x T := by
  by_contra hr
  obtain ⟨S, h1, -, h⟩ := three_colourings H hB hr
  obtain ⟨i, hi⟩ := h (x v)
  exact hi (hv _ (h1 i))

/-- Three selections are stronger than one. -/
theorem ThreeSelections.one (H : ThreeSelections) : ZeroFramesColourable := fun C h1 h2 h3 => by
  obtain ⟨S, -, -, h, -⟩ := H C h1 h2 h3
  exact ⟨S, h⟩

open Classical in
/-- **Weights.**  Without full rank, for any nonnegative weights on finitely many rays some colouring
gives 0 to rays of at least one third of the total weight. -/
theorem third_omitted (H : ThreeSelections) (hB : Bases x T) (hr : ¬FullRank x T) (F : Finset V) (w : V → ℝ)
    (hw : ∀ v ∈ F, 0 ≤ w v) : ∃ c, IsColouring x T c ∧ (∑ v ∈ F, w v) / 3 ≤ ∑ v ∈ F with v ∉ c, w v := by
  obtain ⟨S, h1, -, h⟩ := three_colourings H hB hr
  by_contra hn
  push Not at hn
  have k : ∑ v ∈ F, w v ≤ ∑ i, ∑ v ∈ F with v ∉ {v | x v ∈ S i}, w v := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun v hv => ?_
    obtain ⟨i, hi⟩ := h (x v)
    have := Finset.single_le_sum (f := fun i => if v ∉ {v | x v ∈ S i} then w v else 0)
      (fun i _ => by split_ifs; exacts [le_rfl, hw v hv]) (Finset.mem_univ i)
    rwa [ite_eq_left (show v ∉ {v | x v ∈ S i} from hi)] at this
  rw [Fin.sum_univ_three] at k
  linarith [hn _ (h1 0), hn _ (h1 1), hn _ (h1 2)]

/-- **067j, third statement.**  In an uncolourable family let the rays perpendicular to `a` that occur
in a listed basis missing `a` all lie on one line.  Then the listed bases missing `a` alone have full
rank. -/
theorem bases_missing (H : ThreeSelections) (hB : Bases x T) (hU : Uncolourable x T) (a : V)
    (h1 : ∀ v w, Covered {t ∈ T | a ∉ t} v → Covered {t ∈ T | a ∉ t} w → ⟪x a, x v⟫_ℝ = 0 → ⟪x a, x w⟫_ℝ = 0 →
      ∃ r : ℝ, x w = r • x v) : FullRank x {t ∈ T | a ∉ t} := by
  by_contra hr
  have hB' : Bases x {t ∈ T | a ∉ t} := fun t ht => hB t ht.1
  obtain ⟨c, hc, hcn⟩ : ∃ c, IsColouring x {t ∈ T | a ∉ t} c ∧
      ∀ v, Covered {t ∈ T | a ∉ t} v → ⟪x a, x v⟫_ℝ = 0 → v ∉ c := by
    obtain ⟨S, k1, k2, k⟩ := three_colourings H hB' hr
    by_cases h : ∃ v, Covered {t ∈ T | a ∉ t} v ∧ ⟪x a, x v⟫_ℝ = 0
    · obtain ⟨v, cv, ov⟩ := h
      obtain ⟨i, hi⟩ := k (x v)
      refine ⟨_, k1 i, fun w cw ow hw => hi ?_⟩
      obtain ⟨r, e⟩ := h1 v w cv cw ov ow
      have r0 : r ≠ 0 := by
        rintro rfl
        obtain ⟨t, ht, hwt⟩ := cw
        exact (hB' t ht).2.1 w hwt (by rw [e, zero_smul])
      have hw : x w ∈ S i := hw
      rwa [e, k2 i r _ r0] at hw
    · exact ⟨_, k1 0, fun w cw ow => absurd ⟨w, cw, ow⟩ h⟩
  refine hU (insert a {v | v ∈ c ∧ ⟪x a, x v⟫_ℝ ≠ 0}) ⟨?_, fun t ht => ?_⟩
  · rintro v (rfl | ⟨hv, ov⟩) w (rfl | ⟨hw, ow⟩) vw
    · exact absurd rfl vw
    · exact ow
    · rw [real_inner_comm]; exact ov
    · exact hc.1 v hv w hw vw
  · by_cases hat : a ∈ t
    · exact ⟨a, hat, Set.mem_insert _ _⟩
    · obtain ⟨v, hv, hvc⟩ := hc.2 t ⟨ht, hat⟩
      exact ⟨v, hv, Set.mem_insert_of_mem _ ⟨hvc, fun o => hcn v ⟨t, ⟨ht, hat⟩, hv⟩ o hvc⟩⟩

/-- Zonal cubics satisfy the colouring statement of 067j; no hypothesis. -/
theorem zonal_three {C : E → E → E → ℝ} (hC : IsCubic C) (h0 : ∃ a b c, C a b c ≠ 0) {v : E} (hz : Zonal C v) :
    ∃ S₁ S₂ S₃, IsSelection C S₁ ∧ IsSelection C S₂ ∧ IsSelection C S₃ ∧ Coherent S₁ ∧ Coherent S₂ ∧
      Coherent S₃ ∧ ∀ y, ¬(y ∈ S₁ ∧ y ∈ S₂ ∧ y ∈ S₃) := by
  obtain ⟨S, S', h1, h2, h3, h4, h⟩ := zonal_selection hC h0 hz
  exact ⟨S, S', S, h1, h2, h1, h3, h4, h3, fun y hy => h y ⟨hy.1, hy.2.1⟩⟩

end FrameCubics
