import TypeCosts.Costs
import TypeCosts.RowsP
import TypeCosts.RowsJ
import TypeCosts.RowsK
import TypeCosts.RowsI
import TypeCosts.RowsG
import TenRequired.Main

/-!
# The table of 057c: the first row, the least costs, and the count of rays for the second identity
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace TypeCosts

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {u v : V}

/-- **First row**: a list without colourings has at least eleven bases (036, library `TenRequired`; no hypothesis left). -/
theorem none_eleven (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h : NoColours (orthGraph x) F) : 11 ≤ F.card := by
  refine TenRequired.eleven_required (orthGraph x) x F hx.ne_zero (fun _ _ k => k.2) hF fun c hc => ?_
  by_contra hcon
  push Not at hcon
  exact h c ⟨hc, hcon⟩

theorem HasType.forcesZero {G : SimpleGraph V} (h : HasType G F u u {(false, false)}) : ForcesZero G F u := by
  obtain ⟨c, hc, -⟩ := (h false false).2 (by decide)
  exact ⟨⟨c, hc⟩, h.zero (by decide) (by decide)⟩

/-- The rows of one ray: type `{0}` at one ray. -/
theorem zero_le_ten : 10 ∈ ZeroCosts := ⟨_, _, _, _, rowP10.isRays, rowP10.base, rowP10.type.forcesZero, rowP10.bases⟩

theorem none_thirteen : 13 ∈ OneOrNoneCosts := ⟨_, _, _, rowP13.isRays, rowP13.base, Or.inr fun c hc => by
  by_cases h1 : (0 : Fin 33) ∈ c <;> by_cases h2 : (1 : Fin 33) ∈ c
  · exact rowP13.type.not (p := true) (q := true) (by decide) ⟨c, hc, by simpa using h1, by simpa using h2⟩
  · exact rowP13.type.not (p := true) (q := false) (by decide) ⟨c, hc, by simpa using h1, by simpa using h2⟩
  · exact rowP13.type.not (p := false) (q := true) (by decide) ⟨c, hc, by simpa using h1, by simpa using h2⟩
  · exact rowP13.type.not (p := false) (q := false) (by decide) ⟨c, hc, by simpa using h1, by simpa using h2⟩, rowP13.bases⟩

/-- The least cost `Z` of a forced zero is 9 or 10. -/
theorem zero_cost {Z : ℕ} (h : IsLeast ZeroCosts Z) : Z = 9 ∨ Z = 10 := by
  classical
  have h1 := h.2 zero_le_ten
  obtain ⟨⟨V, x, F, u, hx, hF, hz, e⟩, -⟩ := h
  have := zero_nine hx hF hz.2
  omega

/-- `min(F, K)` is between 10 and 13. -/
theorem one_cost {m : ℕ} (h : IsLeast OneOrNoneCosts m) : 10 ≤ m ∧ m ≤ 13 := by
  refine ⟨?_, h.2 none_thirteen⟩
  obtain ⟨⟨V, x, F, hx, hF, ⟨u, hu⟩ | hn, rfl⟩, -⟩ := h
  · exact (one_ten hx hF hu).2.2.1
  · have := none_eleven hx hF hn; omega

/-- **The first identity for every way to forbid 0, 0** at two rays of a base of the list, also without any colouring: at least `Z + 1`. -/
theorem identity_one_any {Z : ℕ} (hZ : IsLeast ZeroCosts Z) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (huv : u ≠ v)
    (h : ¬Occurs (orthGraph x) F u v false false) (ht : ∃ t ∈ F, u ∈ t ∧ v ∈ t) : Z + 1 ≤ F.card := by
  by_cases hc : ∃ c, Colours (orthGraph x) F c
  · obtain ⟨z, hz, hle⟩ := zero_of_pair hx hF huv hc h ht
    have := hZ.2 hz; omega
  · have := none_eleven hx hF fun c k => hc ⟨c, k⟩
    have := zero_cost hZ
    omega

/-- **The count of rays for the second identity**: if a forced one needs `N + 1` rays (037b: 23), two rays at a right angle that are never 1,
for any list of bases, need `N` rays (22). -/
theorem zero_pair_rays {N : ℕ} (h : ForcedOneNeeds (N + 1)) [Fintype V] (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (huv : (orthGraph x).Adj u v)
    (h0 : ∀ c, Colours (orthGraph x) F c → u ∉ c ∧ v ∉ c) : N ≤ Fintype.card V := by
  classical
  obtain ⟨n, n0, nu, nv⟩ := exists_normal (hx.ne_zero u) (hx.not_parallel u v huv.ne)
  -- in a larger set of rays with a ray along `n`
  have main : ∀ (V' : Type) [Fintype V'] (x' : V' → E) (φ : V → V') (w : V'), Function.Injective φ → (∀ a, x' (φ a) = x a) → IsRays x' →
      (∃ r : ℝ, x' w = r • n) → N + 1 ≤ Fintype.card V' := by
    intro V' _ x' φ w hφ hx' hr ⟨r, hw⟩
    refine h V' x' (Finset.univ.filter fun t => IsBase x' t) w hr (fun t => by simp) fun c hc => ?_
    have o : ∀ a, ⟪n, x a⟫_ℝ = 0 → (orthGraph x').Adj w (φ a) := fun a ha => by
      have o : ⟪x' w, x' (φ a)⟫_ℝ = 0 := by rw [hw, hx', real_inner_smul_left, ha, mul_zero]
      exact ⟨by rintro rfl; exact hr.ne_zero _ (inner_self_eq_zero.1 o), o⟩
    have k := h0 _ (colours_down hφ hx' (F := F) ⟨hc.indep, fun t ht => hc.meets t (by simpa using base_lift hφ hx' hF t ht)⟩)
    have b : IsBase x' {w, φ u, φ v} := SimpleGraph.is3Clique_iff.2 ⟨_, _, _, o u nu, o v nv, (adj_lift hφ hx').2 huv, rfl⟩
    obtain ⟨z, hz, hzc⟩ := hc.meets _ (by simpa using b)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hzc
    · exact absurd hzc k.1
    · exact absurd hzc k.2
  by_cases hw : ∃ v, ∃ r : ℝ, x v = r • n
  · obtain ⟨w, r, e⟩ := hw
    have := main V x id w Function.injective_id (fun _ => rfl) hx ⟨r, e⟩
    omega
  · have := main (Option V) (more x n) some none (Option.some_injective _) (fun _ => rfl) (more_rays hx n0 hw) ⟨1, (one_smul _ _).symm⟩
    rw [Fintype.card_option] at this
    omega

end TypeCosts
