import LoopSeries.Expand

/-!
# The exact formula and the coefficients at an open ray
-/

open Finset

namespace LoopSeries

variable {V ι : Type} [Fintype V] [Fintype ι]

theorem rayFactor_zero (q : ℝ) : rayFactor q 0 = 1 := by simp [rayFactor]

theorem mem_sitesAt {M : Family V ι} {S : Finset ι} {x : V} {F : ι} : F ∈ sitesAt M S x ↔ F ∈ S ∧ x ∈ M.rays F := by
  classical
  simp [sitesAt]

theorem mem_subgraphs {M : Family V ι} {S : Finset ι} {U : Finset V} {L : V → Finset ι} :
    L ∈ subgraphs M S U ↔ ∀ x, (x ∉ U → L x = ∅) ∧ ∀ F ∈ L x, F ∈ S ∧ x ∈ M.rays F := by
  classical
  unfold subgraphs
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun x => ?_
  by_cases h : x ∈ U
  · rw [if_pos h, mem_powerset]
    exact ⟨fun hs => ⟨fun h' => absurd h h', fun F hF => mem_sitesAt.1 (hs hF)⟩, fun hs F hF => mem_sitesAt.2 (hs.2 F hF)⟩
  · rw [if_neg h, mem_singleton]
    exact ⟨fun e => ⟨fun _ => e, by simp [e]⟩, fun e => e.1 h⟩

/-- **083 (1), the exact formula**, for the sites `S` and the glued rays `U`; `p` need not be admissible. -/
theorem exact_formula (M : Family V ι) (p : V → ℝ) (S : Finset ι) (U : Finset V) (h0 : ∀ x ∈ U, p x ≠ 0) (h1 : ∀ x ∈ U, p x ≠ 1) :
    Z M p S U = ∑ L ∈ subgraphs M S U, weight p L := by
  classical
  have e : ∀ ω : ι → Option V, ∏ x ∈ U, glue M p S x ω
      = ∏ x, ∑ J ∈ (if x ∈ U then (sitesAt M S x).powerset else {∅}), rayFactor (p x) J.card * ∏ F ∈ J, cbit p ω x F := by
    intro ω
    rw [← prod_subset (subset_univ U)]
    · refine prod_congr rfl fun x hx => ?_
      rw [if_pos hx, glue_eq M p S x ω (h0 x hx) (h1 x hx)]
    · intro x _ hx
      simp [hx, rayFactor_zero]
  unfold Z
  simp_rw [e]
  rw [expand]
  · unfold subgraphs weight
    refine sum_congr (by congr) fun L _ => rfl
  · intro x J hJ F hF
    split_ifs at hJ with hx
    · exact ⟨(mem_sitesAt.1 (mem_powerset.1 hJ hF)).2, h0 x hx⟩
    · rw [mem_singleton.1 hJ] at hF; simp at hF

open Classical in
/-- **083b, section 1**: the coefficient at an open ray `a` is a mean of centred bits, before normalisation. -/
theorem coefficient_eq (M : Family V ι) (p : V → ℝ) (U : Finset V) (h0 : ∀ x ∈ U, p x ≠ 0) (h1 : ∀ x ∈ U, p x ≠ 1)
    {a : V} (ha : a ∈ U) (J : Finset ι) (hJ : ∀ F ∈ J, a ∈ M.rays F) :
    coefficient M p U a J = mean M p fun ω => (∏ x ∈ U.erase a, glue M p univ x ω) * ∏ F ∈ J, cbit p ω a F := by
  classical
  let R : V → Finset (Finset ι) := fun x => if x = a then {J} else if x ∈ U then (sitesAt M univ x).powerset else {∅}
  let t : V → Finset ι → ℝ := fun x K => if x = a then 1 else rayFactor (p x) K.card
  have e : ∀ ω : ι → Option V, (∏ x ∈ U.erase a, glue M p univ x ω) * ∏ F ∈ J, cbit p ω a F
      = ∏ x, ∑ K ∈ R x, t x K * ∏ F ∈ K, cbit p ω x F := by
    intro ω
    rw [← mul_prod_erase univ _ (mem_univ a), mul_comm]
    congr 1
    · simp [R, t]
    · refine prod_subset_one_on_sdiff (erase_subset_erase _ (subset_univ U)) (fun x hx => ?_) (fun x hx => ?_)
      · have hxa : x ≠ a := ne_of_mem_erase (mem_sdiff.1 hx).1
        have hxU : x ∉ U := fun h => (mem_sdiff.1 hx).2 (mem_erase.2 ⟨hxa, h⟩)
        simp [R, t, hxa, hxU, rayFactor_zero]
      · obtain ⟨hxa, hxU⟩ := mem_erase.1 hx
        simp only [R, t, if_neg hxa, if_pos hxU]
        exact glue_eq M p univ x ω (h0 x hxU) (h1 x hxU)
  simp_rw [e]
  rw [expand]
  · unfold coefficient
    refine sum_congr ?_ fun L _ => ?_
    · ext L
      rw [mem_filter, mem_subgraphs, Fintype.mem_piFinset]
      constructor
      · rintro ⟨h, hL⟩ x
        by_cases hxa : x = a
        · subst hxa; simp [R, hL]
        · by_cases hxU : x ∈ U
          · simp only [R, if_neg hxa, if_pos hxU, mem_powerset]
            exact fun F hF => mem_sitesAt.2 ((h x).2 F hF)
          · simp [R, hxa, hxU, (h x).1 hxU]
      · intro h
        have hL : L a = J := by simpa [R] using h a
        refine ⟨fun x => ?_, hL⟩
        have hx := h x
        by_cases hxa : x = a
        · subst hxa
          exact ⟨fun h' => absurd ha h', fun F hF => ⟨mem_univ _, hJ F (hL ▸ hF)⟩⟩
        · by_cases hxU : x ∈ U
          · simp only [R, if_neg hxa, if_pos hxU, mem_powerset] at hx
            exact ⟨fun h' => absurd hxU h', fun F hF => mem_sitesAt.1 (hx hF)⟩
          · simp only [R, if_neg hxa, if_neg hxU, mem_singleton] at hx
            exact ⟨fun _ => hx, by simp [hx]⟩
    · rw [← mul_prod_erase univ (fun x => t x (L x)) (mem_univ a)]
      simp only [t, if_true, one_mul]
      congr 1
      exact prod_congr rfl fun x hx => by rw [if_neg (ne_of_mem_erase hx)]
  · intro x K hK F hF
    by_cases hxa : x = a
    · subst hxa
      simp only [R, if_true, mem_singleton] at hK
      exact ⟨hJ F (hK ▸ hF), h0 _ ha⟩
    · by_cases hxU : x ∈ U
      · simp only [R, if_neg hxa, if_pos hxU, mem_powerset] at hK
        exact ⟨(mem_sitesAt.1 (hK hF)).2, h0 x hxU⟩
      · simp only [R, if_neg hxa, if_neg hxU, mem_singleton] at hK
        rw [hK] at hF; simp at hF

/-- The sum over the subgraphs with exactly `J` at `a` is the coefficient times the factor of `a`. -/
theorem sumAt_eq (M : Family V ι) (p : V → ℝ) (U : Finset V) (a : V) (J : Finset ι) :
    sumAt M p U a J = rayFactor (p a) J.card * coefficient M p U a J := by
  classical
  unfold sumAt coefficient
  rw [mul_sum]
  refine sum_congr rfl fun L hL => ?_
  rw [weight, ← mul_prod_erase univ _ (mem_univ a), (mem_filter.1 hL).2]; ring

end LoopSeries
