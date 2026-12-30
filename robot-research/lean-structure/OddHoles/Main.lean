import OddHoles.Count
import OddHoles.Few
import OddHoles.Levy

/-!
# Main theorems (math-model 052)

`HolesDecide (orthGraph x)`: every set of the rays without an odd hole induces a perfect graph.  The text takes this from the strong
perfect graph theorem.  Here: `decide_spg` from `StrongPerfectGraph` (named hypothesis), `decide_three` from the much smaller
`ThreeColour` (named hypothesis), and **`decide_small` without any hypothesis for at most 30 rays, or at most 30 orthogonal triples, or if no ray is in more than two
orthogonal triples** (`Small x`).
`Levy` (named hypothesis: the isoperimetric inequality on the sphere) is used in `eleven` only.
`T` is a finite list of bases without a colouring:
every set of rays without a right angle misses a member of `T`.  `V` may contain further rays, and orthogonal
triples that are not in `T`.
-/

open Classical TriangleRules StarBases MeasureTheory
open scoped InnerProductSpace

namespace OddHoles
variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)}

/-- From the strong perfect graph theorem. -/
theorem decide_spg (spg : StrongPerfectGraph) (hx : BowTies.IsRays x) : HolesDecide (orthGraph x) :=
  holesDecide_three (threeColour_of_spg spg) (noFourCycle hx)

/-- From its small case. -/
theorem decide_three (h3 : ThreeColour) (hx : BowTies.IsRays x) : HolesDecide (orthGraph x) := holesDecide_three h3 (noFourCycle hx)

/-- At most 30 rays, or at most 30 orthogonal triples, or no ray in more than two orthogonal triples.  All triples count, listed in `T`
or not. -/
def Small (x : V → E) : Prop :=
  Fintype.card V ≤ 30 ∨ ((orthGraph x).cliqueFinset 3).card ≤ 30 ∨ ∀ v, mult ((orthGraph x).cliqueFinset 3) v ≤ 2

/-- **Without any hypothesis from graph theory** for small systems. -/
theorem decide_small (hx : BowTies.IsRays x) (h : Small x) : HolesDecide (orthGraph x) := by
  rcases h with h | h | h
  · exact holesDecide_slim (slim_of_few (noFourCycle hx) (.inl h))
  · exact holesDecide_slim (slim_of_few (noFourCycle hx) (.inr h))
  · exact holesDecide_slim (slim_of_flat h)

/-- **Inequality (1)**, as a quadratic form: `∑_{v ∈ S} r(v) v vᵀ ⪰ I` (unit vectors) for every set `S` that meets all odd holes. -/
theorem hitting_form (hd : HolesDecide (orthGraph x)) (hx : BowTies.IsRays x) (hT : Turns.Bases x T) (unc : GraphUncolourable (orthGraph x) T)
    (S : Finset V) (hS : ∀ C, IsOddHole (orthGraph x) C → ∃ v ∈ C, v ∈ S) (p : E) :
    ‖p‖ ^ 2 ≤ ∑ v ∈ S, (mult T v : ℝ) * (⟪p, x v⟫_ℝ ^ 2 / ‖x v‖ ^ 2) := by
  by_cases hp : p = 0
  · simp [hp]
  · have h := mul_le_mul_of_nonneg_left (hitting hd hx hT unc S hS hp) (sq_nonneg ‖p‖)
    rw [mul_one, Finset.mul_sum] at h
    refine h.trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_))
    have := norm_ne_zero_iff.2 hp
    have := norm_ne_zero_iff.2 (hx.ne_zero v)
    unfold cosSq; field_simp

/-- **A disjoint odd hole**: if the inequality fails on an odd hole `C` for some direction, another odd hole is disjoint from `C`. -/
theorem disjoint_hole (hd : HolesDecide (orthGraph x)) (hx : BowTies.IsRays x) (hT : Turns.Bases x T) (unc : GraphUncolourable (orthGraph x) T)
    {C : Finset V} {p : E} (hp : ∑ v ∈ C, (mult T v : ℝ) * (⟪p, x v⟫_ℝ ^ 2 / ‖x v‖ ^ 2) < ‖p‖ ^ 2) :
    ∃ C', IsOddHole (orthGraph x) C' ∧ Disjoint C' C := by
  by_contra hn
  push Not at hn
  exact absurd (hitting_form hd hx hT unc C (fun C' h => Finset.not_disjoint_iff.1 (hn C' h)) p) (not_le.2 hp)

/-- From a sum of largest multiplicities to a number of odd holes. -/
theorem count_of_sum {m n : ℕ} (hm : ∀ v, mult T v ≤ m) (h : n ≤ ∑ C ∈ oddHoles x, C.sup (mult T)) : n ≤ (oddHoles x).card * m :=
  h.trans ((Finset.sum_le_card_nsmul _ _ m fun _ _ => Finset.sup_le fun v _ => hm v).trans (by simp))

/-- **Bound (2) of 052**, with Lévy's isoperimetric inequality as a named hypothesis: the sum is at least `6 + 3√2`, so at least 11; at least
11, 6, 4 odd holes if no ray is in more than 1, 2, 3 bases. -/
theorem eleven (hd : HolesDecide (orthGraph x)) (L : Levy) (hx : BowTies.IsRays x) (hT : Turns.Bases x T)
    (unc : GraphUncolourable (orthGraph x) T) :
    6 + 3 * √2 ≤ ((∑ C ∈ oddHoles x, C.sup (mult T) : ℕ) : ℝ) ∧ 11 ≤ ∑ C ∈ oddHoles x, C.sup (mult T) ∧
    ((∀ v, mult T v ≤ 1) → 11 ≤ (oddHoles x).card) ∧ ((∀ v, mult T v ≤ 2) → 6 ≤ (oddHoles x).card) ∧
    ((∀ v, mult T v ≤ 3) → 4 ≤ (oddHoles x).card) := by
  have h := sum_mean hd (holeMean_levy L) hx hT unc
  have s2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have s0 := Real.sqrt_nonneg 2
  have s1 : 1.4 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have e : 6 + 3 * √2 ≤ ((∑ C ∈ oddHoles x, C.sup (mult T) : ℕ) : ℝ) := by nlinarith
  have e' : 11 ≤ ∑ C ∈ oddHoles x, C.sup (mult T) := by
    have : (10 : ℝ) < ((∑ C ∈ oddHoles x, C.sup (mult T) : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨e, e', fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> have := count_of_sum h e' <;> omega

/-- **A slightly weaker bound without an isoperimetric inequality**: the sum is at least 9; at least 9, 5, 3 odd holes if no ray is in
more than 1, 2, 3 bases. -/
theorem nine (hd : HolesDecide (orthGraph x)) (hx : BowTies.IsRays x) (hT : Turns.Bases x T) (unc : GraphUncolourable (orthGraph x) T) :
    9 ≤ ∑ C ∈ oddHoles x, C.sup (mult T) ∧ ((∀ v, mult T v ≤ 1) → 9 ≤ (oddHoles x).card) ∧
    ((∀ v, mult T v ≤ 2) → 5 ≤ (oddHoles x).card) ∧ ((∀ v, mult T v ≤ 3) → 3 ≤ (oddHoles x).card) := by
  have h := sum_mean hd holeMean_two hx hT unc
  have b : 1 / 3 - 2 / (3 * Real.pi) < 1 / 8 := by
    have h1 := Real.pi_lt_d2
    have h2 := Real.pi_pos
    have : 5 / 24 < 2 / (3 * Real.pi) := by rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  have e' : 9 ≤ ∑ C ∈ oddHoles x, C.sup (mult T) := by
    have : (8 : ℝ) < ((∑ C ∈ oddHoles x, C.sup (mult T) : ℕ) : ℝ) := by
      by_contra hn
      push Not at hn
      have : (0:ℝ) ≤ ((∑ C ∈ oddHoles x, C.sup (mult T) : ℕ) : ℝ) := Nat.cast_nonneg _
      have h8 := mul_le_mul_of_nonneg_right b.le this
      have := mul_lt_mul_of_pos_right b (show 0 < ((∑ C ∈ oddHoles x, C.sup (mult T) : ℕ) : ℝ) by linarith)
      linarith
    exact_mod_cast this
  refine ⟨e', fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> have := count_of_sum h e' <;> omega

/-- **At a ray `v`** (section 4): with `F` the bases that miss `v`, some component of the rays not orthogonal to `v` is
contradictory, and the largest context counts on its odd holes sum to at least 3. -/
theorem at_ray (hd : HolesDecide (orthGraph x)) (hx : BowTies.IsRays x) (hT : Turns.Bases x T) (unc : GraphUncolourable (orthGraph x) T) (v : V) :
    ∃ K : Component x v, Contradictory {t ∈ T | v ∉ t} K ∧ 3 ≤ ∑ C ∈ holesIn x (part K), C.sup (mult (contexts {t ∈ T | v ∉ t} K)) := by
  have hF : Turns.Bases x {t ∈ T | v ∉ t} := fun t ht => hT t (Finset.mem_filter.1 ht).1
  have hv : ∀ t ∈ ({t ∈ T | v ∉ t} : Finset _), v ∉ t := fun t ht => (Finset.mem_filter.1 ht).2
  obtain ⟨K, hK⟩ := exists_contradictory hx hF hv (fun A hA hvA => by
    obtain ⟨t, ht, h⟩ := unc_finset unc hA
    exact ⟨t, Finset.mem_filter.2 ⟨ht, fun hvt => h v hvt hvA⟩, h⟩)
  exact ⟨K, hK, component_three hd hx hF hv hK⟩

/-- **After the deletion of any ray and all rays orthogonal to it** at least two odd holes survive if no ray is in more than two bases,
at least three if the bases are disjoint. -/
theorem after_deletion (hd : HolesDecide (orthGraph x)) (hx : BowTies.IsRays x) (hT : Turns.Bases x T) (unc : GraphUncolourable (orthGraph x) T) (v : V) :
    ((∀ u, mult T u ≤ 2) → 2 ≤ (holesIn x (away x v)).card) ∧ ((∀ u, mult T u ≤ 1) → 3 ≤ (holesIn x (away x v)).card) := by
  obtain ⟨K, -, h⟩ := at_ray hd hx hT unc v
  have le : ∀ u, mult (contexts {t ∈ T | v ∉ t} K) u ≤ mult T u := fun u =>
    Finset.card_le_card (Finset.filter_subset_filter _ ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
  have sub : (holesIn x (part K)).card ≤ (holesIn x (away x v)).card := Finset.card_le_card fun C hC => by
    simp only [holesIn, Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
    exact ⟨hC.1, fun u hu => part_away (hC.2 hu)⟩
  have key : ∀ m, (∀ u, mult T u ≤ m) → 3 ≤ (holesIn x (part K)).card * m := fun m hm =>
    h.trans ((Finset.sum_le_card_nsmul _ _ m fun _ _ => Finset.sup_le fun u _ => (le u).trans (hm u)).trans (by simp))
  exact ⟨fun hm => by have := key 2 hm; omega, fun hm => by have := key 1 hm; omega⟩

/-! ### Kochen-Specker systems: `T` = all orthogonal triples -/

omit [Fintype V] in
theorem ks_rays (h : IsKS x) : BowTies.IsRays x := ⟨h.ne_zero, h.not_parallel⟩

theorem ks_bases (_ : IsKS x) : Turns.Bases x ((orthGraph x).cliqueFinset 3) := fun _ h => SimpleGraph.mem_cliqueFinset_iff.1 h

theorem ks_unc (h : IsKS x) : GraphUncolourable (orthGraph x) ((orthGraph x).cliqueFinset 3) := by
  intro c hc
  obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, h1, h2, h3⟩ := h.uncolourable c fun a ha b hb hab o => hc a ha b hb ⟨hab, o⟩
  exact ⟨{u, v, w}, tri_of_adj ⟨uv, o1⟩ ⟨uw, o2⟩ ⟨vw, o3⟩, by simp [h1, h2, h3]⟩

/-- **Finite Kochen-Specker systems**, with the strong perfect graph theorem as a named hypothesis: an odd hole survives the deletion
of all rays in any plane; any two rays can be avoided. -/
theorem ks_plane_cut (spg : StrongPerfectGraph) (h : IsKS x) :
    (∀ n : E, n ≠ 0 → ∃ C, IsOddHole (orthGraph x) C ∧ ∀ v ∈ C, ⟪n, x v⟫_ℝ ≠ 0) ∧
    ∀ a b, ∃ C, IsOddHole (orthGraph x) C ∧ a ∉ C ∧ b ∉ C :=
  have hd := decide_spg spg (ks_rays h)
  ⟨fun _ hn => plane_cut hd (ks_rays h) (ks_bases h) (ks_unc h) hn, two_rays_cut hd (ks_rays h) (ks_bases h) (ks_unc h)⟩

/-- **Small Kochen-Specker systems, without any named hypothesis**: at most 30 rays, or at most 30 orthogonal triples, or no ray in more
than two of them.  With `r(v)` the number of orthogonal triples through `v`: every set that meets all odd holes satisfies (1); an
odd hole survives every plane cut, and the deletion of a ray and all rays orthogonal to it; any two rays can be avoided; the
largest `r` on the odd holes sum to at least 9. -/
theorem ks_small (h : IsKS x) (sm : Small x) :
    (∀ S : Finset V, (∀ C, IsOddHole (orthGraph x) C → ∃ v ∈ C, v ∈ S) → ∀ p : E,
      ‖p‖ ^ 2 ≤ ∑ v ∈ S, (mult ((orthGraph x).cliqueFinset 3) v : ℝ) * (⟪p, x v⟫_ℝ ^ 2 / ‖x v‖ ^ 2)) ∧
    (∀ n : E, n ≠ 0 → ∃ C, IsOddHole (orthGraph x) C ∧ ∀ v ∈ C, ⟪n, x v⟫_ℝ ≠ 0) ∧
    (∀ v, ∃ C, IsOddHole (orthGraph x) C ∧ v ∉ C ∧ ∀ w ∈ C, ¬(orthGraph x).Adj v w) ∧
    (∀ a b, ∃ C, IsOddHole (orthGraph x) C ∧ a ∉ C ∧ b ∉ C) ∧
    9 ≤ ∑ C ∈ oddHoles x, C.sup (mult ((orthGraph x).cliqueFinset 3)) := by
  have hx := ks_rays h
  have hd := decide_small hx sm
  exact ⟨hitting_form hd hx (ks_bases h) (ks_unc h), fun _ hn => plane_cut hd hx (ks_bases h) (ks_unc h) hn,
    ray_cut hd hx (ks_bases h) (ks_unc h), two_rays_cut hd hx (ks_bases h) (ks_unc h), (nine hd hx (ks_bases h) (ks_unc h)).1⟩

/-- **Flat systems, without any named hypothesis**: no ray in more than two orthogonal triples.  Two odd holes survive the deletion of a
ray and all rays orthogonal to it, and there are at least five. -/
theorem ks_flat (h : IsKS x) (flat : ∀ v, mult ((orthGraph x).cliqueFinset 3) v ≤ 2) :
    (∀ v, 2 ≤ {C ∈ oddHoles x | ∀ u ∈ C, u ≠ v ∧ ⟪x v, x u⟫_ℝ ≠ 0}.card) ∧ 5 ≤ (oddHoles x).card := by
  have hx := ks_rays h
  have hd := decide_small hx (.inr (.inr flat))
  refine ⟨fun v => ?_, (nine hd hx (ks_bases h) (ks_unc h)).2.2.1 flat⟩
  have := (after_deletion hd hx (ks_bases h) (ks_unc h) v).1 flat
  refine this.trans (le_of_eq (congrArg _ ?_))
  ext C
  simp [holesIn, oddHoles, away, Set.subset_def]

end OddHoles
