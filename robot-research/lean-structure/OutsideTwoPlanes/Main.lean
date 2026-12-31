import OutsideTwoPlanes.Inequality
import TwelveInterior.Main
import TwoRings.Lift
import ThreeSquares.Space

/-!
# Main theorems (math-model 057zn)

`IsKS x`: `x : V → E` is an uncolourable family of different rays, `V` finite; no bound on its number occurs anywhere.
The three hypotheses `Enumeration`, `OnlyOne16`, `SelectionAt17` are those of 030c (`EighteenActive.eighteen_active`); 056y and 047f have none.
-/

open scoped InnerProductSpace
open Classical TriangleRules BowTies FifteenActive TwoThreefold

namespace OutsideTwoPlanes

variable {V : Type} [Fintype V] {x : V → E} {X Y : E} {A : ℕ}

set_option linter.unusedSectionVars false

/-- 030c as `ActiveAtLeast 18`, with its three hypotheses. -/
theorem active18 (h : Enumeration) (h16 : SeventeenActive.OnlyOne16) (h17 : EighteenActive.SelectionAt17) : ActiveAtLeast 18 :=
  fun W _ y hy p hp => by
    have := EighteenActive.eighteen_active h h16 h17 hy hp
    rwa [Fintype.card_subtype] at this

/-! ### Orthogonal directions: 047f -/

/-- An orthonormal frame with two prescribed perpendicular directions. -/
lemma frame_of (X0 : X ≠ 0) (Y0 : Y ≠ 0) (o : ⟪X, Y⟫_ℝ = 0) : ∃ e : Fin 3 → E, Orthonormal ℝ e ∧ (∀ v, ⟪e 0, v⟫_ℝ ≠ 0 → ⟪v, X⟫_ℝ ≠ 0) ∧
    ∀ v, ⟪e 1, v⟫_ℝ ≠ 0 → ⟪v, Y⟫_ℝ ≠ 0 := by
  have u : ∀ v : E, v ≠ 0 → ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := fun v hv => by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  have o' : ⟪(‖X‖⁻¹ : ℝ) • X, (‖Y‖⁻¹ : ℝ) • Y⟫_ℝ = 0 := by rw [real_inner_smul_left, real_inner_smul_right, o]; simp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ThreeSquares.frame_cr (u X X0) (u Y Y0) o'
  refine ⟨![(‖X‖⁻¹ : ℝ) • X, (‖Y‖⁻¹ : ℝ) • Y, ThreeSquares.cr ((‖X‖⁻¹ : ℝ) • X) ((‖Y‖⁻¹ : ℝ) • Y)], ⟨fun i => ?_, fun i j hij => ?_⟩, fun v h h' => h ?_, fun v h h' => h ?_⟩
  · fin_cases i <;> assumption
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption | (apply ip0; assumption)
  · simp [real_inner_smul_left, ip0 h']
  · simp [real_inner_smul_left, ip0 h']

/-- **Perpendicular `X`, `Y`**: at least twelve rays, by 047f.  Neither has to be absent. -/
theorem orthogonal (hx : IsKS x) (X0 : X ≠ 0) (Y0 : Y ≠ 0) (o : ⟪X, Y⟫_ℝ = 0) : 12 ≤ (off x X Y).card := by
  obtain ⟨e, he, h0, h1⟩ := frame_of X0 Y0 o
  refine (TwelveInterior.main_twelve hx he).trans (Finset.card_le_card fun v hv => ?_)
  have hv := (Finset.mem_filter.1 hv).2
  have a := h0 _ (hv 0)
  have b := h1 _ (hv 1)
  exact mem_off.2 ⟨⟨a, fun r h => b (by rw [h, real_inner_smul_left, o, mul_zero])⟩,
    b, fun r h => a (by rw [h, real_inner_smul_left, ip0 o, mul_zero])⟩

/-- Twelve active rays without any hypothesis, by 047f: `ActiveAtLeast 12`. -/
theorem active12 : ActiveAtLeast 12 := fun W _ y hy p hp => by
  obtain ⟨b, b0, hb⟩ := ThreeSquares.exists_perp p
  refine (orthogonal hy hp b0 hb).trans (Finset.card_le_card fun v hv => ?_)
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_off.1 hv).1⟩

/-! ### The rays active at `Y` -/

/-- **"The rays other than `Y` nonorthogonal to `Y` are exactly `F` and the `X`-leaves"**, and the ray `X` if it is present. -/
theorem active_count (S : Dirs x X Y) : (Finset.univ.filter fun v => Active x Y v).card =
    (off x X Y).card + (leaves x X Y).card + if Absent x X then 0 else 1 := by
  have npar : ∀ {v}, ⟪x v, X⟫_ℝ = 0 → ∀ r : ℝ, x v ≠ r • Y := fun {v} o r e => by
    rw [e, real_inner_smul_left] at o
    rcases mul_eq_zero.1 o with o | o
    exacts [S.rays.ne_zero v (by rw [e, o, zero_smul]), S.C (ip0 o)]
  have d1 : Disjoint (off x X Y) (leaves x X Y) := Finset.disjoint_left.2 fun v h h' => (mem_off.1 h).1.1 (mem_leaves.1 h').1
  split_ifs with ha
  · rw [add_zero, ← Finset.card_union_of_disjoint d1]
    congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, mem_off, mem_leaves]
    refine ⟨fun h => ?_, ?_⟩
    · by_cases o : ⟪x v, X⟫_ℝ = 0
      exacts [Or.inr ⟨o, h.1⟩, Or.inl ⟨⟨o, ha v⟩, h⟩]
    · rintro (h | h)
      exacts [h.2, ⟨h.2, npar h.1⟩]
  · unfold Absent at ha
    push Not at ha
    obtain ⟨u, r, e⟩ := ha
    have r0 : r ≠ 0 := by rintro rfl; exact S.rays.ne_zero u (by rw [e, zero_smul])
    have uX : ⟪x u, X⟫_ℝ ≠ 0 := by rw [e, real_inner_smul_left]; exact mul_ne_zero r0 (inner_self_ne_zero.2 S.X0)
    have uY : Active x Y u := ⟨by rw [e, real_inner_smul_left]; exact mul_ne_zero r0 S.C, fun t h => by
      rw [e] at h
      have t0 : t ≠ 0 := by rintro rfl; exact S.rays.ne_zero u (by rw [e, h, zero_smul])
      exact S.symm.ne (r⁻¹ * t) (by rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ r0, one_smul])⟩
    have nu : u ∉ off x X Y ∪ leaves x X Y := fun h => by
      rcases Finset.mem_union.1 h with h | h
      exacts [(mem_off.1 h).1.2 r e, uX (mem_leaves.1 h).1]
    rw [← Finset.card_union_of_disjoint d1, ← Finset.card_insert_of_notMem nu]
    congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union, mem_off, mem_leaves]
    refine ⟨fun h => ?_, ?_⟩
    · by_cases o : ⟪x v, X⟫_ℝ = 0
      · exact Or.inr (Or.inr ⟨o, h.1⟩)
      by_cases hp : ∃ t : ℝ, x v = t • X
      · obtain ⟨t, ht⟩ := hp
        left
        by_contra n
        exact S.rays.not_parallel u v (Ne.symm n) (t * r⁻¹) (by rw [ht, e, smul_smul, mul_assoc, inv_mul_cancel₀ r0, mul_one])
      · push Not at hp
        exact Or.inr (Or.inl ⟨⟨o, hp⟩, h⟩)
    · rintro (rfl | h | h)
      exacts [uY, h.2, ⟨h.2, npar h.1⟩]

/-! ### Critical subfamilies -/

/-- If `X` is absent and every ray is in a base, every `X`-leaf is covered. -/
lemma covered_of (ha : Absent x X) (h : ∀ v, ∃ s ∈ bases (orthGraph x), v ∈ s) : Covered x X Y := fun l _ => by
  obtain ⟨s, hs, ls⟩ := h l
  exact ⟨s, hs, ls, fun w _ => ha w⟩

/-- In a ray-critical family every ray belongs to a base. -/
lemma critical_base (h : OneCut.RayCritical x) (v : V) : ∃ s ∈ bases (orthGraph x), v ∈ s := by
  obtain ⟨a, b, h1, h2, h3⟩ := Critical.in_triangle ⟨h.ks.uncol, h.needed⟩ v
  exact ⟨_, triangle h1 h2 h3, by simp⟩

/-- "The rays counted in the subset are still counted in the original family." -/
lemma off_sub (T : Finset V) : (off (fun v : T => x v) X Y).card ≤ (off x X Y).card := by
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  refine Finset.card_le_card fun v hv => ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hv
  have h := mem_off.1 hu
  exact mem_off.2 ⟨⟨h.1.1, h.1.2⟩, h.2.1, h.2.2⟩

/-! ### The final count -/

/-- **`A ≤ |F| + L ≤ 2|F| - 3 - e`** for a family in which the `X`-leaves are covered and `X` is absent. -/
theorem final (hA : ActiveAtLeast A) (hx : IsKS x) (S : Dirs x X Y) (ha : Absent x X) (hc : Covered x X Y) :
    A ≤ (off x X Y).card + (leaves x X Y).card ∧ A + (common x X Y).card + 3 ≤ 2 * (off x X Y).card := by
  have h1 := hA V x hx Y S.Y0
  rw [active_count S, if_pos ha, add_zero] at h1
  have h2 := one hx S hc
  exact ⟨h1, by omega⟩

/-- **Nonorthogonal `X`, `Y`, `X` absent**: `|F| ≥ (A + 3)/2`, for every `A`; no cap at twelve. -/
theorem nonorthogonal (hA : ActiveAtLeast A) (hx : IsKS x) (S : Dirs x X Y) (ha : Absent x X) : A + 3 ≤ 2 * (off x X Y).card := by
  obtain ⟨T, hT⟩ := TwoRings.exists_critical_sub hx
  have ha' : Absent (fun v : T => x v) X := fun v => ha v
  have S' : Dirs (fun v : T => x v) X Y := ⟨hT.ks.isRays, S.C, S.ne⟩
  have h1 := (final hA hT.ks S' ha' (covered_of ha' (critical_base hT))).2
  have h2 := off_sub (x := x) (X := X) (Y := Y) T
  omega

/-- **The theorem with the bound of 030c as a number `A`.**  An uncolourable family of any finite size, two different directions, at least one
of them absent: at least `min(12, ⌈(A+3)/2⌉)` rays are nonorthogonal to both and different from both. -/
theorem outside (hA : ActiveAtLeast A) (hx : IsKS x) (X0 : X ≠ 0) (Y0 : Y ≠ 0) (ne : ∀ r : ℝ, Y ≠ r • X) (ha : Absent x X ∨ Absent x Y) :
    min 12 ((A + 4) / 2) ≤ (off x X Y).card := by
  by_cases o : ⟪X, Y⟫_ℝ = 0
  · exact (min_le_left _ _).trans (orthogonal hx X0 Y0 o)
  · have S : Dirs x X Y := ⟨⟨hx.ne_zero, hx.not_parallel⟩, o, ne⟩
    refine (min_le_right _ _).trans ?_
    rcases ha with ha | ha
    · have := nonorthogonal hA hx S ha; omega
    · have := nonorthogonal hA hx S.symm ha
      rw [off_symm]; omega

/-- **Theorem 057zn.**  Take any finite uncolourable family of distinct real rays in dimension three and distinct directions `X`, `Y`, at
least one of them absent from the family.  Then at least eleven rays are nonorthogonal to both and different from both.  No bound on
the order.  Hypotheses: the three of 030c. -/
theorem eleven (h : Enumeration) (h16 : SeventeenActive.OnlyOne16) (h17 : EighteenActive.SelectionAt17) (hx : IsKS x) (X0 : X ≠ 0) (Y0 : Y ≠ 0)
    (ne : ∀ r : ℝ, Y ≠ r • X) (ha : Absent x X ∨ Absent x Y) :
    11 ≤ (Finset.univ.filter fun v => Active x X v ∧ Active x Y v).card := outside (active18 h h16 h17) hx X0 Y0 ne ha

/-- **Both normals missing**: at least eleven rays outside the union of the two planes. -/
theorem eleven_planes (h : Enumeration) (h16 : SeventeenActive.OnlyOne16) (h17 : EighteenActive.SelectionAt17) (hx : IsKS x) (X0 : X ≠ 0) (Y0 : Y ≠ 0)
    (ne : ∀ r : ℝ, Y ≠ r • X) (hX : Absent x X) (_ : Absent x Y) :
    11 ≤ (Finset.univ.filter fun v => ⟪x v, X⟫_ℝ ≠ 0 ∧ ⟪x v, Y⟫_ℝ ≠ 0).card := by
  refine (eleven h h16 h17 hx X0 Y0 ne (Or.inl hX)).trans (Finset.card_le_card fun v hv => ?_)
  have := (Finset.mem_filter.1 hv).2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, this.1.1, this.2.1⟩

/-- **Without any hypothesis**: at least eight. -/
theorem eight (hx : IsKS x) (X0 : X ≠ 0) (Y0 : Y ≠ 0) (ne : ∀ r : ℝ, Y ≠ r • X) (ha : Absent x X ∨ Absent x Y) : 8 ≤ (off x X Y).card :=
  outside active12 hx X0 Y0 ne ha

end OutsideTwoPlanes
