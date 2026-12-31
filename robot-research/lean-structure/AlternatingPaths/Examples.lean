import AlternatingPaths.Data

/-!
# Examples and controls

* `ck_hypotheses`, `ck_table`, `ck_distances`: section 7, the 31 rays of Conway and Kochen;
* `eighteen_attained`: the bound 18 is attained by an UNCOLOURABLE family that satisfies every hypothesis;
* `colourable_no_path`: without uncolourability a path may be missing;
* `frame_required`: with the frame among the required bases the theorem fails.
-/

open scoped InnerProductSpace symmDiff
open TriangleRules

namespace AlternatingPaths

/-! ### Section 7 -/

/-- Rays 2 and 9 and their cross product. -/
theorem ck_frame : FrameZ (0, 1, -1) (1, -1, -1) (-2, -1, -1) := by decide

/-- All hypotheses of `six_alternating_paths` hold for Conway and Kochen in this frame. -/
theorem ck_hypotheses : Realizes (rays ckRays 31) (toT ckBases) ∧ VectorUncolourable (rays ckRays 31) (toT ckBases) ∧
    IsFrame (unit (0, 1, -1)) (unit (1, -1, -1)) (unit (-2, -1, -1)) ∧
    (∀ t ∈ toT ckBases, ∃ v ∈ t,
      ¬OnAxis (unit (0, 1, -1)) (unit (1, -1, -1)) (unit (-2, -1, -1)) (rays ckRays 31 v)) ∧
    (interiorBases (rays ckRays 31) (toT ckBases) (unit (0, 1, -1)) (unit (1, -1, -1))
      (unit (-2, -1, -1))).ncard = 4 :=
  ⟨realizes (by decide +kernel), uncolourable (t := ckTree) (by decide +kernel) (by decide +kernel), isFrame ck_frame,
    frame_not_required ck_frame (by decide +kernel), interior_card ck_frame (by decide +kernel)⟩

/-- The bases `D i` of the table. -/
def ckD : Fin 4 → Finset (Fin 31) := ![{11, 14, 25}, {10, 19, 22}, {3, 17, 29}, {0, 24, 27}]

/-- The sets `S i` of the table. -/
def ckS : Fin 4 → Finset (Fin 31) := ![{0, 1, 4, 5, 8, 12, 13, 16, 17, 21, 22}, {3, 4, 6, 7, 20, 21, 23, 24, 25},
  {10, 11, 12, 15, 16, 26, 27, 28, 30}, {13, 14, 15, 18, 19, 20, 23, 26, 29}]

/-- The table of section 7: the four selections, the four bases (required, disjoint from their selections), the
end points. -/
theorem ck_table : (∀ i v, v ∈ selected (rays ckRays 31) (unit (0, 1, -1)) (unit (1, -1, -1)) (unit (-2, -1, -1)) i ↔
      v ∈ ckS i) ∧ (∀ i, ckD i ∈ toT ckBases ∧ Disjoint (ckD i) (ckS i)) ∧
    ∀ i j, i ≠ j → ckD i ∩ ckS j = {ckP i j} := by
  refine ⟨fun i v => ?_, by decide +kernel, by decide +kernel⟩
  rw [mem_selected ck_frame]; revert i v; decide +kernel

/-- The distances on 01, 02, 03, 12, 13, 23 are 7, 7, 5, 5, 7, 7. -/
theorem ck_distances :
    let d := fun i j => (pairGraph (rays ckRays 31) (unit (0, 1, -1)) (unit (1, -1, -1)) (unit (-2, -1, -1)) i j).dist
      (ckP i j) (ckP j i)
    d 0 1 = 7 ∧ d 0 2 = 7 ∧ d 0 3 = 5 ∧ d 1 2 = 5 ∧ d 1 3 = 7 ∧ d 2 3 = 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact dist_eq ck_frame (l := ckWalk01.tail) (f := ckPot01) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact dist_eq ck_frame (l := ckWalk02.tail) (f := ckPot02) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact dist_eq ck_frame (l := ckWalk03.tail) (f := ckPot03) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact dist_eq ck_frame (l := ckWalk12.tail) (f := ckPot12) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact dist_eq ck_frame (l := ckWalk13.tail) (f := ckPot13) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact dist_eq ck_frame (l := ckWalk23.tail) (f := ckPot23) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-! ### The bound eighteen is attained -/

theorem std_frame : FrameZ (1, 0, 0) (0, 1, 0) (0, 0, 1) := by decide

theorem sh_quad : IsQuad (rays shRays 112) (unit (1, 0, 0)) (unit (0, 1, 0)) (unit (0, 0, 1)) shP :=
  isQuad std_frame (by decide +kernel) (by decide +kernel)

/-- The lines of the 112 rays are different. -/
theorem sh_distinct : ∀ v w : Fin 112, v ≠ w → ∀ r : ℝ, rays shRays 112 w ≠ r • rays shRays 112 v := by
  intro v w vw r e
  have key : ∀ v w : Fin 112, v ≠ w → dotZ (ray shRays v) (ray shRays w) * dotZ (ray shRays v) (ray shRays w) ≠
      dotZ (ray shRays v) (ray shRays v) * dotZ (ray shRays w) (ray shRays w) := by decide +kernel
  apply key v w vw
  have e1 : (dotZ (ray shRays v) (ray shRays w) : ℝ) = r * dotZ (ray shRays v) (ray shRays v) := by
    rw [← inner_toE, ← inner_toE]; change ⟪_, rays shRays 112 w⟫_ℝ = _; rw [e, real_inner_smul_right]; rfl
  have e2 : (dotZ (ray shRays w) (ray shRays w) : ℝ) = r * (r * dotZ (ray shRays v) (ray shRays v)) := by
    rw [← inner_toE, ← inner_toE]; change ⟪rays shRays 112 w, rays shRays 112 w⟫_ℝ = _
    rw [e, real_inner_smul_right, real_inner_smul_left]; rfl
  have : ((dotZ (ray shRays v) (ray shRays w) * dotZ (ray shRays v) (ray shRays w) : ℤ) : ℝ) =
      ((dotZ (ray shRays v) (ray shRays v) * dotZ (ray shRays w) (ray shRays w) : ℤ) : ℝ) := by
    push_cast; rw [e1, e2]; ring
  exact_mod_cast this

/-- **The bound 18 cannot be improved**, not even for uncolourable families of distinct rays: 112 rays with whole
coordinates and 51 required bases satisfy every hypothesis of `six_alternating_paths`, and the six lengths are
1, 1, 1, 5, 5, 5 (the three direct pairs share the base `D 0`). -/
theorem eighteen_attained : Realizes (rays shRays 112) (toT shBases) ∧
    VectorUncolourable (rays shRays 112) (toT shBases) ∧ IsFrame (unit (1, 0, 0)) (unit (0, 1, 0)) (unit (0, 0, 1)) ∧
    (∀ t ∈ toT shBases, ∃ v ∈ t, ¬OnAxis (unit (1, 0, 0)) (unit (0, 1, 0)) (unit (0, 0, 1)) (rays shRays 112 v)) ∧
    (interiorBases (rays shRays 112) (toT shBases) (unit (1, 0, 0)) (unit (0, 1, 0)) (unit (0, 0, 1))).ncard = 4 ∧
    (∀ v w : Fin 112, v ≠ w → ∀ r : ℝ, rays shRays 112 w ≠ r • rays shRays 112 v) ∧
    IsQuad (rays shRays 112) (unit (1, 0, 0)) (unit (0, 1, 0)) (unit (0, 0, 1)) shP ∧
    (∀ i, ({shP i (i + 1), shP i (i + 2), shP i (i + 3)} : Finset (Fin 112)) ∈ toT shBases) ∧
    (∀ i j, i ≠ j → (pairGraph (rays shRays 112) (unit (1, 0, 0)) (unit (0, 1, 0)) (unit (0, 0, 1)) i j).Reachable
      (shP i j) (shP j i)) ∧
    let L := len (rays shRays 112) (unit (1, 0, 0)) (unit (0, 1, 0)) (unit (0, 0, 1)) shP
    (L 0 1 = 1 ∧ L 0 2 = 1 ∧ L 0 3 = 1 ∧ L 1 2 = 5 ∧ L 1 3 = 5 ∧ L 2 3 = 5) ∧ ∑ e ∈ pairs, L e.1 e.2 = 18 := by
  have B := lengths (isFrame std_frame) sh_quad
  have w01 := reachable_of_walk std_frame (L := shRays) (n := 112) (i := 0) (j := 1) (u := shP 0 1) (v := shP 1 0)
    (l := [shP 1 0]) (by decide +kernel)
  have w02 := reachable_of_walk std_frame (L := shRays) (n := 112) (i := 0) (j := 2) (u := shP 0 2) (v := shP 2 0)
    (l := [shP 2 0]) (by decide +kernel)
  have w03 := reachable_of_walk std_frame (L := shRays) (n := 112) (i := 0) (j := 3) (u := shP 0 3) (v := shP 3 0)
    (l := [shP 3 0]) (by decide +kernel)
  have w12 := reachable_of_walk std_frame (L := shRays) (n := 112) (i := 1) (j := 2) (u := shP 1 2) (v := shP 2 1)
    (l := shWalk12.tail) (by decide +kernel)
  have w13 := reachable_of_walk std_frame (L := shRays) (n := 112) (i := 1) (j := 3) (u := shP 1 3) (v := shP 3 1)
    (l := shWalk13.tail) (by decide +kernel)
  have w23 := reachable_of_walk std_frame (L := shRays) (n := 112) (i := 2) (j := 3) (u := shP 2 3) (v := shP 3 2)
    (l := shWalk23.tail) (by decide +kernel)
  set L := len (rays shRays 112) (unit (1, 0, 0)) (unit (0, 1, 0)) (unit (0, 0, 1)) shP with hL
  have one : ∀ j, j ≠ 0 → adjZ shRays (1, 0, 0) (0, 1, 0) (0, 0, 1) 0 j (shP 0 j) (shP j 0) = true := by
    decide +kernel
  have o : ∀ j, j ≠ 0 → L 0 j = 1 := fun j hj =>
    SimpleGraph.edist_eq_one_iff_adj.2 ((adj_iff std_frame 0 j _ _).2 (one j hj))
  have ad : ∀ j, j ≠ 0 → (directGraph L).Adj 0 j := fun j hj => ⟨hj.symm, Or.inl (o j hj)⟩
  have up : ∀ {i j : Fin 4}, (pairGraph (rays shRays 112) (unit (1, 0, 0)) (unit (0, 1, 0)) (unit (0, 0, 1)) i
      j).Reachable (shP i j) (shP j i) → (pairGraph (rays shRays 112) (unit (1, 0, 0)) (unit (0, 1, 0))
      (unit (0, 0, 1)) i j).dist (shP i j) (shP j i) ≤ 5 → L i j ≤ 5 := by
    intro i j r h
    change SimpleGraph.edist _ _ _ ≤ 5
    rw [← r.coe_dist_eq_edist]; exact_mod_cast h
  have five : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → L i j ≤ 5 → L i j = 5 := by
    intro i j hi hj ij h
    refine le_antisymm h (B.tree i j ij ((ad i hi).symm.reachable.trans (ad j hj).reachable) fun e => ?_)
    have : (directGraph L).Adj i j := ⟨ij, Or.inl e⟩
    refine B.forest (.cons (ad i hi) (.cons this (.cons (ad j hj).symm .nil))) ?_
    rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
    refine ⟨?_, by simp, ?_⟩
    · simp [ij, hi, hj, hi.symm, hj.symm]
    · simp [ij, hi, hj]
  have e01 := o 1 (by decide)
  have e02 := o 2 (by decide)
  have e03 := o 3 (by decide)
  have e12 := five 1 2 (by decide) (by decide) (by decide) (up w12.1 w12.2)
  have e13 := five 1 3 (by decide) (by decide) (by decide) (up w13.1 w13.2)
  have e23 := five 2 3 (by decide) (by decide) (by decide) (up w23.1 w23.2)
  refine ⟨realizes (by decide +kernel), uncolourable (t := shTree) (by decide +kernel) (by decide +kernel),
    isFrame std_frame, frame_not_required std_frame (by decide +kernel), interior_card std_frame (by decide +kernel),
    sh_distinct, sh_quad, by decide +kernel, ?_, ⟨e01, e02, e03, e12, e13, e23⟩, ?_⟩
  · have sy : ∀ {i j : Fin 4}, (pairGraph (rays shRays 112) (unit (1, 0, 0)) (unit (0, 1, 0)) (unit (0, 0, 1)) i
        j).Reachable (shP i j) (shP j i) → (pairGraph (rays shRays 112) (unit (1, 0, 0)) (unit (0, 1, 0))
        (unit (0, 0, 1)) j i).Reachable (shP j i) (shP i j) := fun r => by rw [pairGraph_symm]; exact r.symm
    intro i j ij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl ij
      | exact w01.1 | exact w02.1 | exact w03.1 | exact w12.1 | exact w13.1 | exact w23.1
      | exact sy w01.1 | exact sy w02.1 | exact sy w03.1 | exact sy w12.1 | exact sy w13.1 | exact sy w23.1
  · rw [sum_pairs, e01, e02, e03, e12, e13, e23]; rfl

/-! ### Controls -/

/-- The four interior bases of the last example alone (12 rays). -/
def fourBases : List (Fin 12 × Fin 12 × Fin 12) := [(0, 1, 2), (3, 4, 5), (6, 7, 8), (9, 10, 11)]

def fourP : Fin 4 → Fin 4 → Fin 12 := fun i j => ⟨(shP i j).val % 12, Nat.mod_lt _ (by decide)⟩

/-- **Uncolourability is needed for the paths**: four interior bases, all other hypotheses true, and `D 1`, `D 2` are
not joined.  (The bounds on the lengths still hold: `lengths`.) -/
theorem colourable_no_path : Realizes (rays shRays 12) (toT fourBases) ∧
    IsFrame (unit (1, 0, 0)) (unit (0, 1, 0)) (unit (0, 0, 1)) ∧
    (∀ t ∈ toT fourBases, ∃ v ∈ t, ¬OnAxis (unit (1, 0, 0)) (unit (0, 1, 0)) (unit (0, 0, 1)) (rays shRays 12 v)) ∧
    (interiorBases (rays shRays 12) (toT fourBases) (unit (1, 0, 0)) (unit (0, 1, 0)) (unit (0, 0, 1))).ncard = 4 ∧
    IsQuad (rays shRays 12) (unit (1, 0, 0)) (unit (0, 1, 0)) (unit (0, 0, 1)) fourP ∧
    ¬(pairGraph (rays shRays 12) (unit (1, 0, 0)) (unit (0, 1, 0)) (unit (0, 0, 1)) 1 2).Reachable
      (fourP 1 2) (fourP 2 1) :=
  ⟨realizes (by decide +kernel), isFrame std_frame, frame_not_required std_frame (by decide +kernel),
    interior_card std_frame (by decide +kernel), isQuad std_frame (by decide +kernel) (by decide +kernel),
    not_reachable std_frame (fun v => v == fourP 1 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- Conway and Kochen with four more bases, all four without a ray in octant 0. -/
def moreRays : List Z3 := ckRays ++ [(-1, 2, 2), (2, -1, 2), (2, 2, -1), (-2, 3, 6), (6, -2, 3), (3, 6, -2),
  (-2, 6, 3), (3, -2, 6), (6, 3, -2), (-3, 4, 12), (12, -3, 4), (4, 12, -3)]

def moreBases : List (Fin 43 × Fin 43 × Fin 43) :=
  [(0, 3, 15), (0, 10, 20), (0, 24, 27), (1, 7, 15), (2, 4, 15), (2, 21, 26), (3, 13, 30), (3, 14, 16), (3, 17, 29), (4, 19, 28), (5, 6, 15), (8, 11, 20), (9, 12, 20), (9, 16, 23), (10, 18, 21), (10, 19, 22), (11, 14, 25),
    (31, 32, 33), (34, 35, 36), (37, 38, 39), (40, 41, 42)]

/-- **The frame must not be required**: uncolourable, exactly four interior bases, but the frame is itself a required
base; then all four interior bases miss octant 0 and none of them misses octant 1. -/
theorem frame_required : Realizes (rays moreRays 43) (toT moreBases) ∧
    VectorUncolourable (rays moreRays 43) (toT moreBases) ∧ IsFrame (unit (1, 0, 0)) (unit (0, 1, 0)) (unit (0, 0, 1)) ∧
    (interiorBases (rays moreRays 43) (toT moreBases) (unit (1, 0, 0)) (unit (0, 1, 0)) (unit (0, 0, 1))).ncard = 4 ∧
    ∀ t ∈ interiorBases (rays moreRays 43) (toT moreBases) (unit (1, 0, 0)) (unit (0, 1, 0)) (unit (0, 0, 1)),
      (∀ v ∈ t, v ∉ selected (rays moreRays 43) (unit (1, 0, 0)) (unit (0, 1, 0)) (unit (0, 0, 1)) 0) ∧
      ∃ v ∈ t, v ∈ selected (rays moreRays 43) (unit (1, 0, 0)) (unit (0, 1, 0)) (unit (0, 0, 1)) 1 := by
  refine ⟨realizes (by decide +kernel), uncolourable (t := ckTree) (by decide +kernel) (by decide +kernel),
    isFrame std_frame, interior_card std_frame (by decide +kernel), ?_⟩
  rintro t ⟨ht, hI⟩
  obtain ⟨s, hs, rfl⟩ := mem_toT.1 ht
  simp only [InteriorBase, rays, off_iff std_frame, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq] at hI
  simp only [mem_selected std_frame, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left]
  revert s
  have key : (moreBases.all fun s =>
      !(offZ (1, 0, 0) (0, 1, 0) (0, 0, 1) (ray moreRays s.1) && offZ (1, 0, 0) (0, 1, 0) (0, 0, 1) (ray moreRays s.2.1) &&
        offZ (1, 0, 0) (0, 1, 0) (0, 0, 1) (ray moreRays s.2.2)) ||
      (!clsZ (1, 0, 0) (0, 1, 0) (0, 0, 1) 0 (ray moreRays s.1) && !clsZ (1, 0, 0) (0, 1, 0) (0, 0, 1) 0 (ray moreRays s.2.1) &&
        !clsZ (1, 0, 0) (0, 1, 0) (0, 0, 1) 0 (ray moreRays s.2.2) &&
        (clsZ (1, 0, 0) (0, 1, 0) (0, 0, 1) 1 (ray moreRays s.1) || clsZ (1, 0, 0) (0, 1, 0) (0, 0, 1) 1 (ray moreRays s.2.1) ||
          clsZ (1, 0, 0) (0, 1, 0) (0, 0, 1) 1 (ray moreRays s.2.2)))) = true := by decide +kernel
  intro s hs _ hI
  have k := List.all_eq_true.1 key s hs
  simp only [hI.1, hI.2.1, hI.2.2, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at k
  simp only [k.1.1.1, k.1.1.2, k.1.2, Bool.false_eq_true, not_false_eq_true, and_self, true_and]
  exact or_assoc.1 k.2

end AlternatingPaths
