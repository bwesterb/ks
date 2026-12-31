import SharedInteriors.Attain
import SharedInteriors.Data

/-!
# Examples: uncolourable families in which interior bases share rays, with the least possible sums

Every example satisfies all hypotheses of `shared_interiors` (`Family`), has different rays with whole coordinates,
and the frame is the standard one.
-/

open scoped InnerProductSpace
open TriangleRules AlternatingPaths

namespace SharedInteriors

theorem three_family : Family threeRays threeBases threeP where
  realizes := realizes (by decide +kernel)
  uncolourable := uncolourable (t := threeTree) (by decide +kernel) (by decide +kernel)
  frame := isFrame std_frame
  not_required := frame_not_required std_frame (by decide +kernel)
  four := interior_card std_frame (by decide +kernel)
  distinct := distinct_of (by decide +kernel)
  quad := isQuad std_frame (by decide +kernel) (by decide +kernel)
  listed := by decide +kernel

/-- **24 is attained by a ray in three of the four bases**: `D 1, D 2, D 3` share the ray `(1,2,3)`; lengths
5, 3, 1, 5, 5, 5. -/
theorem three_attained : threeP 1 0 = threeP 2 0 ∧ threeP 1 0 = threeP 3 0 ∧
    let L := len (rays threeRays 67) e₁ e₂ e₃ threeP
    (L 0 1 = 5 ∧ L 0 2 = 3 ∧ L 0 3 = 1 ∧ L 1 2 = 5 ∧ L 1 3 = 5 ∧ L 2 3 = 5) ∧ ∑ e ∈ pairs, L e.1 e.2 = 24 := by
  have low := three_share three_family.frame three_family.quad (i := 1) (j := 2) (k := 3) (l := 0) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (shareAt_of_eq (by decide +kernel)) (shareAt_of_eq (by decide +kernel))
  have E := exact_lengths (L := threeRays) (p := threeP) (W := threeWalks) (by decide +kernel) low
  have h0 := E 0; have h1 := E 1; have h2 := E 2; have h3 := E 3; have h4 := E 4; have h5 := E 5
  refine ⟨by decide +kernel, by decide +kernel, ⟨h0, h1, h2, h3, h4, h5⟩, ?_⟩
  simp only [pr, Matrix.cons_val, Fin.isValue] at h0 h1 h2 h3 h4 h5
  rw [sum_pairs, h0, h1, h2, h3, h4, h5]; rfl

theorem star_family : Family starRays starBases starP where
  realizes := realizes (by decide +kernel)
  uncolourable := uncolourable (t := starTree) (by decide +kernel) (by decide +kernel)
  frame := isFrame std_frame
  not_required := frame_not_required std_frame (by decide +kernel)
  four := interior_card std_frame (by decide +kernel)
  distinct := distinct_of (by decide +kernel)
  quad := isQuad std_frame (by decide +kernel) (by decide +kernel)
  listed := by decide +kernel

/-- **24 is attained by a star**: `D 0` shares three different rays with `D 1, D 2, D 3`; lengths 5, 5, 5, 3, 3, 3. -/
theorem star_attained : starP 0 2 = starP 1 2 ∧ starP 0 3 = starP 2 3 ∧ starP 0 1 = starP 3 1 ∧
    let L := len (rays starRays 84) e₁ e₂ e₃ starP
    (L 0 1 = 5 ∧ L 0 2 = 5 ∧ L 0 3 = 5 ∧ L 1 2 = 3 ∧ L 1 3 = 3 ∧ L 2 3 = 3) ∧ ∑ e ∈ pairs, L e.1 e.2 = 24 := by
  have low := (star_sum star_family.frame star_family.quad (i := 0) (j := 1) (k := 2) (l := 3) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (shareAt_of_eq (by decide +kernel)) (shareAt_of_eq (by decide +kernel))
    (shareAt_of_eq (by decide +kernel))).2
  have E := exact_lengths (L := starRays) (p := starP) (W := starWalks) (by decide +kernel) low
  have h0 := E 0; have h1 := E 1; have h2 := E 2; have h3 := E 3; have h4 := E 4; have h5 := E 5
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ⟨h0, h1, h2, h3, h4, h5⟩, ?_⟩
  simp only [pr, Matrix.cons_val, Fin.isValue] at h0 h1 h2 h3 h4 h5
  rw [sum_pairs, h0, h1, h2, h3, h4, h5]; rfl

theorem far_family : Family farRays farBases farP where
  realizes := realizes (by decide +kernel)
  uncolourable := uncolourable (t := farTree) (by decide +kernel) (by decide +kernel)
  frame := isFrame std_frame
  not_required := frame_not_required std_frame (by decide +kernel)
  four := interior_card std_frame (by decide +kernel)
  distinct := distinct_of (by decide +kernel)
  quad := isQuad std_frame (by decide +kernel) (by decide +kernel)
  listed := by decide +kernel

/-- **24 is attained by a path `D 0, D 1, D 2, D 3` with `u` in octant 3**; lengths 5, 3, 3, 5, 3, 5. -/
theorem far_attained : farP 0 3 = farP 1 3 ∧ farP 1 0 = farP 2 0 ∧ farP 2 1 = farP 3 1 ∧
    let L := len (rays farRays 142) e₁ e₂ e₃ farP
    (L 0 1 = 5 ∧ L 0 2 = 3 ∧ L 0 3 = 3 ∧ L 1 2 = 5 ∧ L 1 3 = 3 ∧ L 2 3 = 5) ∧ ∑ e ∈ pairs, L e.1 e.2 = 24 := by
  have low := (path_l far_family.frame far_family.quad (i := 0) (j := 1) (k := 2) (l := 3) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (shareAt_of_eq (by decide +kernel)) (shareAt_of_eq (by decide +kernel))
    (shareAt_of_eq (by decide +kernel))).2
  have E := exact_lengths (L := farRays) (p := farP) (W := farWalks) (by decide +kernel) low
  have h0 := E 0; have h1 := E 1; have h2 := E 2; have h3 := E 3; have h4 := E 4; have h5 := E 5
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ⟨h0, h1, h2, h3, h4, h5⟩, ?_⟩
  simp only [pr, Matrix.cons_val, Fin.isValue] at h0 h1 h2 h3 h4 h5
  rw [sum_pairs, h0, h1, h2, h3, h4, h5]; rfl

theorem near_family : Family nearRays nearBases nearP where
  realizes := realizes (by decide +kernel)
  uncolourable := uncolourable (t := nearTree) (by decide +kernel) (by decide +kernel)
  frame := isFrame std_frame
  not_required := frame_not_required std_frame (by decide +kernel)
  four := interior_card std_frame (by decide +kernel)
  distinct := distinct_of (by decide +kernel)
  quad := isQuad std_frame (by decide +kernel) (by decide +kernel)
  listed := by decide +kernel

/-- **22 is attained by a path `D 0, D 1, D 2, D 3` with `u` in octant 2**; lengths 5, 1, 3, 5, 3, 5.  So the bound 22 for
bases connected by shared rays cannot be improved. -/
theorem near_attained : nearP 0 2 = nearP 1 2 ∧ nearP 1 0 = nearP 2 0 ∧ nearP 2 1 = nearP 3 1 ∧
    (meetGraph (rays nearRays 154) nearP).Connected ∧
    let L := len (rays nearRays 154) e₁ e₂ e₃ nearP
    (L 0 1 = 5 ∧ L 0 2 = 1 ∧ L 0 3 = 3 ∧ L 1 2 = 5 ∧ L 1 3 = 3 ∧ L 2 3 = 5) ∧ ∑ e ∈ pairs, L e.1 e.2 = 22 := by
  have s1 : ShareAt (rays nearRays 154) nearP 0 1 2 := shareAt_of_eq (by decide +kernel)
  have s2 : ShareAt (rays nearRays 154) nearP 1 2 0 := shareAt_of_eq (by decide +kernel)
  have s3 : ShareAt (rays nearRays 154) nearP 2 3 1 := shareAt_of_eq (by decide +kernel)
  have low := (path_k near_family.frame near_family.quad (i := 0) (j := 1) (k := 2) (l := 3) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s1 s2 s3).2
  have E := exact_lengths (L := nearRays) (p := nearP) (W := nearWalks) (by decide +kernel) low
  have h0 := E 0; have h1 := E 1; have h2 := E 2; have h3 := E 3; have h4 := E 4; have h5 := E 5
  have a1 : (meetGraph (rays nearRays 154) nearP).Adj 0 1 := ⟨by decide, Or.inl ⟨_, s1⟩⟩
  have a2 : (meetGraph (rays nearRays 154) nearP).Adj 1 2 := ⟨by decide, Or.inl ⟨_, s2⟩⟩
  have a3 : (meetGraph (rays nearRays 154) nearP).Adj 2 3 := ⟨by decide, Or.inl ⟨_, s3⟩⟩
  have C : (meetGraph (rays nearRays 154) nearP).Connected := by
    refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨0, fun v => ?_⟩
    fin_cases v
    exacts [.refl _, a1.reachable, a1.reachable.trans a2.reachable,
      (a1.reachable.trans a2.reachable).trans a3.reachable]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, C, ⟨h0, h1, h2, h3, h4, h5⟩, ?_⟩
  simp only [pr, Matrix.cons_val, Fin.isValue] at h0 h1 h2 h3 h4 h5
  rw [sum_pairs, h0, h1, h2, h3, h4, h5]; rfl

/-! ### Longer paths -/

theorem bare_family : Family bareRays bareBases bareP where
  realizes := realizes (by decide +kernel)
  uncolourable := uncolourable (t := bareTree) (by decide +kernel) (by decide +kernel)
  frame := isFrame std_frame
  not_required := frame_not_required std_frame (by decide +kernel)
  four := interior_card std_frame (by decide +kernel)
  distinct := distinct_of (by decide +kernel)
  quad := isQuad std_frame (by decide +kernel) (by decide +kernel)
  listed := by decide +kernel

/-- **A shared pair can be longer than five** in an uncolourable family: `D 1` and `D 3` share a ray and have distance 11. -/
theorem shared_eleven : bareP 1 0 = bareP 3 0 ∧
    (pairGraph (rays bareRays 61) e₁ e₂ e₃ 1 3).dist (bareP 1 3) (bareP 3 1) = 11 :=
  ⟨by decide +kernel, dist_eq std_frame (l := bareWalk.tail) (f := barePot) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)⟩

/-! ### Controls -/

/-- **The shared rays are needed**: the uncolourable family of `AlternatingPaths.eighteen_attained` satisfies all hypotheses,
its four interior bases are pairwise disjoint; three pairs have length one and the sum is 18. -/
theorem without_shared_rays : Family shRays shBases shP ∧ (∀ i j k l, i ≠ j → k ≠ i → l ≠ j → shP i k ≠ shP j l) ∧
    len (rays shRays 112) e₁ e₂ e₃ shP 0 1 = 1 ∧ ∑ e ∈ pairs, len (rays shRays 112) e₁ e₂ e₃ shP e.1 e.2 = 18 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, h9, h10⟩ := eighteen_attained
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, by decide +kernel, h9.1, h10⟩

/-- **The exception in the contact table is needed**: a right angle between the end points themselves does not make a product
larger than one; here (the pair 03 of `three_family`) both products are below one. -/
theorem end_points_exception : ⟪rays threeRays 67 (threeP 0 3), rays threeRays 67 (threeP 3 0)⟫_ℝ = 0 ∧
    ∀ r, r ≠ col 0 3 → endProduct (rays threeRays 67) e₁ e₂ e₃ 0 3 (threeP 0) (threeP 3) r < 1 := by
  have o : ⟪rays threeRays 67 (threeP 0 3), rays threeRays 67 (threeP 3 0)⟫_ℝ = 0 := (inner_rays _ _).2 (by decide +kernel)
  exact ⟨o, direct_products three_family.frame (misses_of_quad three_family.quad 0) (misses_of_quad three_family.quad 3)
    (by decide) o⟩

end SharedInteriors
