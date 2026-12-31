import SingleOrbit.Main

/-!
# Controls

* `met`: the hypotheses of `single_orbit` hold for the 31 rays of Conway and Kochen.
* `one_orbit_needed`: the 33 rays of Peres are a Kochen-Specker system and no ray has the squares `(1/3,1/3,1/3)`: all interior
  rays have the squares `1/2, 1/4, 1/4` in *some* order.  So "one orbit" cannot be weakened to "one orbit up to a
  permutation of the indices" (the qualification in the text), and in the lemma modulo eight the index of `√2` must be the
  same for all rays.
* `uncolourable_needed`: one ray `(2,1,1)` satisfies the orbit hypothesis; the conclusion fails.
* `one_third_central`, `half_central`: the two exceptional triples are central.
-/

open scoped InnerProductSpace
open TriangleRules EqualProducts ExceptionalProducts

namespace SingleOrbit

theorem third_triple : Triple third := ⟨fun i => by unfold third; norm_num, by unfold third; norm_num⟩

/-- **The hypotheses can be met**, in every frame. -/
theorem met (b : OrthonormalBasis (Fin 3) ℝ E) : IsKS (ckRays b) ∧ Uncolourable (ckRays b) ∧
    ∀ v w, Interior b (ckRays b v) → Interior b (ckRays b w) → Orbit (sq b (ckRays b v)) (sq b (ckRays b w)) :=
  ⟨ck_ks b, uncolourable_of_ks (ck_ks b), fun v w iv iw =>
    ((ck_orbit b v iv).symm third_triple).trans (ck_orbit b w iw)⟩

/-- The interior rays of Peres have the squares `1/2, 1/4, 1/4` in some order. -/
theorem peres_half (k : Fin 33) (h : Interior std (peres k)) : ∃ m, sq std (peres k) = half m := by
  have co' : ∀ i, co std (peres k) i = gvec (pn k) i := fun i => by unfold co; rw [std_inner]; rfl
  have nz : ∀ i, cab (pn k) i ≠ 0 := fun i e => h i ((co' i).trans (gvec_zero.2 e))
  have sh : (∀ i, cab (pn k) i ≠ 0) → ∃ m, cab (pn k) m = 2 ∧ ∀ j, j ≠ m → cab (pn k) j = 1 := by
    clear nz co' h; revert k; decide +kernel
  obtain ⟨m, h2, h1⟩ := sh nz
  have s : ∀ i, gvec (pn k) i ^ 2 = 2 ^ (cab (pn k) i - 1) := fun i => by
    unfold gvec; rw [ite_eq_right (nz i), mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, Real.sq_sqrt (by norm_num)]
    cases cng (pn k) i <;> simp
  obtain ⟨j, l, d⟩ := ex_D m
  have N : ‖peres k‖ ^ 2 = 4 := by
    rw [← real_inner_self_eq_norm_sq, ← co_dot std, d.dot, co', co', co', ← _root_.sq, ← _root_.sq, ← _root_.sq, s, s, s, h2, h1 j d.1.symm,
      h1 l d.2.1.symm]
    norm_num
  refine ⟨m, ?_⟩
  ext i
  rw [sq_eq, co', s, N]
  by_cases e : i = m
  · rw [e, h2]; simp [half]; norm_num
  · rw [h1 i e]; simp [half, e]

/-- **"One orbit" is needed, with the indices in place**: the 33 rays of Peres. -/
theorem one_orbit_needed : IsKS peres ∧ (∀ k, Interior std (peres k) → ∃ m, sq std (peres k) = half m) ∧
    (∀ k, sq std (peres k) ≠ third) := by
  refine ⟨peres_isKS, peres_half, fun k e => ?_⟩
  have h : Interior std (peres k) := fun i z => by
    have := (sq_zero std (peres_isKS.ne_zero k) i).2 z
    rw [e] at this; unfold third at this; norm_num at this
  obtain ⟨m, hm⟩ := peres_half k h
  have := congrFun (e.symm.trans hm) m
  simp [third, half] at this

/-- **"Uncolourable" is needed**: the single ray `(2,1,1)`. -/
theorem uncolourable_needed (b : OrthonormalBasis (Fin 3) ℝ E) : ∃ x : Unit → E, (∀ v, x v ≠ 0) ∧
    (∀ v w, Interior b (x v) → Interior b (x w) → Orbit (sq b (x v)) (sq b (x w))) ∧
      ¬∃ r, Interior b (x r) ∧ sq b (x r) = third := by
  have c : co b (vec b ![2, 1, 1]) = ![2, 1, 1] := co_vec b _
  have n : vec b ![2, 1, 1] ≠ 0 := ne_of_co b (by rw [c]; intro e; have := congrFun e 1; simp at this)
  refine ⟨fun _ => vec b ![2, 1, 1], fun _ => n, fun _ _ _ _ => .refl, ?_⟩
  rintro ⟨r, _, e⟩
  have := ((third_iff b n).1 e).1
  change |co b _ 0| = |co b _ 1| at this
  rw [c] at this; norm_num at this

/-- Both exceptional triples of `exceptional` are central. -/
theorem half_central (m i : Fin 3) : half m i ≤ 1 / 2 := by unfold half; split_ifs <;> norm_num
theorem one_third_central (i : Fin 3) : third i ≤ 1 / 2 := by unfold third; norm_num

/-- The two orbits are different: the orbit of `(1/2,1/4,1/4)` supports no Kochen-Specker system. -/
theorem half_not_third (m : Fin 3) : ¬Orbit (half m) third := by
  have t : Triple (half m) := by
    obtain ⟨j, l, d⟩ := ex_D m
    refine triple_of d ?_ ?_ ?_ ?_ <;> simp [half, d.1.symm, d.2.1.symm]; norm_num
  intro h
  have := congrFun (central_unique t (half_central m) h one_third_central) m
  simp [third, half] at this

end SingleOrbit
