import IslandField.Main

/-! # At most two completions (the last paragraph of 064b)

Three placements that agree on `S` (the same vectors), have the same right angles and the same missed base, and in which `S` with an axis generates: two of them have the
same rays. -/

open scoped InnerProductSpace
open TriangleRules CosineField LinearRelations OneFailure SevenPairs

namespace IslandField

variable {V : Type} {S : Set V} {F : Fin 3 → V}

/-- Placements with the same right angles that agree, up to factors, on `Y` agree on what `Y` generates. -/
theorem agree {x x' : V → E} (hx : IsKS x) (hx' : IsKS x') (hG : orthGraph x' = orthGraph x) {Y : Set V} (hY : ∀ v ∈ Y, ∃ r : ℝ, r ≠ 0 ∧ x' v = r • x v) :
    ∀ v ∈ reached x Y, ∃ r : ℝ, r ≠ 0 ∧ x' v = r • x v := by
  refine reached_least (A := {v | ∃ r : ℝ, r ≠ 0 ∧ x' v = r • x v}) hY fun v a ha b hb hab h1 h2 => ?_
  obtain ⟨r, r0, ea⟩ := ha
  obtain ⟨s, s0, eb⟩ := hb
  have k1 := (hG ▸ h1 : (orthGraph x').Adj v a).2
  have k2 := (hG ▸ h2 : (orthGraph x').Adj v b).2
  rw [ea, real_inner_smul_right] at k1; rw [eb, real_inner_smul_right] at k2
  obtain ⟨c, hc⟩ := BowTies.perp_unique (hx.ne_zero a) (hx.ne_zero v) (hx.not_parallel a b hab) h1.2 h2.2 ((mul_eq_zero.1 k1).resolve_left r0) ((mul_eq_zero.1 k2).resolve_left s0)
  exact ⟨c, fun c0 => hx'.ne_zero v (by rw [hc, c0, zero_smul]), hc⟩

/-- **One value of `U`, one completion**: `U` is the squared cosine of the axis `F 2` and a blocker of `F 0`. -/
theorem determined_by_U {x x' : V → E} (hx : IsKS x) (hx' : IsKS x') (hG : orthGraph x' = orthGraph x) (h : IsOneFailure (orthGraph x) S F) (hp : Positive x S)
    (hS : ∀ v ∈ S, x' v = x v) (hr : reached x (insert (F 2) S) = Set.univ) {u : Fin 3 → V} (hu : ∀ i, u i ∈ blockers (orthGraph x) S (F i))
    (hU : cosSq (x' (F 2)) (x' (u 0)) = cosSq (x (F 2)) (x (u 0))) : ∀ v, ∃ r : ℝ, r ≠ 0 ∧ x' v = r • x v := by
  obtain ⟨y, hy, hz, pos⟩ := hp.units0
  have hy' : ∀ v ∈ S, ⟪y v, y v⟫_ℝ = 1 ∧ ∃ r : ℝ, r ≠ 0 ∧ y v = r • x' v := fun v hv => by rw [hS v hv]; exact hy v hv
  obtain ⟨e, he⟩ := exists_signed hx h hy hz pos
  obtain ⟨e', he'⟩ := exists_signed hx' (hG ▸ h) hy' hz pos
  have hu' : ∀ i, u i ∈ blockers (orthGraph x') S (F i) := hG ▸ hu
  have z0 := he.zero _ 0 (hu 0).2; have z1 := he.zero _ 1 (hu 1).2; have z2 := he.zero _ 2 (hu 2).2
  have z0' := he'.zero _ 0 (hu' 0).2; have z1' := he'.zero _ 1 (hu' 1).2; have z2' := he'.zero _ 2 (hu' 2).2
  have p01 := he.pos _ (hu 0).1 0 (hu 0).2 1 (by decide); have p02 := he.pos _ (hu 0).1 0 (hu 0).2 2 (by decide)
  have p10 := he.pos _ (hu 1).1 1 (hu 1).2 0 (by decide); have p12 := he.pos _ (hu 1).1 1 (hu 1).2 2 (by decide)
  have p20 := he.pos _ (hu 2).1 2 (hu 2).2 0 (by decide); have p21 := he.pos _ (hu 2).1 2 (hu 2).2 1 (by decide)
  have p02' := he'.pos _ (hu' 0).1 0 (hu' 0).2 2 (by decide)
  -- `U` in both frames
  have cU : ⟪e' 2, y (u 0)⟫_ℝ = ⟪e 2, y (u 0)⟫_ℝ := by
    obtain ⟨r, r0, e2⟩ := he.axis 2
    obtain ⟨r', r0', e2'⟩ := he'.axis 2
    obtain ⟨n, s, s0, es⟩ := hy _ (hu 0).1
    obtain ⟨-, s', s0', es'⟩ := hy' _ (hu 0).1
    refine (pow_left_inj₀ p02'.le p02.le two_ne_zero).1 ?_
    have a : ⟪e 2, y (u 0)⟫_ℝ ^ 2 = cosSq (x (F 2)) (x (u 0)) := by
      rw [← smul_cosSq r0 s0, ← e2, ← es, cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, he.norm, n]; simp
    have b : ⟪e' 2, y (u 0)⟫_ℝ ^ 2 = cosSq (x' (F 2)) (x' (u 0)) := by
      rw [← smul_cosSq r0' s0', ← e2', ← es', cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, he'.norm, n]; simp
    rw [a, b, hU]
  have cV : ⟪e' 2, y (u 1)⟫_ℝ = ⟪e 2, y (u 1)⟫_ℝ := by
    have a := he.expand (y (u 0)) (y (u 1)); have b := he'.expand (y (u 0)) (y (u 1))
    rw [z0, z1] at a; rw [z0', z1', cU] at b
    exact mul_left_cancel₀ p02.ne' (by linarith)
  -- `e' 2 - e 2` is at a right angle to the three blockers
  have zero : e' 2 - e 2 = 0 := by
    set d := e' 2 - e 2 with hd
    have d0 : ⟪d, y (u 0)⟫_ℝ = 0 := by rw [hd, inner_sub_left, cU, sub_self]
    have d1 : ⟪d, y (u 1)⟫_ℝ = 0 := by rw [hd, inner_sub_left, cV, sub_self]
    have d2 : ⟪d, y (u 2)⟫_ℝ = 0 := by rw [hd, inner_sub_left, z2, z2', sub_self]
    have self := he.expand d d
    rw [he.expand] at d0 d1 d2
    rw [z0] at d0; rw [z1] at d1; rw [z2] at d2
    set a := ⟪e 0, d⟫_ℝ; set b := ⟪e 1, d⟫_ℝ; set c := ⟪e 2, d⟫_ℝ
    set u1 := ⟪e 1, y (u 0)⟫_ℝ; set u2 := ⟪e 2, y (u 0)⟫_ℝ
    set v0 := ⟪e 0, y (u 1)⟫_ℝ; set v2 := ⟪e 2, y (u 1)⟫_ℝ
    set w0 := ⟪e 0, y (u 2)⟫_ℝ; set w1 := ⟪e 1, y (u 2)⟫_ℝ
    have c0 : c = 0 := by
      have : c * (u2 * v0 * w1 + u1 * v2 * w0) = 0 := by linear_combination (v0 * w1) * d0 + (u1 * w0) * d1 - (u1 * v0) * d2
      exact (mul_eq_zero.1 this).resolve_right (by positivity)
    have a0 : a = 0 := by rw [c0] at d1; exact (mul_eq_zero.1 (by linarith : a * v0 = 0)).resolve_right p10.ne'
    have b0 : b = 0 := by rw [c0] at d0; exact (mul_eq_zero.1 (by linarith : b * u1 = 0)).resolve_right p01.ne'
    rw [a0, b0, c0] at self
    exact inner_self_eq_zero.1 (by rw [self]; ring)
  have eq : e' 2 = e 2 := sub_eq_zero.1 zero
  intro v
  refine agree hx hx' hG (Y := insert (F 2) S) ?_ v (hr ▸ Set.mem_univ v)
  rintro w (rfl | hw)
  · obtain ⟨r, r0, e2⟩ := he.axis 2
    obtain ⟨r', r0', e2'⟩ := he'.axis 2
    exact ⟨r'⁻¹ * r, mul_ne_zero (inv_ne_zero r0') r0, by rw [mul_smul, ← e2, ← eq, e2', smul_smul, inv_mul_cancel₀ r0', one_smul]⟩
  · exact ⟨1, one_ne_zero, by rw [one_smul, hS w hw]⟩

/-- `U` is a root of the quadratic equation of the text, whose coefficients depend on `S` only. -/
theorem U_root {x : V → E} (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) (hp : Positive x S) {u : Fin 3 → V} (hu : ∀ i, u i ∈ blockers (orthGraph x) S (F i)) :
    (1 - cosSq (x (u 1)) (x (u 2))) * cosSq (x (F 2)) (x (u 0)) ^ 2 -
      (1 + cosSq (x (u 0)) (x (u 1)) - cosSq (x (u 0)) (x (u 2)) - cosSq (x (u 1)) (x (u 2))) * cosSq (x (F 2)) (x (u 0)) +
      cosSq (x (u 0)) (x (u 1)) * (1 - cosSq (x (u 0)) (x (u 2))) = 0 := by
  obtain ⟨y, hy, hz, pos⟩ := hp.units0
  obtain ⟨e, he⟩ := exists_signed hx h hy hz pos
  obtain ⟨c1, c2, c3, -, -, -⟩ := three_cosines hy he hu
  obtain ⟨r, r0, e2⟩ := he.axis 2
  obtain ⟨n, s, s0, es⟩ := hy _ (hu 0).1
  have a : cosSq (x (F 2)) (x (u 0)) = ⟪e 2, y (u 0)⟫_ℝ ^ 2 := by
    rw [← smul_cosSq r0 s0, ← e2, ← es, cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, he.norm, n]; simp
  rw [a, c1, c2, c3]; exact root _ _ _

/-- **At most two completions**: of three placements that agree on `S`, with the same right angles, two have the same rays. -/
theorem two_completions {x : Fin 3 → V → E} (hx : ∀ k, IsKS (x k)) (hG : ∀ k, orthGraph (x k) = orthGraph (x 0)) (h : IsOneFailure (orthGraph (x 0)) S F)
    (hp : Positive (x 0) S) (hS : ∀ k, ∀ v ∈ S, x k v = x 0 v) {i : Fin 3} (hr : ∀ k, reached (x k) (insert (F i) S) = Set.univ) :
    ∃ k l, k ≠ l ∧ ∀ v, ∃ r : ℝ, r ≠ 0 ∧ x l v = r • x k v := by
  choose u hu using blockers_nonempty (square_of_ks (hx 0)) h (noColouring_of_ks (hx 0))
  have h' : ∀ k, IsOneFailure (orthGraph (x k)) S F := fun k => by rw [hG k]; exact h
  have hu' : ∀ k i, u i ∈ blockers (orthGraph (x k)) S (F i) := fun k => by rw [hG k]; exact hu
  have hp' : ∀ k, Positive (x k) S := fun k => by
    obtain ⟨ε, hε⟩ := hp
    exact ⟨ε, fun v hv w hw => by rw [hS k v hv, hS k w hw]; exact hε v hv w hw⟩
  have hr2 : ∀ k, reached (x k) (insert (F 2) S) = Set.univ := fun k => by
    have sub : S ⊆ reached (x k) (insert (F 2) S) := fun v hv => .start v (Or.inr hv)
    refine Set.eq_univ_of_univ_subset (hr k ▸ reached_mono fun v hv => ?_)
    rcases hv with rfl | hv
    exacts [axes_reached (hx k) (h' k) sub (i := 2) (.start _ (Or.inl rfl)) i, sub hv]
  let U : Fin 3 → ℝ := fun k => cosSq (x k (F 2)) (x k (u 0))
  have rt : ∀ k, (1 - cosSq (x 0 (u 1)) (x 0 (u 2))) * U k ^ 2 - (1 + cosSq (x 0 (u 0)) (x 0 (u 1)) - cosSq (x 0 (u 0)) (x 0 (u 2)) - cosSq (x 0 (u 1)) (x 0 (u 2))) * U k +
      cosSq (x 0 (u 0)) (x 0 (u 1)) * (1 - cosSq (x 0 (u 0)) (x 0 (u 2))) = 0 := fun k => by
    have := U_root (hx k) (h' k) (hp' k) (hu' k)
    rw [hS k _ (hu 0).1, hS k _ (hu 1).1, hS k _ (hu 2).1] at this
    simp only [U]; rw [hS k _ (hu 0).1]; exact this
  have lead : 1 - cosSq (x 0 (u 1)) (x 0 (u 2)) ≠ 0 :=
    (sub_pos.2 (cosSq_lt_one (hx 0) fun c => blocker_one (square_of_ks (hx 0)) h (hu 1).1 (by decide : (1 : Fin 3) ≠ 2) (hu 1).2 (by rw [c]; exact (hu 2).2))).ne'
  obtain ⟨k, l, kl, e⟩ : ∃ k l, k ≠ l ∧ U l = U k := by
    by_contra n
    push Not at n
    have r0 := rt 0; have r1 := rt 1; have r2 := rt 2
    have n1 := sub_ne_zero.2 (n 0 1 (by decide)); have n2 := sub_ne_zero.2 (n 0 2 (by decide)); have n3 := sub_ne_zero.2 (n 1 2 (by decide))
    generalize 1 - cosSq (x 0 (u 1)) (x 0 (u 2)) = A at *
    generalize 1 + cosSq (x 0 (u 0)) (x 0 (u 1)) - cosSq (x 0 (u 0)) (x 0 (u 2)) - cosSq (x 0 (u 1)) (x 0 (u 2)) = B at *
    have q1 : A * (U 1 + U 0) - B = 0 := (mul_eq_zero.1 (by linear_combination r1 - r0 : (U 1 - U 0) * (A * (U 1 + U 0) - B) = 0)).resolve_left n1
    have q2 : A * (U 2 + U 0) - B = 0 := (mul_eq_zero.1 (by linear_combination r2 - r0 : (U 2 - U 0) * (A * (U 2 + U 0) - B) = 0)).resolve_left n2
    exact mul_ne_zero lead n3 (by linear_combination q2 - q1)
  exact ⟨k, l, kl, determined_by_U (hx k) (hx l) (by rw [hG l, hG k]) (h' k) (hp' k) (fun v hv => by rw [hS l v hv, hS k v hv]) (hr2 k) (hu' k) e⟩

end IslandField
