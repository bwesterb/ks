import RigidFifteen.Place

/-! # Covering the six labels on no base: exactly four new rays (section 3) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares
open SevenAndThree (RealRays NoSquare)

namespace RigidFifteen

variable {t : ℝ}

theorem det15 : ∀ i j k : Fin 15, i < j → j < k → detZ (table i) (table j) (table k) ≠ 0 ∨ ∃ m, form (table m) (table i) = 0 ∧ form (table m) (table j) = 0 := by decide +kernel

/-- **"Each new ray meets at most two old labels perpendicularly"**: a vector at right angles to three of the fifteen is on the line of one of them. -/
theorem third_ray (h : IsRoot t) {v : E} (v0 : v ≠ 0) {i j k : Fin 15} (ij : i < j) (jk : j < k) (h1 : ⟪v, fifteen t i⟫_ℝ = 0) (h2 : ⟪v, fifteen t j⟫_ℝ = 0) (h3 : ⟪v, fifteen t k⟫_ℝ = 0) :
    ∃ m, ∃ r : ℝ, v = r • fifteen t m := by
  have hx := rays15 h
  have hc := cr_ne (hx.1 i) (hx.2 i j ij.ne)
  obtain ⟨r, e⟩ := parallel_cr hc h1 h2
  have r0 : r ≠ 0 := by rintro rfl; exact v0 (by rw [e, zero_smul])
  rcases det15 i j k ij jk with d | ⟨m, m1, m2⟩
  · refine absurd ((ev_zero h).1 ?_) d
    rw [e, real_inner_smul_left] at h3
    have := (mul_eq_zero.1 h3).resolve_left r0
    rw [fifteen, fifteen, fifteen, inner_cr_vec h] at this
    exact (mul_eq_zero.1 this).resolve_left (Real.sqrt_pos.2 h.1).ne'
  · obtain ⟨s, e'⟩ := parallel_cr (v := fifteen t m) hc (by rw [fifteen, fifteen, inner_vec h, m1]; simp [ev]) (by rw [fifteen, fifteen, inner_vec h, m2]; simp [ev])
    have s0 : s ≠ 0 := by rintro rfl; exact hx.1 m (by rw [e', zero_smul])
    exact ⟨m, r * s⁻¹, by rw [e', smul_smul, inv_mul_cancel_right₀ s0, e]⟩

theorem loose_edges : ∀ q ∈ loose, (graph15.Adj 8 q → q = 3) ∧ (graph15.Adj 10 q → q = 3) := by decide +kernel

open Classical in
/-- **At least four new rays.**  A family of real rays that contains a placement `f` of the fifteen, and in which the six loose labels lie in bases, has at least 19 rays. -/
theorem four_new {W : Type} [Fintype W] (y : W → E) (hy : RealRays y) (f : Fin 15 → W) (hf : Function.Injective f) (h : ∀ i j, graph15.Adj i j → ⟪y (f i), y (f j)⟫_ℝ = 0)
    (cov : ∀ l ∈ loose, InBase (orthGraph y) (f l)) : 19 ≤ Fintype.card W := by
  obtain ⟨t, U, ht, hU⟩ := placement (y ∘ f) (realRays_comp hy hf) h
  choose r hr using hU
  have r0 : ∀ i, r i ≠ 0 := fun i k => hy.1 (f i) (by have := hr i; rw [k, zero_smul] at this; exact this)
  -- the right angles between old rays
  have old : ∀ i j, (orthGraph y).Adj (f i) (f j) → graph15.Adj i j := fun i j a => by
    rw [← orth15 ht]
    refine ⟨fun e => a.1 (congrArg f e), ?_⟩
    have a2 := a.2
    rw [show y (f i) = _ from hr i, show y (f j) = _ from hr j, real_inner_smul_left, real_inner_smul_right, U.inner_map_map] at a2
    exact (mul_eq_zero.1 ((mul_eq_zero.1 a2).resolve_left (r0 i))).resolve_left (r0 j)
  let N : Finset W := Finset.univ \ Finset.univ.image f
  have mN : ∀ {w}, w ∈ N ↔ ∀ i, f i ≠ w := fun {w} => by simp [N]
  have cN : N.card = Fintype.card W - 15 := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have c15 : 15 ≤ Fintype.card W := by have := Fintype.card_le_of_injective f hf; simpa using this
  by_contra lt
  have N3 : N.card ≤ 3 := by omega
  let O : W → Finset (Fin 15) := fun n => Finset.univ.filter fun i => (orthGraph y).Adj (f i) n
  have mO : ∀ {n i}, i ∈ O n ↔ (orthGraph y).Adj (f i) n := fun {n i} => by simp [O]
  have two : ∀ n ∈ N, (O n).card ≤ 2 := fun n hn => by
    by_contra k
    obtain ⟨S, hS, S3⟩ := Finset.exists_subset_card_eq (show 3 ≤ (O n).card by omega)
    let g := S.orderEmbOfFin S3
    have mem : ∀ a, ⟪U.symm (y n), fifteen t (g a)⟫_ℝ = 0 := fun a => by
      have := (mO.1 (hS (Finset.orderEmbOfFin_mem S S3 a))).2
      rw [show y (f _) = _ from hr _, real_inner_smul_left] at this
      rw [← U.inner_map_map, U.apply_symm_apply, real_inner_comm]
      exact (mul_eq_zero.1 this).resolve_left (r0 _)
    obtain ⟨m, s, e⟩ := third_ray ht (v := U.symm (y n)) (fun e => hy.1 n (by rw [← U.apply_symm_apply (y n), e, map_zero])) (g.strictMono (show (0 : Fin 3) < 1 by decide)) (g.strictMono (show (1 : Fin 3) < 2 by decide)) (mem 0) (mem 1) (mem 2)
    refine hy.2 (f m) n (mN.1 hn m) (s * (r m)⁻¹) ?_
    rw [show y (f m) = _ from hr m, smul_smul, inv_mul_cancel_right₀ (r0 m), ← map_smul, ← e, U.apply_symm_apply]
  let D : Fin 15 → Finset W := fun l => N.filter fun n => (orthGraph y).Adj (f l) n
  have mD : ∀ {l n}, n ∈ D l ↔ n ∈ N ∧ (orthGraph y).Adj (f l) n := fun {l n} => Finset.mem_filter
  -- a base at a loose label has a new ray
  have split : ∀ w, w ∈ N ∨ ∃ i, f i = w := fun w => by
    by_cases k : ∃ i, f i = w
    exacts [Or.inr k, Or.inl (mN.2 fun i e => k ⟨i, e⟩)]
  have base : ∀ l ∈ loose, ∃ n ∈ D l, ∃ b, (orthGraph y).Adj (f l) b ∧ (orthGraph y).Adj n b := fun l hl => by
    obtain ⟨a, b, h1, h2, h3⟩ := cov l hl
    rcases split a with ha | ⟨i, rfl⟩
    · exact ⟨a, mD.2 ⟨ha, h1⟩, b, h2, h3⟩
    · rcases split b with hb | ⟨j, rfl⟩
      · exact ⟨b, mD.2 ⟨hb, h2⟩, _, h1, h3.symm⟩
      · exact absurd ⟨i, j, old _ _ h1, old _ _ h2, old _ _ h3⟩ ((loose_exact l).1 hl)
  have pos : ∀ l ∈ loose, 1 ≤ (D l).card := fun l hl => by obtain ⟨n, hn, _⟩ := base l hl; exact Finset.card_pos.2 ⟨n, hn⟩
  have count : ∑ l ∈ loose, (D l).card = ∑ n ∈ N, (loose.filter fun l => (orthGraph y).Adj (f l) n).card := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
  have sub : ∀ n, (loose.filter fun l => (orthGraph y).Adj (f l) n) ⊆ O n := fun n i hi => mO.2 (Finset.mem_filter.1 hi).2
  have le2 : ∀ n ∈ N, (loose.filter fun l => (orthGraph y).Adj (f l) n).card ≤ 2 := fun n hn => (Finset.card_le_card (sub n)).trans (two n hn)
  have c6 : loose.card = 6 := by decide
  have up : ∑ n ∈ N, (loose.filter fun l => (orthGraph y).Adj (f l) n).card ≤ N.card * 2 := Finset.sum_le_card_nsmul _ _ _ le2
  have lo : loose.card * 1 ≤ ∑ l ∈ loose, (D l).card := Finset.card_nsmul_le_sum _ _ _ pos
  have one : ∀ l ∈ loose, (D l).card = 1 := fun l hl => by
    have := (Finset.sum_eq_sum_iff_of_le pos).1 (by rw [Finset.sum_const, smul_eq_mul]; omega) l hl
    exact this.symm
  have full : ∀ n ∈ N, O n ⊆ loose := fun n hn => by
    have e := (Finset.sum_eq_sum_iff_of_le le2).1 (by rw [Finset.sum_const, smul_eq_mul]; omega) n hn
    have := Finset.eq_of_subset_of_card_le (sub n) (by rw [e]; exact two n hn)
    rw [← this]; exact Finset.filter_subset _ _
  -- so each of them is matched to a loose neighbour
  have mate : ∀ l ∈ loose, ∃ n ∈ D l, ∃ q ∈ loose, graph15.Adj l q ∧ n ∈ D q := fun l hl => by
    obtain ⟨n, hn, b, h1, h2⟩ := base l hl
    obtain ⟨u, hu⟩ := Finset.card_eq_one.1 (one l hl)
    rcases split b with hb | ⟨q, rfl⟩
    · have a1 : n = u := by simpa [hu] using hn
      have a2 : b = u := by have : b ∈ D l := mD.2 ⟨hb, h1⟩; simpa [hu] using this
      exact absurd (a1.trans a2.symm) h2.1
    · have nN := (mD.1 hn).1
      exact ⟨n, hn, q, full n nN (mO.2 h2.symm), old _ _ h1, mD.2 ⟨nN, h2.symm⟩⟩
  obtain ⟨n, hn, q, hq, a, hn'⟩ := mate 8 (by decide)
  obtain ⟨n', hm, q', hq', a', hm'⟩ := mate 10 (by decide)
  obtain rfl := (loose_edges q hq).1 a
  obtain rfl := (loose_edges q' hq').2 a'
  obtain ⟨u, hu⟩ := Finset.card_eq_one.1 (one 3 (by decide))
  have e1 : n = u := by simpa [hu] using hn'
  have e2 : n' = u := by simpa [hu] using hm'
  have e : n' = n := e2.trans e1.symm
  rw [e] at hm
  have : ({8, 10, 3} : Finset (Fin 15)) ⊆ O n := fun i hi => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    exacts [mO.2 (mD.1 hn).2, mO.2 (mD.1 hm).2, mO.2 (mD.1 hn').2]
  have := (Finset.card_le_card this).trans (two n (mD.1 hn).1)
  exact absurd this (by decide)

/-! ### Four are enough -/

/-- The fifteen, and the third rays of the bases on the four edges `3 8`, `3 10`, `4 12`, `7 12`. -/
def table19 : Fin 19 → Fin 3 → Z3 := Fin.append table
  ![![(0,-1,0), (2,0,0), (0,1,0)], ![(0,1,0), (0,2,0), (0,-1,0)], ![(0,0,1), (-1,-2,0), (0,1,0)], ![(-1,-1,0), (0,-1,0), (0,2,1)]]

noncomputable def nineteen (t : ℝ) : Fin 19 → E := fun i => vec t (table19 i)

/-- For each ray two others of a base. -/
def mates19 : Fin 19 → Fin 19 × Fin 19 :=
  ![(5, 13), (6, 14), (11, 14), (8, 15), (12, 17), (0, 13), (1, 14), (12, 18), (3, 15), (1, 13), (3, 16), (2, 14), (4, 17), (1, 9), (1, 6), (3, 8), (3, 10), (4, 12), (7, 12)]

/-- **Four new rays are enough, and then every ray is in a base.** -/
theorem four_enough (h : IsRoot t) : RealRays (nineteen t) ∧ (∀ i : Fin 15, nineteen t (i.castAdd 4) = fifteen t i) ∧ ∀ v, InBase (orthGraph (nineteen t)) v := by
  refine ⟨realRays_vec h (by decide +kernel) (by decide +kernel), fun i => ?_, fun v => ?_⟩
  · simp only [nineteen, fifteen, table19, Fin.append_left]
  · have k : ∀ v : Fin 19, (v ≠ (mates19 v).1 ∧ form (table19 v) (table19 (mates19 v).1) = 0) ∧ (v ≠ (mates19 v).2 ∧ form (table19 v) (table19 (mates19 v).2) = 0) ∧
        (mates19 v).1 ≠ (mates19 v).2 ∧ form (table19 (mates19 v).1) (table19 (mates19 v).2) = 0 := by decide +kernel
    exact ⟨_, _, (orth_vec h).2 (k v).1, (orth_vec h).2 (k v).2.1, (orth_vec h).2 (k v).2.2⟩

end RigidFifteen
