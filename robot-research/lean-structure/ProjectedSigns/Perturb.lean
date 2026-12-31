import ProjectedSigns.Signs

/-! The formal perturbation of 056ap, section 2: directions in general position that keep every strict sign. -/

open scoped InnerProductSpace Topology
open TriangleRules hiding cross
open BowTies Filter

namespace ProjectedSigns

variable {p : E}

theorem exists_br_ne (hp : p ≠ 0) : ∃ e f : E, br p e f ≠ 0 := by
  by_contra! h
  apply hp
  have h0 := h (!₂[0, 1, 0]) (!₂[0, 0, 1])
  have h1 := h (!₂[0, 0, 1]) (!₂[1, 0, 0])
  have h2 := h (!₂[1, 0, 0]) (!₂[0, 1, 0])
  rw [br_coord] at h0 h1 h2
  simp at h0 h1 h2
  ext k; fin_cases k <;> simpa

theorem small_sign {A B C : ℝ} (hA : A ≠ 0) : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < (A + e * B + e ^ 2 * C) * A := by
  have h : Tendsto (fun e : ℝ => (A + e * B + e ^ 2 * C) * A) (𝓝 0) (𝓝 (A * A)) := by
    have : Continuous fun e : ℝ => (A + e * B + e ^ 2 * C) * A := by fun_prop
    simpa using this.tendsto 0
  exact (h.mono_left nhdsWithin_le_nhds).eventually_const_lt (mul_self_pos.2 hA)

theorem small_ne {A B C : ℝ} (hC : C ≠ 0) : ∀ᶠ e : ℝ in 𝓝[>] 0, A + e * B + e ^ 2 * C ≠ 0 := by
  by_cases hA : A = 0
  · by_cases hB : B = 0
    · filter_upwards [self_mem_nhdsWithin] with e he
      have : (e : ℝ) ≠ 0 := (Set.mem_Ioi.1 he).ne'
      rw [hA, hB]; simp [this, hC]
    · filter_upwards [self_mem_nhdsWithin, small_sign (B := C) (C := 0) hB] with e he h1 h2
      have h0 : (0 : ℝ) < e := he
      rw [hA] at h2
      have : e * (B + e * C + e ^ 2 * 0) = 0 := by linear_combination h2
      rcases mul_eq_zero.1 this with h | h
      · exact h0.ne' h
      · rw [h, zero_mul] at h1; exact lt_irrefl _ h1
  · filter_upwards [small_sign (B := B) (C := C) hA] with e h1 h2
    rw [h2, zero_mul] at h1; exact lt_irrefl _ h1

/-- **The perturbation.**  Finitely many directions `u i` can be moved as little as one likes to directions `u' i` with all brackets
different from zero, so that every bracket and every planar product that was not zero keeps its sign.  Nothing is said about right
angles between the `u' i`: they are not rays of a system. -/
theorem perturbation {ι : Type} [Finite ι] (hp : p ≠ 0) (u : ι → E) {δ : ℝ} (hδ : 0 < δ) : ∃ u' : ι → E,
    (∀ i, ‖u' i - u i‖ < δ) ∧ (∀ i j, i ≠ j → br p (u' i) (u' j) ≠ 0) ∧
    (∀ i j, br p (u i) (u j) ≠ 0 → SameSign (br p (u' i) (u' j)) (br p (u i) (u j))) ∧
    (∀ i j, pl p (u i) (u j) ≠ 0 → SameSign (pl p (u' i) (u' j)) (pl p (u i) (u j))) := by
  classical
  obtain ⟨e, f, hef⟩ := exists_br_ne hp
  obtain ⟨n, ⟨k⟩⟩ := Finite.exists_equiv_fin ι
  let w : ι → E := fun i => e + ((k i : ℕ) : ℝ) • f
  have hw : ∀ i j, br p (w i) (w j) = (((k j : ℕ) : ℝ) - ((k i : ℕ) : ℝ)) * br p e f := by
    intro i j
    simp only [w, br_add_left, br_add_right, br_smul_left, br_smul_right, br_self]
    rw [br_anti p e f]; ring
  have hb : ∀ (ε : ℝ) i j, br p (u i + ε • w i) (u j + ε • w j) =
      br p (u i) (u j) + ε * (br p (u i) (w j) + br p (w i) (u j)) + ε ^ 2 * br p (w i) (w j) := by
    intro ε i j; simp only [br_add_left, br_add_right, br_smul_left, br_smul_right]; ring
  have hq : ∀ (ε : ℝ) i j, pl p (u i + ε • w i) (u j + ε • w j) =
      pl p (u i) (u j) + ε * (pl p (u i) (w j) + pl p (w i) (u j)) + ε ^ 2 * pl p (w i) (w j) := by
    intro ε i j; simp only [pl_add_left, pl_add_right, pl_smul_left, pl_smul_right]; ring
  have h0 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, ‖ε • w i‖ < δ := by
    refine eventually_all.2 fun i => ?_
    have : Tendsto (fun ε : ℝ => ‖ε • w i‖) (𝓝 0) (𝓝 0) := by
      have : Continuous fun ε : ℝ => ‖ε • w i‖ := by fun_prop
      simpa using this.tendsto 0
    exact (this.mono_left nhdsWithin_le_nhds).eventually_lt_const hδ
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → br p (u i + ε • w i) (u j + ε • w j) ≠ 0 := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun n => ?_
    simp only [hb]
    refine small_ne ?_
    rw [hw]
    refine mul_ne_zero (sub_ne_zero.2 fun h => n ?_) hef
    exact (k.injective (Fin.ext (Nat.cast_injective h))).symm
  have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i j, br p (u i) (u j) ≠ 0 →
      SameSign (br p (u i + ε • w i) (u j + ε • w j)) (br p (u i) (u j)) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun n => ?_
    simp only [hb, SameSign]; exact small_sign n
  have h3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i j, pl p (u i) (u j) ≠ 0 →
      SameSign (pl p (u i + ε • w i) (u j + ε • w j)) (pl p (u i) (u j)) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun n => ?_
    simp only [hq, SameSign]; exact small_sign n
  obtain ⟨ε, g0, g1, g2, g3⟩ := (h0.and (h1.and (h2.and h3))).exists
  exact ⟨fun i => u i + ε • w i, fun i => by simpa using g0 i, g1, g2, g3⟩

/-! ### The rules of section 2 for any directions in the plane -/

variable {a b c d i : E}

/-- Quarter rule for perturbed directions: only planar products are used. -/
theorem plane_quarter (ha : pl p i a < 0) (hb : pl p i b < 0) (o : OppSign (br p i a) (br p i b)) :
    SameSign (br p a b) (br p i a) := by
  have k := plane_br p i a b
  unfold OppSign at o; unfold SameSign
  have : 0 < pl p i i * (br p a b * br p i a) := by
    have : pl p i i * (br p a b * br p i a) = -pl p i a * -(br p i a * br p i b) + br p i a ^ 2 * -pl p i b := by
      rw [← mul_assoc, k]; ring
    rw [this]
    have h1 := mul_pos (neg_pos.2 ha) (neg_pos.2 o)
    have h2 := mul_nonneg (sq_nonneg (br p i a)) (neg_pos.2 hb).le
    linarith
  exact pos_of_mul_pos_right this (pl_nonneg p i)

/-- Triangle rule for perturbed directions: three directions pairwise more than 90 degrees apart, with brackets that are not zero. -/
theorem plane_triangle (ab : pl p a b < 0) (bc : pl p b c < 0) (ca : pl p c a < 0) (h : br p a b ≠ 0) (h' : br p b c ≠ 0)
    (h'' : br p c a ≠ 0) : SameSign (br p a b) (br p b c) ∧ SameSign (br p b c) (br p c a) := by
  -- if `[b, a]` and `[b, c]` had one sign, `a` and `c` would be less than 90 degrees apart
  have P : 0 < ⟪p, p⟫_ℝ := inner_self_pos (by rintro rfl; simp [br] at h)
  have go : ∀ {x y z : E}, pl p y x < 0 → pl p y z < 0 → pl p x z < 0 → br p y x ≠ 0 → br p y z ≠ 0 →
      br p y x * br p y z < 0 := by
    intro x y z h1 h2 h3 n1 n2
    by_contra c
    have k := plane_pl p y x z
    have t1 := mul_pos_of_neg_of_neg h1 h2
    have t2 := mul_nonneg P.le (not_lt.1 c)
    have t3 := mul_nonneg (pl_nonneg p y) (neg_pos.2 h3).le
    linarith
  have g1 := go (x := a) (y := b) (z := c) (by rwa [pl_symm]) bc (by rwa [pl_symm]) (by rw [br_anti]; exact neg_ne_zero.2 h) h'
  have g2 := go (x := b) (y := c) (z := a) (by rwa [pl_symm]) ca (by rwa [pl_symm]) (by rw [br_anti]; exact neg_ne_zero.2 h') h''
  rw [br_anti p a b] at g1; rw [br_anti p b c] at g2
  unfold SameSign
  constructor <;> linarith

/-- **Four directions**: the three signs `[a,b][c,d]`, `-[a,c][b,d]`, `[a,d][b,c]` are not all equal; if two agree the third is opposite. -/
theorem plane_four (p a b c d : E) (s : SameSign (br p a b * br p c d) (-(br p a c * br p b d))) :
    OppSign (br p a d * br p b c) (br p a b * br p c d) := third_opposite (four_directions p a b c d) s

end ProjectedSigns
