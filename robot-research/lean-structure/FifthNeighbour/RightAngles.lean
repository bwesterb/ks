import FifthNeighbour.Angles

/-! Section 2: the three right angles forced by "`p` cannot be zero", and formula (3). -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches

set_option linter.unusedSectionVars false

namespace FifthNeighbour

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p a b : E}
variable {h h' k k' : V} {X Y I O : ZMod 4 → V} {A g : ZMod 4 → ℝ} {D : ℝ}

theorem rot_dot (i : ZMod 4) (z w : ℝ × ℝ) : dot (rot i z) (rot (i + 1) w) = dot z (rot 1 w) := by
  rcases four i with rfl | rfl | rfl | rfl
  · rw [show (0 + 1 : ZMod 4) = 1 from rfl, rot0]
  · rw [show (1 + 1 : ZMod 4) = 2 from rfl, rot1, rot2, rot1]; simp only [dot]; ring
  · rw [show (2 + 1 : ZMod 4) = 3 from rfl, rot3, rot2, rot1]; simp only [dot]; ring
  · rw [show (3 + 1 : ZMod 4) = 0 from rfl, rot3, rot0, rot1]; simp only [dot]; ring

namespace Conf

/-- **Formula (3)** for consecutive outer bases. -/
theorem outer_ratio (C : Conf x T p a b h h' k k' X Y A g D) (hp : p ≠ 0) {i : ZMod 4} {z w : V} (o : Out x T p X Y i z)
    (o' : Out x T p X Y (i + 1) w) (q : Orth x z w) : A i ^ 2 - A (i + 1) ^ 2 = D * A i * A (i + 1) := by
  obtain ⟨-, H, -, e, s⟩ := C.out_slope hp o
  obtain ⟨-, H', -, e', s'⟩ := C.out_slope hp o'
  have r := (orth_iff hp C.ax o.2.2.2.2.2 o'.2.2.2.2.2).1 q
  rw [s, s', rot_dot, rot1] at r
  have A0 := C.A0 i
  have A1 := C.A0 (i + 1)
  have D0 := C.D0
  simp only [dot] at r
  generalize A i = α at *
  generalize A (i + 1) = β at *
  field_simp at e e'
  have : (α * H' - β * H) * (D * α * β) = D * α * β := by
    have : α * H' - β * H = 1 := by linarith
    rw [this, one_mul]
  nlinarith

/-- **Formula (3)** for consecutive inner bases. -/
theorem inner_ratio (C : Conf x T p a b h h' k k' X Y A g D) (hp : p ≠ 0) {i : ZMod 4} {z w : V} (o : Inn x T p X Y i z)
    (o' : Inn x T p X Y (i + 1) w) (q : Orth x z w) : D * (A (i + 1) ^ 2 - A i ^ 2) = A i * A (i + 1) := by
  obtain ⟨-, s⟩ := C.inn_slope hp o
  obtain ⟨-, s'⟩ := C.inn_slope hp o'
  have r := (orth_iff hp C.ax o.2.2.2.2.2 o'.2.2.2.2.2).1 q
  rw [s, s', rot_dot, rot1] at r
  have A0 := C.A0 i
  have A1 := C.A0 (i + 1)
  simp only [dot] at r
  generalize A i = α at *
  generalize A (i + 1) = β at *
  field_simp at r
  linarith

/-- `O₂ ⟂ O₃` in both shapes (the second base of index 1 may be of either type). -/
theorem right_23 (C : Conf x T p a b h h' k k' X Y A g D) (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    {i0 o2 o3 : V} (I0 : Inn x T p X Y 0 i0) (O2 : Out x T p X Y 2 o2) (O3 : Out x T p X Y 3 o3)
    (cov : ∀ t ∈ untouched x T p, i0 ∈ t ∨ o2 ∈ t ∨ o3 ∈ t ∨ X 1 ∈ t ∨ Y 1 ∈ t) : Orth x o2 o3 := by
  by_contra n
  have ln := C.lines
  have ft := C.feet hp
  have D0 := C.D0
  have a0 := C.A0 0; have a1 := C.A0 1; have a2 := C.A0 2; have a3 := C.A0 3
  have g1 := C.g0 1
  obtain ⟨-, s0⟩ := C.inn_slope hp I0
  obtain ⟨-, H2, H20, e2, s2⟩ := C.out_slope hp O2
  obtain ⟨-, H3, H30, e3, s3⟩ := C.out_slope hp O3
  rw [rot0] at s0; rw [rot2] at s2; rw [rot3] at s3
  simp only [neg_neg] at s2 s3
  have b0 : 0 < 1 / A 0 := by positivity
  have b2 : 0 < 1 / A 2 := by positivity
  have b3 : 0 < 1 / A 3 := by positivity
  have acI := I0.2.2.2.2.2
  have ac2 := O2.2.2.2.2.2
  have ac3 := O3.2.2.2.2.2
  have self : ∀ s, ¬Orth x s s := fun s o => orth_ne hx o rfl
  have c02 : ¬Orth x i0 o2 := by
    rw [orth_iff hp C.ax acI ac2, s0, s2]; simp only [dot]
    have : D * (A 0 + 1 / A 0) * H2 = (A 0 + 1 / A 0) * (A 2 + 1 / A 2) := by rw [← e2]; ring
    have := mul_pos a0 b2; have := mul_pos b0 a2; have := mul_pos b0 b2
    intro q; nlinarith
  have c03 : ¬Orth x i0 o3 := by
    rw [orth_iff hp C.ax acI ac3, s0, s3]; simp only [dot]
    have := mul_pos a0 H30; have := mul_pos (mul_pos D0 (add_pos a0 b0)) a3
    intro q; nlinarith
  obtain ⟨t, ht, hm⟩ := sector_four (C.pick' hp) hx hT hp hB C.ax (0, 1) (-1, 1 * D) (by simp) (by simp) (ln.2.1 1) (ln.2.2.2 1)
    (by simp only [dot]; linarith) {i0, o2, o3}
    (by
      rintro u (rfl | rfl | rfl)
      · exact ⟨acI, I0.2.2.2.2.1, by rw [s0]; simp only [dot]; have := mul_pos D0 (add_pos a0 b0); linarith,
          by rw [s0]; simp only [dot]; have := mul_pos (mul_pos D0 (add_pos a0 b0)) D0; linarith⟩
      · exact ⟨ac2, O2.2.2.2.2.1, by rw [s2]; simp only [dot]; linarith, by rw [s2]; simp only [dot]; linarith⟩
      · exact ⟨ac3, O3.2.2.2.2.1, by rw [s3]; simp only [dot]; linarith,
          by rw [s3]; simp only [dot]; have := mul_pos a3 D0; linarith⟩)
    (by
      rintro u (rfl | rfl | rfl) w (rfl | rfl | rfl) o
      exacts [self _ o, c02 o, c03 o, c02 (osymm o), self _ o, n o, c03 (osymm o), n (osymm o), self _ o])
  rcases cov t ht with c | c | c | c | c
  · exact (hm _ c).1 (by simp)
  · exact (hm _ c).1 (by simp)
  · exact (hm _ c).1 (by simp)
  · exact (hm _ c).2.1 (C.acX _) ft.1.2.2.1 (by rw [C.sX, rot1]; simp only [dot]; have : 0 < 1 / A 1 := by positivity
                                                linarith)
  · exact (hm _ c).2.2 (C.acY _) ft.2.2.2.1 (by rw [C.sY, rot1]; simp only [dot]; have := mul_pos (mul_pos g1 D0) D0
                                                linarith)

/-- `O₃ ⟂ O₀`.  `z` is one more ray of the choice: `I₁` in the second shape, and `O₃` again in the first. -/
theorem right_30 (C : Conf x T p a b h h' k k' X Y A g D) (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    {o3 o0 z : V} (O3 : Out x T p X Y 3 o3) (O0 : Out x T p X Y 0 o0) (hz : z = o3 ∨ Inn x T p X Y 1 z)
    (cov : ∀ t ∈ untouched x T p, z ∈ t ∨ o3 ∈ t ∨ o0 ∈ t ∨ X 2 ∈ t ∨ Y 2 ∈ t) : Orth x o3 o0 := by
  by_contra n
  have ln := C.lines
  have ft := C.feet hp
  have D0 := C.D0
  have a0 := C.A0 0; have a1 := C.A0 1; have a2 := C.A0 2; have a3 := C.A0 3
  have g2 := C.g0 2
  obtain ⟨-, H0, H00, e0, s0⟩ := C.out_slope hp O0
  obtain ⟨-, H3, H30, e3, s3⟩ := C.out_slope hp O3
  rw [rot0] at s0; rw [rot3] at s3
  simp only [neg_neg] at s3
  have b0 : 0 < 1 / A 0 := by positivity
  have b1 : 0 < 1 / A 1 := by positivity
  have b3 : 0 < 1 / A 3 := by positivity
  have ac0 := O0.2.2.2.2.2
  have ac3 := O3.2.2.2.2.2
  have self : ∀ s, ¬Orth x s s := fun s o => orth_ne hx o rfl
  have f3 : Active x p o3 ∧ Lonely x p o3 ∧ 0 ≤ dot (slope p a b (x o3)) (-1, 0) ∧ 0 ≤ dot (slope p a b (x o3)) (-1 * D, -1) :=
    ⟨ac3, O3.2.2.2.2.1, by rw [s3]; simp only [dot]; linarith, by rw [s3]; simp only [dot]; linarith⟩
  have key : (Active x p z ∧ Lonely x p z ∧ 0 ≤ dot (slope p a b (x z)) (-1, 0) ∧ 0 ≤ dot (slope p a b (x z)) (-1 * D, -1)) ∧
      ¬Orth x z o3 ∧ ¬Orth x z o0 := by
    rcases hz with rfl | I1
    · exact ⟨f3, self _, n⟩
    · obtain ⟨-, s1⟩ := C.inn_slope hp I1
      rw [rot1] at s1
      have q := mul_pos D0 (add_pos a1 b1)
      refine ⟨⟨I1.2.2.2.2.2, I1.2.2.2.2.1, by rw [s1]; simp only [dot]; linarith, ?_⟩, ?_, ?_⟩
      · rw [s1]; simp only [dot]; have := mul_pos q D0; linarith
      · rw [orth_iff hp C.ax I1.2.2.2.2.2 ac3, s1, s3]; simp only [dot]
        have : D * (A 1 + 1 / A 1) * H3 = (A 1 + 1 / A 1) * (A 3 + 1 / A 3) := by rw [← e3]; ring
        have := mul_pos a1 b3; have := mul_pos b1 a3; have := mul_pos b1 b3
        intro q; nlinarith
      · rw [orth_iff hp C.ax I1.2.2.2.2.2 ac0, s1, s0]; simp only [dot]
        have := mul_pos q a0; have := mul_pos a1 H00
        intro q; nlinarith
  obtain ⟨t, ht, hm⟩ := sector_four (C.pick hp) hx hT hp hB C.ax (-1, 0) (-1 * D, -1) (by simp) (by simp) (ln.1 _) (ln.2.2.1 _)
    (by simp only [dot]; linarith) {z, o3, o0}
    (by
      rintro u (rfl | rfl | rfl)
      · exact key.1
      · exact f3
      · exact ⟨ac0, O0.2.2.2.2.1, by rw [s0]; simp only [dot]; linarith,
          by rw [s0]; simp only [dot]; have := mul_pos a0 D0; linarith⟩)
    (by
      rintro u (rfl | rfl | rfl) w (rfl | rfl | rfl) o
      exacts [self _ o, key.2.1 o, key.2.2 o, key.2.1 (osymm o), self _ o, n o, key.2.2 (osymm o), n (osymm o), self _ o])
  rcases cov t ht with c | c | c | c | c
  · exact (hm _ c).1 (by simp)
  · exact (hm _ c).1 (by simp)
  · exact (hm _ c).1 (by simp)
  · exact (hm _ c).2.1 (C.acX _) ft.1.2.1 (by rw [C.sX, rot2]; simp only [dot]; have : 0 < 1 / A 2 := by positivity
                                              linarith)
  · exact (hm _ c).2.2 (C.acY _) ft.2.2.1 (by rw [C.sY, rot2]; simp only [dot]; have := mul_pos (mul_pos g2 D0) D0
                                              linarith)

/-- `O₁ ⟂ O₂` in the first shape. -/
theorem right_12 (C : Conf x T p a b h h' k k' X Y A g D) (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    {o1 o2 : V} (O1 : Out x T p X Y 1 o1) (O2 : Out x T p X Y 2 o2)
    (cov : ∀ t ∈ untouched x T p, o1 ∈ t ∨ o2 ∈ t ∨ X 0 ∈ t ∨ Y 0 ∈ t) : Orth x o1 o2 := by
  by_contra n
  have ln := C.lines
  have ft := C.feet hp
  have D0 := C.D0
  have a0 := C.A0 0; have a1 := C.A0 1; have a2 := C.A0 2
  have g0 := C.g0 0
  obtain ⟨-, H1, H10, e1, s1⟩ := C.out_slope hp O1
  obtain ⟨-, H2, H20, e2, s2⟩ := C.out_slope hp O2
  rw [rot1] at s1; rw [rot2] at s2
  simp only [neg_neg] at s1 s2
  have b1 : 0 < 1 / A 1 := by positivity
  have self : ∀ s, ¬Orth x s s := fun s o => orth_ne hx o rfl
  obtain ⟨t, ht, hm⟩ := sector_four (C.pick hp) hx hT hp hB C.ax (1, 0) (1 * D, 1) (by simp) (by simp) (ln.1 _) (ln.2.2.1 _)
    (by simp only [dot]; linarith) {o1, o2}
    (by
      rintro u (rfl | rfl)
      · exact ⟨O1.2.2.2.2.2, O1.2.2.2.2.1, by rw [s1]; simp only [dot]; linarith, by rw [s1]; simp only [dot]; linarith⟩
      · exact ⟨O2.2.2.2.2.2, O2.2.2.2.2.1, by rw [s2]; simp only [dot]; linarith,
          by rw [s2]; simp only [dot]; have := mul_pos a2 D0; linarith⟩)
    (by
      rintro u (rfl | rfl) w (rfl | rfl) o
      exacts [self _ o, n o, n (osymm o), self _ o])
  rcases cov t ht with c | c | c | c
  · exact (hm _ c).1 (by simp)
  · exact (hm _ c).1 (by simp)
  · exact (hm _ c).2.1 (C.acX _) ft.1.1 (by rw [C.sX, rot0]; simp only [dot]; have : 0 < 1 / A 0 := by positivity
                                            linarith)
  · exact (hm _ c).2.2 (C.acY _) ft.2.1 (by rw [C.sY, rot0]; simp only [dot]; have := mul_pos (mul_pos g0 D0) D0
                                            linarith)

/-- `I₀ ⟂ I₁` in the second shape. -/
theorem right_01 (C : Conf x T p a b h h' k k' X Y A g D) (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    {i0 i1 o3 : V} (I0 : Inn x T p X Y 0 i0) (I1 : Inn x T p X Y 1 i1) (O3 : Out x T p X Y 3 o3)
    (cov : ∀ t ∈ untouched x T p, i0 ∈ t ∨ i1 ∈ t ∨ o3 ∈ t ∨ X 2 ∈ t ∨ Y 1 ∈ t) : Orth x i0 i1 := by
  by_contra n
  have ln := C.lines
  have ft := C.feet hp
  have D0 := C.D0
  have a0 := C.A0 0; have a1 := C.A0 1; have a2 := C.A0 2; have a3 := C.A0 3
  have g1 := C.g0 1
  obtain ⟨-, s0⟩ := C.inn_slope hp I0
  obtain ⟨-, s1⟩ := C.inn_slope hp I1
  obtain ⟨-, H3, H30, e3, s3⟩ := C.out_slope hp O3
  rw [rot0] at s0; rw [rot1] at s1; rw [rot3] at s3
  simp only [neg_neg] at s1 s3
  have b0 : 0 < 1 / A 0 := by positivity
  have b1 : 0 < 1 / A 1 := by positivity
  have b3 : 0 < 1 / A 3 := by positivity
  have q0 := mul_pos D0 (add_pos a0 b0)
  have q1 := mul_pos D0 (add_pos a1 b1)
  have acI := I0.2.2.2.2.2
  have ac1 := I1.2.2.2.2.2
  have ac3 := O3.2.2.2.2.2
  have self : ∀ s, ¬Orth x s s := fun s o => orth_ne hx o rfl
  have c03 : ¬Orth x i0 o3 := by
    rw [orth_iff hp C.ax acI ac3, s0, s3]; simp only [dot]
    have := mul_pos a0 H30; have := mul_pos q0 a3
    intro q; nlinarith
  have c13 : ¬Orth x i1 o3 := by
    rw [orth_iff hp C.ax ac1 ac3, s1, s3]; simp only [dot]
    have : D * (A 1 + 1 / A 1) * H3 = (A 1 + 1 / A 1) * (A 3 + 1 / A 3) := by rw [← e3]; ring
    have := mul_pos a1 b3; have := mul_pos b1 a3; have := mul_pos b1 b3
    intro q; nlinarith
  obtain ⟨t, ht, hm⟩ := sector_four (C.pick_mixed hp) hx hT hp hB C.ax (-1, 0) (-1, 1 * D) (by simp) (by simp) (ln.1 _)
    (ln.2.2.2 1) (by simp only [dot]; linarith) {i0, i1, o3}
    (by
      rintro u (rfl | rfl | rfl)
      · exact ⟨acI, I0.2.2.2.2.1, by rw [s0]; simp only [dot]; linarith,
          by rw [s0]; simp only [dot]; have := mul_pos q0 D0; linarith⟩
      · exact ⟨ac1, I1.2.2.2.2.1, by rw [s1]; simp only [dot]; linarith,
          by rw [s1]; simp only [dot]; have := mul_pos D0 b1; linarith⟩
      · exact ⟨ac3, O3.2.2.2.2.1, by rw [s3]; simp only [dot]; linarith,
          by rw [s3]; simp only [dot]; have := mul_pos a3 D0; linarith⟩)
    (by
      rintro u (rfl | rfl | rfl) w (rfl | rfl | rfl) o
      exacts [self _ o, n o, c03 o, n (osymm o), self _ o, c13 o, c03 (osymm o), c13 (osymm o), self _ o])
  rcases cov t ht with c | c | c | c | c
  · exact (hm _ c).1 (by simp)
  · exact (hm _ c).1 (by simp)
  · exact (hm _ c).1 (by simp)
  · exact (hm _ c).2.1 (C.acX _) ft.1.2.1 (by rw [C.sX, rot2]; simp only [dot]; have : 0 < 1 / A 2 := by positivity
                                              linarith)
  · exact (hm _ c).2.2 (C.acY _) ft.2.2.2.1 (by rw [C.sY, rot1]; simp only [dot]; have := mul_pos (mul_pos g1 D0) D0
                                                linarith)

/-- **Section 2, first shape**: `O₁ ⟂ O₂ ⟂ O₃ ⟂ O₀`. -/
theorem together_right (C : Conf x T p a b h h' k k' X Y A g D) (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    (S : Together x T p X Y I O) : Orth x (O 1) (O 2) ∧ Orth x (O 2) (O 3) ∧ Orth x (O 3) (O 0) := by
  obtain ⟨i0, o0, o1, o2, o3, all⟩ := S
  refine ⟨C.right_12 hx hT hp hB o1 o2 fun t ht => ?_, C.right_23 hx hT hp hB i0 o2 o3 fun t ht => ?_,
    C.right_30 hx hT hp hB o3 o0 (Or.inl rfl) fun t ht => ?_⟩ <;>
  rcases all t ht with e | e | e | e | e <;> rw [e] <;> simp

/-- **Section 2, second shape**: `O₂ ⟂ O₃ ⟂ O₀` and `I₀ ⟂ I₁`. -/
theorem apart_right (C : Conf x T p a b h h' k k' X Y A g D) (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    (S : Apart x T p X Y I O) : Orth x (O 2) (O 3) ∧ Orth x (O 3) (O 0) ∧ Orth x (I 0) (I 1) := by
  obtain ⟨i0, o0, i1, o2, o3, all⟩ := S
  refine ⟨C.right_23 hx hT hp hB i0 o2 o3 fun t ht => ?_, C.right_30 hx hT hp hB o3 o0 (Or.inr i1) fun t ht => ?_,
    C.right_01 hx hT hp hB i0 i1 o3 fun t ht => ?_⟩ <;>
  rcases all t ht with e | e | e | e | e <;> rw [e] <;> simp

/-- The positive root of `t² - 1 = D t`. -/
theorem same_ratio {α β γ : ℝ} (α0 : 0 < α) (_ : 0 < β) (γ0 : 0 < γ) {D : ℝ} (h1 : α ^ 2 - β ^ 2 = D * α * β)
    (h2 : β ^ 2 - γ ^ 2 = D * β * γ) : α * γ = β * β := by
  have : (α * γ - β * β) * (α + γ) = 0 := by linear_combination γ * h1 - α * h2
  have q : 0 < α + γ := by positivity
  linarith [(mul_eq_zero.1 this).resolve_right q.ne']

/-- **Formula (4)**: all heights in the first shape. -/
theorem together_heights (C : Conf x T p a b h h' k k' X Y A g D) (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    (S : Together x T p X Y I O) : ∃ K : ℝ, 0 < K ∧ A 3 = K * A 0 ∧ A 2 = K ^ 2 * A 0 ∧ A 1 = K ^ 3 * A 0 ∧ D * K ^ 3 = 1 ∧
      (K ^ 2) ^ 2 = K ^ 2 + 1 := by
  obtain ⟨r1, r2, r3⟩ := C.together_right hx hT hp hB S
  obtain ⟨i0, o0, o1, o2, o3, all⟩ := S
  have a0 := C.A0 0; have a1 := C.A0 1; have a2 := C.A0 2; have a3 := C.A0 3
  have q1 := C.outer_ratio hp o1 o2 r1
  have q2 := C.outer_ratio hp o2 o3 r2
  have q3 := C.outer_ratio hp o3 o0 r3
  rw [show (1 + 1 : ZMod 4) = 2 from rfl] at q1
  rw [show (2 + 1 : ZMod 4) = 3 from rfl] at q2
  rw [show (3 + 1 : ZMod 4) = 0 from rfl] at q3
  have g1 := (C.inn_slope hp i0).1
  have g2 := (C.out_slope hp o1).1
  rw [show (0 + 2 : ZMod 4) = 2 from rfl] at g1
  rw [show (1 + 1 : ZMod 4) = 2 from rfl] at g2
  rw [g2] at g1
  have s1 := same_ratio a1 a2 a3 q1 q2
  have s2 := same_ratio a2 a3 a0 q2 q3
  have e2 : A 2 = (A 3 / A 0) ^ 2 * A 0 := by field_simp; linarith
  have e1 : A 1 = (A 3 / A 0) ^ 3 * A 0 := by
    apply mul_right_cancel₀ a3.ne'; rw [s1, e2]; field_simp
  refine ⟨A 3 / A 0, by positivity, by field_simp, e2, e1, ?_, ?_⟩
  · rw [e1] at g1
    apply mul_right_cancel₀ a0.ne'; linarith
  · have k : (A 3 / A 0) ^ 2 - 1 = D * (A 3 / A 0) := by field_simp; linarith
    have k3 : D * (A 3 / A 0) ^ 3 = 1 := by
      rw [e1] at g1
      apply mul_right_cancel₀ a0.ne'; linarith
    linear_combination (A 3 / A 0) ^ 2 * k + k3

/-- **Formula (5)**: all heights in the second shape. -/
theorem apart_heights (C : Conf x T p a b h h' k k' X Y A g D) (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    (S : Apart x T p X Y I O) : ∃ K : ℝ, 0 < K ∧ A 3 = K * A 0 ∧ A 2 = K ^ 2 * A 0 ∧ A 1 = K ^ 2 * D * A 0 ∧ K ^ 2 - 1 = D * K ∧
      (K ^ 2) ^ 3 - 2 * (K ^ 2) ^ 2 - 1 = 0 := by
  obtain ⟨r1, r2, r3⟩ := C.apart_right hx hT hp hB S
  obtain ⟨i0, o0, i1, o2, o3, all⟩ := S
  have a0 := C.A0 0; have a1 := C.A0 1; have a2 := C.A0 2; have a3 := C.A0 3
  have D0 := C.D0
  have q1 := C.outer_ratio hp o2 o3 r1
  have q2 := C.outer_ratio hp o3 o0 r2
  have q3 := C.inner_ratio hp i0 i1 r3
  rw [show (2 + 1 : ZMod 4) = 3 from rfl] at q1
  rw [show (3 + 1 : ZMod 4) = 0 from rfl] at q2
  rw [show (0 + 1 : ZMod 4) = 1 from rfl] at q3
  have g1 := (C.inn_slope hp i1).1
  have g2 := (C.out_slope hp o2).1
  rw [show (1 + 2 : ZMod 4) = 3 from rfl] at g1
  rw [show (2 + 1 : ZMod 4) = 3 from rfl] at g2
  rw [g2] at g1
  have s := same_ratio a2 a3 a0 q1 q2
  have e2 : A 2 = (A 3 / A 0) ^ 2 * A 0 := by field_simp; linarith
  have K0 : 0 < A 3 / A 0 := by positivity
  have k : (A 3 / A 0) ^ 2 - 1 = D * (A 3 / A 0) := by field_simp; linarith
  have e3 : A 3 = A 3 / A 0 * A 0 := by field_simp
  generalize A 3 / A 0 = K at *
  have e1 : A 1 = K ^ 2 * D * A 0 := by rw [← g1, e2]; ring
  refine ⟨K, K0, e3, e2, e1, k, ?_⟩
  -- `U² D² = U + 1`
  have m : K ^ 4 * D ^ 2 - 1 = K ^ 2 := by
    rw [e1] at q3
    apply mul_left_cancel₀ (mul_pos D0 (pow_pos a0 2)).ne'
    linear_combination q3
  linear_combination m + K ^ 2 * (K ^ 2 - 1 + D * K) * k

end Conf

end FifthNeighbour
