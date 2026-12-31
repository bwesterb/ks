import ProjectedSigns.Signs
import QuadrantSwitches.Main

/-! The order of five untouched bases (057zd, section 1): tools. -/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches

namespace ProjectedSigns

section axes
variable {p a b y : E}

theorem turn_once (A : Axes p a b) : Axes p b (-a) :=
  ⟨A.norm_b, by rw [norm_neg]; exact A.norm_a, by rw [inner_neg_right, real_inner_comm, A.ab, neg_zero], A.pb,
    by rw [inner_neg_right, A.pa, neg_zero]⟩

theorem turn_once_quadrant (hp : p ≠ 0) (A : Axes p a b) (hy : ∀ r : ℝ, y ≠ r • p) :
    quadrant p b (-a) y = quadrant p a b y - 1 ∧ angle p b (-a) y = angle p a b y := by
  have n := A.plane' hp hy
  have n' : ¬(side p y * ⟪y, b⟫_ℝ = 0 ∧ side p y * ⟪y, -a⟫_ℝ = 0) := by
    rw [inner_neg_right]; rintro ⟨h1, h2⟩; exact n ⟨by linarith, h1⟩
  obtain ⟨h1, h2⟩ := quarter n'
  have e : -(side p y * ⟪y, -a⟫_ℝ) = side p y * ⟪y, a⟫_ℝ := by rw [inner_neg_right]; ring
  rw [e] at h1 h2
  constructor
  · unfold quadrant; rw [h1]; ring
  · unfold angle; rw [h2]

/-- The axes can be turned by any number of quarter-turns; the angles modulo 90 degrees stay. -/
theorem turn_axes (hp : p ≠ 0) (A : Axes p a b) (q : ZMod 4) : ∃ a' b', Axes p a' b' ∧
    ∀ y, (∀ r : ℝ, y ≠ r • p) → quadrant p a' b' y = quadrant p a b y - q ∧ angle p a' b' y = angle p a b y := by
  have go : ∀ n : ℕ, ∃ a' b', Axes p a' b' ∧
      ∀ y, (∀ r : ℝ, y ≠ r • p) → quadrant p a' b' y = quadrant p a b y - n ∧ angle p a' b' y = angle p a b y := by
    intro n
    induction n with
    | zero => exact ⟨a, b, A, fun y _ => by simp⟩
    | succ n ih =>
      obtain ⟨a', b', A', H⟩ := ih
      refine ⟨b', -a', turn_once A', fun y hy => ?_⟩
      obtain ⟨h1, h2⟩ := H y hy
      obtain ⟨h3, h4⟩ := turn_once_quadrant hp A' hy
      exact ⟨by rw [h3, h1]; push_cast; ring, h4.trans h2⟩
  have := go q.val
  rwa [ZMod.natCast_zmod_val] at this

theorem residue_nonneg {X Y : ℝ} (h : ¬(X = 0 ∧ Y = 0)) : 0 ≤ residue X Y := by
  obtain ⟨P, R, hP, hR, e, -⟩ := quad_form h
  rw [e]; exact div_nonneg hR hP.le

theorem angle_nonneg (hp : p ≠ 0) (A : Axes p a b) (hy : ∀ r : ℝ, y ≠ r • p) : 0 ≤ angle p a b y := residue_nonneg (A.plane' hp hy)

/-- Axes along two perpendicular horizontal vectors: their neighbours have the angle 0 modulo 90 degrees. -/
theorem axes_along {u w : E} (hu : u ≠ 0) (hw : w ≠ 0) (pu : ⟪p, u⟫_ℝ = 0) (pw : ⟪p, w⟫_ℝ = 0) (uw : ⟪u, w⟫_ℝ = 0) :
    Axes p (‖u‖⁻¹ • u) (‖w‖⁻¹ • w) ∧ ∀ y, ⟪u, y⟫_ℝ = 0 ∨ ⟪w, y⟫_ℝ = 0 → angle p (‖u‖⁻¹ • u) (‖w‖⁻¹ • w) y = 0 := by
  have nu : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have nw : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  refine ⟨⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nu], by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nw],
    by rw [real_inner_smul_left, real_inner_smul_right, uw]; ring, by rw [real_inner_smul_right, pu, mul_zero],
    by rw [real_inner_smul_right, pw, mul_zero]⟩, fun y h => ?_⟩
  unfold angle residue quad
  rcases h with h | h
  · have e : ⟪y, ‖u‖⁻¹ • u⟫_ℝ = 0 := by rw [real_inner_smul_right, real_inner_comm, h, mul_zero]
    rw [e, mul_zero]; simp
  · have e : ⟪y, ‖w‖⁻¹ • w⟫_ℝ = 0 := by rw [real_inner_smul_right, real_inner_comm, h, mul_zero]
    rw [e, mul_zero]
    split_ifs <;> simp
end axes

/-! ### Counting -/

/-- At most four in each quadrant, fifteen in all: one quadrant has three. -/
theorem defect_step {f g : ZMod 4 → ℕ} (q : ZMod 4) (f4 : ∀ j, f j ≤ 4) (fs : ∑ j, f j = 15) (g4 : ∀ j, g j ≤ 4)
    (h : ∀ j, g j + (if q = j then 1 else 0) = f j + if q - 1 = j then 1 else 0) : f (q - 1) = 3 ∧ g q = 3 := by
  rw [sum4] at fs
  have a0 := f4 0; have a1 := f4 1; have a2 := f4 2; have a3 := f4 3
  have b0 := g4 0; have b1 := g4 1; have b2 := g4 2; have b3 := g4 3
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have key : ∀ q : ZMod 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
  rcases key q with rfl | rfl | rfl | rfl
  · have e : (0 : ZMod 4) - 1 = 3 := by decide
    rw [e] at h0 h1 h2 h3 ⊢
    simp [(by decide : (0 : ZMod 4) ≠ 1), (by decide : (0 : ZMod 4) ≠ 2), (by decide : (0 : ZMod 4) ≠ 3), (by decide : (3 : ZMod 4) ≠ 0),
      (by decide : (3 : ZMod 4) ≠ 1), (by decide : (3 : ZMod 4) ≠ 2)] at h0 h1 h2 h3; omega
  · have e : (1 : ZMod 4) - 1 = 0 := by decide
    rw [e] at h0 h1 h2 h3 ⊢
    simp [(by decide : (0 : ZMod 4) ≠ 1), (by decide : (0 : ZMod 4) ≠ 2), (by decide : (0 : ZMod 4) ≠ 3), (by decide : (1 : ZMod 4) ≠ 0),
      (by decide : (1 : ZMod 4) ≠ 3), (by decide : (1 : ZMod 4) ≠ 2)] at h0 h1 h2 h3; omega
  · have e : (2 : ZMod 4) - 1 = 1 := by decide
    rw [e] at h0 h1 h2 h3 ⊢
    simp [(by decide : (2 : ZMod 4) ≠ 1), (by decide : (2 : ZMod 4) ≠ 0), (by decide : (2 : ZMod 4) ≠ 3), (by decide : (1 : ZMod 4) ≠ 0),
      (by decide : (1 : ZMod 4) ≠ 3), (by decide : (1 : ZMod 4) ≠ 2)] at h0 h1 h2 h3; omega
  · have e : (3 : ZMod 4) - 1 = 2 := by decide
    rw [e] at h0 h1 h2 h3 ⊢
    simp [(by decide : (2 : ZMod 4) ≠ 1), (by decide : (2 : ZMod 4) ≠ 0), (by decide : (2 : ZMod 4) ≠ 3), (by decide : (3 : ZMod 4) ≠ 0),
      (by decide : (3 : ZMod 4) ≠ 1), (by decide : (3 : ZMod 4) ≠ 2)] at h0 h1 h2 h3; omega

theorem defect_unique {f : ZMod 4 → ℕ} (f4 : ∀ j, f j ≤ 4) (fs : ∑ j, f j = 15) {d d' : ZMod 4} (h : f d ≤ 3) (h' : f d' ≤ 3) :
    d = d' := by
  rw [sum4] at fs
  have a0 := f4 0; have a1 := f4 1; have a2 := f4 2; have a3 := f4 3
  have key : ∀ q : ZMod 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
  rcases key d with rfl | rfl | rfl | rfl <;> rcases key d' with rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; omega)

section
variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p a b : E}

/-- The occurrences in untouched bases of the rays with colour `j`. -/
noncomputable def cnt (x : V → E) (T : Finset (Finset V)) (p : E) (k : V → ZMod 4) (j : ZMod 4) : ℕ :=
  ∑ u, if k u = j then mult x T p u else 0

open Classical in
/-- Every admissible assignment of quadrants leaves at most four occurrences in each quadrant. -/
theorem cnt_le (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (h5 : (untouched x T p).card = 5) {k : V → ZMod 4}
    (hk : Fits x p k) (hP : Proper x p k) : (∀ j, cnt x T p k j ≤ 4) ∧ ∑ j, cnt x T p k j = 15 := by
  have e : ∀ j, cnt x T p k j = ∑ u with k u = j, mult x T p u := fun j => by unfold cnt; rw [Finset.sum_filter]
  have h1 := fun j => misses_add hx hT hP (p := p) j
  have h2 := sum_misses hx hT hP (p := p)
  have h3 : ∀ j, 1 ≤ misses x T p k j := by
    intro j
    obtain ⟨t, ht, H⟩ := missed hx hT hp hB hk (hP.free j)
    unfold misses
    exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, H⟩⟩
  constructor
  · intro j; rw [e]; have := h1 j; have := h3 j; omega
  · have : ∑ j, (misses x T p k j + cnt x T p k j) = 20 := by
      rw [Finset.sum_congr rfl fun j _ => by rw [e, h1 j, h5]]; rfl
    rw [Finset.sum_add_distrib, h2, h5] at this; omega

open Classical in
/-- One ray that occurs once goes back by one quadrant. -/
theorem cnt_step {k k' : V → ZMod 4} {z : V} (hz : mult x T p z = 1) (h1 : k' z = k z - 1)
    (h2 : ∀ u, mult x T p u ≠ 0 → u ≠ z → k' u = k u) (j : ZMod 4) :
    cnt x T p k' j + (if k z = j then 1 else 0) = cnt x T p k j + if k z - 1 = j then 1 else 0 := by
  unfold cnt
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z), ← Finset.add_sum_erase _ (fun u => if k u = j then _ else _) (Finset.mem_univ z)]
  have : ∑ u ∈ Finset.univ.erase z, (if k' u = j then mult x T p u else 0) = ∑ u ∈ Finset.univ.erase z, if k u = j then mult x T p u else 0 := by
    refine Finset.sum_congr rfl fun u hu => ?_
    by_cases m : mult x T p u = 0
    · simp [m]
    · rw [h2 u m (Finset.mem_erase.1 hu).1]
  rw [this, hz, h1]; ring

end

end ProjectedSigns
