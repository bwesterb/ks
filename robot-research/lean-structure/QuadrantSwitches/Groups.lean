import QuadrantSwitches.Core
import QuadrantSwitches.Plane
import TriangleRules.Rules

/-! The groups, the quadrants of the rays, and inequality (2) for a set of groups with one angle modulo 90 degrees. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies

namespace QuadrantSwitches

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {p a b : E}

/-! ### Common perpendiculars -/

theorem ray_unique (hx : IsRays x) {b d : E} (hb : b ≠ 0) (hd : ∀ r : ℝ, d ≠ r • b) {u w : V} (ub : ⟪b, x u⟫_ℝ = 0)
    (ud : ⟪d, x u⟫_ℝ = 0) (wb : ⟪b, x w⟫_ℝ = 0) (wd : ⟪d, x w⟫_ℝ = 0) : u = w := by
  by_contra n
  obtain ⟨r, hr⟩ := perp_unique hb (hx.ne_zero u) hd (by rwa [real_inner_comm]) (by rwa [real_inner_comm])
    (c := x w) (by rwa [real_inner_comm]) (by rwa [real_inner_comm])
  exact hx.not_parallel u w n r hr

/-- A horizontal ray has at most one horizontal neighbour. -/
theorem mate_unique (hx : IsRays x) (hp : p ≠ 0) {h h₁ h₂ : V} (hh : Horizontal x p h) (h1 : Horizontal x p h₁)
    (h2 : Horizontal x p h₂) (o1 : Orth x h h₁) (o2 : Orth x h h₂) : h₁ = h₂ :=
  ray_unique hx hp (hh.off hx hp) h1 o1 h2 o2

/-- An active ray has at most one horizontal neighbour. -/
theorem foot_unique (hx : IsRays x) (hp : p ≠ 0) {u h₁ h₂ : V} (hu : Active x p u) (h1 : Horizontal x p h₁)
    (h2 : Horizontal x p h₂) (o1 : Orth x h₁ u) (o2 : Orth x h₂ u) : h₁ = h₂ :=
  ray_unique hx hp hu.2 h1 (osymm o1) h2 (osymm o2)

/-- Two rays have at most one common neighbour. -/
theorem common_unique (hx : IsRays x) {u w y z : V} (n : u ≠ w) (h1 : Orth x u y) (h2 : Orth x w y) (h3 : Orth x u z)
    (h4 : Orth x w z) : y = z :=
  ray_unique hx (hx.ne_zero u) (hx.not_parallel u w n) h1 h2 h3 h4

theorem Mates.symm {h h' : V} (m : Mates x p h h') : Mates x p h' h :=
  ⟨m.2.1, m.1, m.2.2.imp Eq.symm osymm⟩

theorem Mates.trans (hx : IsRays x) (hp : p ≠ 0) {h h' h'' : V} (m : Mates x p h h') (n : Mates x p h' h'') :
    Mates x p h h'' := by
  refine ⟨m.1, n.2.1, ?_⟩
  rcases m.2.2 with e | o
  · subst e; exact n.2.2
  · rcases n.2.2 with e | o'
    · subst e; exact Or.inr o
    · exact Or.inl (mate_unique hx hp n.1 m.1 n.2.1 (osymm o) o')

theorem Mates.refl {h : V} (hh : Horizontal x p h) : Mates x p h h := ⟨hh, hh, Or.inl rfl⟩

theorem SameGroup.refl {u : V} (hu : Active x p u) : SameGroup x p u u := ⟨hu, hu, Or.inl rfl⟩

theorem SameGroup.symm {u w : V} (h : SameGroup x p u w) : SameGroup x p w u := by
  obtain ⟨h1, h2, rfl | ⟨h, h', m, o, o'⟩⟩ := h
  · exact ⟨h1, h1, Or.inl rfl⟩
  · exact ⟨h2, h1, Or.inr ⟨h', h, m.symm, o', o⟩⟩

theorem SameGroup.trans (hx : IsRays x) (hp : p ≠ 0) {u w z : V} (h : SameGroup x p u w) (g : SameGroup x p w z) :
    SameGroup x p u z := by
  obtain ⟨h1, h2, rfl | ⟨h, h', m, o, o'⟩⟩ := h
  · exact g
  obtain ⟨g1, g2, rfl | ⟨k, k', n, q, q'⟩⟩ := g
  · exact ⟨h1, h2, Or.inr ⟨h, h', m, o, o'⟩⟩
  obtain rfl := foot_unique hx hp h2 m.2.1 n.1 o' q
  exact ⟨h1, g2, Or.inr ⟨h, k', m.trans hx hp n, o, q'⟩⟩

/-! ### Coordinates -/

theorem Axes.frame (hp : p ≠ 0) (A : Axes p a b) : IsFrame a b (‖p‖⁻¹ • p) := by
  refine ⟨A.norm_a, A.norm_b, ?_, A.ab, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp)]
  · rw [real_inner_smul_right, real_inner_comm, A.pa, mul_zero]
  · rw [real_inner_smul_right, real_inner_comm, A.pb, mul_zero]

theorem exists_axes (hp : p ≠ 0) : ∃ a b, Axes p a b := by
  obtain ⟨q, hq, h⟩ : ∃ q : E, q ≠ 0 ∧ ⟪p, q⟫_ℝ = 0 := by
    by_cases h : p 0 = 0
    · exact ⟨!₂[1, 0, 0], fun e => by simpa using congrArg (fun z : E => z 0) e, by rw [inner_eq]; simp [h]⟩
    · exact ⟨!₂[p 1, -p 0, 0], fun e => h (by simpa using congrArg (fun z : E => z 1) e), by rw [inner_eq]; simp; ring⟩
  obtain ⟨c, a, b, ⟨n1, n2, n3, h1, h2, h3⟩, ⟨r, hr, e⟩, -⟩ := exists_frame hp hq h
  subst e
  rw [real_inner_smul_left] at h1 h2
  exact ⟨a, b, n2, n3, h3, (mul_eq_zero.1 h1).resolve_left hr, (mul_eq_zero.1 h2).resolve_left hr⟩

theorem Axes.inner (hp : p ≠ 0) (A : Axes p a b) (u w : E) :
    ⟪u, w⟫_ℝ = ⟪u, a⟫_ℝ * ⟪w, a⟫_ℝ + ⟪u, b⟫_ℝ * ⟪w, b⟫_ℝ + (‖p‖⁻¹) ^ 2 * (⟪p, u⟫_ℝ * ⟪p, w⟫_ℝ) := by
  rw [(A.frame hp).inner u w, real_inner_smul_right, real_inner_smul_right, real_inner_comm p u, real_inner_comm p w]
  ring

theorem Axes.plane (hp : p ≠ 0) (A : Axes p a b) {u : E} (hu : ∀ r : ℝ, u ≠ r • p) :
    ¬(⟪u, a⟫_ℝ = 0 ∧ ⟪u, b⟫_ℝ = 0) := by
  rintro ⟨h1, h2⟩
  have := (A.frame hp).repr u
  rw [h1, h2, zero_smul, zero_smul, zero_add, zero_add, smul_smul] at this
  exact hu _ this

theorem side_cases (p y : E) : side p y = 1 ∨ side p y = -1 := by unfold side; split_ifs <;> simp
theorem side_ne (p y : E) : side p y ≠ 0 := by rcases side_cases p y with h | h <;> rw [h] <;> norm_num
theorem side_pos {p y : E} (h : ⟪p, y⟫_ℝ ≠ 0) : 0 < side p y * ⟪p, y⟫_ℝ := by
  unfold side; split_ifs with c
  · linarith
  · rw [one_mul]; exact lt_of_le_of_ne (not_lt.1 c) h.symm

theorem Axes.plane' (hp : p ≠ 0) (A : Axes p a b) {u : E} (hu : ∀ r : ℝ, u ≠ r • p) :
    ¬(side p u * ⟪u, a⟫_ℝ = 0 ∧ side p u * ⟪u, b⟫_ℝ = 0) := by
  simpa [side_ne] using A.plane hp hu

/-- A horizontal ray and a neighbour: neighbouring quadrants, equal angle modulo 90 degrees. -/
theorem geo_right (hx : IsRays x) (hp : p ≠ 0) (A : Axes p a b) {h u : V} (hh : Horizontal x p h)
    (hu : Horizontal x p u ∨ Active x p u) (o : Orth x h u) :
    (quadrant p a b (x u) = quadrant p a b (x h) + 1 ∨ quadrant p a b (x u) = quadrant p a b (x h) + 3) ∧
      angle p a b (x h) = angle p a b (x u) := by
  refine right (A.plane' hp (hh.off hx hp)) (A.plane' hp (hu.elim (fun h => h.off hx hp) fun h => h.2)) ?_
  have o : ⟪x h, x u⟫_ℝ = 0 := o
  have hh : ⟪p, x h⟫_ℝ = 0 := hh
  rw [A.inner hp, hh] at o
  linear_combination side p (x h) * side p (x u) * o

/-- Perpendicular active rays: different quadrants, and from a quadrant to the next one the angle modulo 90 degrees
increases (the arrows of 051k). -/
theorem geo_obtuse (hp : p ≠ 0) (A : Axes p a b) {u w : V} (hu : Active x p u) (hw : Active x p w) (o : Orth x u w) :
    quadrant p a b (x u) ≠ quadrant p a b (x w) ∧
      (quadrant p a b (x w) = quadrant p a b (x u) + 1 → angle p a b (x u) < angle p a b (x w)) := by
  refine obtuse ?_
  have o : ⟪x u, x w⟫_ℝ = 0 := o
  rw [A.inner hp] at o
  have h1 := mul_pos (side_pos hu.1) (side_pos hw.1)
  have h2 : 0 < (‖p‖⁻¹) ^ 2 := by have := norm_pos_iff.2 hp; positivity
  have h3 := mul_pos h2 h1
  have : side p (x u) * ⟪x u, a⟫_ℝ * (side p (x w) * ⟪x w, a⟫_ℝ) + side p (x u) * ⟪x u, b⟫_ℝ * (side p (x w) * ⟪x w, b⟫_ℝ)
      = -((‖p‖⁻¹) ^ 2 * (side p (x u) * ⟪p, x u⟫_ℝ * (side p (x w) * ⟪p, x w⟫_ℝ))) := by
    linear_combination side p (x u) * side p (x w) * o
  linarith

/-! ### Moving the borders -/

/-- A set of rays that contains with a horizontal ray all its neighbours, and conversely. -/
def Whole (x : V → E) (p : E) (L : Set V) : Prop :=
  ∀ h u, Horizontal x p h → (Horizontal x p u ∨ Active x p u) → Orth x h u → (h ∈ L ↔ u ∈ L)

/-- The quadrants after the borders have passed the rays of `L`. -/
noncomputable def moved (x : V → E) (p a b : E) (L : Set V) (u : V) : ZMod 4 :=
  quadrant p a b (x u) - if u ∈ L then 1 else 0

theorem moved_fits (hx : IsRays x) (hp : p ≠ 0) (A : Axes p a b) {L : Set V} (hL : Whole x p L) :
    Fits x p (moved x p a b L) := by
  constructor
  · intro h u hh hu o
    have := (geo_right hx hp A hh hu o).1
    unfold moved
    simp only [hL h u hh hu o]
    rcases this with e | e <;> rw [e]
    · left; ring
    · right; ring
  · intro h u w hh hu hw o o1 o2
    have := (geo_obtuse hp A hu hw o).1
    unfold moved
    simp only [← hL h u hh (Or.inr hu) o1, ← hL h w hh (Or.inr hw) o2]
    exact fun e => this (sub_left_inj.1 e)

theorem moved_proper (hp : p ≠ 0) (A : Axes p a b) {L : Set V}
    (hL : ∀ u w, Active x p u → Active x p w → w ∈ L → angle p a b (x u) < angle p a b (x w) → u ∈ L) :
    Proper x p (moved x p a b L) := by
  intro u w hu hw o
  obtain ⟨h1, h2⟩ := geo_obtuse hp A hu hw o
  obtain ⟨-, h3⟩ := geo_obtuse hp A hw hu (osymm o)
  unfold moved
  by_cases cu : u ∈ L <;> by_cases cw : w ∈ L <;> simp only [cu, cw, ite_true, ite_false, sub_zero]
  · exact fun e => h1 (sub_left_inj.1 e)
  · exact fun e => cw (hL w u hw hu cu (h3 (by rw [← e]; ring)))
  · exact fun e => cu (hL u w hu hw cw (h2 (by rw [e]; ring)))
  · exact h1

/-- A set of active rays that is a union of groups. -/
structure Groups (x : V → E) (p : E) (A : Set V) : Prop where
  active : ∀ u ∈ A, Active x p u
  closed : ∀ u w, SameGroup x p u w → u ∈ A → w ∈ A

/-- The groups with their horizontal rays. -/
def hull (x : V → E) (p : E) (A : Set V) : Set V := {h | h ∈ A ∨ ∃ h' w, Mates x p h h' ∧ w ∈ A ∧ Orth x h' w}

theorem hull_active {A : Set V} {u : V} (hu : Active x p u) : u ∈ hull x p A ↔ u ∈ A :=
  ⟨fun h => h.resolve_right fun ⟨_, _, m, _⟩ => hu.1 m.1, Or.inl⟩

theorem hull_whole (hx : IsRays x) (hp : p ≠ 0) {A : Set V} (hA : Groups x p A) : Whole x p (hull x p A) := by
  have hor : ∀ {h}, Horizontal x p h → (h ∈ hull x p A ↔ ∃ h' w, Mates x p h h' ∧ w ∈ A ∧ Orth x h' w) := by
    intro h hh
    exact ⟨fun k => k.resolve_left fun q => (hA.active h q).1 hh, Or.inr⟩
  intro h u hh hu o
  rcases hu with hu | hu
  · have m : Mates x p h u := ⟨hh, hu, Or.inr o⟩
    rw [hor hh, hor hu]
    constructor
    · rintro ⟨h', w, n, k⟩; exact ⟨h', w, m.symm.trans hx hp n, k⟩
    · rintro ⟨h', w, n, k⟩; exact ⟨h', w, m.trans hx hp n, k⟩
  · rw [hor hh, hull_active hu]
    constructor
    · rintro ⟨h', w, n, hw, k⟩
      exact hA.closed w u ⟨hA.active w hw, hu, Or.inr ⟨h', h, n.symm, k, o⟩⟩ hw
    · exact fun k => ⟨h, u, Mates.refl hh, k, o⟩

/-- The angle modulo 90 degrees is the same in a group. -/
theorem angle_group (hx : IsRays x) (hp : p ≠ 0) (A : Axes p a b) {u w : V} (h : SameGroup x p u w) :
    angle p a b (x u) = angle p a b (x w) := by
  obtain ⟨h1, h2, rfl | ⟨h, h', m, o, o'⟩⟩ := h
  · rfl
  rw [← (geo_right hx hp A m.1 (Or.inr h1) o).2, ← (geo_right hx hp A m.2.1 (Or.inr h2) o').2]
  rcases m.2.2 with rfl | k
  · rfl
  · exact (geo_right hx hp A m.1 (Or.inl m.2.1) k).2

/-- **Inequality (2)**, for a union `A` of groups with one angle modulo 90 degrees (the text has one group). -/
theorem weights_of_groups [Fintype V] (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (X : Axes p a b)
    {A : Set V} (hA : Groups x p A) {ρ : ℝ} (hρ : ∀ u ∈ A, angle p a b (x u) = ρ) :
    4 + ∑ j, ((∑ u with u ∈ A ∧ quadrant p a b (x u) = j + 1, mult x T p u)
      - ∑ u with u ∈ A ∧ quadrant p a b (x u) = j, mult x T p u) ≤ (untouched x T p).card := by
  have w0 : Whole x p {u | angle p a b (x u) < ρ} := fun h u hh hu o => by
    simp only [Set.mem_ofPred_eq, (geo_right hx hp X hh hu o).2]
  have w1 : Whole x p ({u | angle p a b (x u) < ρ} ∪ hull x p A) := fun h u hh hu o =>
    or_congr (w0 h u hh hu o) (hull_whole hx hp hA h u hh hu o)
  have key := switch hx hT hp hB (k := moved x p a b {u | angle p a b (x u) < ρ})
    (k' := moved x p a b ({u | angle p a b (x u) < ρ} ∪ hull x p A)) A
    (moved_fits hx hp X w0) (moved_proper hp X fun u w _ _ h h' => lt_trans h' h) (moved_fits hx hp X w1)
    (moved_proper hp X fun u w _ hw h h' => by
      rcases h with h | h
      · exact Or.inl (lt_trans h' h)
      · exact Or.inl (lt_of_lt_of_eq h' (hρ w ((hull_active hw).1 h))))
    (fun u hu h => by
      have h1 : u ∉ {u | angle p a b (x u) < ρ} := fun q => lt_irrefl _ (lt_of_eq_of_lt (hρ u h).symm q)
      have h2 : u ∈ {u | angle p a b (x u) < ρ} ∪ hull x p A := Or.inr (Or.inl h)
      simp only [moved, h1, h2, ite_true, ite_false, sub_zero])
    (fun u hu h => by
      have h1 : u ∈ {u | angle p a b (x u) < ρ} ∪ hull x p A ↔ u ∈ {u | angle p a b (x u) < ρ} :=
        ⟨fun q => q.resolve_right fun q => h ((hull_active hu).1 q), Or.inl⟩
      simp only [moved, h1])
  have e : ∀ u ∈ A, moved x p a b {u | angle p a b (x u) < ρ} u = quadrant p a b (x u) := by
    intro u h
    have h1 : u ∉ {u | angle p a b (x u) < ρ} := fun q => lt_irrefl _ (lt_of_eq_of_lt (hρ u h).symm q)
    simp only [moved, h1, ite_false, sub_zero]
  have e' : ∀ j, (Finset.univ.filter fun u => u ∈ A ∧ moved x p a b {u | angle p a b (x u) < ρ} u = j) =
      Finset.univ.filter fun u => u ∈ A ∧ quadrant p a b (x u) = j := by
    intro j; ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun h => by rw [e u h]
  simpa only [e'] using key

end QuadrantSwitches
