import WindingNumber.Main
import QuadrantSwitches.Examples

/-!
# Controls

* `pentagon`: a ring of five vertices, consecutive ones two fifths of a circle apart, all weights 1: the least winding is exactly 2, the largest weight of an independent set.
* `lonely`: one vertex without a neighbour, weight 1: there is no cover at all, so "every vertex of positive weight has a neighbour" is needed.
* `not_obtainable`: two triangles with a colouring, and an order for which a cover winds only once (= T - 1): no dual `h`, `s` finds a colouring for this order.
* `ck_least`: the 31 rays of Conway and Kochen from the pole (3, 4, 13): the least winding is exactly 16 = T - 1.  So the bound (1) is attained.
* `five_met`: 31 rays for which (0, 0, 1) cannot be zero, exactly five untouched bases, two groups with 3 and 2 occurrences: the hypotheses of section 4 can be met.
-/

open scoped InnerProductSpace
open TriangleRules BowTies QuadrantSwitches
open Exchange.Examples (dot vec inner_vec)
open QuadrantSwitches.Examples

namespace WindingNumber.Examples

/-! ### Small graphs -/

/-- The ring 0, 1, 2, 3, 4. -/
def C5 : SimpleGraph (Fin 5) where
  Adj i j := j = i + 1 ∨ i = j + 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

/-- The place of the vertex on the circle: twice its number, modulo 5. -/
def place : Fin 5 → ℕ := ![0, 2, 4, 1, 3]

theorem pentagon : IsLeast {z : ℤ | ∃ L, RingCover C5 (fun _ => 1) L ∧ total (crossing place) L = z} 2 ∧
    (∀ S : Finset (Fin 5), C5.IsIndepSet S → S.card ≤ 2) := by
  constructor
  · constructor
    · refine ⟨[[0, 1, 2, 3, 4]], ⟨?_, ?_⟩, ?_⟩
      · intro C hC
        rw [List.mem_singleton.1 hC]
        refine ⟨by simp, by decide, ?_⟩
        have : ∀ e ∈ [((0 : Fin 5), (1 : Fin 5)), (1, 2), (2, 3), (3, 4), (4, 0)], e.2 = e.1 + 1 ∨ e.1 = e.2 + 1 := by decide
        exact this
      · intro u; fin_cases u <;> simp [ringVisits]
      · simp [total, along, nexts, crossing, place]
    · rintro z ⟨L, hL, rfl⟩
      have : IsPotential C5 (crossing place) (fun _ => 0) ![1, 0, 0, 1, 0] := by
        constructor
        · decide
        · intro a b h
          have : ∀ a b : Fin 5, (b = a + 1 ∨ a = b + 1) → (0 : ℤ) + (![1, 0, 0, 1, 0] : Fin 5 → ℤ) b ≤ 0 + if place b < place a then 1 else 0 := by decide
          have := this a b h
          unfold crossing; split_ifs at this ⊢ <;> exact this
      have := weak_rings this hL
      refine le_trans ?_ this
      decide
  · intro S hS
    have key : ∀ S : Finset (Fin 5), (∀ a ∈ S, ∀ b ∈ S, ¬(b = a + 1 ∨ a = b + 1)) → S.card ≤ 2 := by decide +kernel
    have n : ∀ a b : Fin 5, (b = a + 1 ∨ a = b + 1) → a ≠ b := by decide
    exact key S fun a ha b hb h => hS ha hb (n a b h) h

/-- Without a neighbour a vertex of positive weight cannot be covered. -/
theorem lonely : ¬∃ L, RingCover (⊥ : SimpleGraph (Fin 1)) (fun _ => 1) L := by
  rintro ⟨L, h1, h2⟩
  have : L = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun C hC => ?_
    obtain ⟨n, -, h⟩ := h1 C hC
    obtain ⟨u, C', rfl⟩ := List.exists_cons_of_ne_nil n
    have hm : (nexts (u :: C')) ≠ [] := by
      intro h; have := congrArg List.length h; simp [nexts] at this
    obtain ⟨e, l, he⟩ := List.exists_cons_of_ne_nil hm
    exact h e (by rw [he]; exact List.mem_cons_self)
  subst this
  have := h2 0
  simp [ringVisits] at this

/-- The octahedron: six vertices, all pairs joined except opposite ones. -/
def Oct : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧ j ≠ i + 3
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

def two : Finset (Finset (Fin 6)) := {{0, 2, 4}, {1, 3, 5}}

/-- **A colouring that no dual finds.**  `{0, 3}` is a colouring of the two triangles, but in the order 0, 1, …, 5 every dual has a value of at most 1. -/
theorem not_obtainable : Oct.IsIndepSet {0, 3} ∧ (∀ t ∈ two, Oct.IsClique t ∧ t.card = 3 ∧ ∃ u ∈ t, u ∈ ({0, 3} : Set (Fin 6))) ∧
    ∀ h s : Fin 6 → ℤ, IsPotential Oct (crossing fun i : Fin 6 => i.val) h s → ∑ u, (times two u : ℤ) * s u ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb _ h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    have : ∀ a b : Fin 6, (a = 0 ∨ a = 3) → (b = 0 ∨ b = 3) → ¬(a ≠ b ∧ b ≠ a + 3) := by decide
    exact this a b ha hb h
  · have h : ∀ t ∈ two, (∀ a ∈ t, ∀ b ∈ t, a ≠ b → a ≠ b ∧ b ≠ a + 3) ∧ t.card = 3 ∧ ∃ u ∈ t, u = 0 ∨ u = 3 := by decide
    intro t ht
    obtain ⟨h1, h2, h3⟩ := h t ht
    exact ⟨fun a ha b hb n => h1 a ha b hb n, h2, h3⟩
  · intro h s hp
    have c : RingCover Oct (times two) [[0, 1, 2, 3, 4, 5]] := by
      constructor
      · intro C hC
        rw [List.mem_singleton.1 hC]
        refine ⟨by simp, by decide, ?_⟩
        have : ∀ e ∈ [((0 : Fin 6), (1 : Fin 6)), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)], e.1 ≠ e.2 ∧ e.2 ≠ e.1 + 3 := by decide
        exact this
      · intro u
        have e : times two u = (two.filter fun t => u ∈ t).card := by unfold times; congr 1; ext t; simp
        rw [e]
        have : ∀ u : Fin 6, (two.filter fun t => u ∈ t).card ≤ 1 := by decide
        refine (this u).trans ?_
        fin_cases u <;> simp [ringVisits]
    refine (weak_rings hp c).trans (le_of_eq ?_)
    simp [total, along, nexts, crossing]

/-! ### Conway and Kochen from a pole perpendicular to no ray -/

theorem quad_scale {c d X Y : ℝ} (hc : 0 < c) (hd : 0 < d) : quad (c * X) (d * Y) = quad X Y := by
  have h1 : ∀ {c X : ℝ}, 0 < c → ((0 < c * X ↔ 0 < X) ∧ (0 ≤ c * X ↔ 0 ≤ X) ∧ (c * X < 0 ↔ X < 0) ∧ (c * X ≤ 0 ↔ X ≤ 0)) := by
    intro c X h
    have a := mul_pos_iff_of_pos_left h (b := X)
    have b := mul_nonneg_iff_of_pos_left h (b := X)
    exact ⟨a, b, by rw [← not_le, ← not_le, b], by rw [← not_lt, ← not_lt, a]⟩
  unfold quad
  simp only [(h1 hc (X := X)).1, (h1 hc (X := X)).2.2.1, (h1 hc (X := X)).2.2.2, (h1 hd (X := Y)).1, (h1 hd (X := Y)).2.1, (h1 hd (X := Y)).2.2.2]

/-- The quadrant, computed in whole numbers. -/
def quadZ (X Y : ℤ) : ZMod 4 := if 0 < X ∧ 0 ≤ Y then 0 else if X ≤ 0 ∧ 0 < Y then 1 else if X < 0 ∧ Y ≤ 0 then 2 else 3

theorem quadZ_eq (X Y : ℤ) : quad (X : ℝ) (Y : ℝ) = quadZ X Y := by
  unfold quad quadZ
  congr 1
  · exact_mod_cast rfl
  · congr 1
    · exact_mod_cast rfl
    · congr 1; exact_mod_cast rfl

/-- The quadrant of `y` for the pole `p` and the axes in the directions `a`, `b`. -/
def quadrantZ (p a b y : ℤ × ℤ × ℤ) : ZMod 4 := if dot p y < 0 then quadZ (-dot y a) (-dot y b) else quadZ (dot y a) (dot y b)

theorem vec_norm_pos {a : ℤ × ℤ × ℤ} (h : dot a a ≠ 0) : 0 < ‖vec a‖ := by
  refine norm_pos_iff.2 fun e => h ?_
  have := inner_vec a a
  rw [e, inner_zero_left] at this; exact_mod_cast this.symm

theorem axesZ {p a b : ℤ × ℤ × ℤ} (ha : dot a a ≠ 0) (hb : dot b b ≠ 0) (ab : dot a b = 0) (pa : dot p a = 0) (pb : dot p b = 0) :
    Axes (vec p) (‖vec a‖⁻¹ • vec a) (‖vec b‖⁻¹ • vec b) := by
  have na := (vec_norm_pos ha).ne'; have nb := (vec_norm_pos hb).ne'
  constructor
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ na]
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nb]
  · rw [real_inner_smul_left, real_inner_smul_right, inner_vec, ab]; simp
  · rw [real_inner_smul_right, inner_vec, pa]; simp
  · rw [real_inner_smul_right, inner_vec, pb]; simp

theorem quadrant_vec {p a b : ℤ × ℤ × ℤ} (ha : dot a a ≠ 0) (hb : dot b b ≠ 0) (y : ℤ × ℤ × ℤ) :
    quadrant (vec p) (‖vec a‖⁻¹ • vec a) (‖vec b‖⁻¹ • vec b) (vec y) = quadrantZ p a b y := by
  have na := inv_pos.2 (vec_norm_pos ha); have nb := inv_pos.2 (vec_norm_pos hb)
  unfold quadrant quadrantZ QuadrantSwitches.side
  rw [real_inner_smul_right, real_inner_smul_right, inner_vec, inner_vec, inner_vec]
  by_cases c : dot p y < 0
  · have c' : ((dot p y : ℤ) : ℝ) < 0 := by exact_mod_cast c
    rw [ite_eq_left c', ite_eq_left c, ← quadZ_eq]
    refine Eq.trans ?_ (quad_scale na nb)
    congr 1 <;> push_cast <;> ring
  · have c' : ¬((dot p y : ℤ) : ℝ) < 0 := by exact_mod_cast c
    rw [ite_eq_right c', ite_eq_right c, ← quadZ_eq]
    refine Eq.trans ?_ (quad_scale na nb)
    congr 1 <;> ring

abbrev R := Exchange.Examples.rays
abbrev B := Exchange.Examples.tris
noncomputable abbrev ck := Exchange.Examples.ck

/-- The pole and two whole-number directions at right angles to it and to each other. -/
def pole : ℤ × ℤ × ℤ := (3, 4, 13)
def axA : ℤ × ℤ × ℤ := (4, -3, 0)
def axB : ℤ × ℤ × ℤ := (39, 52, -25)
noncomputable def unitA : E := ‖vec axA‖⁻¹ • vec axA
noncomputable def unitB : E := ‖vec axB‖⁻¹ • vec axB

def kZ (i : Fin 31) : ℕ := (quadrantZ pole axA axB (pt R i)).val
/-- The independent set of the dual (nine rays that meet 16 of the 17 bases), and the potential. -/
def sZ (i : Fin 31) : ℤ := if i ∈ ([3, 4, 5, 7, 8, 9, 10, 25, 26] : List (Fin 31)) then 1 else 0
def hZ (i : Fin 31) : ℤ := if i ∈ ([15, 16, 20, 21, 22, 24, 27, 28, 30] : List (Fin 31)) then 0 else -1

set_option maxRecDepth 100000 in
theorem ck_ok : good R B = true ∧ full R B = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ck_card : (sets B).card = 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem ck_pole : ∀ i : Fin 31, dot pole (pt R i) ≠ 0 := by decide +kernel
set_option maxRecDepth 100000 in
theorem ck_dual : ∀ i j : Fin 31, dot (pt R i) (pt R j) = 0 → hZ j + sZ j ≤ hZ i + if kZ j < kZ i then 1 else 0 := by decide +kernel
set_option maxRecDepth 100000 in
theorem ck_value : ∑ i : Fin 31, (((sets B).filter fun t => i ∈ t).card : ℤ) * sZ i = 16 := by decide +kernel

theorem ck_axes : Axes (vec pole) unitA unitB := axesZ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem ck_generic (u : Fin 31) : ⟪vec pole, ck u⟫_ℝ ≠ 0 := by
  change ⟪vec pole, vec (pt R u)⟫_ℝ ≠ 0
  rw [inner_vec]; exact_mod_cast ck_pole u

theorem ck_all : allBases ck = sets B := Finset.ext fun t => mem_all R B ck_ok.1 ck_ok.2 t

/-- **The bound (1) is attained**: for the 31 rays of Conway and Kochen (17 bases) and the pole (3, 4, 13) the least winding of a cover is exactly 16. -/
theorem ck_least : IsLeast {z : ℝ | ∃ L, RingCover (orthGraph ck) (times (allBases ck)) L ∧
    (L.map (winding fun u => azimuth (vec pole) unitA unitB (ck u))).sum = z} 16 := by
  have p0 : vec pole ≠ 0 := norm_pos_iff.1 (vec_norm_pos (by decide))
  have orth : ∀ u w, (orthGraph ck).Adj u w → ⟪ck u, ck w⟫_ℝ = 0 := fun u w h => h.2
  have low : ∀ L, RingCover (orthGraph ck) (times (allBases ck)) L →
      16 ≤ (L.map (winding fun u => azimuth (vec pole) unitA unitB (ck u))).sum := by
    intro L hL
    rw [winding_quadrants orth p0 ck_generic ck_axes hL.1]
    have k : ∀ u, (colour ck (vec pole) unitA unitB u).val = kZ u := fun u =>
      congrArg ZMod.val (quadrant_vec (p := pole) (a := axA) (b := axB) (by decide) (by decide) (pt R u))
    simp only [k]
    have d : IsPotential (orthGraph ck) (crossing kZ) hZ sZ := by
      constructor
      · intro i; unfold sZ; split_ifs <;> norm_num
      · intro i j h
        have := ck_dual i j ((sys_orth R).1 h.2)
        unfold crossing; split_ifs at this ⊢ <;> exact this
    have w := weak_rings d hL
    have v : ∑ u, (times (allBases ck) u : ℤ) * sZ u = 16 := by
      rw [← ck_value]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [ck_all]; unfold times; congr 3; ext t; simp
    rw [v] at w; exact_mod_cast w
  obtain ⟨L, h1, h2, -⟩ := ks_pole Exchange.Examples.ck_isKS ck_generic ck_axes
  rw [ck_all, ck_card] at h2
  refine ⟨⟨L, h1, le_antisymm (h2.trans (by norm_num)) (low L h1)⟩, ?_⟩
  rintro z ⟨L', k, rfl⟩; exact low L' k

/-! ### The hypotheses of section 4 -/

/-- Horizontal for the ray 0 of the list `L5`, in whole numbers. -/
def hz (i : Fin 31) : Prop := dot (pt L5 (0 : Fin 31)) (pt L5 i) = 0
instance (i : Fin 31) : Decidable (hz i) := inferInstanceAs (Decidable (_ = _))
def grp5 (u w : Fin 31) : Prop := u = w ∨ ∃ h, (hz h ∧ dot (pt L5 h) (pt L5 u) = 0) ∧ ∃ h', (hz h' ∧ dot (pt L5 h') (pt L5 w) = 0) ∧ (h = h' ∨ dot (pt L5 h) (pt L5 h') = 0)
instance (u w : Fin 31) : Decidable (grp5 u w) := inferInstanceAs (Decidable (_ ∨ _))

set_option maxRecDepth 100000 in
theorem five_ok : (∑ w : Fin 31, if (¬hz w ∧ w ≠ 0) ∧ grp5 6 w then ((free L5 T5 0).filter fun t => w ∈ t).card else 0) = 3 ∧
    (∑ w : Fin 31, if (¬hz w ∧ w ≠ 0) ∧ grp5 23 w then ((free L5 T5 0).filter fun t => w ∈ t).card else 0) = 2 ∧ ¬hz 6 ∧ ¬hz 23 := by decide +kernel

noncomputable abbrev x5 : Fin 31 → E := sys L5

theorem active5 (w : Fin 31) : Active x5 (x5 0) w ↔ ¬hz w ∧ w ≠ 0 := by
  refine and_congr (not_congr (sys_orth L5)) ⟨fun h e => h 1 (by rw [e, one_smul]), fun h r e => ?_⟩
  exact sharp_five.1.not_parallel 0 w h.symm r e

theorem same5 {u : Fin 31} (hu : ¬hz u ∧ u ≠ 0) (w : Fin 31) : w ∈ group x5 (x5 0) u ↔ (¬hz w ∧ w ≠ 0) ∧ grp5 u w := by
  have o : ∀ i j, Orth x5 i j ↔ dot (pt L5 i) (pt L5 j) = 0 := fun i j => sys_orth L5
  have z : ∀ i, Horizontal x5 (x5 0) i ↔ hz i := fun i => sys_orth L5
  constructor
  · rintro (rfl | ⟨-, hw, h | ⟨h, h', ⟨h1, h2, h3⟩, h4, h5⟩⟩)
    · exact ⟨hu, Or.inl rfl⟩
    · exact ⟨(active5 w).1 hw, Or.inl h⟩
    · exact ⟨(active5 w).1 hw, Or.inr ⟨h, ⟨(z h).1 h1, (o _ _).1 h4⟩, h', ⟨(z h').1 h2, (o _ _).1 h5⟩, h3.imp id (o _ _).1⟩⟩
  · rintro ⟨hw, h | ⟨h, ⟨h1, h4⟩, h', ⟨h2, h5⟩, h3⟩⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨(active5 u).2 hu, (active5 w).2 hw, Or.inr ⟨h, h', ⟨(z h).2 h1, (z h').2 h2, h3.imp id (o _ _).2⟩, (o _ _).2 h4, (o _ _).2 h5⟩⟩

theorem count5 {u : Fin 31} (hu : ¬hz u ∧ u ≠ 0) : groupCount x5 (allBases x5) (x5 0) (group x5 (x5 0) u) =
    ∑ w : Fin 31, if (¬hz w ∧ w ≠ 0) ∧ grp5 u w then ((free L5 T5 0).filter fun t => w ∈ t).card else 0 := by
  unfold groupCount
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [mult_eq L5 T5 ok5.1 ok5.2.1]
  have e := same5 hu w
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (e.1 h1) h2
  · exact absurd (e.2 h2) h1
  · rfl

/-- **The hypotheses of section 4 can be met**: 31 rays, `v` the first one, five untouched bases, two different groups with 3 and 2 occurrences; so the cycle of `forced_ray_five` exists here. -/
theorem five_met : IsRays x5 ∧ CannotBeZero x5 0 ∧ (untouched x5 (allBases x5) (x5 0)).card = 5 ∧
    ∃ g ∈ positive x5 (allBases x5) (x5 0), ∃ g' ∈ positive x5 (allBases x5) (x5 0), g ≠ g' := by
  obtain ⟨k1, k2, k3, k4⟩ := five_ok
  have c1 := (count5 (u := 6) ⟨k3, by decide⟩).trans k1
  have c2 := (count5 (u := 23) ⟨k4, by decide⟩).trans k2
  refine ⟨sharp_five.1, sharp_five.2.1, sharp_five.2.2.1, _, ⟨⟨6, rfl⟩, by rw [c1]; simp⟩, _, ⟨⟨23, rfl⟩, by rw [c2]; simp⟩, fun e => ?_⟩
  rw [e, c2] at c1; exact absurd c1 (by decide)

end WindingNumber.Examples
