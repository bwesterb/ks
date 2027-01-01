import ExternalSeven.Core
import SixUntouched.External

/-!
# Six untouched bases at an external pole: groups of weight at most two, and four occurrences (101zi §§1-2)
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches SixUntouched
open Classical
namespace ExternalSeven

variable {V : Type} [Fintype V] {x : V → E} {p a b : E}

/-- `M u`: the number of untouched bases through `u`. -/
noncomputable abbrev M (x : V → E) (p : E) (u : V) : ℕ := mult x (allBases x) p u

theorem bas (x : V → E) : Bases x (allBases x) := fun _ ht => SimpleGraph.mem_cliqueFinset_iff.1 ht

/-- Axes such that every ray of the group of `u` is at a right angle to one of them. -/
theorem axes_group (hx : IsRays x) (hp : p ≠ 0) {u : V} (hu : Active x p u) :
    ∃ a b, Axes p a b ∧ ∀ w, SameGroup x p u w → ⟪a, x w⟫_ℝ = 0 ∨ ⟪b, x w⟫_ℝ = 0 := by
  by_cases h : ∃ h, Horizontal x p h ∧ Orth x h u
  · obtain ⟨h, hh, o⟩ := h
    obtain ⟨b, A⟩ := axes_on hp (hx.ne_zero h) hh
    refine ⟨_, b, A, fun w hw => ?_⟩
    have ho : ∀ w, Orth x h w → ⟪‖x h‖⁻¹ • x h, x w⟫_ℝ = 0 := fun w o => by
      have o : ⟪x h, x w⟫_ℝ = 0 := o
      rw [real_inner_smul_left, o, mul_zero]
    obtain ⟨-, -, rfl | ⟨k, k', m, o1, o2⟩⟩ := hw
    · exact Or.inl (ho _ o)
    · obtain rfl := foot_unique hx hp hu m.1 hh o1 o
      rcases m.2.2 with rfl | o3
      · exact Or.inl (ho _ o2)
      · right
        have o4 : ⟪x k', ‖x k‖⁻¹ • x k⟫_ℝ = 0 := by rw [real_inner_comm]; exact ho _ o3
        have e := on_second hp A o4 m.2.1
        have n : ⟪x k', b⟫_ℝ ≠ 0 := fun h0 => hx.ne_zero k' (by rw [e, h0, zero_smul])
        have o2 : ⟪x k', x w⟫_ℝ = 0 := o2
        rw [e, real_inner_smul_left] at o2
        exact (mul_eq_zero.1 o2).resolve_left n
  · obtain ⟨a, b, A⟩ := exists_axes hp
    -- the horizontal part of `x u`, turned by a right angle
    let y : E := (-⟪x u, b⟫_ℝ) • a + ⟪x u, a⟫_ℝ • b
    have aa : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, A.norm_a, one_pow]
    have bb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, A.norm_b, one_pow]
    have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact A.ab
    have y0 : y ≠ 0 := by
      intro h0
      have e1 : ⟪y, a⟫_ℝ = 0 := by rw [h0, inner_zero_left]
      have e2 : ⟪y, b⟫_ℝ = 0 := by rw [h0, inner_zero_left]
      simp only [y, inner_add_left, real_inner_smul_left, aa, bb, ba, A.ab] at e1 e2
      exact A.plane hp hu.2 ⟨by linarith, by linarith⟩
    have yp : ⟪p, y⟫_ℝ = 0 := by simp only [y, inner_add_right, real_inner_smul_right, A.pa, A.pb]; ring
    have yu : ⟪y, x u⟫_ℝ = 0 := by
      rw [real_inner_comm]; simp only [y, inner_add_right, real_inner_smul_right]; ring
    obtain ⟨b', A'⟩ := axes_on hp y0 yp
    refine ⟨_, b', A', fun w hw => ?_⟩
    obtain ⟨-, -, rfl | ⟨k, k', m, o1, o2⟩⟩ := hw
    · left; rw [real_inner_smul_left, yu, mul_zero]
    · exact absurd ⟨k, m.1, o1⟩ h

/-- **Every group has weight at most two** (101zi §1), if just six bases are untouched. -/
theorem group_le_two (hK : IsKS x) (hp : p ≠ 0) (no : Absent x p) (h6 : (untouched x (allBases x) p).card = 6)
    {u : V} (hu : Active x p u) : ∑ w with SameGroup x p u w, M x p w ≤ 2 := by
  have hx := hK.isRays
  obtain ⟨a, b, A, h⟩ := axes_group hx hp hu
  rw [sum_mult_of_le_one]
  · have h4 := four_off hK hp no A
    have h5 := Finset.card_filter_add_card_filter_not (s := untouched x (allBases x) p)
      fun t => ∀ u ∈ t, ⟪a, x u⟫_ℝ ≠ 0 ∧ ⟪b, x u⟫_ℝ ≠ 0
    have h7 : (Finset.filter (fun t => ∃ w ∈ t, w ∈ Finset.univ.filter fun w => SameGroup x p u w) (untouched x (allBases x) p)).card ≤
        (Finset.filter (fun t => ¬∀ u ∈ t, ⟪a, x u⟫_ℝ ≠ 0 ∧ ⟪b, x u⟫_ℝ ≠ 0) (untouched x (allBases x) p)).card := by
      refine Finset.card_le_card fun t ht => ?_
      obtain ⟨h1, w, hw, hg⟩ := Finset.mem_filter.1 ht
      refine Finset.mem_filter.2 ⟨h1, fun hall => ?_⟩
      have := hall w hw
      rcases h w (Finset.mem_filter.1 hg).2 with e | e
      · exact this.1 e
      · exact this.2 e
    omega
  · intro t ht v hv w hw h1 h2
    exact one_per_base hx (bas x) hp ht hv hw
      (((Finset.mem_filter.1 h1).2).symm.trans hx hp (Finset.mem_filter.1 h2).2)

/-! ### The sweep -/

/-- The counts just before the borders pass the angle `ρ`, and what they allow to a group of this angle. -/
theorem counts (hK : IsKS x) (hp : p ≠ 0) (h6 : (untouched x (allBases x) p).card = 6) (X : Axes p a b) (u : V) (j : ZMod 4) :
    let c := cnt (M x p) (col (fun v => quadrant p a b (x v)) (fun v => angle p a b (x v)) (angle p a b (x u)))
    (∑ i, c i = 18) ∧ c j ≤ 5 ∧ c j + weight x (allBases x) p a b u (j + 1) ≤ 5 + weight x (allBases x) p a b u j := by
  have hx := hK.isRays
  have hT := bas x
  have hB := ks_blocks hK p
  set ρ := angle p a b (x u) with hρ
  set L : Set V := {v | angle p a b (x v) < ρ} with hL
  set A : Set V := {w | SameGroup x p u w} with hA
  have gA : Groups x p A := group_groups hx hp
  have rA : ∀ w ∈ A, angle p a b (x w) = ρ := fun w h => (angle_group hx hp X h).symm
  have w0 : Whole x p L := fun h u hh hu o => by
    simp only [hL, Set.mem_ofPred_eq, (geo_right hx hp X hh hu o).2]
  have w1 : Whole x p (L ∪ hull x p A) := fun h u hh hu o => or_congr (w0 h u hh hu o) (hull_whole hx hp gA h u hh hu o)
  have ek : col (fun v => quadrant p a b (x v)) (fun v => angle p a b (x v)) ρ = moved x p a b L := by
    ext v; unfold col moved; simp only [hL, Set.mem_ofPred_eq]
  have f0 := moved_fits hx hp X w0
  have p0 : Proper x p (moved x p a b L) := moved_proper hp X fun u w _ _ h h' => lt_trans h' h
  have f1 := moved_fits hx hp X w1
  have p1 : Proper x p (moved x p a b (L ∪ hull x p A)) := moved_proper hp X fun u w _ hw h h' => by
    rcases h with h | h
    · exact Or.inl (lt_trans h' h)
    · exact Or.inl (lt_of_lt_of_eq h' (rA w ((hull_active hw).1 h)))
  have pos : ∀ {k : V → ZMod 4}, Fits x p k → Proper x p k → ∀ j, 1 ≤ misses x (allBases x) p k j := by
    intro k hk hP j
    obtain ⟨t, ht, h⟩ := missed hx hT hp hB hk (hP.free j)
    exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, h⟩⟩
  have c1 := fun j => misses_add hx hT p0 j
  have c2 := fun j => misses_add hx hT p1 j
  have s1 := sum_misses hx hT p0
  simp only [ek]
  have d1 : ∀ i, cnt (M x p) (moved x p a b L) i + misses x (allBases x) p (moved x p a b L) i = 6 := fun i => by
    rw [add_comm, ← h6]; exact c1 i
  refine ⟨?_, ?_, ?_⟩
  · have := Finset.sum_congr (rfl : (Finset.univ : Finset (ZMod 4)) = _) fun i _ => d1 i
    rw [Finset.sum_add_distrib, s1, h6, Finset.sum_const, Finset.card_univ, ZMod.card] at this
    simp only [smul_eq_mul] at this; omega
  · have := d1 j; have := pos f0 p0 j; omega
  · have h1 := d1 j
    have h2 := c2 j
    have h3 := pos f1 p1 j
    have zero : ∀ v, ¬Active x p v → M x p v = 0 := fun v hv => by
      by_contra h; exact hv (mult_active hx hT h)
    have e : ∑ v with moved x p a b (L ∪ hull x p A) v = j, mult x (allBases x) p v + weight x (allBases x) p a b u j =
        cnt (M x p) (moved x p a b L) j + weight x (allBases x) p a b u (j + 1) := by
      unfold cnt weight
      simp only [Finset.sum_filter]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases ha : Active x p v
      · by_cases hg : SameGroup x p u v
        · have n1 : v ∉ L := fun h => lt_irrefl _ (lt_of_eq_of_lt (rA v hg).symm h)
          have n2 : v ∈ L ∪ hull x p A := Or.inr (Or.inl hg)
          simp only [moved, n1, n2, ite_true, ite_false, sub_zero, hg, true_and, sub_eq_iff_eq_add]
          exact add_comm _ _
        · have : v ∈ L ∪ hull x p A ↔ v ∈ L := ⟨fun q => q.resolve_right fun q => hg ((hull_active ha).1 q), Or.inl⟩
          simp only [moved, this, hg, false_and, ite_false, add_zero]
          rfl
      · have := zero v ha
        simp only [M] at this
        simp [this]
    rw [h6] at h2
    omega

/-- The occurrences that are alone in their group or have a partner at an odd number of quarter turns. -/
noncomputable def lone (x : V → E) (p a b : E) : Finset V := Finset.univ.filter fun u => M x p u = 1 ∧
  ¬∃ w, w ≠ u ∧ SameGroup x p u w ∧ M x p w = 1 ∧
    (quadrant p a b (x w) = quadrant p a b (x u) ∨ quadrant p a b (x w) = quadrant p a b (x u) + 2)

/-- **101zi §2**: if a group has two occurrences in one quadrant (in particular if a ray is in two untouched
bases), at least four occurrences are in single or adjacent groups. -/
theorem four_lone (hK : IsKS x) (hp : p ≠ 0) (no : Absent x p) (h6 : (untouched x (allBases x) p).card = 6)
    (X : Axes p a b) {u₀ : V} (h2 : 2 ≤ weight x (allBases x) p a b u₀ (quadrant p a b (x u₀))) :
    4 ≤ (lone x p a b).card := by
  have hx := hK.isRays
  have hT := bas x
  have act : ∀ {v}, M x p v ≠ 0 → Active x p v := fun h => mult_active hx hT h
  have sw : ∀ v, ∑ j, weight x (allBases x) p a b v j = ∑ w with SameGroup x p v w, M x p w := by
    intro v
    unfold weight
    have := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun w => SameGroup x p v w) (t := Finset.univ)
      (g := fun w => quadrant p a b (x w)) (fun _ _ => Finset.mem_univ _) (fun w => M x p w)
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext w; simp
  have le2 : ∀ v, M x p v ≤ 2 := by
    intro v
    by_cases h : M x p v = 0
    · omega
    · have ha := act h
      refine le_trans ?_ (group_le_two hK hp no h6 ha)
      exact Finset.single_le_sum (f := fun w => M x p w) (fun _ _ => Nat.zero_le _) (Finset.mem_filter.2 ⟨Finset.mem_univ v, SameGroup.refl ha⟩)
  let R : Finset V := Finset.univ.filter fun u => M x p u = 1 ∧
    ∃ w, w ≠ u ∧ SameGroup x p u w ∧ M x p w = 1 ∧
      (quadrant p a b (x w) = quadrant p a b (x u) ∨ quadrant p a b (x w) = quadrant p a b (x u) + 2)
  have ex : ∀ u ∈ R, ∃ w, w ≠ u ∧ SameGroup x p u w ∧ M x p w = 1 ∧
      (quadrant p a b (x w) = quadrant p a b (x u) ∨ quadrant p a b (x w) = quadrant p a b (x u) + 2) :=
    fun u hu => (Finset.mem_filter.1 hu).2.2
  have one : ∀ u ∈ R, M x p u = 1 := fun u hu => (Finset.mem_filter.1 hu).2.1
  choose! τ t1 t2 t3 t4 using ex
  have uniq : ∀ u v w, M x p u = 1 → M x p v = 1 → M x p w = 1 → v ≠ u → w ≠ u → SameGroup x p u v → SameGroup x p u w → v = w := by
    intro u v w hu hv hw h1 h2 h3 h4
    by_contra hne
    have ha : Active x p u := h3.1
    have := group_le_two hK hp no h6 ha
    have h5 : ∑ z ∈ ({u, v, w} : Finset V), M x p z ≤ ∑ z with SameGroup x p u z, M x p z :=
      Finset.sum_le_sum_of_subset fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rcases hz with rfl | rfl | rfl
        · exact SameGroup.refl ha
        · exact h3
        · exact h4
    rw [Finset.sum_insert (by simp [h1.symm, h2.symm]), Finset.sum_pair hne] at h5
    omega
  have flip : ∀ z w : ZMod 4, (w = z ∨ w = z + 2) → (z = w ∨ z = w + 2) := by decide
  have tR : ∀ u ∈ R, τ u ∈ R := fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ _, t3 u hu, u, (t1 u hu).symm,
    (t2 u hu).symm, one u hu, flip _ _ (t4 u hu)⟩
  refine parity (m := M x p) (q := fun v => quadrant p a b (x v)) (a := fun v => angle p a b (x v)) τ (D := lone x p a b) (R := R)
    (r := angle p a b (x u₀)) ?_ ?_ tR ?_ t1 ?_ t4 ?_ ?_ ?_
  · rw [Finset.disjoint_left]; intro u h1 h2
    exact (Finset.mem_filter.1 h1).2.2 (Finset.mem_filter.1 h2).2.2
  · intro u
    have := le2 u
    by_cases h : M x p u = 1
    · rw [h, ite_eq_left]; · rfl
      by_cases h' : u ∈ R
      · exact Or.inr h'
      · left; refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h, fun h'' => h' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h, h''⟩)⟩
    · rw [ite_eq_right (fun h' => h (h'.elim (fun h => (Finset.mem_filter.1 h).2.1) (one u)))]
      rcases (by omega : M x p u = 0 ∨ M x p u = 2) with h | h <;> rw [h] <;> rfl
  · intro u hu
    exact uniq (τ u) _ _ (t3 u hu) (t3 _ (tR u hu)) (one u hu) (t1 _ (tR u hu)) (t1 u hu).symm (t2 _ (tR u hu)) (t2 u hu).symm
  · intro u hu; exact (angle_group hx hp X (t2 u hu)).symm
  · have e1 : ∑ u, M x p u = 18 := by
      have := sum_mult (x := x) (T := allBases x) (p := p) (Finset.univ : Finset V)
      rw [this, Finset.sum_congr rfl (g := fun _ => 3) fun t ht => ?_, Finset.sum_const, h6]; · rfl
      rw [Finset.filter_true_of_mem fun _ _ => Finset.mem_univ _]; exact (hT t (mem_untouched.1 ht).1).2
    rw [e1]; rfl
  · -- the counts at a double
    have c := fun j => counts hK hp h6 X u₀ j
    have hu : Active x p u₀ := by
      by_contra h
      have : weight x (allBases x) p a b u₀ (quadrant p a b (x u₀)) = 0 := by
        unfold weight
        exact Finset.sum_eq_zero fun w hw => absurd (Finset.mem_filter.1 hw).2.1.1 h
      omega
    have tot := (sw u₀).le.trans (group_le_two hK hp no h6 hu)
    set z := quadrant p a b (x u₀)
    rw [sum_turned z] at tot
    have s := (c 0).1
    rw [sum_turned z] at s
    have e : z + 3 + 1 = z := by rw [add_assoc]; exact add_eq_left.2 (by decide)
    have a0 := (c z).2.1; have a1 := (c (z + 1)).2.1; have a2 := (c (z + 2)).2.1; have a3 := (c (z + 3)).2.2
    rw [e] at a3
    have all : ∀ z j : ZMod 4, j = z ∨ j = z + 1 ∨ j = z + 2 ∨ j = z + 3 := by decide
    intro j
    rcases all z j with h | h | h | h <;> rw [h]
    · rw [show cnt (M x p) (col (fun v => quadrant p a b (x v)) (fun v => angle p a b (x v)) (angle p a b (x u₀))) z = 5 by omega]; rfl
    · rw [show cnt (M x p) (col (fun v => quadrant p a b (x v)) (fun v => angle p a b (x v)) (angle p a b (x u₀))) (z + 1) = 5 by omega]; rfl
    · rw [show cnt (M x p) (col (fun v => quadrant p a b (x v)) (fun v => angle p a b (x v)) (angle p a b (x u₀))) (z + 2) = 5 by omega]; rfl
    · rw [show cnt (M x p) (col (fun v => quadrant p a b (x v)) (fun v => angle p a b (x v)) (angle p a b (x u₀))) (z + 3) = 3 by omega]; rfl
  · -- the counts at an opposite pair
    intro u hu ho
    have c := fun j => counts hK hp h6 X u j
    have tot := (sw u).le.trans (group_le_two hK hp no h6 (t2 u hu).1)
    have b0 : 1 ≤ weight x (allBases x) p a b u (quadrant p a b (x u)) := by
      have := le_weight (x := x) (T := allBases x) (p := p) (a := a) (b := b) (SameGroup.refl (t2 u hu).1)
      have h := one u hu
      simp only [M] at h; omega
    have b2 : 1 ≤ weight x (allBases x) p a b u (quadrant p a b (x u) + 2) := by
      have := le_weight (x := x) (T := allBases x) (p := p) (a := a) (b := b) (t2 u hu)
      have h := t3 u hu
      rw [ho] at this
      simp only [M] at h; omega
    set z := quadrant p a b (x u)
    rw [sum_turned z] at tot
    have s := (c 0).1
    rw [sum_turned z] at s
    have e : z + 3 + 1 = z := by rw [add_assoc]; exact add_eq_left.2 (by decide)
    have e' : z + 1 + 1 = z + 2 := by rw [add_assoc]; rfl
    have a0 := (c z).2.1; have a1 := (c (z + 1)).2.2; have a2 := (c (z + 2)).2.1; have a3 := (c (z + 3)).2.2
    rw [e] at a3; rw [e'] at a1
    generalize cnt (M x p) (col (fun v => quadrant p a b (x v)) (fun v => angle p a b (x v)) (angle p a b (x u))) = f at *
    have f0 : f z = 5 := by omega
    have f1 : f (z + 1) = 4 := by omega
    have f2 : f (z + 2) = 5 := by omega
    have f3 : f (z + 3) = 4 := by omega
    have four : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
    rcases four z with h | h | h | h <;> rw [h] at f0 f1 f2 f3
    · rw [show (0 : ZMod 4) + 1 = 1 by decide] at f1; rw [show (0 : ZMod 4) + 2 = 2 by decide] at f2
      rw [f0, f1, f2]; exact ⟨rfl, rfl⟩
    · rw [show (1 : ZMod 4) + 1 = 2 by decide] at f1; rw [show (1 : ZMod 4) + 3 = 0 by decide] at f3
      rw [f0, f1, f3]; exact ⟨rfl, rfl⟩
    · rw [show (2 : ZMod 4) + 2 = 0 by decide] at f2; rw [show (2 : ZMod 4) + 3 = 1 by decide] at f3
      rw [f0, f2, f3]; exact ⟨rfl, rfl⟩
    · rw [show (3 : ZMod 4) + 1 = 0 by decide] at f1; rw [show (3 : ZMod 4) + 2 = 1 by decide] at f2
      rw [show (3 : ZMod 4) + 3 = 2 by decide] at f3
      rw [f1, f2, f3]; exact ⟨rfl, rfl⟩

end ExternalSeven
