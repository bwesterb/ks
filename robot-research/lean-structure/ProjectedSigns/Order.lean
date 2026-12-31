import ProjectedSigns.OrderStatement
import ProjectedSigns.Sweep
import Mathlib.Data.Fin.Tuple.Sort

/-! The order of five untouched bases (057zd, section 1): proof. -/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches
open Classical

namespace ProjectedSigns

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p a b : E} {U W : V}

namespace FiveSetting

theorem mult_one (S : FiveSetting x T p U W) {u : V} (hu : u ∈ usedRays x T p) : mult x T p u = 1 := by
  have h0 := mem_used.1 hu
  have : mult x T p u ≤ 1 := by
    refine Finset.card_le_one.2 fun t ht t' ht' => ?_
    by_contra n
    exact Finset.disjoint_left.1 (S.disjoint t (Finset.mem_filter.1 ht).1 t' (Finset.mem_filter.1 ht').1 n)
      (Finset.mem_filter.1 ht).2 (Finset.mem_filter.1 ht').2
  omega

theorem active (S : FiveSetting x T p U W) {u : V} (hu : u ∈ usedRays x T p) : Active x p u :=
  mult_active S.rays S.bases (mem_used.1 hu)

omit [Fintype V] in
theorem matesUW (S : FiveSetting x T p U W) : Mates x p U W := ⟨S.horU, S.horW, Or.inr S.mates⟩

omit [Fintype V] in
theorem mem_around (S : FiveSetting x T p U W) {u : V} (hu : Active x p u) : u ∈ around x p U ↔ Orth x U u ∨ Orth x W u := by
  constructor
  · rintro ⟨-, h, ⟨-, hh, m⟩, o⟩
    rcases m with rfl | m
    · exact Or.inl o
    · right; rwa [mate_unique S.rays S.pole S.horU S.horW hh S.mates m]
  · rintro (o | o)
    · exact ⟨hu, U, Mates.refl S.horU, o⟩
    · exact ⟨hu, W, S.matesUW, o⟩

theorem anchor_iff (S : FiveSetting x T p U W) {u : V} (hu : u ∈ usedRays x T p) : Anchor x T p U W u ↔ u ∈ around x p U := by
  rw [S.mem_around (S.active hu)]; exact ⟨And.right, fun h => ⟨hu, h⟩⟩

/-- An unpaired horizontal has at most one neighbour in untouched bases. -/
theorem side_le (S : FiveSetting x T p U W) {h : V} (hh : Horizontal x p h) (nU : h ≠ U) (nW : h ≠ W) : meeting x T p h ≤ 1 := by
  have := unpaired S.rays S.bases S.pole S.blocks hh fun h' hh' o => (S.only h h' hh hh' o).elim nU nW
  rw [S.five] at this; omega

/-- Apart from the anchors every group has one member in untouched bases. -/
theorem single (S : FiveSetting x T p U W) {u w : V} (hu : u ∈ usedRays x T p) (hw : w ∈ usedRays x T p) (n : u ∉ around x p U)
    (g : SameGroup x p u w) : u = w := by
  obtain ⟨au, aw, e | ⟨h, h', ⟨hh, hh', m⟩, o, o'⟩⟩ := g
  · exact e
  have nU : h ≠ U := by rintro rfl; exact n ((S.mem_around au).2 (Or.inl o))
  have nW : h ≠ W := by rintro rfl; exact n ((S.mem_around au).2 (Or.inr o))
  rcases m with rfl | m
  · by_contra c
    have h1 := S.side_le hh nU nW
    rw [← sum_neighbours S.rays S.bases S.pole hh] at h1
    have h2 : ∑ z ∈ ({u, w} : Finset V), mult x T p z ≤ ∑ z with Orth x h z, mult x T p z :=
      Finset.sum_le_sum_of_subset fun z hz => by
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, o⟩
        · rw [Finset.mem_singleton.1 hz]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, o'⟩
    rw [Finset.sum_pair c, S.mult_one hu, S.mult_one hw] at h2; omega
  · exact ((S.only h h' hh hh' m).elim nU nW).elim

theorem card_used (S : FiveSetting x T p U W) : (usedRays x T p).card = 15 := by
  have h := sum_used (x := x) (p := p) S.bases
  rw [Finset.sum_congr rfl fun u hu => S.mult_one hu, S.five, Finset.sum_const, smul_eq_mul, mul_one] at h
  exact h

/-- The weight of the anchors in quadrant `j`. -/
noncomputable def wt (x : V → E) (T : Finset (Finset V)) (p a b : E) (U : V) (j : ZMod 4) : ℕ :=
  ∑ u with u ∈ around x p U ∧ quadrant p a b (x u) = j, mult x T p u

/-- **The sweep.**  For axes that give the anchors the angle 0 the other rays of the untouched bases, by increasing angle, lie in
consecutive quadrants; just before the first of them the quadrant before it has three occurrences. -/
theorem sweep (S : FiveSetting x T p U W) (A : Axes p a b) (ha : ∀ u ∈ around x p U, angle p a b (x u) = 0) {n : ℕ} (hn : 0 < n)
    (hc : {u ∈ usedRays x T p | u ∉ around x p U}.card = n) :
    ∃ (e : Fin n → V) (q : ZMod 4) (f g : ZMod 4 → ℕ), Function.Injective e ∧ (∀ u, (u ∈ usedRays x T p ∧ u ∉ around x p U) ↔ ∃ i, e i = u) ∧
      Monotone (fun i => angle p a b (x (e i))) ∧ (∀ i, quadrant p a b (x (e i)) = q + (i : ℕ)) ∧
      (∀ j, f j ≤ 4) ∧ ∑ j, f j = 15 ∧ (∀ j, g j ≤ 4) ∧ ∑ j, g j = 15 ∧
      (∀ j, g j + wt x T p a b U j = f j + wt x T p a b U (j + 1)) ∧ g (q - 1) = 3 := by
  have hx := S.rays; have hT := S.bases; have hp := S.pole
  let R : Finset V := {u ∈ usedRays x T p | u ∉ around x p U}
  let c : Fin n ≃ R := (Fin.castOrderIso hc.symm).toEquiv.trans R.equivFin.symm
  let ang : Fin n → ℝ := fun i => angle p a b (x (c i))
  let e : Fin n → V := fun i => c (Tuple.sort ang i)
  have e_inj : Function.Injective e := fun i j h => (Tuple.sort ang).injective (c.injective (Subtype.ext h))
  have e_mem : ∀ i, e i ∈ usedRays x T p ∧ e i ∉ around x p U := fun i => Finset.mem_filter.1 (c (Tuple.sort ang i)).2
  have e_range : ∀ u, (u ∈ usedRays x T p ∧ u ∉ around x p U) ↔ ∃ i, e i = u := by
    intro u
    constructor
    · intro h
      refine ⟨(Tuple.sort ang).symm (c.symm ⟨u, Finset.mem_filter.2 h⟩), ?_⟩
      simp only [e, Equiv.apply_symm_apply]
    · rintro ⟨i, rfl⟩; exact e_mem i
  have e_mono : Monotone (fun i => angle p a b (x (e i))) := Tuple.monotone_sort ang
  have Ahull : ∀ A : Set V, Groups x p A → Whole x p (hull x p A) := fun A h => hull_whole hx hp h
  -- the rays passed before number `k`
  have sets : ∀ k ≤ n, ∃ L : Set V, Whole x p L ∧
      (∀ u w, Active x p u → Active x p w → w ∈ L → angle p a b (x u) < angle p a b (x w) → u ∈ L) ∧
      (∀ u ∈ around x p U, u ∈ L) ∧ ∀ i : Fin n, e i ∈ L ↔ (i : ℕ) < k := by
    intro k hk
    rcases Nat.eq_or_lt_of_le hk with rfl | hk
    · exact ⟨Set.univ, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ _ => trivial, fun _ _ => trivial, fun i => by simp⟩
    let k' : Fin n := ⟨k, hk⟩
    let L : Set V := {u | angle p a b (x u) < angle p a b (x (e k'))} ∪ (hull x p (around x p U) ∪
      {u | ∃ i : Fin n, (i : ℕ) < k ∧ u ∈ hull x p {w | SameGroup x p (e i) w}})
    have act : ∀ {A : Set V} {u}, Active x p u → (u ∈ hull x p A ↔ u ∈ A) := fun h => hull_active h
    refine ⟨L, ?_, ?_, fun u hu => Or.inr (Or.inl (Or.inl hu)), fun i => ?_⟩
    · intro h u hh hu o
      refine or_congr ?_ (or_congr (Ahull _ (around_groups hx hp U) h u hh hu o) (exists_congr fun i => and_congr_right' ?_))
      · simp only [Set.mem_ofPred_eq, (geo_right hx hp A hh hu o).2]
      · exact Ahull _ (group_groups hx hp) h u hh hu o
    · intro u w hu hw hL lt
      left
      rcases hL with h | h | ⟨i, hi, h⟩
      · exact lt.trans h
      · rw [ha w ((act hw).1 h)] at lt
        exact absurd lt (not_lt.2 (angle_nonneg hp A hu.2))
      · have h1 := angle_group hx hp A ((act hw).1 h)
        rw [← h1] at lt
        exact lt_of_lt_of_le lt (e_mono (show i ≤ k' from Fin.le_def.2 hi.le))
    · have ai := S.active (e_mem i).1
      constructor
      · rintro (h | h | ⟨i', hi', h⟩)
        · by_contra c
          exact absurd (e_mono (show k' ≤ i from Fin.le_def.2 (not_lt.1 c))) (not_le.2 h)
        · exact absurd ((act ai).1 h) (e_mem i).2
        · have := S.single (e_mem i').1 (e_mem i).1 (e_mem i').2 ((act ai).1 h)
          rwa [e_inj this] at hi'
      · intro h
        exact Or.inr (Or.inr ⟨i, h, (act ai).2 (SameGroup.refl ai)⟩)
  choose! L hL1 hL2 hL3 hL4 using sets
  let C : ℕ → ZMod 4 → ℕ := fun k => cnt x T p (moved x p a b (L k))
  have bound : ∀ k ≤ n, (∀ j, C k j ≤ 4) ∧ ∑ j, C k j = 15 := fun k hk =>
    cnt_le hx hT hp S.blocks S.five (moved_fits hx hp A (hL1 k hk)) (moved_proper hp A (hL2 k hk))
  have bound0 := cnt_le hx hT hp S.blocks S.five (moved_fits hx hp A (L := ∅) (fun _ _ _ _ _ => Iff.rfl))
    (moved_proper hp A (L := ∅) fun _ _ _ _ h _ => h)
  have used : ∀ u, mult x T p u ≠ 0 → u ∈ around x p U ∨ ∃ i, e i = u := by
    intro u hu
    by_cases h : u ∈ around x p U
    · exact Or.inl h
    · exact Or.inr ((e_range u).1 ⟨mem_used.2 hu, h⟩)
  have step : ∀ i : Fin n, C i (quadrant p a b (x (e i)) - 1) = 3 ∧ C (i + 1) (quadrant p a b (x (e i))) = 3 := by
    intro i
    have hi := i.2
    have q0 : moved x p a b (L i) (e i) = quadrant p a b (x (e i)) := by
      unfold moved
      rw [ite_eq_right (by rw [hL4 i hi.le]; exact lt_irrefl _), sub_zero]
    have q1 : moved x p a b (L (i + 1)) (e i) = quadrant p a b (x (e i)) - 1 := by
      unfold moved
      rw [ite_eq_left ((hL4 (i + 1) hi i).2 (Nat.lt_succ_self _))]
    refine defect_step _ (bound i hi.le).1 (bound i hi.le).2 (bound (i + 1) hi).1 fun j => ?_
    have := cnt_step (x := x) (T := T) (p := p) (k := moved x p a b (L i)) (k' := moved x p a b (L (i + 1))) (z := e i)
      (S.mult_one (e_mem i).1) (by rw [q0, q1]) (fun u hu ne => by
        have : u ∈ L (i + 1) ↔ u ∈ L i := by
          rcases used u hu with h | ⟨i', rfl⟩
          · exact ⟨fun _ => hL3 i hi.le u h, fun _ => hL3 (i + 1) hi u h⟩
          · rw [hL4 _ hi, hL4 _ hi.le]
            have : (i' : ℕ) ≠ i := fun h => ne (by rw [Fin.ext h])
            omega
        unfold moved; simp only [this]) j
    rw [q0] at this
    exact this
  let i0 : Fin n := ⟨0, hn⟩
  have quads : ∀ m (hm : m < n), quadrant p a b (x (e ⟨m, hm⟩)) = quadrant p a b (x (e i0)) + (m : ℕ) := by
    intro m
    induction m with
    | zero => intro _; simp [i0]
    | succ m ih =>
      intro hm
      have h1 := (step ⟨m, by omega⟩).2
      have h2 := (step ⟨m + 1, hm⟩).1
      have B := bound (m + 1) hm.le
      have := defect_unique B.1 B.2 h1.le h2.le
      rw [ih (by omega)] at this
      rw [← eq_sub_iff_add_eq.1 this]; push_cast; ring
  refine ⟨e, quadrant p a b (x (e i0)), cnt x T p (moved x p a b ∅), C 0, e_inj, e_range, e_mono, fun i => quads i i.2,
    bound0.1, bound0.2, (bound 0 (Nat.zero_le _)).1, (bound 0 (Nat.zero_le _)).2, fun j => ?_, (step i0).1⟩
  -- the crossing of the anchors
  unfold wt
  simp only [C, cnt, Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases m : mult x T p u = 0
  · simp [m]
  have e0 : moved x p a b ∅ u = quadrant p a b (x u) := by unfold moved; simp
  rw [e0]
  rcases used u m with h | ⟨i, rfl⟩
  · have e1 : moved x p a b (L 0) u = quadrant p a b (x u) - 1 := by
      unfold moved; rw [ite_eq_left (hL3 0 (Nat.zero_le _) u h)]
    rw [e1]
    simp only [h, true_and, sub_eq_iff_eq_add]
    ring
  · have e1 : moved x p a b (L 0) (e i) = quadrant p a b (x (e i)) := by
      unfold moved
      rw [ite_eq_right (by rw [hL4 0 (Nat.zero_le _)]; exact Nat.not_lt_zero _), sub_zero]
    rw [e1]
    simp only [(e_mem i).2, false_and, ite_false]

end FiveSetting

end ProjectedSigns
