import TwoHighStars.Statement
import TwoThreefold.Graph

/-!
# Counting the bases for a frame whose axes need not be rays (math-model 056v, sections 1 and 2), without vectors

* `Geo.split`: every base has an axis, or is a side of exactly one label, or an interior triple;
* `Geo.free_split`: the bases untouched by the axis `i`;
* `load_ge`, `load_ge_extra`: `k(v) ≥ m(v) + z(v)`, and more if an extra neighbour is in many bases.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Classical
open SixResidual (times pos)
open TwoThreefold CommonMate

namespace TwoHighStars

open Place

variable {V : Type} [Fintype V] {G : SimpleGraph V} {place : V → Place} {l : Fin 3 → V → ℝ}

/-- The bases with an axis. -/
noncomputable def axial (G : SimpleGraph V) (place : V → Place) : Finset (Finset V) := {t ∈ bases G | ∃ v ∈ t, ∃ j, place v = axis j}

lemma mem_mul {v : V} {t : Finset V} : t ∈ (bases G).filter (fun t => v ∈ t) ↔ t ∈ bases G ∧ v ∈ t := Finset.mem_filter

lemma mul_def (v : V) : mul G v = ((bases G).filter fun t => v ∈ t).card := rfl

/-- The only base of a private ray. -/
lemma base_private {v : V} (h : mul G v = 1) {t t' : Finset V} (ht : t ∈ bases G) (ht' : t' ∈ bases G) (hv : v ∈ t) (hv' : v ∈ t') :
    t = t' := Finset.card_le_one.1 (le_of_eq h) t (Finset.mem_filter.2 ⟨ht, hv⟩) t' (Finset.mem_filter.2 ⟨ht', hv'⟩)

namespace Geo
variable (P : Geo G place l)
include P

lemma sq : TwoThreefold.NoSquare G := P.square

/-- A plane ray and an axis at a right angle have the same number. -/
lemma axis_plane {a v : V} {i j : Fin 3} {s : Bool} (ha : place a = axis i) (hv : place v = plane j s) : G.Adj a v ↔ i = j := by
  rw [P.axis_adj i a ha v]
  constructor
  · rintro (⟨k, -, h⟩ | ⟨s', h⟩) <;> rw [hv] at h <;> cases h
    rfl
  · rintro rfl; exact Or.inr ⟨s, hv⟩

lemma axis_axis {a v : V} {i j : Fin 3} (ha : place a = axis i) (hv : place v = axis j) : G.Adj a v ↔ i ≠ j := by
  rw [P.axis_adj i a ha v]
  constructor
  · rintro (⟨k, hk, h⟩ | ⟨s', h⟩) <;> rw [hv] at h <;> cases h
    exact hk.symm
  · intro h; exact Or.inl ⟨j, h.symm, hv⟩

lemma axis_inner {a v : V} {i : Fin 3} {q : Fin 4} (ha : place a = axis i) (hv : place v = inner q) : ¬G.Adj a v := by
  rw [P.axis_adj i a ha v]
  rintro (⟨k, -, h⟩ | ⟨s', h⟩) <;> rw [hv] at h <;> cases h

/-- The plane rays of a base have the same number. -/
lemma same_plane {t : Finset V} (ht : t ∈ bases G) {v w : V} {i j : Fin 3} {s s' : Bool} (hv : v ∈ t) (hw : w ∈ t)
    (h1 : place v = plane i s) (h2 : place w = plane j s') : i = j := by
  by_cases h : v = w
  · subst h; rw [h1] at h2; injection h2
  · exact (P.plane_adj v w i j s s' ((mem_bases.1 ht).1 v hv w hw h) h1 h2).1

/-- **Every base is of exactly one kind.** -/
theorem split : (axial G place).card + ((sides G place 0).card + (sides G place 1).card + (sides G place 2).card) + (triples G place).card =
    (bases G).card := by
  unfold axial sides triples
  simp only [Finset.card_filter]
  rw [Finset.card_eq_sum_ones (bases G)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  by_cases h : ∃ v ∈ t, ∃ j, place v = axis j
  · have a1 : ¬∀ v ∈ t, ∀ j, place v ≠ axis j := fun h' => by obtain ⟨v, hv, j, hj⟩ := h; exact h' v hv j hj
    have a3 : ¬∀ v ∈ t, ∃ q, place v = Place.inner q := fun h' => by
      obtain ⟨v, hv, j, hj⟩ := h; obtain ⟨q, hq⟩ := h' v hv; rw [hj] at hq; cases hq
    simp only [if_pos h, a1, a3, false_and, if_false]; rfl
  have h' : ∀ v ∈ t, ∀ j, place v ≠ axis j := fun v hv j hj => h ⟨v, hv, j, hj⟩
  rw [if_neg h]
  simp only [and_iff_right h']
  by_cases hin : ∀ v ∈ t, ∃ q, place v = Place.inner q
  · have no : ∀ i, ¬∃ v ∈ t, ∃ s, place v = plane i s := fun i => by
      rintro ⟨v, hv, s, hs⟩; obtain ⟨q, hq⟩ := hin v hv; rw [hs] at hq; cases hq
    simp only [no, if_false, if_pos hin]; rfl
  · rw [if_neg hin]
    push Not at hin
    obtain ⟨u, hu, hn⟩ := hin
    rcases hp : place u with j | ⟨j, s⟩ | q
    · exact absurd hp (h' u hu j)
    · have e : ∀ i, (∃ v ∈ t, ∃ s, place v = plane i s) ↔ i = j := fun i =>
        ⟨fun ⟨v, hv, s', hs'⟩ => P.same_plane ht hv hu hs' hp, by rintro rfl; exact ⟨u, hu, s, hp⟩⟩
      simp only [e]
      clear * -
      fin_cases j <;> simp
    · exact absurd hp (hn q)

omit P in
/-- **The bases untouched by an axis**: all without an axis that are no side of this label. -/
theorem free_split (i : Fin 3) : (untouched G place i).card + (sides G place i).card + (axial G place).card = (bases G).card := by
  unfold axial sides untouched
  simp only [Finset.card_filter]
  rw [Finset.card_eq_sum_ones (bases G)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : ∃ v ∈ t, ∃ j, place v = axis j
  · have a1 : ¬∀ v ∈ t, ∀ j, place v ≠ axis j := fun h' => by obtain ⟨v, hv, j, hj⟩ := h; exact h' v hv j hj
    have a2 : ¬∀ v ∈ t, (∀ j, place v ≠ axis j) ∧ ∀ s, place v ≠ plane i s := fun h' => a1 fun v hv => (h' v hv).1
    simp only [if_pos h, a1, a2, false_and, if_false]
  have h' : ∀ v ∈ t, ∀ j, place v ≠ axis j := fun v hv j hj => h ⟨v, hv, j, hj⟩
  rw [if_neg h]
  simp only [and_iff_right h']
  by_cases hs : ∃ v ∈ t, ∃ s, place v = plane i s
  · have a2 : ¬∀ v ∈ t, (∀ j, place v ≠ axis j) ∧ ∀ s, place v ≠ plane i s := fun h' => by
      obtain ⟨v, hv, s, hs⟩ := hs; exact (h' v hv).2 s hs
    rw [if_neg a2, if_pos hs]
  · have a2 : ∀ v ∈ t, (∀ j, place v ≠ axis j) ∧ ∀ s, place v ≠ plane i s := fun v hv => ⟨h' v hv, fun s hv' => hs ⟨v, hv, s, hv'⟩⟩
    rw [if_pos a2, if_neg hs]

/-- For an axis that is a ray these are the bases without a neighbour of it. -/
theorem free_eq {i : Fin 3} {a : V} (ha : place a = axis i) : free G a = untouched G place i := by
  ext t
  rw [mem_free, untouched, Finset.mem_filter]
  refine and_congr_right fun tb => ⟨fun h v hv => ⟨fun j hj => ?_, fun s hs => h v hv ((P.axis_plane ha hs).2 rfl)⟩, fun h v hv o => ?_⟩
  · by_cases hij : i = j
    · subst hij
      obtain rfl := P.axis_one i v a hj ha
      obtain ⟨y, hy, h3⟩ := (mem_touched.1 (touched_of_mem tb hv)).2
      exact h y hy h3
    · exact h v hv ((P.axis_axis ha hj).2 hij)
  · rcases (P.axis_adj i a ha v).1 o with ⟨j, -, hj⟩ | ⟨s, hs⟩
    exacts [(h v hv).1 j hj, (h v hv).2 s hs]

end Geo

/-! ### The numbers `k`, `m`, `z` -/

lemma cost_mate {v w : V} (h : Together G v w) : cost G v w = mul G w - 1 := if_pos h
lemma cost_extra {v w : V} (h : ¬Together G v w) : cost G v w = mul G w := if_neg h

lemma together_symm {v w : V} (h : Together G v w) : Together G w v := by obtain ⟨t, a, b, c⟩ := h; exact ⟨t, a, c, b⟩

lemma marks_eq (v : V) : extraDeg G v + sharedMates G v =
    ∑ w with G.Adj v w, if ¬Together G v w ∨ 2 ≤ mul G w then (1 : ℕ) else 0 := by
  unfold extraDeg sharedMates
  rw [← Finset.card_filter, Finset.filter_filter, ← Finset.card_union_of_disjoint]
  · congr 1; ext w
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    unfold Extra
    have := Finset.mem_univ w
    tauto
  · rw [Finset.disjoint_left]
    intro w h1 h2
    exact (Finset.mem_filter.1 h1).2.2 (Finset.mem_filter.1 h2).2.2.1

lemma mark_le (h1 : ∀ v, 1 ≤ mul G v) (v w : V) : (if ¬Together G v w ∨ 2 ≤ mul G w then (1 : ℕ) else 0) ≤ cost G v w := by
  have := h1 w
  unfold cost
  split_ifs with a b b
  · have := a.resolve_left (not_not.2 b); omega
  all_goals omega

/-- `k(v) ≥ m(v) + z(v)`. -/
theorem load_ge (h1 : ∀ v, 1 ≤ mul G v) (v : V) : extraDeg G v + sharedMates G v ≤ load G v := by
  rw [marks_eq]; exact Finset.sum_le_sum fun w _ => mark_le h1 v w

/-- `k(v) ≥ m(v) + z(v) - 1 + r(h)` for an extra neighbour `h`. -/
theorem load_ge_extra (h1 : ∀ v, 1 ≤ mul G v) {v h : V} (hh : Extra G v h) :
    extraDeg G v + sharedMates G v + mul G h ≤ load G v + 1 := by
  rw [marks_eq]
  have mem : h ∈ Finset.univ.filter fun w => G.Adj v w := by simp [hh.1]
  unfold load
  rw [← Finset.add_sum_erase _ _ mem, ← Finset.add_sum_erase _ _ mem, cost_extra hh.2, if_pos (Or.inl hh.2)]
  have := Finset.sum_le_sum fun w (_ : w ∈ (Finset.univ.filter fun w => G.Adj v w).erase h) => mark_le h1 v w
  omega

/-- Different neighbours. -/
lemma cost_sum_le {v : V} {S : Finset V} (hS : ∀ w ∈ S, G.Adj v w) : ∑ w ∈ S, cost G v w ≤ load G v :=
  Finset.sum_le_sum_of_subset fun w hw => by simp [hS w hw]

/-- A set of bases that miss `v` and contain a neighbour of it. -/
lemma le_load (sq : TwoThreefold.NoSquare G) {v : V} {S : Finset (Finset V)} (hS : ∀ t ∈ S, t ∈ bases G ∧ v ∉ t ∧ ∃ w ∈ t, G.Adj v w) :
    S.card ≤ load G v := by
  rw [load_eq sq]
  exact Finset.card_le_card fun t ht => Finset.mem_filter.2 ⟨mem_touched.2 ⟨(hS t ht).1, (hS t ht).2.2⟩, (hS t ht).2.1⟩

lemma load_le (sq : TwoThreefold.NoSquare G) {v : V} {S : Finset (Finset V)} (hS : ∀ t ∈ bases G, v ∉ t → (∃ w ∈ t, G.Adj v w) → t ∈ S) :
    load G v ≤ S.card := by
  rw [load_eq sq]
  exact Finset.card_le_card fun t ht => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    exact hS t (mem_touched.1 h1).1 h2 (mem_touched.1 h1).2

end TwoHighStars
