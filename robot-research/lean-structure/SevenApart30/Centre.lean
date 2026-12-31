import SevenApart30.Table
import TenRequired.Plug

/-!
# A base of three shared rays among eleven bases (math-model 056f, sections 1 and 3; 056g, sections 1 to 3)

`Centre`: the setting of the texts.  `star_of`: the seven other bases have the property `Star`.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual
open TwelveInterior hiding pos

namespace SevenApart30

variable {V : Type} [Fintype V] {x : V → E}

/-- Eleven bases, all geometric bases counted, that cover the rays; 29 or more rays. -/
structure Eleven (x : V → E) : Prop where
  ks : IsKS x
  eleven : (allBases x).card = 11
  cover : ∀ v, ∃ t ∈ allBases x, v ∈ t
  size : 29 ≤ Fintype.card V

/-- `t` is a base, each of its rays `p 0, p 1, p 2` is in two bases, and `e i` is on the line of `p i`. -/
structure Centre (x : V → E) (t : Finset V) (e : Fin 3 → E) (p : Fin 3 → V) : Prop where
  base : t ∈ allBases x
  frame : Orthonormal ℝ e
  inj : Function.Injective p
  mem : ∀ i, p i ∈ t
  all : ∀ v ∈ t, ∃ i, v = p i
  line : ∀ i, OnLine x (e i) (p i)
  twice : ∀ i, times (allBases x) (p i) = 2

namespace Eleven
variable (h : Eleven x)
include h

lemma rays : Cutting.IsRays x := ks_rays h.ks
lemma real : Realizes x (allBases x) := (ks_system h.ks).1
lemma unc : VectorUncolourable x (allBases x) := (ks_system h.ks).2

lemma le_two (v : V) : times (allBases x) v ≤ 2 := by
  have := ray_bound h.real h.rays h.unc v
  rw [h.eleven] at this; omega

lemma one_le (v : V) : 1 ≤ times (allBases x) v := by
  obtain ⟨t, ht, hv⟩ := h.cover v
  exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hv⟩⟩

lemma sum_times : ∑ v, times (allBases x) v = 33 := by
  unfold times
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ t ∈ allBases x, (∑ v, if v ∈ t then 1 else 0) = 3 := fun t ht => by
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, (h.real t ht).1]
  rw [Finset.sum_congr rfl this, Finset.sum_const, h.eleven]; rfl

/-- The number of the shared rays is `33 - n`. -/
lemma shared_card : (Finset.univ.filter fun v => times (allBases x) v = 2).card + Fintype.card V = 33 := by
  rw [← h.sum_times, ← Finset.card_univ, Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := h.le_two v; have := h.one_le v
  split_ifs <;> omega

end Eleven

namespace Centre
variable {t : Finset V} {e : Fin 3 → E} {p : Fin 3 → V} (h : Eleven x) (C : Centre x t e p)
include h C

lemma axis (i : Fin 3) : Ax i (at_ x e (p i)) := ax_of_onLine C.frame (h.rays.ne_zero _) (C.line i)

/-- A ray on an axis belongs to the centre. -/
lemma of_axis {i : Fin 3} {v : V} (hv : Ax i (at_ x e v)) : v = p i :=
  onLine_unique h.rays (onLine_of_ax C.frame hv) (C.line i)

omit h in
/-- The centre with renamed axes. -/
lemma moved (π : Equiv.Perm (Fin 3)) (r : Fin 4) : Centre x t (moved π r e) (p ∘ π) where
  base := C.base
  frame := moved_orthonormal π r C.frame
  inj := C.inj.comp π.injective
  mem i := C.mem _
  all v hv := by obtain ⟨i, rfl⟩ := C.all v hv; exact ⟨π.symm i, by simp⟩
  line i := (moved_onLine π r).2 (C.line _)
  twice i := C.twice _

lemma mult_two (i : Fin 3) : SixResidual.mult x (allBases x) (e i) = 2 := by
  rw [← C.twice i]
  unfold SixResidual.mult times
  congr 1; ext s
  simp only [Finset.mem_filter, and_congr_right_iff]
  exact fun _ => ⟨fun ⟨w, hw, h'⟩ => onLine_unique h.rays (C.line i) h' ▸ hw, fun h' => ⟨_, h', C.line i⟩⟩

lemma seven : (residual x (allBases x) e).card = 7 := by
  have := residual_card h.real h.rays C.frame
  rw [if_pos ⟨t, C.base, fun i => ⟨p i, C.mem i, C.line i⟩⟩, Fin.sum_univ_three, C.mult_two h, C.mult_two h, C.mult_two h, h.eleven] at this
  omega

/-- **Exactly one perpendicular pair in every plane**: `pᵢ` and `qᵢ`. -/
lemma two_paired (i : Fin 3) : (paired (planeRays x e i)).card = 2 := by
  have := paired_card h.rays h.real C.frame (fun i => ⟨p i, C.line i⟩) (fun _ h _ => h) i
  rw [C.mult_two h] at this; omega

/-- The centre is essential, because ten bases always have a colouring (036). -/
lemma essential : EssentialBases.Essential x (allBases x) t := by
  obtain ⟨c, hc, hit⟩ := TenRequired.colourPrice x ((allBases x).erase t) h.rays (fun s hs => by
    exact (mem_allBases.1 (Finset.mem_of_mem_erase hs))) (by rw [Finset.card_erase_of_mem C.base, h.eleven]; norm_num)
  exact ⟨c, hc, fun s hs hst => hit s (Finset.mem_erase.2 ⟨hst, hs⟩)⟩

/-- Every label occurs. -/
lemma contact (i : Fin 3) : EssentialBases.Contact x (allBases x) e i :=
  EssentialBases.contact_of_essential h.rays h.real h.unc C.frame (C.essential h) C.mem C.line i

/-- At least five bases are untouched by an axis (024d). -/
lemma five (h30 : Fintype.card V ≤ 30) (i : Fin 3) : 5 ≤ (QuadrantSwitches.untouched x (allBases x) (e i)).card := by
  refine (FiveUntouched.fiveUntouched30 x h.ks h30 (p i)).trans (Finset.card_le_card fun s hs => ?_)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
  refine QuadrantSwitches.mem_untouched.2 ⟨h1, fun v hv h0 => h2 v hv ?_⟩
  obtain ⟨r, hr⟩ := C.line i
  rw [hr, real_inner_smul_left, h0, mul_zero]

/-! ### Rays outside the centre -/

lemma shared_unique {v w : V} (hv : times (allBases x) v = 2) (hw : times (allBases x) w = 2) (vt : v ∉ t) (wt : w ∉ t) : v = w := by
  by_contra hvw
  have sub : ({p 0, p 1, p 2, v, w} : Finset V) ⊆ Finset.univ.filter fun v => times (allBases x) v = 2 := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rcases hu with rfl | rfl | rfl | rfl | rfl
    exacts [C.twice 0, C.twice 1, C.twice 2, hv, hw]
  have c := Finset.card_le_card sub
  have ne : ∀ i {u}, u ∉ t → p i ≠ u := fun i u hu e => hu (e ▸ C.mem i)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hvw] at c
  · have := h.shared_card; have := h.size; omega
  · simp [ne 2 vt, ne 2 wt]
  · simp [ne 1 vt, ne 1 wt, C.inj.eq_iff]
  · simp [ne 0 vt, ne 0 wt, C.inj.eq_iff]

lemma plane_notin {i : Fin 3} {v : V} (hv : Pl i (at_ x e v)) : v ∉ t := fun hvt => by
  obtain ⟨j, rfl⟩ := C.all v hvt
  obtain ⟨k, h1, h2⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by clear * -; revert i j; decide
  exact hv.2 k h1 ((C.axis h j).2 k h2)

lemma axis_orth {i : Fin 3} {v : V} : ⟪x (p i), x v⟫_ℝ = 0 ↔ at_ x e v i = 0 := by
  constructor
  · intro o; exact (C.axis h i).zero ((orth_iff C.frame).1 o)
  · intro o
    obtain ⟨r, hr⟩ := C.line i
    rw [hr, real_inner_smul_left]; exact mul_eq_zero_of_right _ o

omit h C in
lemma mem_all {a b c : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) (o1 : ⟪x a, x b⟫_ℝ = 0) (o2 : ⟪x a, x c⟫_ℝ = 0)
    (o3 : ⟪x b, x c⟫_ℝ = 0) : ({a, b, c} : Finset V) ∈ allBases x := by
  refine isBase_iff.2 ⟨by rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3], ?_⟩
  have o1' := o1; have o2' := o2; have o3' := o3
  rw [real_inner_comm] at o1' o2' o3'
  intro v hv w hw hvw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
  rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> first
    | exact absurd rfl hvw
    | assumption

/-- A perpendicular pair of the plane `i` is in a base with the axis. -/
lemma wing {i : Fin 3} {v w : V} (hv : Pl i (at_ x e v)) (hw : Pl i (at_ x e w)) (o : ⟪x v, x w⟫_ℝ = 0) :
    ({p i, v, w} : Finset V) ∈ allBases x := by
  refine mem_all (fun e' => C.plane_notin h hv (e' ▸ C.mem i)) (fun e' => C.plane_notin h hw (e' ▸ C.mem i)) ?_
    ((C.axis_orth h).2 hv.1) ((C.axis_orth h).2 hw.1) o
  rintro rfl; exact h.rays.ne_zero v (inner_self_eq_zero.1 o)

/-! ### The two contact conditions -/

/-- A ray of a plane and a right angle: the other ray is interior, in the same plane, or the axis. -/
lemma plane_cases {i : Fin 3} {v w : V} (hv : Pl i (at_ x e v)) (o : ⟪x v, x w⟫_ℝ = 0) :
    Interior (at_ x e w) ∨ Pl i (at_ x e w) ∨ w = p i := by
  rcases hv.of_dot ((orth_iff C.frame).1 o) (coords_ne C.frame (h.rays.ne_zero w)) with a | a | a
  exacts [Or.inl a, Or.inr (Or.inl a), Or.inr (Or.inr (C.of_axis h a))]

/-- **The contact argument of section 1** in general form: `Q` the bases through the plane ray `v` that the choice may miss.
Every base through `v` is in `Q`, no base of `Q` contains an axis `p a`, `a ≠ i`.  Then `v` has a neighbour outside the bases of `Q`. -/
lemma escape {i : Fin 3} {v : V} (hv : Pl i (at_ x e v)) (Q : Finset (Finset V)) (hQ : ∀ s ∈ allBases x, s ∈ Q ↔ v ∈ s) (hQ' : Q ⊆ allBases x) :
    ∃ w, w ≠ v ∧ ⟪x v, x w⟫_ℝ = 0 ∧ w ≠ p i ∧ ∀ s ∈ Q, w ∉ s := by
  by_contra hno
  push Not at hno
  obtain ⟨a, hai⟩ := exists_ne i
  have vt := C.plane_notin h hv
  have ap : at_ x e v a ≠ 0 := hv.2 a hai
  have aQ : ∀ s ∈ Q, p a ∉ s := fun s hs ha => ap ((C.axis_orth h).1 ((h.real s (hQ' hs)).2.2 _ ha _ ((hQ s (hQ' hs)).1 hs) fun e' => vt (e' ▸ C.mem a)))
  have cQ : Q.card = times (allBases x) v := by
    unfold times; congr 1; ext s
    rw [Finset.mem_filter]
    exact ⟨fun hs => ⟨hQ' hs, (hQ s (hQ' hs)).1 hs⟩, fun hs => (hQ s hs.1).2 hs.2⟩
  have c1 : ((allBases x).filter fun s => p a ∉ s).card = 9 := by
    have := Finset.card_filter_add_card_filter_not (s := allBases x) (fun s => p a ∈ s)
    have e' : ((allBases x).filter fun s => p a ∈ s).card = 2 := C.twice a
    rw [e', h.eleven] at this; omega
  have c2 : (((allBases x).filter fun s => p a ∉ s) \ Q).card ≤ 8 := by
    rw [Finset.card_sdiff_of_subset fun s hs => Finset.mem_filter.2 ⟨hQ' hs, aQ s hs⟩, c1, cQ]
    have := h.one_le v; omega
  obtain ⟨c, hc, ha, hit⟩ := NineRequired.exists_choice h.rays (v := p a) (F := ((allBases x).filter fun s => p a ∉ s) \ Q)
    (fun s hs => by
      have := Finset.mem_filter.1 (Finset.mem_sdiff.1 hs).1
      exact ⟨mem_allBases.1 this.1, this.2⟩) c2
  have hit : ∀ s ∈ allBases x, s ∉ Q → ∃ u ∈ s, u ∈ c := fun s hs hsQ => by
    by_cases hp : p a ∈ s
    · exact ⟨_, hp, ha⟩
    · exact hit s (Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨hs, hp⟩, hsQ⟩)
  -- some base of `Q` is not hit
  obtain ⟨q, hq, hqc⟩ : ∃ q ∈ Q, ∀ u ∈ q, u ∉ c := by
    by_contra hall
    push Not at hall
    obtain ⟨s, hs, miss⟩ := h.unc c hc
    by_cases hsQ : s ∈ Q
    · obtain ⟨u, hu, huc⟩ := hall s hsQ; exact miss u hu huc
    · obtain ⟨u, hu, huc⟩ := hit s hs hsQ; exact miss u hu huc
  have pic : p i ∉ c := fun hi => hc _ hi _ ha (C.inj.ne hai.symm) ((h.real t C.base).2.2 _ (C.mem i) _ (C.mem a) (C.inj.ne hai.symm))
  -- the changed choice
  have free : ∀ w, w ∈ c → (∀ s ∈ Q, w ∉ s) → w ≠ v → ⟪x v, x w⟫_ℝ ≠ 0 := fun w hw hwQ hwv o => by
    obtain ⟨s, hs, hws⟩ := hno w hwv o fun e' => pic (e' ▸ hw)
    exact hwQ s hs hws
  obtain ⟨s, hs, miss⟩ := h.unc ({w | w ∈ c ∧ ∀ s ∈ Q, w ∉ s} ∪ {v}) (by
    rintro u (⟨hu, hu'⟩ | hu) w (⟨hw, hw'⟩ | hw) huw
    · exact hc u hu w hw huw
    · rw [Set.mem_singleton_iff] at hw; subst hw
      rw [real_inner_comm]; exact free u hu hu' huw
    · rw [Set.mem_singleton_iff] at hu; subst hu
      exact free w hw hw' huw.symm
    · rw [Set.mem_singleton_iff] at hu hw; exact absurd (hu.trans hw.symm) huw)
  have hsQ : s ∉ Q := fun hsQ => miss v ((hQ s hs).1 hsQ) (Or.inr rfl)
  obtain ⟨u, hus, huc⟩ := hit s hs hsQ
  apply miss u hus
  refine Or.inl ⟨huc, fun q' hq' huq' => ?_⟩
  -- `u` is in two bases, `q'` and `s`
  have uv : u ≠ v := by rintro rfl; exact hsQ ((hQ s hs).2 hus)
  have qq : q' ≠ q := by rintro rfl; exact hqc u huq' huc
  have two : ∀ {w : V} {s s' : Finset V}, s ∈ allBases x → s' ∈ allBases x → s ≠ s' → w ∈ s → w ∈ s' → times (allBases x) w = 2 := by
    intro w s s' h1 h2 h3 h4 h5
    refine le_antisymm (h.le_two w) ?_
    rw [← Finset.card_pair h3]
    refine Finset.card_le_card fun r hr => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    exacts [Finset.mem_filter.2 ⟨h1, h4⟩, Finset.mem_filter.2 ⟨h2, h5⟩]
  have tv := two (hQ' hq') (hQ' hq) qq ((hQ _ (hQ' hq')).1 hq') ((hQ _ (hQ' hq)).1 hq)
  have tu := two hs (hQ' hq') (fun e' => hsQ (e' ▸ hq')) hus huq'
  refine uv (C.shared_unique h tu tv (fun hut => ?_) vt)
  obtain ⟨j, rfl⟩ := C.all u hut
  by_cases hji : j = i
  · subst hji; exact pic huc
  · exact hv.2 j hji ((C.axis_orth h).1 ((h.real q' (hQ' hq')).2.2 _ huq' _ ((hQ _ (hQ' hq')).1 hq') uv))

end Centre
end SevenApart30
