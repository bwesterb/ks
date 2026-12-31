import DirectedContacts.Pairs
import CommonMate.Examples

/-!
# Controls

All in the 31 whole-number rays of Conway and Kochen (17 bases), except `count_from_the_occurrence`.

* `ck_two_discards`: for the ray 24 = (1,2,0), in one base, two of the 16 other bases can be discarded one after the other; 14 remain, nothing
  more can be discarded, and the ray is still impossible at one.
* `ck_core_not_least`: one of these 14 bases is not needed all the same.  So "no active ray of directed degree zero" does not make a base needed.
* `zero_and_active_needed`: the base {2,4,15} is needed for the ray 0.  Its active rays have positive directed degree, its ray 15 is not active
  and has directed degree zero.  So `discard` is false without "`d(B,u) = 0`", and false without "`u` is active".
* `count_from_the_occurrence`: three bases in which the directed degree is 0 and the contact degree of 056aa is 1.  The contact has a base
  disjoint from another base of `u`, not from `B`: a count without "disjoint from `B`" would not allow this discard.
* `ck_formula`: directed degree 2 = one extra neighbour + one mate in another base.
* `ck_eleven`: eleven bases make a ray impossible at one.  The bound in `nine_remain` is nine; no list with nine is known to us.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open TwoThreefold (mul)
open QuadrantSwitches.Examples (Z3 sys pt ob good full raysOK fails fails_sound sets sys_orth)
open Exchange.Examples (dot ck ck_isKS)
open CommonMate.Examples (LC TC okC ck_eq bases_eq mul_eq adj together)

namespace DirectedContacts.Examples

/-! ### Checks for whole-number rays -/

section generic
variable {n : ℕ} (L : List Z3) {F : Finset (Finset (Fin n))} {B : Finset (Fin n)} {u v y : Fin n}

lemma act_iff : ⟪(sys L : Fin n → E) v, sys L u⟫_ℝ ≠ 0 ↔ dot (pt L v) (pt L u) ≠ 0 := not_congr (sys_orth L)

lemma directed_dot : Directed (sys L : Fin n → E) v F B u y ↔
    dot (pt L v) (pt L y) ≠ 0 ∧ dot (pt L u) (pt L y) = 0 ∧ ∃ C ∈ F, Disjoint B C ∧ y ∈ C := by
  unfold Directed; rw [act_iff, sys_orth]

/-- The three rays of a listed base. -/
def el (t : Fin n × Fin n × Fin n) : List (Fin n) := [t.1, t.2.1, t.2.2]

lemma mem_el {t : Fin n × Fin n × Fin n} {a : Fin n} : a ∈ el t ↔ a ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin n)) := by simp [el]

lemma mem_sets {T : List (Fin n × Fin n × Fin n)} : B ∈ sets T ↔ ∃ t ∈ T, B = {t.1, t.2.1, t.2.2} := by
  unfold sets
  rw [List.mem_toFinset, List.mem_map]
  exact ⟨fun ⟨t, h, e⟩ => ⟨t, h, e.symm⟩, fun ⟨t, h, e⟩ => ⟨t, h, e.symm⟩⟩

variable {T : List (Fin n × Fin n × Fin n)}

/-- The check for `d(b,u) = 0`. -/
def zeroOK (T : List (Fin n × Fin n × Fin n)) (v u : Fin n) (b : Fin n × Fin n × Fin n) : Bool :=
  T.all fun t => (el t).any (fun y => (el b).contains y) || (el t).all fun y => !ob L u y || ob L v y

lemma loose_of {b : Fin n × Fin n × Fin n} (hB : b ∈ T) (hu : u ∈ el b) (a : dot (pt L v) (pt L u) ≠ 0)
    (h : zeroOK L T v u b = true) :
    Loose (sys L : Fin n → E) v (sets T) {b.1, b.2.1, b.2.2} :=
  ⟨mem_sets.2 ⟨b, hB, rfl⟩, u, mem_el.1 hu, (act_iff L).2 a, dirDeg_eq_zero.2 fun y hy => by
    obtain ⟨h1, h2, C, hC, h3, h4⟩ := (directed_dot L).1 hy
    obtain ⟨t, ht, rfl⟩ := mem_sets.1 hC
    have := List.all_eq_true.1 h t ht
    rw [Bool.or_eq_true, List.any_eq_true, List.all_eq_true] at this
    rcases this with ⟨z, hz, hz'⟩ | this
    · exact Finset.disjoint_left.1 h3 (mem_el.1 (List.contains_iff_mem.1 hz')) (mem_el.1 hz)
    · have := this y (mem_el.2 h4)
      rw [Bool.or_eq_true, Bool.not_eq_true', ob, ob, decide_eq_false_iff_not, decide_eq_true_eq] at this
      exact h1 (this.resolve_left (not_not.2 h2))⟩

lemma not_loose (h : ∀ b ∈ T, ∀ u ∈ el b, dot (pt L v) (pt L u) ≠ 0 → ∃ t ∈ T, (∀ y ∈ el t, y ∉ el b) ∧ ∃ y ∈ el t,
    dot (pt L u) (pt L y) = 0 ∧ dot (pt L v) (pt L y) ≠ 0) : ∀ B, ¬Loose (sys L : Fin n → E) v (sets T) B := by
  rintro B ⟨hB, u, hu, a, h0⟩
  obtain ⟨b, hb, rfl⟩ := mem_sets.1 hB
  obtain ⟨t, ht, h1, y, hy, h2, h3⟩ := h b hb u (mem_el.2 hu) ((act_iff L).1 a)
  exact dirDeg_eq_zero.1 h0 y ((directed_dot L).2 ⟨h3, h2, _, mem_sets.2 ⟨t, ht, rfl⟩,
    Finset.disjoint_left.2 fun z hz hz' => h1 z (mem_el.2 hz') (mem_el.2 hz), mem_el.1 hy⟩)

lemma missing_eq (T : List (Fin n × Fin n × Fin n)) (hg : good L T = true) (hf : full L T = true) (v : Fin n) :
    missing (sys L : Fin n → E) v = (sets T).filter fun t => v ∉ t := by
  unfold missing; rw [bases_eq L T hg hf]; ext t; simp

/-- A search that starts with `v` at one; `z` is a ray at a right angle to `v`, so 0. -/
lemma forces_of (T : List (Fin n × Fin n × Fin n)) {z : Fin n} (zv : z ≠ v) (z0 : dot (pt L v) (pt L z) = 0)
    (h : fails L z T [v] = true) : Forces (sys L : Fin n → E) (sets T : Finset (Finset (Fin n))) v := by
  intro c hc hv
  obtain ⟨t, ht, h1, h2, h3⟩ := fails_sound L (c := c) (fun hz => hc v hv z hz zv.symm ((sys_orth L).2 z0))
    (fun i hi j hj ne e => hc i hi j hj ne ((sys_orth L).2 e)) T [v] h (fun i hi => by rw [List.mem_singleton.1 hi]; exact hv)
  refine ⟨_, Finset.mem_coe.2 (List.mem_toFinset.2 (List.mem_map.2 ⟨t, ht, rfl⟩)), fun a ha => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl <;> assumption

lemma dirDeg_dot : dirDeg (sys L : Fin n → E) v F B u = (Finset.univ.filter fun y : Fin n =>
    dot (pt L v) (pt L y) ≠ 0 ∧ dot (pt L u) (pt L y) = 0 ∧ ∃ C ∈ F, Disjoint B C ∧ y ∈ C).card := by
  unfold dirDeg
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← directed_dot L]
  exact ⟨fun h => h.2, fun h => ⟨h.mem_rays, h⟩⟩

lemma step_of {F' : Finset (Finset (Fin n))} (h : Loose (sys L : Fin n → E) v F B) (e : F' = F.erase B) : Step (sys L : Fin n → E) v F F' :=
  ⟨B, h, by rw [e]; ext t; simp only [Finset.mem_erase]⟩

end generic

/-! ### Conway and Kochen -/

/-- The 14 bases that remain for the ray 24. -/
def T14 : List (Fin 31 × Fin 31 × Fin 31) := [(0, 3, 15), (0, 10, 20), (1, 7, 15), (2, 4, 15), (2, 21, 26), (3, 14, 16), (4, 19, 28),
  (5, 6, 15), (8, 11, 20), (9, 12, 20), (9, 16, 23), (10, 18, 21), (10, 19, 22), (11, 14, 25)]

/-- The 16 bases without the ray 24, and the 15 without {3, 13, 30}. -/
def T16 : List (Fin 31 × Fin 31 × Fin 31) := (3, 13, 30) :: (3, 17, 29) :: T14
def T15 : List (Fin 31 × Fin 31 × Fin 31) := (3, 17, 29) :: T14

/-- The same without {8, 11, 20}, in a good order for the search. -/
def T13 : List (Fin 31 × Fin 31 × Fin 31) := [(2, 21, 26), (4, 19, 28), (2, 4, 15), (0, 3, 15), (3, 14, 16), (0, 10, 20), (9, 16, 23),
  (10, 19, 22), (5, 6, 15), (11, 14, 25), (10, 18, 21), (1, 7, 15), (9, 12, 20)]

set_option maxRecDepth 100000 in
/-- **Two bases can be discarded, one after the other**, for the ray 24 (which is in one base). -/
theorem ck_two_discards : mul (orthGraph ck) 24 = 1 ∧ (missing ck 24).card = 16 ∧ Reduces ck 24 (missing ck 24) (sets T14) ∧
    (sets T14).card = 14 ∧ (∀ B, ¬Loose ck 24 (sets T14) B) ∧ Forces ck (sets T14 : Finset (Finset (Fin 31))) 24 := by
  obtain ⟨g, f, r⟩ := okC
  have red : Reduces ck 24 (missing ck 24) (sets T14) := by
    rw [← ck_eq, missing_eq LC TC g f]
    have e : ((sets TC).filter fun t => (24 : Fin 31) ∉ t) = sets T16 := by decide +kernel
    rw [e]
    have s1 : Step (sys LC : Fin 31 → E) 24 (sets T16) (sets T15) :=
      step_of LC (loose_of LC (b := (3, 13, 30)) (u := 13) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
        (by decide +kernel)
    have s2 : Step (sys LC : Fin 31 → E) 24 (sets T15) (sets T14) :=
      step_of LC (loose_of LC (b := (3, 17, 29)) (u := 17) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
        (by decide +kernel)
    exact .tail (.single s1) s2
  refine ⟨?_, ?_, red, by decide +kernel, ?_, ?_⟩
  · rw [← ck_eq, mul_eq LC TC g f]; decide +kernel
  · rw [← ck_eq, missing_eq LC TC g f]; decide +kernel
  · rw [← ck_eq]; exact not_loose LC (by decide +kernel)
  · exact (reduces_iff (Cutting.IsKS.isRays' ck_isKS) (fun t ht => (missing_base t ht).1) red).1 (missing_forces ck_isKS 24)

set_option maxRecDepth 100000 in
/-- **The core is not the least list**: a base with all directed degrees positive that is not needed. -/
theorem ck_core_not_least : ({8, 11, 20} : Finset (Fin 31)) ∈ sets T14 ∧ ¬Loose ck 24 (sets T14) {8, 11, 20} ∧
    Forces ck ((sets T14).erase {8, 11, 20} : Finset (Finset (Fin 31))) 24 := by
  refine ⟨by decide +kernel, ck_two_discards.2.2.2.2.1 _, ?_⟩
  rw [show (sets T14).erase {8, 11, 20} = sets T13 by decide +kernel, ← ck_eq]
  exact forces_of LC T13 (z := 0) (by decide) (by decide +kernel) (by decide +kernel)

/-- A colouring with one mistake: the ray 0 is 1 and only the base {2, 4, 15} (of those without 0) is missed. -/
def c0 : Finset (Fin 31) := {0, 1, 5, 11, 12, 16, 17, 21, 22, 28, 30}

set_option maxRecDepth 100000 in
/-- **Both conditions on `u` are needed.** -/
theorem zero_and_active_needed : ({2, 4, 15} : Finset (Fin 31)) ∈ missing ck 0 ∧ Forces ck (missing ck 0) 0 ∧
    ¬Forces ck ((missing ck 0).erase {2, 4, 15} : Finset (Finset (Fin 31))) 0 ∧
    (⟪ck 0, ck 2⟫_ℝ ≠ 0 ∧ dirDeg ck 0 (missing ck 0) {2, 4, 15} 2 = 2) ∧
    (⟪ck 0, ck 15⟫_ℝ = 0 ∧ dirDeg ck 0 (missing ck 0) {2, 4, 15} 15 = 0) := by
  obtain ⟨g, f, r⟩ := okC
  refine ⟨?_, missing_forces ck_isKS 0, fun h => ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← ck_eq, missing_eq LC TC g f]; decide +kernel
  · rw [← ck_eq, missing_eq LC TC g f] at h
    have k1 : ∀ a ∈ c0, ∀ b ∈ c0, a ≠ b → dot (pt LC a) (pt LC b) ≠ 0 := by decide +kernel
    have k2 : (0 : Fin 31) ∈ c0 := by decide +kernel
    have k3 : ∀ t ∈ TC, (0 : Fin 31) ∉ el t → t ≠ (2, 4, 15) → ∃ a ∈ el t, a ∈ c0 := by decide +kernel
    obtain ⟨t, ht, h⟩ := h {a | a ∈ c0} (fun a ha b hb ne e => k1 a ha b hb ne ((sys_orth LC).1 e)) k2
    obtain ⟨ne, ht⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 ht)
    obtain ⟨ht, h0⟩ := Finset.mem_filter.1 ht
    obtain ⟨t, ht', rfl⟩ := mem_sets.1 ht
    obtain ⟨a, ha, hc⟩ := k3 t ht' (fun k => h0 (mem_el.1 k)) (fun e => ne (by rw [e]))
    exact h a (mem_el.1 ha) hc
  · rw [← ck_eq]; exact (act_iff LC).2 (by decide +kernel)
  · rw [← ck_eq, missing_eq LC TC g f, dirDeg_dot]; decide +kernel
  · rw [← ck_eq]; exact (sys_orth LC).2 (by decide +kernel)
  · rw [← ck_eq, missing_eq LC TC g f, dirDeg_dot]; decide +kernel

set_option maxRecDepth 100000 in
/-- **The formula of section 3 in numbers**: `d({2,4,15}, 2) = 2`, one extra neighbour and so one mate in another base. -/
theorem ck_formula : dirDeg ck 0 (missing ck 0) {2, 4, 15} 2 = 2 ∧ CommonMate.extraDeg (orthGraph ck) 2 = 1 := by
  obtain ⟨g, f, r⟩ := okC
  refine ⟨zero_and_active_needed.2.2.2.1.2, ?_⟩
  rw [← ck_eq]
  have : CommonMate.extraDeg (orthGraph (sys LC : Fin 31 → E)) 2 =
      (Finset.univ.filter fun y : Fin 31 => ob LC 2 y = true ∧ ¬∃ t ∈ sets TC, 2 ∈ t ∧ y ∈ t).card := by
    unfold CommonMate.extraDeg
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [CommonMate.Extra, adj LC r, together LC TC g f]
  rw [this]; decide +kernel

/-- Eleven bases without the ray 3. -/
def T11 : List (Fin 31 × Fin 31 × Fin 31) := [(11, 14, 25), (2, 4, 15), (2, 21, 26), (0, 24, 27), (9, 16, 23), (0, 10, 20), (4, 19, 28),
  (10, 18, 21), (1, 7, 15), (5, 6, 15), (10, 19, 22)]

set_option maxRecDepth 100000 in
/-- **Eleven bases** that miss the ray 3 make it impossible at one. -/
theorem ck_eleven : (sets T11).card = 11 ∧ (∀ t ∈ sets T11, IsBase ck t ∧ 3 ∉ t) ∧
    Forces ck (sets T11 : Finset (Finset (Fin 31))) 3 := by
  obtain ⟨g, f, r⟩ := okC
  have sub : sets T11 ⊆ missing (sys LC : Fin 31 → E) 3 := by rw [missing_eq LC TC g f]; decide +kernel
  refine ⟨by decide +kernel, fun t ht => missing_base t (ck_eq ▸ sub ht), ?_⟩
  · rw [← ck_eq]; exact forces_of LC T11 (z := 0) (by decide) (by decide +kernel) (by decide +kernel)

/-! ### The count starts at one occurrence -/

/-- `u = (0,0,1)`, its base with (1,0,0), (0,1,0); a second base of `u`; a second base of (1,0,0); the ray `v = (1,2,4)`. -/
def L8 : List Z3 := [(0, 0, 1), (1, 0, 0), (0, 1, 0), (1, 1, 0), (1, -1, 0), (0, 1, 1), (0, 1, -1), (1, 2, 4)]
def T8 : List (Fin 8 × Fin 8 × Fin 8) := [(0, 1, 2), (0, 3, 4), (1, 5, 6)]

set_option maxRecDepth 100000 in
/-- **The directed degree is not the contact degree**: `{0,1,2}` can be discarded with `u = 0`, `d({0,1,2}, 0) = 0`, but the ray 0 has the contact
0, 1 (from its other base).  All three rays of the base are active. -/
theorem count_from_the_occurrence : IsRays (sys L8 : Fin 8 → E) ∧ (∀ t ∈ sets T8, IsBase (sys L8 : Fin 8 → E) t ∧ 7 ∉ t) ∧
    Loose (sys L8 : Fin 8 → E) 7 (sets T8) {0, 1, 2} ∧ dirDeg (sys L8 : Fin 8 → E) 7 (sets T8) {0, 1, 2} 0 = 0 ∧
    1 ≤ ActivePairs.deg (sys L8 : Fin 8 → E) 7 (sets T8) 0 := by
  have hr := QuadrantSwitches.Examples.isRays (n := 8) L8 (by decide +kernel)
  refine ⟨⟨hr.ne_zero, hr.not_parallel⟩, fun t ht => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have h : t.card = 3 ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → dot (pt L8 a) (pt L8 b) = 0 :=
      (show ∀ t ∈ sets T8, t.card = 3 ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → dot (pt L8 a) (pt L8 b) = 0 by decide +kernel) t ht
    exact ⟨fun a ha b hb ne => ⟨ne, (sys_orth L8).2 (h.2 a ha b hb ne)⟩, h.1⟩
  · exact (show ∀ t ∈ sets T8, (7 : Fin 8) ∉ t by decide +kernel) t ht
  · exact loose_of L8 (b := (0, 1, 2)) (u := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rw [dirDeg_dot]; decide +kernel
  · have l : ActivePairs.Linked (sys L8 : Fin 8 → E) 7 (sets T8) 0 1 := ⟨{0, 3, 4}, by decide +kernel, {1, 5, 6}, by decide +kernel,
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, (act_iff L8).2 (by decide +kernel), (act_iff L8).2 (by decide +kernel),
        (sys_orth L8).2 (by decide +kernel)⟩⟩
    classical exact Finset.card_pos.2 ⟨1, Finset.mem_filter.2 ⟨ActivePairs.linked_rays (ActivePairs.linked_symm l), l⟩⟩

end DirectedContacts.Examples
