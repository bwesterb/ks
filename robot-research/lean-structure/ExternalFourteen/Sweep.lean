import ExternalFourteen.Table

/-!
# The first crossing and the reversal (101zo §2)
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches SixUntouched ExternalSeven ExternalFifteen
open Classical Finset
namespace ExternalFourteen

variable {V : Type} [Fintype V] {x : V → E} {p a b : E}

/-! ### The group that crosses first -/

theorem start_anchor {u₀ : V} (h : Start x p u₀) : Anchor x p u₀ := by
  rcases h with h | ⟨-, h, -, -, hu⟩
  · have : mult x (allBases x) p u₀ = 2 := (mem_filter.1 h).2
    change mult x (allBases x) p u₀ ≠ 0; omega
  · exact (mem_near.1 hu).1

/-- The group of a start has two occurrences. -/
theorem start_two (S : Six x p) {u₀ : V} (h : Start x p u₀) : ∑ w with SameGroup x p u₀ w, M x p w = 2 := by
  have ua := anc_act S (start_anchor h)
  refine le_antisymm (group_le_two S.ks S.pole S.absent S.six ua) ?_
  rcases h with h | ⟨-, h, hl, ⟨u, v, n, e, o1, o2⟩, hu⟩
  · have : M x p u₀ = 2 := (mem_filter.1 h).2
    rw [← this]
    exact single_le_sum (f := M x p) (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ _, SameGroup.refl ua⟩)
  · have hh := (mem_lonely.1 hl).1
    have g : ∀ w ∈ near x p h, SameGroup x p u₀ w := fun w hw =>
      ⟨ua, anc_act S (mem_near.1 hw).1, Or.inr ⟨h, h, Mates.refl hh, (mem_near.1 hu).2, (mem_near.1 hw).2⟩⟩
    have h1 : ∑ w ∈ ({u, v} : Finset V), M x p w ≤ ∑ w with SameGroup x p u₀ w, M x p w :=
      sum_le_sum_of_subset fun w hw => mem_filter.2 ⟨mem_univ _, g w (e ▸ hw)⟩
    have m1 : M x p u = 1 := o1.1
    have m2 : M x p v = 1 := o2.1
    rw [sum_pair n, m1, m2] at h1; exact h1

/-- All anchors of this group are in the quadrant of `u₀` or the opposite one. -/
theorem start_even (S : Six x p) (X : Axes p a b) {u₀ : V} (h : Start x p u₀) {w : V} (hw : Anchor x p w) (g : SameGroup x p u₀ w) :
    quadrant p a b (x w) = quadrant p a b (x u₀) ∨ quadrant p a b (x w) = quadrant p a b (x u₀) + 2 := by
  have hx := S.ks.isRays
  have two := start_two S h
  have ua := anc_act S (start_anchor h)
  rcases h with h | ⟨-, h, hl, U, hu⟩
  · by_cases n : w = u₀
    · rw [n]; exact Or.inl rfl
    exfalso
    have : M x p u₀ = 2 := (mem_filter.1 h).2
    have h1 : ∑ w ∈ ({u₀, w} : Finset V), M x p w ≤ ∑ w with SameGroup x p u₀ w, M x p w :=
      sum_le_sum_of_subset fun z hz => by
        rw [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_filter.2 ⟨mem_univ _, SameGroup.refl ua⟩
        · exact mem_filter.2 ⟨mem_univ _, g⟩
    have hw : M x p w ≠ 0 := hw
    rw [sum_pair (Ne.symm n), two] at h1; omega
  · obtain ⟨hh, no⟩ := mem_lonely.1 hl
    have o := (mem_near.1 hu).2
    have o' : Orth x h w := by
      obtain ⟨-, -, rfl | ⟨h1, h2, mm, o1, o2⟩⟩ := g
      · exact o
      obtain rfl := foot_unique hx S.pole ua hh mm.1 o o1
      rcases mm.2.2 with rfl | o3
      · exact o2
      · exact absurd ⟨h2, mm.2.1, o3⟩ no
    have q1 := (geo_right hx S.pole X hh (Or.inr ua) o).1
    have q2 := (geo_right hx S.pole X hh (Or.inr (anc_act S hw)) o').1
    revert q1 q2
    generalize quadrant p a b (x u₀) = z1
    generalize quadrant p a b (x w) = z2
    generalize quadrant p a b (x h) = z3
    revert z1 z2 z3; decide

/-! ### The states of a base -/

/-- Three different quadrants: one is missed. -/
theorem miss_unique {t : Finset V} (c3 : t.card = 3) {f : V → ZMod 4} (inj : ∀ v ∈ t, ∀ w ∈ t, v ≠ w → f v ≠ f w) {i j : ZMod 4}
    (hi : ∀ v ∈ t, f v ≠ i) (hj : ∀ v ∈ t, f v ≠ j) : i = j := by
  by_contra n
  have h1 : (t.image f).card = 3 := by
    rw [card_image_of_injOn, c3]; intro v hv w hw e; by_contra h; exact inj v hv w hw h e
  have h2 : t.image f ⊆ (univ.erase i).erase j := fun z hz => by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hz
    exact mem_erase.2 ⟨hj v hv, mem_erase.2 ⟨hi v hv, mem_univ _⟩⟩
  have := card_le_card h2
  rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm n, mem_univ _⟩), card_erase_of_mem (mem_univ _), h1, card_univ, ZMod.card] at this
  omega

/-- **The first crossing**: the four other bases miss one quadrant each. -/
theorem others_miss (S : Six x p) {q : V → ZMod 4} {r : V → ℕ}
    (proper : ∀ s, Proper x p (state q r s))
    (cross : ∀ t ∈ untouched x (allBases x) p, ∀ u ∈ t, state q r (r u) u = q u ∧ (∀ v ∈ t, state q r (r u) v ≠ q u - 1) ∧
      ∀ v ∈ t, state q r (r u + 1) v ≠ q u)
    (missed : ∀ s j, ∃ t ∈ untouched x (allBases x) p, ∀ v ∈ t, state q r s v ≠ j)
    (even : ∀ w, Anchor x p w → r w = 0 → q w = 1 ∨ q w = 3)
    (two : ((untouched x (allBases x) p).filter fun t => ∃ w ∈ t, r w = 0).card = 2) (j : ZMod 4) :
    ∃! t, t ∈ untouched x (allBases x) p ∧ (∀ w ∈ t, r w ≠ 0) ∧ ∀ w ∈ t, q w ≠ j := by
  have hx := S.ks.isRays
  let O := (untouched x (allBases x) p).filter fun t => ¬∃ w ∈ t, r w = 0
  have O4 : O.card = 4 := by
    have := card_filter_add_card_filter_not (s := untouched x (allBases x) p) fun t => ∃ w ∈ t, r w = 0
    rw [two, S.six] at this; change 2 + O.card = 6 at this; omega
  have inj : ∀ s, ∀ t ∈ untouched x (allBases x) p, ∀ v ∈ t, ∀ w ∈ t, v ≠ w → state q r s v ≠ state q r s w := fun s t ht v hv w hw n =>
    proper s v w (active_of_untouched hx (bas x) ht hv) (active_of_untouched hx (bas x) ht hw) (base_orth (bas x t (mem_untouched.1 ht).1) hv hw n)
  have c3 : ∀ t ∈ untouched x (allBases x) p, t.card = 3 := fun t ht => (bas x t (mem_untouched.1 ht).1).2
  have s0 : ∀ v, state q r 0 v = q v := fun v => by simp [state]
  have anc : ∀ t ∈ untouched x (allBases x) p, ∀ w ∈ t, Anchor x p w := fun t ht w hw => card_ne_zero.2 ⟨t, mem_filter.2 ⟨ht, hw⟩⟩
  have exi : ∀ j, ∃ t ∈ O, ∀ w ∈ t, q w ≠ j := by
    intro j
    obtain ⟨t, ht, h0⟩ := missed 0 j
    obtain ⟨t', ht', h1⟩ := missed 1 j
    by_cases c : ∃ w ∈ t, r w = 0
    · by_cases c' : ∃ w ∈ t', r w = 0
      · exfalso
        obtain ⟨w, hw, e⟩ := c
        obtain ⟨w', hw', e'⟩ := c'
        have a1 := (cross t ht w hw).2.1
        have a2 := (cross t' ht' w' hw').2.2
        rw [e] at a1; rw [e'] at a2
        have i1 := miss_unique (c3 t ht) (inj 0 t ht) h0 a1
        have i2 := miss_unique (c3 t' ht') (inj 1 t' ht') h1 a2
        have e1 := even w (anc t ht w hw) e
        have e2 := even w' (anc t' ht' w' hw') e'
        rw [i2] at i1
        revert i1 e1 e2
        generalize q w = z1
        generalize q w' = z2
        revert z1 z2; decide
      · refine ⟨t', mem_filter.2 ⟨ht', c'⟩, fun w hw h => h1 w hw ?_⟩
        push Not at c'
        have := c' w hw
        simp only [state]; rw [ite_eq_right (by omega), sub_zero, h]
    · exact ⟨t, mem_filter.2 ⟨ht, c⟩, fun w hw h => h0 w hw (by rw [s0, h])⟩
  choose f f1 f2 using exi
  have fi : Function.Injective f := fun i j e => by
    have hi := f2 i
    have hj := f2 j
    rw [← e] at hj
    have ht := (mem_filter.1 (f1 i)).1
    exact miss_unique (c3 _ ht) (fun v hv w hw n => by have := inj 0 _ ht v hv w hw n; rwa [s0, s0] at this) hi hj
  have im : univ.image f = O := eq_of_subset_of_card_le (fun t ht => by obtain ⟨j, -, rfl⟩ := mem_image.1 ht; exact f1 j)
    (by rw [card_image_of_injective _ fi, card_univ, ZMod.card, O4])
  refine ⟨f j, ⟨(mem_filter.1 (f1 j)).1, fun w hw e => (mem_filter.1 (f1 j)).2 ⟨w, hw, e⟩, f2 j⟩, ?_⟩
  rintro t ⟨ht, h1, h2⟩
  have : t ∈ univ.image f := by
    rw [im]; exact mem_filter.2 ⟨ht, fun ⟨w, hw, e⟩ => h1 w hw e⟩
  obtain ⟨i, -, rfl⟩ := mem_image.1 this
  rw [miss_unique (c3 _ ht) (fun v hv w hw n => by have := inj 0 _ ht v hv w hw n; rwa [s0, s0] at this) (f2 i) h2]

/-! ### The sweep from a given start -/

theorem exists_sweep (S : Six x p) {u₀ : V} (h : Start x p u₀) : ∃ q r, Swept x p u₀ q r := by
  have hx := S.ks.isRays
  have a0 := anc_act S (start_anchor h)
  obtain ⟨a, b, X, q0, t0⟩ := axes_first S a0
  obtain ⟨r, r1, r2, r3⟩ := exists_rank S X u₀ fun u => by rw [t0]; exact angle_nonneg S X u
  have cr := fun t (ht : t ∈ untouched x (allBases x) p) u (hu : u ∈ t) => crossing S X r1 r2 ht hu
  have mi := fun s j => missed hx (bas x) S.pole (ks_blocks S.ks p) (state_ok S X r1 r2 s).1 ((state_ok S X r1 r2 s).2.free j)
  have gr : ∀ w, Active x p w → (r w = 0 ↔ SameGroup x p u₀ w) := fun w hw => by
    rw [← r3, r2]
    exact ⟨fun e => lab_aa S a0 hw e.symm, fun g => (lab_group S g).symm⟩
  have ev : ∀ w, Anchor x p w → r w = 0 → quadrant p a b (x w) = 1 ∨ quadrant p a b (x w) = 3 := fun w hw e => by
    have := start_even S X h hw ((gr w (anc_act S hw)).1 e)
    rw [q0] at this; exact this
  have tw : ((untouched x (allBases x) p).filter fun t => ∃ w ∈ t, r w = 0).card = 2 := by
    rw [← start_two S h]
    have := sum_mult_of_le_one (x := x) (T := allBases x) (p := p) (univ.filter fun w => SameGroup x p u₀ w) fun t ht u hu w hw gu gw =>
      one_per_base hx (bas x) S.pole ht hu hw (lab_aa S (active_of_untouched hx (bas x) ht hu) (active_of_untouched hx (bas x) ht hw)
        ((lab_group S (mem_filter.1 gu).2).symm.trans (lab_group S (mem_filter.1 gw).2)))
    rw [this]
    congr 1
    refine filter_congr fun t ht => exists_congr fun w => and_congr_right fun hw => ?_
    rw [gr w (active_of_untouched hx (bas x) ht hw), mem_filter]; simp
  refine ⟨fun u => quadrant p a b (x u), r, ?_⟩
  exact
    { apart1 := fun h u v hh hu hv n A hA B hB uA vB => apart_one S hh hu hv n hA hB uA vB
      apart2 := fun s hs hs' u us v vs n A hA B hB uA vB AB C hC CA CB => apart_two S hs hs' us vs n hA hB uA vB AB hC CA CB
      apart3 := fun h k u v P hu hv A hA => apart_three S P hu hv hA
      rank_hor := fun h u hh o => (r2 h u).2 (lab_eq_hor S hh o)
      rank_act := fun u w hu hw => ⟨fun e => lab_aa S hu hw ((r2 u w).1 e), fun g => (r2 u w).2 (lab_group S g)⟩
      rank_act_hor := fun h u hh hu e => lab_ha S hh hu ((r2 h u).1 e)
      rank_hor_hor := fun h k hh hk e => lab_hh hh hk ((r2 h k).1 e)
      quad_hor := fun h u hh o => (geo_right hx S.pole X hh (S.act_or u) o).1
      quad_side := fun h u v hh o o' o2 => by
        have hu : Active x p u := (S.act_or u).resolve_left fun hu => by
          rcases S.act_or v with hv | hv
          · exact orth_ne hx o2 (mate_unique hx S.pole hh hu hv o o')
          · exact orth_ne hx o (foot_unique hx S.pole hv hh hu o' o2)
        have hv : Active x p v := (S.act_or v).resolve_left fun hv =>
          orth_ne hx o' (foot_unique hx S.pole hu hh hv o (osymm o2))
        have q1 := (geo_right hx S.pole X hh (Or.inr hu) o).1
        have q2 := (geo_right hx S.pole X hh (Or.inr hv) o').1
        have q3 := (geo_obtuse S.pole X hu hv o2).1
        revert q1 q2 q3
        generalize quadrant p a b (x u) = z1
        generalize quadrant p a b (x v) = z2
        generalize quadrant p a b (x h) = z3
        revert z1 z2 z3; decide
      cross := cr
      missed := mi
      first := ⟨r3, q0⟩
      first_even := ev
      first_two := tw
      others := others_miss S (fun s => (state_ok S X r1 r2 s).2) cr mi ev tw
      sign_act := fun u w hu hw d => by
        rw [planar_dot S X]
        have h1 := (reading S X r1 u w).2.2 d
        have h2 : 0 < (‖p‖⁻¹) ^ 2 := by have := norm_pos_iff.2 S.pole; positivity
        have := mul_pos h2 (mul_pos (up_pos hu) (up_pos hw))
        linarith
      sign_hor := fun h w hh no => by
        have e := planar_dot S X h w
        have h0 : ⟪p, up x p h⟫_ℝ = 0 := by
          have hh : ⟪p, x h⟫_ℝ = 0 := hh
          unfold up; rw [real_inner_smul_right, hh, mul_zero]
        rw [h0, zero_mul, mul_zero, add_zero] at e
        have n0 : ⟪up x p h, up x p w⟫_ℝ ≠ 0 := fun h => no (orth_of_up h)
        rw [e] at n0 ⊢
        exact (reading S X r1 h w).2.1 n0
      sign_path := fun u y z w hy hz o1 o2 o3 n1 n2 => by
        have d1 := area_ne hx S.pole S.absent X hy o1 o2 n1
        have d2 := area_ne hx S.pole S.absent X hz o2 o3 n2.symm
        have s1 := (reading S X r1 u z).1 d1
        have s2 := (reading S X r1 y w).1 d2
        rw [path_sign S.pole X hy hz o1 o2 o3, s1, s2]
        exact ⟨rfl, by rw [← s1]; exact sign_ne_zero.2 d1, by rw [← s2]; exact sign_ne_zero.2 d2⟩ }

/-! ### Reversal -/

/-- The quadrants at the start of the reversed sweep. -/
def flip (q : V → ZMod 4) (r : V → ℕ) (v : V) : ZMod 4 := if r v = 0 then 2 - q v else 1 - q v

/-- The reversed order: the first group stays the first. -/
def rev (R : ℕ) (r : V → ℕ) (v : V) : ℕ := if r v = 0 then 0 else R - r v

section reverse
variable {q : V → ZMod 4} {r : V → ℕ} {R : ℕ}

theorem state_zero (v : V) : state (flip q r) (rev R r) 0 v = 1 - state q r 1 v := by
  simp only [state, flip, rev, Nat.not_lt_zero, ite_false, sub_zero]
  by_cases h : r v = 0
  · simp only [h, ite_true, Nat.lt_one_iff]; ring
  · simp only [h, ite_false, Nat.lt_one_iff]; ring

/-- The states of the reversed sweep are the negatives of the states of the sweep. -/
theorem state_rev {s : ℕ} (h1 : 1 ≤ s) (hs : s ≤ R) (v : V) : state (flip q r) (rev R r) (R - s + 1) v = -state q r s v := by
  simp only [state, flip, rev]
  by_cases h : r v = 0
  · simp only [h, ite_true]
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]; ring
  · simp only [h, ite_false]
    by_cases c : r v < s
    · rw [ite_eq_right (by omega), ite_eq_left c]; ring
    · rw [ite_eq_left (by omega), ite_eq_right c]; ring

theorem rev_eq (hR : ∀ v, r v < R) (u w : V) : rev R r u = rev R r w ↔ r u = r w := by
  have h1 := hR u
  have h2 := hR w
  unfold rev; split_ifs <;> omega

theorem cmp_rev (hR : ∀ v, r v < R) {u w : V} (hu : r u ≠ 0) (hw : r w ≠ 0) : ExternalFifteen.cmp (rev R r) u w = ExternalFifteen.cmp r w u := by
  have h1 := hR u
  have h2 := hR w
  unfold ExternalFifteen.cmp rev; rw [ite_eq_right hu, ite_eq_right hw]; congr 1; push_cast [h1.le, h2.le]; ring

theorem cmp_pos {u w : V} (h : r u < r w) : ExternalFifteen.cmp r u w = 1 := by unfold ExternalFifteen.cmp; rw [sign_eq_one_iff]; omega
theorem cmp_neg {u w : V} (h : r w < r u) : ExternalFifteen.cmp r u w = -1 := by unfold ExternalFifteen.cmp; rw [sign_eq_neg_one_iff]; omega
theorem cmp_zero {u w : V} (h : r w = r u) : ExternalFifteen.cmp r u w = 0 := by unfold ExternalFifteen.cmp; rw [h, sub_self, sign_zero]
theorem cmp_swap (u w : V) : ExternalFifteen.cmp r w u = -ExternalFifteen.cmp r u w := by
  unfold ExternalFifteen.cmp; rw [← Left.sign_neg]; congr 1; ring

/-- The dot products keep their sign, the areas change it. -/
theorem signs_rev (hR : ∀ v, r v < R) (u w : V) : dot (flip q r) (rev R r) u w = dot q r u w ∧
    area (flip q r) (rev R r) u w = -area q r u w := by
  have h1 := hR u
  have h2 := hR w
  by_cases hu : r u = 0 <;> by_cases hw : r w = 0
  · have e : ExternalFifteen.cmp (rev R r) u w = 0 := cmp_zero (by simp [rev, hu, hw])
    have e' : ExternalFifteen.cmp r u w = 0 := cmp_zero (hw.trans hu.symm)
    unfold dot area flip
    simp only [e, e', hu, hw, ite_true]
    generalize q u = z1
    generalize q w = z2
    revert z1 z2; decide
  · have e : ExternalFifteen.cmp (rev R r) u w = 1 := cmp_pos (by simp only [rev, hu, hw, ite_true, ite_false]; omega)
    have e' : ExternalFifteen.cmp r u w = 1 := cmp_pos (by omega)
    unfold dot area flip
    simp only [e, e', hu, hw, ite_true, ite_false]
    generalize q u = z1
    generalize q w = z2
    revert z1 z2; decide
  · have e : ExternalFifteen.cmp (rev R r) u w = -1 := cmp_neg (by simp only [rev, hu, hw, ite_true, ite_false]; omega)
    have e' : ExternalFifteen.cmp r u w = -1 := cmp_neg (by omega)
    unfold dot area flip
    simp only [e, e', hu, hw, ite_true, ite_false]
    generalize q u = z1
    generalize q w = z2
    revert z1 z2; decide
  · have e := (cmp_rev hR hu hw).trans (cmp_swap u w)
    unfold dot area flip
    simp only [e, hu, hw, ite_false]
    generalize ExternalFifteen.cmp r u w = c
    generalize q u = z1
    generalize q w = z2
    revert z1 z2 c; decide

/-- **The reversed sweep** is again a sweep with the same first crossing. -/
theorem reverse {u₀ : V} (L : Swept x p u₀ q r) (hR : ∀ v, r v < R) : Swept x p u₀ (flip q r) (rev R r) := by
  have r0 : ∀ v, rev R r v = 0 ↔ r v = 0 := fun v => by have := hR v; unfold rev; split_ifs with h <;> omega
  have R1 : 1 ≤ R := by have := hR u₀; omega
  have neg1 : ∀ {z w : ZMod 4}, z ≠ w → 1 - z ≠ 1 - w := fun h e => h (by linear_combination -e)
  have neg0 : ∀ {z w : ZMod 4}, z ≠ w → -z ≠ -w := fun h e => h (neg_injective e)
  exact
    { apart1 := L.apart1
      apart2 := L.apart2
      apart3 := L.apart3
      rank_hor := fun h u hh o => (rev_eq hR h u).2 (L.rank_hor h u hh o)
      rank_act := fun u w hu hw => (rev_eq hR u w).trans (L.rank_act u w hu hw)
      rank_act_hor := fun h u hh hu e => L.rank_act_hor h u hh hu ((rev_eq hR h u).1 e)
      rank_hor_hor := fun h k hh hk e => L.rank_hor_hor h k hh hk ((rev_eq hR h k).1 e)
      quad_hor := fun h u hh o => by
        have e := L.rank_hor h u hh o
        have := L.quad_hor h u hh o
        unfold flip; rw [e]
        revert this
        generalize q u = z1
        generalize q h = z2
        split_ifs <;> revert z1 z2 <;> decide
      quad_side := fun h u v hh o o' o2 => by
        have e := (L.rank_hor h u hh o).symm.trans (L.rank_hor h v hh o')
        have := L.quad_side h u v hh o o' o2
        unfold flip; rw [e, this]
        generalize q u = z1
        split_ifs <;> revert z1 <;> decide
      cross := fun t ht u hu => by
        obtain ⟨c1, c2, c3⟩ := L.cross t ht u hu
        by_cases h : r u = 0
        · have hr := (r0 u).2 h
          rw [h] at c2 c3
          have e1 : flip q r u = 2 - q u := by unfold flip; rw [ite_eq_left h]
          have s1 := state_rev (q := q) (r := r) (le_refl R |>.trans' R1) (le_refl R)
          rw [hr]
          refine ⟨by simp [state], fun v hv => ?_, fun v hv => ?_⟩
          · rw [state_zero, e1, show (2 : ZMod 4) - q u - 1 = 1 - q u by ring]; exact neg1 (c3 v hv)
          · rw [Nat.sub_self] at s1
            rw [s1 v, e1]
            have hv' := hR v
            have e2 : state q r R v = q v - 1 := by simp [state, hv']
            have := c2 v hv
            simp only [state, Nat.not_lt_zero, ite_false, sub_zero] at this
            rw [e2]; intro e; exact this (by linear_combination -e)
        · have hk := hR u
          have hr : rev R r u = R - (r u + 1) + 1 := by unfold rev; rw [ite_eq_right h]; omega
          have hr' : rev R r u + 1 = R - r u + 1 := by unfold rev; rw [ite_eq_right h]
          have e1 : flip q r u = 1 - q u := by unfold flip; rw [ite_eq_right h]
          rw [hr', hr]
          refine ⟨?_, fun v hv => ?_, fun v hv => ?_⟩
          · rw [state_rev (by omega) hk, e1]
            have : state q r (r u + 1) u = q u - 1 := by simp [state]
            rw [this]; ring
          · rw [state_rev (by omega) hk, e1, show (1 : ZMod 4) - q u - 1 = -q u by ring]; exact neg0 (c3 v hv)
          · rw [state_rev (by omega) hk.le, e1, show (1 : ZMod 4) - q u = -(q u - 1) by ring]; exact neg0 (c2 v hv)
      missed := fun s j => by
        rcases Nat.eq_zero_or_pos s with rfl | h
        · obtain ⟨t, ht, m⟩ := L.missed 1 (1 - j)
          refine ⟨t, ht, fun v hv => ?_⟩
          rw [state_zero]; intro e; exact m v hv (by linear_combination -e)
        · by_cases c : s ≤ R
          · obtain ⟨t, ht, m⟩ := L.missed (R - s + 1) (-j)
            refine ⟨t, ht, fun v hv => ?_⟩
            have := state_rev (q := q) (r := r) (by omega : 1 ≤ R - s + 1) (by omega : R - s + 1 ≤ R) v
            rw [show R - (R - s + 1) + 1 = s by omega] at this
            rw [this]; intro e; exact m v hv (by linear_combination -e)
          · obtain ⟨t, ht, m⟩ := L.missed 1 (-j)
            refine ⟨t, ht, fun v hv => ?_⟩
            have := state_rev (q := q) (r := r) (le_refl 1) R1 v
            have e2 : state (flip q r) (rev R r) s v = state (flip q r) (rev R r) (R - 1 + 1) v := by
              have h1 : rev R r v < R := by have := hR v; unfold rev; split_ifs <;> omega
              simp only [state]; rw [ite_eq_left (by omega), ite_eq_left (by omega)]
            rw [e2, this]; intro e; exact m v hv (by linear_combination -e)
      first := ⟨(r0 u₀).2 L.first.1, by unfold flip; rw [ite_eq_left L.first.1, L.first.2]; decide⟩
      first_even := fun w hw e => by
        have e := (r0 w).1 e
        have := L.first_even w hw e
        unfold flip; rw [ite_eq_left e]
        revert this; generalize q w = z; revert z; decide
      first_two := by rw [← L.first_two]; simp only [r0]
      others := fun j => by
        obtain ⟨t, ⟨h1, h2, h3⟩, h4⟩ := L.others (1 - j)
        have key : ∀ t : Finset V, (∀ w ∈ t, r w ≠ 0) → ((∀ w ∈ t, flip q r w ≠ j) ↔ ∀ w ∈ t, q w ≠ 1 - j) := fun t h =>
          forall₂_congr fun w hw => by
            unfold flip; rw [ite_eq_right (h w hw)]
            exact not_congr ⟨fun e => by linear_combination -e, fun e => by linear_combination -e⟩
        refine ⟨t, ⟨h1, fun w hw => mt (r0 w).1 (h2 w hw), (key t h2).2 h3⟩, ?_⟩
        rintro t' ⟨g1, g2, g3⟩
        have g2 : ∀ w ∈ t', r w ≠ 0 := fun w hw => mt (r0 w).2 (g2 w hw)
        exact h4 t' ⟨g1, g2, (key t' g2).1 g3⟩
      sign_act := fun u w hu hw d => L.sign_act u w hu hw (by rwa [← (signs_rev hR u w).1])
      sign_hor := fun h w hh no => by rw [(signs_rev hR h w).1]; exact L.sign_hor h w hh no
      sign_path := fun u y z w hy hz o1 o2 o3 n1 n2 => by
        obtain ⟨h1, h2, h3⟩ := L.sign_path u y z w hy hz o1 o2 o3 n1 n2
        rw [(signs_rev hR u z).2, (signs_rev hR y w).2, neg_mul_neg]
        exact ⟨h1, fun h => h2 (by simpa using h), fun h => h3 (by simpa using h)⟩ }

end reverse

/-- **Reversal halves the starts**: a base off the first crossing may be taken to miss an even quadrant. -/
theorem exists_even (S : Six x p) {u₀ : V} (h : Start x p u₀) {C : Finset V} (hC : C ∈ untouched x (allBases x) p)
    (no : ∀ w ∈ C, ¬SameGroup x p u₀ w) : ∃ q r, Swept x p u₀ q r ∧ EvenStart q C := by
  have hx := S.ks.isRays
  obtain ⟨q, r, L⟩ := exists_sweep S h
  have n0 : ∀ w ∈ C, r w ≠ 0 := fun w hw e => no w hw
    ((L.rank_act u₀ w (anc_act S (start_anchor h)) (active_of_untouched hx (bas x) hC hw)).1 (L.first.1.trans e.symm))
  obtain ⟨j, hj⟩ : ∃ j, ∀ w ∈ C, q w ≠ j := by
    by_contra c; push Not at c
    choose f f1 f2 using c
    have : (univ.image f).card ≤ C.card := card_le_card fun z hz => by obtain ⟨j, -, rfl⟩ := mem_image.1 hz; exact f1 j
    rw [card_image_of_injective _ fun i j e => by rw [← f2 i, ← f2 j, e], card_univ, ZMod.card, (bas x C (mem_untouched.1 hC).1).2] at this
    omega
  by_cases c : j = 0 ∨ j = 2
  · exact ⟨q, r, L, j, c, hj⟩
  · have hR : ∀ v, r v < univ.sup r + 1 := fun v => Nat.lt_succ_of_le (le_sup (mem_univ v))
    refine ⟨_, _, reverse L hR, 1 - j, by clear hj; revert j; decide, fun w hw e => hj w hw ?_⟩
    unfold flip at e; rw [ite_eq_right (n0 w hw)] at e
    linear_combination -e

end ExternalFourteen
