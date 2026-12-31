import SixUntouched.Ring

/-! # The compulsory chain between consecutive moving groups (057zg, section 4) -/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches
open WindingNumber
open Classical

namespace SixUntouched

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p a b : E}

/-- The occurrences before the angle `ρ`. -/
noncomputable def st (x : V → E) (T : Finset (Finset V)) (p a b : E) (ρ : ℝ) : ℕ := ∑ u with angle p a b (x u) < ρ, mult x T p u

/-- The occurrences with the angle `ρ`. -/
noncomputable def sz (x : V → E) (T : Finset (Finset V)) (p a b : E) (ρ : ℝ) : ℕ := ∑ u with angle p a b (x u) = ρ, mult x T p u

theorem bef_phase {u v w : E} : Bef (phase p a b u) (phase p a b v) (phase p a b w) ↔ Bef (angle p a b u) (angle p a b v) (angle p a b w) := by
  unfold Bef
  rw [← not_lt, phase_lt, phase_lt, phase_lt, not_lt]

theorem occ_level (C : Ctx x T p a b) {u : V} (hu : Active x p u) (j : ZMod 4) :
    occ x T p a b (group x p u) j = ∑ w with angle p a b (x w) = angle p a b (x u) ∧ quadrant p a b (x w) = j, mult x T p w := by
  unfold occ
  rw [wt_group C.rays C.pole hu]
  unfold weight
  refine Finset.sum_subset_zero_on_sdiff (fun w hw => ?_) (fun w hw => ?_) fun _ _ => rfl
  · obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hw).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (angle_group C.rays C.pole C.axes h1).symm, h2⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hw
    obtain ⟨h3, h4⟩ := (Finset.mem_filter.1 h1).2
    refine mult_active' C.rays C.bases fun hw' => h2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, same_group C hu hw' h3.symm, h4⟩)

theorem sum_level (ρ : ℝ) : ∑ j, ∑ w with angle p a b (x w) = ρ ∧ quadrant p a b (x w) = j, mult x T p w = sz x T p a b ρ := by
  unfold sz
  rw [← Finset.sum_fiberwise (Finset.univ.filter fun u => angle p a b (x u) = ρ) (fun u => quadrant p a b (x u))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.filter_filter]

/-- The weight of a group is at most five. -/
theorem sz_le (C : Ctx x T p a b) {u : V} (hu : Active x p u) : sz x T p a b (angle p a b (x u)) = groupCount x T p (group x p u) ∧
    sz x T p a b (angle p a b (x u)) ≤ 5 := by
  have e : sz x T p a b (angle p a b (x u)) = groupCount x T p (group x p u) := by
    rw [groupCount_eq (a := a) (b := b) C.rays C.pole hu, ← sum_level]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← occ_level C hu, WindingNumber.occ, wt_group C.rays C.pole hu]
  exact ⟨e, e ▸ (demand_five C.rays C.bases C.pole C.blocks C.axes C.five u).1⟩

theorem moves_sz (C : Ctx x T p a b) {u : V} (hu : Active x p u) :
    WindingNumber.Moves x T p a b (group x p u) ↔ sz x T p a b (angle p a b (x u)) % 4 ≠ 0 := by
  obtain ⟨e, h⟩ := sz_le C hu
  rw [moves_iff_count C.rays C.bases C.pole C.blocks C.axes C.five, ← e]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Level sums divisible by four: the sum over a set of levels is divisible by four. -/
theorem four_dvd (C : Ctx x T p a b) (P : ℝ → Prop) [DecidablePred P] (h : ∀ u, Active x p u → P (angle p a b (x u)) → sz x T p a b (angle p a b (x u)) % 4 = 0) :
    4 ∣ ∑ u with P (angle p a b (x u)), mult x T p u := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ.filter fun u => P (angle p a b (x u))).image fun u => angle p a b (x u))
    (fun u hu => Finset.mem_image_of_mem _ hu)]
  refine Finset.dvd_sum fun r hr => ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hr
  have pu := (Finset.mem_filter.1 hu).2
  have e : ∑ w ∈ (Finset.univ.filter fun u => P (angle p a b (x u))) with angle p a b (x w) = angle p a b (x u), mult x T p w = sz x T p a b (angle p a b (x u)) := by
    unfold sz
    rw [Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun w _ => ⟨fun h => h.2, fun h => ⟨h ▸ pu, h⟩⟩) fun _ _ => rfl
  rw [e]
  by_cases k : ∃ w, Active x p w ∧ angle p a b (x w) = angle p a b (x u)
  · obtain ⟨w, hw, e⟩ := k
    rw [← e]; exact Nat.dvd_of_mod_eq_zero (h w hw (e ▸ pu))
  · push Not at k
    unfold sz
    rw [Finset.sum_eq_zero fun w hw => mult_active' C.rays C.bases fun h => k w h (Finset.mem_filter.1 hw).2]
    exact dvd_zero _

theorem st_split (ρ σ : ℝ) (h : ρ < σ) : st x T p a b σ = st x T p a b ρ + sz x T p a b ρ + ∑ u with (ρ < angle p a b (x u) ∧ angle p a b (x u) < σ), mult x T p u := by
  unfold st sz
  rw [← Finset.sum_union, ← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro k; rcases lt_trichotomy (angle p a b (x u)) ρ with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨h, k⟩
    · rintro ((k | k) | k)
      · exact k.trans h
      · exact k ▸ h
      · exact k.2
  · rw [Finset.disjoint_left]; intro u h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at h1 h2
    rcases h1 with h1 | h1 <;> linarith [h2.1]
  · rw [Finset.disjoint_left]; intro u h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    linarith

theorem st_all (C : Ctx x T p a b) (ρ : ℝ) : 15 = st x T p a b ρ + sz x T p a b ρ + ∑ u with ρ < angle p a b (x u), mult x T p u := by
  rw [← fifteen (x := x) (p := p) C.bases C.five]
  unfold st sz
  rw [← Finset.sum_union, ← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rcases lt_trichotomy (angle p a b (x u)) ρ with h | h | h <;> simp [h]
  · rw [Finset.disjoint_left]; intro u h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at h1 h2
    rcases h1 with h1 | h1 <;> linarith
  · rw [Finset.disjoint_left]; intro u h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    linarith

theorem cast_mod {m n k : ℕ} (h : 4 ∣ k) (e : m = n + k) : ((m : ℕ) : ZMod 4) = (n : ℕ) := by
  have : ((k : ℕ) : ZMod 4) = 0 := (ZMod.natCast_eq_zero_iff k 4).2 h
  rw [e]; push_cast; rw [this, add_zero]

/-- The place where the next group on the ring starts: no moving group is passed. -/
theorem next_start (C : Ctx x T p a b) {u w : V}
    (n : ∀ v, Active x p v → sz x T p a b (angle p a b (x v)) % 4 ≠ 0 → angle p a b (x v) ≠ angle p a b (x w) →
      ¬Bef (angle p a b (x v)) (angle p a b (x w)) (angle p a b (x u))) :
    (angle p a b (x u) < angle p a b (x w) →
      ((st x T p a b (angle p a b (x w)) : ℕ) : ZMod 4) = (st x T p a b (angle p a b (x u)) + sz x T p a b (angle p a b (x u)) : ℕ)) ∧
    (angle p a b (x w) < angle p a b (x u) →
      ((st x T p a b (angle p a b (x w)) : ℕ) : ZMod 4) = (st x T p a b (angle p a b (x u)) + sz x T p a b (angle p a b (x u)) + 1 : ℕ)) := by
  constructor
  · intro h
    refine cast_mod (four_dvd C (fun r => angle p a b (x u) < r ∧ r < angle p a b (x w)) fun v hv k => ?_) (st_split _ _ h)
    by_contra m
    exact n v hv m k.2.ne (Or.inl ⟨k.2.le, Or.inr k.1⟩)
  · intro h
    have d1 : 4 ∣ st x T p a b (angle p a b (x w)) := four_dvd C (fun r => r < angle p a b (x w)) fun v hv k => by
      by_contra m
      exact n v hv m k.ne (Or.inl ⟨k.le, Or.inl h⟩)
    have d2 := four_dvd C (fun r => angle p a b (x u) < r) fun v hv k => by
      by_contra m
      exact n v hv m (h.trans k).ne' (Or.inr ⟨h.trans k, k, h⟩)
    have e := st_all C (angle p a b (x u))
    obtain ⟨c, hc⟩ := d1
    obtain ⟨d, hd⟩ := d2
    rw [hd] at e
    have h1 : st x T p a b (angle p a b (x w)) % 4 = (st x T p a b (angle p a b (x u)) + sz x T p a b (angle p a b (x u)) + 1) % 4 := by omega
    exact (ZMod.natCast_eq_natCast_iff' _ _ 4).2 h1

/-- The last slot of the run of a moving group is the quadrant of its last position. -/
theorem run_end {w : ZMod 4 → ℕ} {I O : ZMod 4} {s n : ℕ} (h : IsRun w I O) (n5 : n ≤ 5) (n0 : n % 4 ≠ 0)
    (hw : ∀ j, w j = ((Finset.range n).filter fun i => ((s + i : ℕ) : ZMod 4) = j).card) : I = (s : ℕ) ∧ O = (s + n + 3 : ℕ) := by
  obtain ⟨h1, c, hc⟩ := h
  have cs : ∀ (s : ZMod 4) (n : Fin 6) (c : Fin 6) (I O : ZMod 4), (n : ℕ) % 4 ≠ 0 → O ≠ I - 1 →
      (∀ j : ZMod 4, ((Finset.range n).filter fun i : ℕ => s + (i : ZMod 4) = j).card = (c : ℕ) + if (j - I).val ≤ (O - I).val then 1 else 0) →
      I = s ∧ O = s + ((n : ℕ) : ZMod 4) + 3 := by decide +kernel
  have c5 : c ≤ 5 := by
    have := hc I
    rw [hw] at this
    have le := Finset.card_filter_le (Finset.range n) fun i => ((s + i : ℕ) : ZMod 4) = I
    rw [Finset.card_range] at le
    omega
  have := cs (s : ZMod 4) ⟨n, by omega⟩ ⟨c, by omega⟩ I O n0 h1 fun j => by
    rw [← hc j, hw j]; push_cast; rfl
  push_cast
  exact this

theorem order_help {a u w b : ℝ} (h1 : Bef a u b) (h2 : ¬Bef b w u) (n : u ≠ w) (_ : w ≠ b) : Bef a u w ∧ Bef a w b := by
  unfold Bef at *
  push Not at h2
  rcases lt_trichotomy u w with h | h | h
  · grind
  · exact absurd h n
  · grind

/-- **The chain.** -/
theorem chain_rays (C : Ctx x T p a b) (N : Normal x T p a b) {u₀ v₀ : V} (hu : Active x p u₀) (hv : Active x p v₀)
    (ne : angle p a b (x u₀) ≠ angle p a b (x v₀)) (mu : sz x T p a b (angle p a b (x u₀)) % 4 ≠ 0) (mv : sz x T p a b (angle p a b (x v₀)) % 4 ≠ 0)
    (nx : ∀ v, Active x p v → sz x T p a b (angle p a b (x v)) % 4 ≠ 0 → Bef (angle p a b (x u₀)) (angle p a b (x u₀)) (angle p a b (x v)) →
      ¬Bef (angle p a b (x u₀)) (angle p a b (x v)) (angle p a b (x v₀)))
    (S : Set V) (hS : ∀ u w, angle p a b (x u) = angle p a b (x w) → u ∈ S → w ∈ S) (uS : u₀ ∈ S) (vS : v₀ ∉ S) :
    ∃ u w, Active x p u ∧ Active x p w ∧ Orth x u w ∧ u ∈ S ∧ w ∉ S ∧ Bef (angle p a b (x u₀)) (angle p a b (x u)) (angle p a b (x w)) ∧
      Bef (angle p a b (x u₀)) (angle p a b (x u)) (angle p a b (x v₀)) ∧
      (angle p a b (x w) = angle p a b (x v₀) ∨ Bef (angle p a b (x u₀)) (angle p a b (x w)) (angle p a b (x v₀))) ∧
      quadrant p a b (x u) = (st x T p a b (angle p a b (x u)) + sz x T p a b (angle p a b (x u)) + 3 : ℕ) ∧
      quadrant p a b (x w) = (st x T p a b (angle p a b (x w)) : ℕ) := by
  have gne : ∀ {u w : V}, angle p a b (x u) ≠ angle p a b (x w) → Active x p u → group x p u ≠ group x p w := fun h hu e =>
    h (angle_group C.rays C.pole C.axes ((group_eq C.rays C.pole hu).1 e.symm))
  obtain ⟨l, R⟩ := exists_ring C ⟨_, _, gne ne hu, (moves_sz C hu).2 mu, (moves_sz C hv).2 mv⟩
  -- the step into the group of a moving ray
  have into : ∀ v, Active x p v → sz x T p a b (angle p a b (x v)) % 4 ≠ 0 → ∃ e ∈ l, to' e = group x p v ∧ angle p a b (x e.1.2) = angle p a b (x v) := by
    intro v hv m
    obtain ⟨e, he, h⟩ := List.mem_map.1 (R.moving _ ((moves_sz C hv).2 m))
    obtain ⟨e', he', h'⟩ := cycle_prev R.cycle he
    refine ⟨e', he', h'.trans h, ?_⟩
    exact (angle_group C.rays C.pole C.axes ((group_eq C.rays C.pole hv).1 (h'.trans h))).symm
  have ends : ∀ e ∈ l, angle p a b (x e.1.1) ≠ angle p a b (x e.1.2) := fun e he h => by
    rcases (R.step e he).2 with k | k
    · exact absurd k.1 (by rw [phase_lt, h]; exact lt_irrefl _)
    · exact absurd k.1 (by rw [phase_lt, h]; exact lt_irrefl _)
  -- no step passes a moving group
  have pass : ∀ e ∈ l, ∀ v, Active x p v → sz x T p a b (angle p a b (x v)) % 4 ≠ 0 → angle p a b (x v) ≠ angle p a b (x e.1.2) →
      ¬Bef (angle p a b (x v)) (angle p a b (x e.1.2)) (angle p a b (x e.1.1)) := by
    intro e he v hv m n B
    obtain ⟨d, hd, -, h⟩ := into v hv m
    have := R.unique C (v := v) hv.2 he hd (bef_phase.2 B) (bef_phase.2 (by
      rw [h]; exact Or.inl ⟨le_rfl, (h ▸ ends d hd).lt_or_gt.symm⟩))
    subst this
    exact n h.symm
  -- arrival in the first slot
  have arrive : ∀ e ∈ l, quadrant p a b (x e.1.1) = (st x T p a b (angle p a b (x e.1.1)) + sz x T p a b (angle p a b (x e.1.1)) + 3 : ℕ) →
      quadrant p a b (x e.1.2) = (st x T p a b (angle p a b (x e.1.2)) : ℕ) := by
    intro e he h
    obtain ⟨n1, n2⟩ := next_start C (pass e he)
    have four : ((3 : ℕ) : ZMod 4) + 1 = 0 := by decide
    rcases (R.step e he).2 with k | k
    · rw [phase_lt] at k
      have k2 : quadrant p a b (x e.1.2) = quadrant p a b (x e.1.1) + 1 := k.2
      rw [n1 k.1, k2, h, Nat.cast_add _ 3, add_assoc, four, add_zero]
    · rw [phase_lt] at k
      have k2 : quadrant p a b (x e.1.2) = quadrant p a b (x e.1.1) + 2 := k.2
      rw [n2 k.1, k2, h]; push_cast
      rw [add_assoc (_ + _), show (3 : ZMod 4) + 2 = 1 by decide]
  -- walk along the ring
  have go : ∀ n, ∀ e ∈ l, e.1.1 ∈ S → Bef (angle p a b (x u₀)) (angle p a b (x e.1.1)) (angle p a b (x v₀)) →
      quadrant p a b (x e.1.1) = (st x T p a b (angle p a b (x e.1.1)) + sz x T p a b (angle p a b (x e.1.1)) + 3 : ℕ) →
      (Finset.univ.filter fun v => Bef (angle p a b (x u₀)) (angle p a b (x e.1.1)) (angle p a b (x v))).card ≤ n →
      ∃ u w, Active x p u ∧ Active x p w ∧ Orth x u w ∧ u ∈ S ∧ w ∉ S ∧ Bef (angle p a b (x u₀)) (angle p a b (x u)) (angle p a b (x w)) ∧
        Bef (angle p a b (x u₀)) (angle p a b (x u)) (angle p a b (x v₀)) ∧
        (angle p a b (x w) = angle p a b (x v₀) ∨ Bef (angle p a b (x u₀)) (angle p a b (x w)) (angle p a b (x v₀))) ∧
        quadrant p a b (x u) = (st x T p a b (angle p a b (x u)) + sz x T p a b (angle p a b (x u)) + 3 : ℕ) ∧
        quadrant p a b (x w) = (st x T p a b (angle p a b (x w)) : ℕ) := by
    intro n
    induction n with
    | zero =>
      intro e he _ B _ c
      have := Finset.card_eq_zero.1 (Nat.le_zero.1 c)
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ v₀, B⟩) (by rw [this]; exact Finset.notMem_empty _)
    | succ n ih =>
      intro e he hS1 B q c
      obtain ⟨a1, a2, a3⟩ := e.2.1
      have q2 := arrive e he q
      by_cases last : angle p a b (x e.1.2) = angle p a b (x v₀)
      · exact ⟨e.1.1, e.1.2, a1, a2, a3, hS1, fun h => vS (hS _ _ last h), last ▸ B, B, Or.inl last, q, q2⟩
      · obtain ⟨b1, b2⟩ := order_help B (pass e he v₀ hv mv (Ne.symm last)) (ends e he) last
        by_cases inS : e.1.2 ∈ S
        · obtain ⟨e', he', h'⟩ := cycle_next R.cycle he
          have g : angle p a b (x e'.1.1) = angle p a b (x e.1.2) :=
            (angle_group C.rays C.pole C.axes ((group_eq C.rays C.pole a2).1 h')).symm
          have still : sz x T p a b (angle p a b (x e.1.2)) % 4 = 0 := by
            by_contra m
            refine nx _ a2 m ?_ b2
            unfold Bef at b1 ⊢; grind
          have sl := (R.slots e he e' he' h'.symm).resolve_left fun k => (moves_sz C a2).1 k.1 still
          refine ih e' he' (hS _ _ g.symm inS) (g ▸ b2) ?_ ?_
          · have k2 : quadrant p a b (x e'.1.1) = quadrant p a b (x e.1.2) - 1 := sl.2
            rw [k2, q2, g, Nat.cast_add _ 3, Nat.cast_add, show ((sz x T p a b (angle p a b (x e.1.2)) : ℕ) : ZMod 4) = 0 from
              (ZMod.natCast_eq_zero_iff _ 4).2 (Nat.dvd_of_mod_eq_zero still), add_zero, sub_eq_add_neg, show (-1 : ZMod 4) = ((3 : ℕ) : ZMod 4) by decide]
          · refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ⟨fun v hv => ?_, fun h => ?_⟩) c)
            · have := (Finset.mem_filter.1 hv).2
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
              rw [g] at this
              unfold Bef at b1 this ⊢; grind
            · have := (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨Finset.mem_univ e.1.2, b1⟩))).2
              rw [g] at this
              unfold Bef at this; grind
        · exact ⟨e.1.1, e.1.2, a1, a2, a3, hS1, inS, b1, B, Or.inr b2, q, q2⟩
  -- the start
  obtain ⟨d, hd, d1, d2⟩ := into u₀ hu mu
  obtain ⟨e, he, h⟩ := cycle_next R.cycle hd
  have g : angle p a b (x e.1.1) = angle p a b (x u₀) := (angle_group C.rays C.pole C.axes ((group_eq C.rays C.pole hu).1 (h.trans d1))).symm
  have sl := (R.slots d hd e he h.symm).resolve_right fun k => k.1 (d1 ▸ (moves_sz C hu).2 mu)
  have r := sl.2
  rw [d1] at r
  have r := (run_end (s := st x T p a b (angle p a b (x u₀))) r (sz_le C hu).2 mu fun j => by
    rw [occ_level C hu]
    exact numbered_level C.rays C.bases C.pole C.blocks C.five C.axes N _ j).2
  exact go _ e he (hS _ _ g.symm uS) (by rw [g]; unfold Bef; grind) (by rw [g]; exact r) le_rfl

end SixUntouched
