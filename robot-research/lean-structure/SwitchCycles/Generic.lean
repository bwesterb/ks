import SwitchCycles.Board
import SwitchCycles.Angle

/-! Section 5: a pole that is perpendicular to no ray; one group per ray. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches

set_option linter.unusedSectionVars false

namespace SwitchCycles

/-! ### Rings and cycles -/

section rings
variable {V : Type}

/-- The consecutive pairs of the sources of a closed walk are its (source, target) pairs. -/
theorem nexts_map {A : Type} {s t : A → V} {l : List A} {u : V} (h : IsWalk s t u l u) :
    nexts (l.map s) = l.map fun a => (s a, t a) := by
  have e : (l.map s).rotate 1 = l.map t := by
    cases l with
    | nil => rfl
    | cons a l =>
      have h1 := walk_shift h
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h1
      rw [List.map_cons, List.map_cons, List.rotate_cons_succ, List.rotate_zero, h1.2, h1.1]
  unfold nexts
  rw [e, List.zip_map']

end rings

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p a b : E} {G : SimpleGraph V}

/-- The hypotheses of the generic case: `G` has right angles only, `T` is a list of triangles of `G`, the list has no colouring
that respects the edges of `G`, and the pole `p` is perpendicular to no ray. -/
structure Generic (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)) (p : E) : Prop where
  orth : ∀ u w, G.Adj u w → ⟪x u, x w⟫_ℝ = 0
  bases : ∀ t ∈ T, G.IsNClique 3 t
  uncolourable : GraphUncolourable G T
  pole : ∀ u, ⟪p, x u⟫_ℝ ≠ 0

/-- One group per ray: the demand is the number of bases through the ray. -/
theorem demand_id {m : ℕ} [NeZero m] (hm : 1 < m) (k : V → ZMod m) (T : Finset (Finset V)) (u : V) :
    demand (id : V → V) k T u = times T u := by
  have := Fact.mk hm
  have w : ∀ i, wt (id : V → V) k T u i = if k u = i then times T u else 0 := by
    intro i
    unfold wt
    split_ifs with h
    · rw [Finset.sum_eq_single u (fun w hw n => absurd (by simpa using (Finset.mem_filter.1 hw).2.1) n) (fun h' => absurd (by simp [h]) h')]
    · refine Finset.sum_eq_zero fun w hw => absurd ?_ h
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hw).2
      rw [← h2, show w = u from h1]
  unfold demand
  simp only [w]
  have n : k u ≠ k u - 1 := fun h => one_ne_zero (sub_eq_self.1 h.symm)
  rw [Finset.sum_eq_single (k u - 1)]
  · simp [n]
  · intro i _ hi
    rw [ite_eq_right (fun h => hi (by rw [h]; ring))]; simp
  · simp

theorem Generic.ne_zero (hg : Generic x G T p) : p ≠ 0 := by
  obtain ⟨t, ht, -⟩ := hg.uncolourable ∅ (by simp)
  obtain ⟨u, -⟩ := Finset.card_pos.1 (by rw [(hg.bases t ht).2]; norm_num : 0 < t.card)
  rintro rfl
  exact hg.pole u (by simp)

theorem Generic.proper (hg : Generic x G T p) (X : Axes p a b) : ProperOn G.Adj (colour x p a b) := by
  intro u w h e
  have := (edgePrice_eq hg.ne_zero X (hg.pole u) (hg.pole w) (hg.orth u w h))
  have hy := off_of_orth (hg.pole w) (hg.orth u w h) (hg.pole u)
  have hz := off_of_orth (hg.pole u) (hg.orth w u h.symm) (hg.pole w)
  have h1 := phase_mem p a b _ hg.ne_zero X hy
  have h2 := phase_mem p a b _ hg.ne_zero X hz
  have e : quadrant p a b (x u) = quadrant p a b (x w) := e
  rw [e, sub_self] at this
  have h3 := this.1; have h4 := this.2.1
  rw [h3] at h4; simp at h4; linarith [h1.1, h2.2]

theorem Generic.stuck (hg : Generic x G T p) {m : ℕ} (k : V → ZMod m) : Stuck (id : V → V) G.Adj k T := by
  intro h hp j
  obtain ⟨t, ht, n⟩ := hg.uncolourable {u | shifted id k h u = j} fun v hv w hw a => hp v w a (hv.trans hw.symm)
  exact ⟨t, ht, fun u hu e => n u hu e⟩

/-- **Prices are whole numbers.**  The price of a ring is the sum of `D - 1`, a whole number `k ≥ 1`, and `4 ∣ length + k`. -/
theorem ring_price (hg : ∀ u w, G.Adj u w → ⟪x u, x w⟫_ℝ = 0) (hp : p ≠ 0) (X : Axes p a b) (pole : ∀ u, ⟪p, x u⟫_ℝ ≠ 0) {C : List V} (hC : IsRing G C) :
    ringPrice x p a b C = (((nexts C).map fun e => step (colour x p a b) e.1 e.2).sum : ℤ) ∧
      1 ≤ ((nexts C).map fun e => step (colour x p a b) e.1 e.2).sum ∧
      (4 : ℤ) ∣ C.length + ((nexts C).map fun e => step (colour x p a b) e.1 e.2).sum := by
  have ln : (nexts C).length = C.length := by simp [nexts]
  have tele : ∀ {M : Type} [AddCommGroup M] (q : V → M), ((nexts C).map fun e => q e.2 - q e.1).sum = 0 := by
    intro M _ q
    have h : ∀ L : List (V × V), (L.map fun e => q e.2 - q e.1).sum = (L.map fun e => q e.2).sum - (L.map fun e => q e.1).sum := by
      intro L; induction L with
      | nil => simp
      | cons e L ih => simp only [List.map_cons, List.sum_cons, ih]; abel
    have h1 : (nexts C).map (fun e => q e.1) = C.map q := by
      rw [show (fun e : V × V => q e.1) = q ∘ Prod.fst from rfl, ← List.map_map]
      unfold nexts; rw [List.map_fst_zip (by simp)]
    have h2 : (nexts C).map (fun e => q e.2) = (C.rotate 1).map q := by
      rw [show (fun e : V × V => q e.2) = q ∘ Prod.snd from rfl, ← List.map_map]
      unfold nexts; rw [List.map_snd_zip (by simp)]
    rw [h, h1, h2, ((List.rotate_perm C 1).map q).sum_eq, sub_self]
  have e1 : ringPrice x p a b C = (((nexts C).map fun e => step (colour x p a b) e.1 e.2).sum : ℤ) := by
    have h := tele fun u => phase p a b (x u)
    rw [← add_zero (Int.cast _), ← h]
    unfold ringPrice
    have : ∀ L : List (V × V), (∀ e ∈ L, G.Adj e.1 e.2) → (L.map fun e => edgePrice p a b (x e.1) (x e.2)).sum =
        ((L.map fun e => step (colour x p a b) e.1 e.2).sum : ℤ) + (L.map fun e => phase p a b (x e.2) - phase p a b (x e.1)).sum := by
      intro L; induction L with
      | nil => simp
      | cons e L ih =>
        intro hL
        have h1 := (edgePrice_eq hp X (pole e.1) (pole e.2) (hg _ _ (hL e List.mem_cons_self))).1
        simp only [List.map_cons, List.sum_cons, ih fun e he => hL e (List.mem_cons_of_mem _ he), h1]
        unfold step colour
        push_cast; ring
    exact this _ hC.2.2
  refine ⟨e1, ?_, ?_⟩
  · have : 0 < ringPrice x p a b C := by
      refine List.sum_pos _ ?_ ?_
      · intro r hr
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
        exact (edgePrice_eq hp X (pole e.1) (pole e.2) (hg _ _ (hC.2.2 e he))).2.1
      · intro h
        have := congrArg List.length h
        rw [List.length_map, ln] at this
        exact hC.1 (List.length_eq_zero_iff.1 this)
    rw [e1] at this
    exact_mod_cast this
  · have h := tele (colour x p a b)
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 ?_
    rw [← h, ← ln]
    have : ∀ L : List (V × V), (((L.length : ℤ) + (L.map fun e => step (colour x p a b) e.1 e.2).sum : ℤ) : ZMod 4) =
        (L.map fun e => colour x p a b e.2 - colour x p a b e.1).sum := by
      intro L; induction L with
      | nil => simp
      | cons e L ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, ← ih]
        unfold step
        push_cast [ZMod.natCast_zmod_val]; ring
    exact this _

/-- A triangle through `u`, in one of its two directions, has price one. -/
theorem triangle_ring (hg : ∀ u w, G.Adj u w → ⟪x u, x w⟫_ℝ = 0) (hp : p ≠ 0) (X : Axes p a b) (pole : ∀ u, ⟪p, x u⟫_ℝ ≠ 0)
    {t : Finset V} (ht : G.IsNClique 3 t) {u : V} (hu : u ∈ t) :
    ∃ C : List V, IsRing G C ∧ ringPrice x p a b C = 1 ∧ C.length = 3 ∧ u ∈ C ∧ ∀ w ∈ C, w ∈ t := by
  obtain ⟨v, w, uv, uw, vw, rfl⟩ := tri_mem ht hu
  have ring : ∀ v w, G.Adj u v → G.Adj u w → G.Adj v w → IsRing G [u, v, w] := by
    intro v w uv uw vw
    refine ⟨by simp, by simp [uv.ne, uw.ne, vw.ne], ?_⟩
    simp [nexts, uv, vw, uw.symm]
  have r1 := ring_price hg hp X pole (ring v w uv uw vw)
  have r2 := ring_price hg hp X pole (ring w v uw uv vw.symm)
  simp only [nexts, List.rotate_cons_succ, List.rotate_zero, List.nil_append, List.cons_append, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.length_cons, List.length_nil, step] at r1 r2
  have v' : ∀ i j : ZMod 4, i ≠ j → (i - j).val + (j - i).val = 4 := by decide
  have pr : ∀ {u w}, G.Adj u w → colour x p a b u ≠ colour x p a b w := by
    intro u w h e
    have k := edgePrice_eq hp X (pole u) (pole w) (hg u w h)
    have k' := edgePrice_eq hp X (pole w) (pole u) (hg w u h.symm)
    have e : quadrant p a b (x u) = quadrant p a b (x w) := e
    rw [e, sub_self] at k k'
    have := k.2.1; have := k'.2.1
    rw [k.1] at *; rw [k'.1] at *; simp at *; linarith
  have s1 := v' _ _ (pr uv); have s2 := v' _ _ (pr uw); have s3 := v' _ _ (pr vw)
  by_cases c : ringPrice x p a b [u, v, w] = 1
  · exact ⟨_, ring v w uv uw vw, c, rfl, by simp, by simp⟩
  · refine ⟨_, ring w v uw uv vw.symm, ?_, rfl, by simp, by simp⟩
    rw [r2.1]
    rw [r1.1] at c
    have c' : ∀ z : ℤ, (z : ℝ) ≠ 1 → z ≠ 1 := fun z h e => h (by rw [e]; simp)
    have c := c' _ c
    have : ∀ z : ℤ, z = 1 → (z : ℝ) = 1 := fun z h => by rw [h]; simp
    apply this
    obtain ⟨-, l1, d1⟩ := r1; obtain ⟨-, l2, d2⟩ := r2
    omega

/-- A simple cycle of arrows (without loop) gives a ring. -/
theorem ring_of_cycle {l : List (Arrow (id : V → V) G.Adj)} (h : IsCycle from' to' l) : IsRing G (l.map from') := by
  obtain ⟨h1, h2, u, h3⟩ := h
  refine ⟨by simpa using h1, h2, ?_⟩
  rw [nexts_map h3]
  intro e he
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 he
  exact a.2.1

/-- A simple cycle with a return loop is that loop alone. -/
theorem loop_alone {A N : Type} {s t : A → N} {l : List (A ⊕ N)} (h : IsCycle (src s) (tgt t) l) :
    (∃ g, l = [Sum.inr g]) ∨ ∃ l' : List A, l = l'.map Sum.inl ∧ IsCycle s t l' := by
  have w : ∀ l' : List A, ∀ u v, IsWalk (src s) (tgt t) u (l'.map Sum.inl) v ↔ IsWalk s t u l' v := by
    intro l'; induction l' with
    | nil => intro u v; rfl
    | cons a l' ih => intro u v; exact and_congr_right fun _ => ih _ _
  by_cases c : ∃ g, Sum.inr g ∈ l
  · left
    obtain ⟨g, hg⟩ := c
    refine ⟨g, ?_⟩
    obtain ⟨-, hn, u, hw⟩ := h
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hg
    obtain ⟨v, h1, h2, h3⟩ := walk_append.1 hw
    have h2 : g = v := h2
    have h3 : IsWalk (src s) (tgt t) g l₂ u := h3
    subst h2
    rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hn
    obtain ⟨-, ⟨n1, -⟩, n2⟩ := hn
    cases l₂ with
    | cons b l₂ => exact absurd (by rw [List.map_cons]; exact List.mem_cons.2 (Or.inl h3.1.symm)) n1
    | nil =>
      have h3 : g = u := h3
      subst h3
      cases l₁ with
      | nil => rfl
      | cons b l₁ => exact absurd h1.1 (n2 _ (by simp) g (by simp [src]))
  · right
    have : ∃ l' : List A, l = l'.map Sum.inl := by
      clear h
      induction l with
      | nil => exact ⟨[], rfl⟩
      | cons b l ih =>
        obtain ⟨l', rfl⟩ := ih fun ⟨g, hg⟩ => c ⟨g, List.mem_cons_of_mem _ hg⟩
        rcases b with a | g
        · exact ⟨a :: l', rfl⟩
        · exact absurd ⟨g, List.mem_cons_self⟩ c
    obtain ⟨l', rfl⟩ := this
    refine ⟨l', rfl, by simpa using h.1, ?_, ?_⟩
    · have := h.2.1
      rwa [List.map_map] at this
    · obtain ⟨u, hu⟩ := h.2.2
      exact ⟨u, (w _ _ _).1 hu⟩

/-- **Section 3 for a generic pole**: the numbers of bases through the rays are covered by simple cycles, with return loops of cost one,
of total cost at most `T - 4`. -/
theorem cover_generic (hg : Generic x G T p) (X : Axes p a b) : ∃ L : List (List (Arrow (id : V → V) G.Adj ⊕ V)),
    IsCover (src from') (tgt to') (times T) L ∧ totalCost (price (stepCost (colour x p a b))) L + 4 ≤ T.card := by
  obtain ⟨L, ⟨c1, c2⟩, c3⟩ := board_cover (grp := (id : V → V)) (adj := G.Adj) (k := colour x p a b) (T := T) (fun u w h => h.symm)
    (fun t ht u hu w hw n => (hg.bases t ht).1 hu hw n) (hg.proper X) (hg.stuck _)
  have c4 : ∑ t ∈ T, (t.card : ℤ) = 3 * T.card := by
    rw [Finset.sum_congr rfl fun t ht => by rw [(hg.bases t ht).2], Finset.sum_const, nsmul_eq_mul]; push_cast; ring
  rw [c4] at c3
  have c5 : totalCost (price (stepCost (colour x p a b))) L + 4 ≤ T.card := by push_cast at c3; linarith
  simp only [demand_id (by norm_num : 1 < 4)] at c2
  exact ⟨L, ⟨c1, c2⟩, c5⟩

/-- **Section 5.**  A list of rings that visits every ray `u` at least `times T u` times, with total price at most `T - 4`. -/
theorem rings_cover (hg : Generic x G T p) (X : Axes p a b) : ∃ L : List (List V), (∀ C ∈ L, IsRing G C) ∧
    (∀ u, times T u ≤ (L.map fun C => C.count u).sum) ∧ (L.map (ringPrice x p a b)).sum + 4 ≤ T.card := by
  have hp := hg.ne_zero
  obtain ⟨L, ⟨c1, c2⟩, c5⟩ := cover_generic hg X
  -- translate one cycle after the other
  have tr : ∀ L : List (List (Arrow (id : V → V) G.Adj ⊕ V)), (∀ l ∈ L, IsCycle (src from') (tgt to') l) →
      ∃ M : List (List V), (∀ C ∈ M, IsRing G C) ∧
        (∀ u, times T u ≠ 0 → visits (src from') L u ≤ (M.map fun C => C.count u).sum) ∧
        (M.map (ringPrice x p a b)).sum ≤ (totalCost (price (stepCost (colour x p a b))) L : ℝ) := by
    intro L
    induction L with
    | nil => intro _; exact ⟨[], by simp, by simp [visits], by simp [totalCost]⟩
    | cons l L ih =>
      intro hL
      obtain ⟨M, m1, m2, m3⟩ := ih fun l hl => hL l (List.mem_cons_of_mem _ hl)
      have ev : ∀ u, visits (src from') (l :: L) u = (l.map (src from')).count u + visits (src from') L u := fun u => by simp [visits]
      have ec : totalCost (price (stepCost (colour x p a b))) (l :: L) = cost (price (stepCost (colour x p a b))) l +
          totalCost (price (stepCost (colour x p a b))) L := by simp [totalCost]
      rcases loop_alone (hL l List.mem_cons_self) with ⟨g, rfl⟩ | ⟨l', rfl, h'⟩
      · have e1 : cost (price (stepCost (grp := (id : V → V)) (adj := G.Adj) (colour x p a b))) [Sum.inr g] = 1 := by simp [cost, price]
        by_cases z : times T g = 0
        · refine ⟨M, m1, fun u hu => ?_, ?_⟩
          · rw [ev]
            have : ([Sum.inr g].map (src (from' (grp := (id : V → V)) (adj := G.Adj)))).count u = 0 := by
              rw [List.count_eq_zero]; simp only [List.map_cons, List.map_nil, List.mem_singleton]
              rintro rfl; exact hu z
            rw [this, zero_add]; exact m2 u hu
          · rw [ec, e1]; push_cast; linarith
        · obtain ⟨t, ht⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero z)
          obtain ⟨ht, hgt⟩ := Finset.mem_filter.1 ht
          obtain ⟨C, k1, k2, -, k3, -⟩ := triangle_ring hg.orth hp X hg.pole (hg.bases t ht) hgt
          refine ⟨C :: M, by simpa using ⟨k1, m1⟩, fun u hu => ?_, ?_⟩
          · rw [ev, show ((C :: M).map fun C => C.count u).sum = C.count u + (M.map fun C => C.count u).sum by simp]
            refine add_le_add ?_ (m2 u hu)
            by_cases q : u = g
            · subst q
              refine le_trans ?_ (List.one_le_count_iff.2 k3)
              simp [src]
            · rw [List.count_eq_zero_of_not_mem (by simpa [src] using q)]; exact Nat.zero_le _
          · rw [ec, e1, List.map_cons, List.sum_cons, k2]; push_cast; linarith
      · refine ⟨l'.map from' :: M, by simpa using ⟨ring_of_cycle h', m1⟩, fun u hu => ?_, ?_⟩
        · rw [ev, List.map_cons, List.sum_cons, List.map_map]
          exact add_le_add le_rfl (m2 u hu)
        · rw [ec, List.map_cons, List.sum_cons, (ring_price hg.orth hp X hg.pole (ring_of_cycle h')).1]
          obtain ⟨-, -, u, hu⟩ := h'
          have : ((nexts (l'.map from')).map fun e => step (colour x p a b) e.1 e.2).sum = cost (price (stepCost (colour x p a b))) (l'.map (Sum.inl : _ → _ ⊕ V)) := by
            rw [nexts_map hu]; unfold cost; rw [List.map_map, List.map_map]; rfl
          rw [this]; push_cast; linarith
  obtain ⟨M, m1, m2, m3⟩ := tr L c1
  refine ⟨M, m1, fun u => ?_, ?_⟩
  · by_cases z : times T u = 0
    · rw [z]; exact Nat.zero_le _
    · exact (c2 u).trans (m2 u z)
  · have : (totalCost (price (stepCost (colour x p a b))) L : ℝ) + 4 ≤ T.card := by exact_mod_cast c5
    linarith

end SwitchCycles
