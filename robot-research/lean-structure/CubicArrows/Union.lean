import CubicArrows.One

/-! # Section 2: several targets at once -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts SeparatedTargets Classical

namespace CubicArrows

variable {V : Type} {x : V → E} {F P : Finset (Finset V)} {S c : Set V} {A B C D : Finset V} {a b u v w y z : V}

/-- **The dichotomy of the text**: a source that is the target of an arrow points back, so it is an endpoint of a mutual pair. -/
theorem mutual_of_source (s : Source x F A a y) (s' : Source x F B y z) : z = a := by
  rcases s'.near a s.adj.symm with k | k
  · exact (s.out (s.only B s'.base k ▸ s'.mem)).elim
  · exact k.symm

/-- **Every target is nonmutual or an endpoint of a mutual pair.** -/
theorem nonmutual_or (s : Source x F A a y) : Nonmutual x F y ∨ ∃ B, Source x F B y a := by
  by_cases k : ∃ B z, Source x F B y z
  · obtain ⟨B, z, s'⟩ := k
    obtain rfl := mutual_of_source s s'
    exact Or.inr ⟨B, s'⟩
  · push Not at k; exact Or.inl ⟨⟨A, a, s⟩, k⟩

/-- **The marking that starts with all arrows into `S` gives the union of the predecessor sets**, if `S` contains no source. -/
theorem marked_union (hS : ∀ v ∈ S, ∀ B z, ¬Source x F B v z) : Marked x F S A ↔ ∃ y ∈ S, Marked x F {y} A := by
  constructor
  · intro h
    induction h with
    | direct s hy ha => exact ⟨_, hy, .direct s rfl fun k => hS _ hy _ _ (Set.mem_singleton_iff.1 k ▸ s)⟩
    | step _ s hw ha ih =>
      obtain ⟨y, hy, k⟩ := ih
      exact ⟨y, hy, .step k s hw fun k => hS _ hy _ _ (Set.mem_singleton_iff.1 k ▸ s)⟩
  · rintro ⟨y, hy, k⟩
    exact k.mono_source (by simpa using hy) hS

theorem pred_pair (hy : ∀ B z, ¬Source x F B y z) (hz : ∀ B w, ¬Source x F B z w) : pred x F {y, z} = pred x F {y} ∪ pred x F {z} := by
  ext A
  rw [Finset.mem_union, mem_pred, mem_pred, mem_pred, marked_union]
  · simp
  · rintro v (rfl | rfl)
    exacts [hy, hz]

/-- **The bases outside `P(S)` never let all of `S` be 0.**  (`S` may contain sources: they are then not used as sources.) -/
theorem union_forbids (h : Listed x F) (hc : Colours (orthGraph x) (F \ pred x F S) c) : ∃ y ∈ S, y ∈ c := pred_discharged.one_of h.none hc

/-- **`|P(S)| ≤ T - 9` if `S` lies in one plane.** -/
theorem union_plane (h : Listed x F) {n : E} (hn : n ≠ 0) (hS : ∀ s ∈ S, ⟪n, x s⟫_ℝ = 0) : (pred x F S).card + 9 ≤ F.card :=
  pred_discharged.card_le_plane h hn hS

/-- Two different rays lie in a plane. -/
theorem union_pair (h : Listed x F) (hyz : y ≠ z) : (pred x F {y, z}).card + 9 ≤ F.card := by
  obtain ⟨n, h0, h1, h2⟩ := exists_normal (h.rays.ne_zero y) (h.rays.not_parallel y z hyz)
  exact union_plane h h0 (by rintro s (rfl | rfl); exacts [h1, h2])

/-- **The common normal at equality**: with `|P(S)| = T - 9` a ray at a right angle to all of `S` lies in no residual base; in general in at
most `T - 9 - |P(S)|`. -/
theorem union_normal (h : Listed x F) (hS : ∀ s ∈ S, (orthGraph x).Adj w s) : (pred x F S).card + 9 + mult (F \ pred x F S) w ≤ F.card :=
  never_rest h pred_sub fun c hc k => by
    obtain ⟨s, hs, hsc⟩ := union_forbids h hc; exact hc.indep w k s hsc (hS s hs)

/-- **Equality for a pair: both rays lie in the residual bases.** -/
theorem pair_present (h : Listed x F) (he : (pred x F {y, z}).card + 9 = F.card) : (∃ t ∈ F \ pred x F {y, z}, y ∈ t) ∧
    ∃ t ∈ F \ pred x F {y, z}, z ∈ t := by
  have h1 := card_rest (pred_sub (x := x) (F := F) (S := {y, z}))
  have key : ∀ u, ∃ c, Colours (orthGraph x) (F \ pred x F {y, z}) c ∧ u ∉ c := fun u => zero_possible h.rays (base_rest h) (by omega) u
  constructor
  all_goals
    by_contra hno
    push Not at hno
  · obtain ⟨c, hc, hz⟩ := key z
    obtain ⟨s, rfl | rfl, hs⟩ := union_forbids h (colours_trim hc)
    · obtain ⟨-, t, ht, k⟩ := hs; exact hno t ht k
    · exact hz hs.1
  · obtain ⟨c, hc, hz⟩ := key y
    obtain ⟨s, rfl | rfl, hs⟩ := union_forbids h (colours_trim hc)
    · exact hz hs.1
    · obtain ⟨-, t, ht, k⟩ := hs; exact hno t ht k

/-! ### Two-element predecessor sets with a common base -/

/-- No arrow enters a private slot of a base that is in two different two-element predecessor sets. -/
theorem no_entry (hy : Nonmutual x F y) (hz : Nonmutual x F z) (e1 : pred x F {y} = {A, B}) (e2 : pred x F {z} = {A, C}) (hBC : B ≠ C)
    (hw : PrivateSlot F A w) : ¬Source x F D b w := by
  intro s
  have hDA : D ≠ A := by rintro rfl; exact s.out hw.1
  have k1 : D ∈ pred x F {y} := mem_pred.2 (.step (mem_pred.1 (by rw [e1]; simp)) s hw fun k => hy.2 _ _ (Set.mem_singleton_iff.1 k ▸ s))
  have k2 : D ∈ pred x F {z} := mem_pred.2 (.step (mem_pred.1 (by rw [e2]; simp)) s hw fun k => hz.2 _ _ (Set.mem_singleton_iff.1 k ▸ s))
  rw [e1] at k1; rw [e2] at k2
  simp only [Finset.mem_insert, Finset.mem_singleton, hDA, false_or] at k1 k2
  exact hBC (k1 ▸ k2)

/-- How `A` is marked in `{A, B}`: it points to the target or into a private slot of `B`. -/
theorem how_marked (e : pred x F {y} = {A, B}) : ∃ a w, Source x F A a w ∧ (w = y ∨ PrivateSlot F B w) := by
  have h : A ∈ pred x F {y} := by rw [e]; simp
  rcases mem_pred.1 h with ⟨s, hw, -⟩ | @⟨_, D, a, w, hD, s, hw, -⟩
  · exact ⟨_, _, s, Or.inl hw⟩
  · have k := mem_pred.2 hD
    rw [e] at k
    simp only [Finset.mem_insert, Finset.mem_singleton] at k
    rcases k with rfl | rfl
    exacts [(s.out hw.1).elim, ⟨a, w, s, Or.inr hw⟩]

/-- **The arrows from the common base `A` leave from different slots.** -/
theorem slots_differ (hy : Nonmutual x F y) (hz : Nonmutual x F z) (e1 : pred x F {y} = {A, B}) (e2 : pred x F {z} = {A, C}) (hBC : B ≠ C)
    (hAB : A ≠ B) (hAC : A ≠ C) (hw : w = y ∨ PrivateSlot F B w) : ¬(w = z ∨ PrivateSlot F C w) := by
  -- the mixed case: `w` is the target of `{A, C'}` and a private slot of `B'`
  have mixed : ∀ {y z B C}, Nonmutual x F y → Nonmutual x F z → pred x F {y} = {A, B} → pred x F {z} = {A, C} → B ≠ C → A ≠ C →
      ¬PrivateSlot F B z := by
    intro y z B C hy hz e1 e2 hBC hAC hw
    obtain ⟨p, q, s', hq⟩ := how_marked (B := A) (e2.trans (Finset.pair_comm A C))
    rcases hq with rfl | hq
    · have k : C ∈ pred x F {y} := mem_pred.2 (.step (mem_pred.1 (by rw [e1]; simp)) s' hw fun k => hy.2 _ _ (Set.mem_singleton_iff.1 k ▸ s'))
      rw [e1] at k
      simp only [Finset.mem_insert, Finset.mem_singleton, hAC.symm, hBC.symm, or_self] at k
    · exact no_entry hy hz e1 e2 hBC hq s'
  rintro (rfl | h2)
  · rcases hw with rfl | h1
    · rw [e1] at e2
      have k : B ∈ ({A, C} : Finset (Finset V)) := by rw [← e2]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, hAB.symm, hBC, or_self] at k
    · exact mixed hy hz e1 e2 hBC hAC h1
  · rcases hw with rfl | h1
    · exact mixed hz hy e2 e1 hBC.symm hAB h2
    · obtain ⟨p, q, s', -⟩ := how_marked (B := A) (e2.trans (Finset.pair_comm A C))
      exact hBC (h2.2 B (by
        obtain ⟨p, q, s', -⟩ := how_marked (B := A) (e1.trans (Finset.pair_comm A B)); exact s'.base) h1.1)

theorem mem_pairSets : P ∈ pairSets x F ↔ P.card = 2 ∧ ∃ y, Nonmutual x F y ∧ pred x F {y} = P := by
  unfold pairSets
  rw [Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  rintro ⟨-, y, -, rfl⟩; exact pred_sub

/-- **At most three different two-element predecessor sets contain the same base**, for every `T`. -/
theorem star_le_three (h : Listed x F) (A : Finset V) : ((pairSets x F).filter fun P => A ∈ P).card ≤ 3 := by
  set Q := (pairSets x F).filter fun P => A ∈ P with hQ
  have data : ∀ P ∈ Q, ∃ B y a w, A ≠ B ∧ P = {A, B} ∧ Nonmutual x F y ∧ pred x F {y} = {A, B} ∧ Source x F A a w ∧
      (w = y ∨ PrivateSlot F B w) := by
    intro P hP
    rw [hQ, Finset.mem_filter, mem_pairSets] at hP
    obtain ⟨⟨h2, y, hy, e⟩, hA⟩ := hP
    obtain ⟨p, q, hpq, e'⟩ := Finset.card_eq_two.1 h2
    obtain ⟨B, hAB, e'⟩ : ∃ B, A ≠ B ∧ P = {A, B} := by
      rw [e', Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl
      exacts [⟨q, hpq, e'⟩, ⟨p, hpq.symm, by rw [e', Finset.pair_comm]⟩]
    obtain ⟨a, w, s, hw⟩ := how_marked (e.trans e')
    exact ⟨B, y, a, w, hAB, e', hy, e.trans e', s, hw⟩
  by_cases hne : Q.Nonempty
  · obtain ⟨P0, hP0⟩ := hne
    obtain ⟨-, y0, -⟩ := data P0 hP0
    have : Nonempty V := ⟨y0⟩
    choose! β η α ω hAB hP hη hpr hs hω using data
    have hA := h.base A (hs P0 hP0).base
    rw [← hA.card_eq]
    refine Finset.card_le_card_of_injOn α (fun P hP => (hs P hP).mem) fun P hP' R hR e => ?_
    by_contra hPR
    have hB : β P ≠ β R := fun k => hPR (by rw [hP P hP', hP R hR, k])
    have hw : ω P = ω R := (hs P hP').target_unique (e ▸ hs R hR)
    exact slots_differ (hη P hP') (hη R hR) (hpr P hP') (hpr R hR) hB (hAB P hP') (hAB R hR) (hω P hP') (hw ▸ hω R hR)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp

end CubicArrows
