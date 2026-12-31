import ArcCharges.Arc

/-!
# The counting theorem for arbitrary charges

An `Entry` is any list of arcs with a real weight and a real price (in quarter-turns).  `sum_length` is the exact balance: the weighted lengths of
all arcs are the integrals of the loads over the loops.  `counting_le`, `counting_lt`: if the loads are at most `D v` and every list of arcs is at
least (more) as long as its price, then the weighted prices are at most (less than) `∑ D v`.
-/

open scoped InnerProductSpace
open TriangleRules FrameRings MeasureTheory Real

namespace ArcCharges
variable {V : Type*} [DecidableEq V]

/-- Some arcs, with a weight and a price in quarter-turns. -/
structure Entry (V : Type*) where
  weight : ℝ
  turns : List (Turn V)
  price : ℝ

/-- The arc lies on the loop of its pivot: the two neighbours are at right angles to the pivot; no vector is 0. -/
structure Turn.OnLoop (x : V → E) (τ : Turn V) : Prop where
  pivot_ne : x τ.pivot ≠ 0
  left_ne : x τ.left ≠ 0
  right_ne : x τ.right ≠ 0
  left_orth : ⟪x τ.pivot, x τ.left⟫_ℝ = 0
  right_orth : ⟪x τ.pivot, x τ.right⟫_ℝ = 0

/-- How many of the arcs lie on the loop of `v` and contain the frame with the bits `b`. -/
def uses (T : List (Turn V)) (v : V) (b : V → Bool) : ℕ := T.countP fun τ => decide (τ.pivot = v) && τ.hit b

/-- The load, with real weights. -/
def weightLoad (L : List (Entry V)) (v : V) (b : V → Bool) : ℝ := (L.map fun p => p.weight * (uses p.turns v b : ℝ)).sum

/-- The total length of some arcs. -/
noncomputable def lengths (x : V → E) (T : List (Turn V)) : ℝ := (T.map (Turn.length x)).sum

/-- The bits of all rays in the frame at the angle `θ`. -/
noncomputable def bits (x : V → E) (e : E × E) (θ : ℝ) (a : V) : Bool := bit (fr e.1 e.2 θ).1 (fr e.1 e.2 θ).2 (x a)

variable {x : V → E}

omit [DecidableEq V] in
theorem hit_ae {T : List (Turn V)} (hT : ∀ τ ∈ T, τ.OnLoop x) {v : V} {e : E × E} (he : IsFrame (x v) e.1 e.2) :
    ∀ᵐ θ ∂(volume : Measure ℝ), ∀ τ ∈ T, τ.pivot = v →
      mark (fr e.1 e.2 θ).1 (fr e.1 e.2 θ).2 (x τ.left) ≠ 0 ∧ mark (fr e.1 e.2 θ).1 (fr e.1 e.2 θ).2 (x τ.right) ≠ 0 := by
  induction T with
  | nil => simp
  | cons τ T ih =>
    have h := hT τ (by simp)
    have key : ∀ᵐ θ ∂(volume : Measure ℝ), τ.pivot = v →
      mark (fr e.1 e.2 θ).1 (fr e.1 e.2 θ).2 (x τ.left) ≠ 0 ∧ mark (fr e.1 e.2 θ).1 (fr e.1 e.2 θ).2 (x τ.right) ≠ 0 := by
      by_cases hv : τ.pivot = v
      · subst hv
        obtain ⟨α, ma, -⟩ := polar he h.pivot_ne h.left_orth h.left_ne
        obtain ⟨β, mb, -⟩ := polar he h.pivot_ne h.right_orth h.right_ne
        have pa : 0 < ‖x τ.left‖ := norm_pos_iff.2 h.left_ne
        have pb : 0 < ‖x τ.right‖ := norm_pos_iff.2 h.right_ne
        filter_upwards [sin_ae α, sin_ae β] with θ h1 h2 _
        exact ⟨by rw [ma]; exact mul_ne_zero (by positivity) h1, by rw [mb]; exact mul_ne_zero (by positivity) h2⟩
      · exact Filter.Eventually.of_forall fun θ h => absurd h hv
    filter_upwards [key, ih fun σ hσ => hT σ (by simp [hσ])] with θ h1 h2 σ hσ
    rcases List.mem_cons.1 hσ with rfl | h3
    · exact h1
    · exact h2 σ h3

/-- The arcs of one list, one loop. -/
theorem uses_integral {T : List (Turn V)} (hT : ∀ τ ∈ T, τ.OnLoop x) {v : V} {e : E × E} (he : IsFrame (x v) e.1 e.2) :
    IntervalIntegrable (fun θ => (uses T v (bits x e θ) : ℝ)) volume 0 (π / 2) ∧
    ∫ θ in (0 : ℝ)..π / 2, (uses T v (bits x e θ) : ℝ) = (T.map fun τ => if τ.pivot = v then τ.length x else 0).sum := by
  induction T with
  | nil => simp [uses]
  | cons τ T ih =>
    obtain ⟨i1, i2⟩ := ih fun σ hσ => hT σ (by simp [hσ])
    have h := hT τ (by simp)
    have e1 : ∀ θ, (uses (τ :: T) v (bits x e θ) : ℝ) =
        uses T v (bits x e θ) + if τ.pivot = v then (if τ.hit (bits x e θ) then (1 : ℝ) else 0) else 0 := by
      intro θ
      unfold uses
      rw [List.countP_cons]
      by_cases hv : τ.pivot = v <;> by_cases hh : τ.hit (bits x e θ) <;> simp [hv, hh]
    simp only [e1, List.map_cons, List.sum_cons]
    by_cases hv : τ.pivot = v
    · subst hv
      obtain ⟨j1, j2⟩ := arc_length he h.pivot_ne h.left_orth h.right_orth h.left_ne h.right_ne
      simp only [ite_true]
      change IntervalIntegrable (fun θ => if τ.hit (bits x e θ) then (1 : ℝ) else 0) volume 0 (π / 2) at j1
      change ∫ θ in (0 : ℝ)..π / 2, (if τ.hit (bits x e θ) then (1 : ℝ) else 0) = _ at j2
      refine ⟨i1.add j1, ?_⟩
      rw [intervalIntegral.integral_add i1 j1, i2, j2, add_comm]
    · simp only [hv, ite_false, add_zero, zero_add]
      exact ⟨i1, i2⟩

theorem sum_pivots {T : List (Turn V)} {P : Finset V} (hP : ∀ τ ∈ T, τ.pivot ∈ P) :
    ∑ v ∈ P, (T.map fun τ => if τ.pivot = v then τ.length x else 0).sum = lengths x T := by
  induction T with
  | nil => simp [lengths]
  | cons τ T ih =>
    simp only [List.map_cons, List.sum_cons, lengths]
    rw [Finset.sum_add_distrib, ih fun σ hσ => hP σ (by simp [hσ]), Finset.sum_ite_eq, ite_eq_left (hP τ (by simp))]; rfl

theorem load_integral {L : List (Entry V)} (hL : ∀ p ∈ L, ∀ τ ∈ p.turns, τ.OnLoop x) {v : V} {e : E × E} (he : IsFrame (x v) e.1 e.2) :
    IntervalIntegrable (fun θ => weightLoad L v (bits x e θ)) volume 0 (π / 2) ∧
    ∫ θ in (0 : ℝ)..π / 2, weightLoad L v (bits x e θ) =
      (L.map fun p => p.weight * (p.turns.map fun τ => if τ.pivot = v then τ.length x else 0).sum).sum := by
  induction L with
  | nil => simp [weightLoad]
  | cons p L ih =>
    obtain ⟨i1, i2⟩ := ih fun q hq => hL q (by simp [hq])
    obtain ⟨j1, j2⟩ := uses_integral (hL p (by simp)) he
    simp only [weightLoad, List.map_cons, List.sum_cons] at i1 i2 ⊢
    refine ⟨(j1.const_mul _).add i1, ?_⟩
    rw [intervalIntegral.integral_add (j1.const_mul _) i1, i2, intervalIntegral.integral_const_mul, j2]

/-- **The balance**: the weighted lengths of all arcs are the integrals of the loads over the loops. -/
theorem sum_length {L : List (Entry V)} {P : Finset V} (hL : ∀ p ∈ L, ∀ τ ∈ p.turns, τ.OnLoop x) (hP : ∀ p ∈ L, ∀ τ ∈ p.turns, τ.pivot ∈ P)
    {e : V → E × E} (he : ∀ v ∈ P, IsFrame (x v) (e v).1 (e v).2) :
    ∑ v ∈ P, ∫ θ in (0 : ℝ)..π / 2, weightLoad L v (bits x (e v) θ) = (L.map fun p => p.weight * lengths x p.turns).sum := by
  rw [Finset.sum_congr rfl fun v hv => (load_integral hL (he v hv)).2]
  clear he
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Finset.sum_add_distrib, ih (fun q hq => hL q (by simp [hq])) (fun q hq => hP q (by simp [hq])), ← Finset.mul_sum,
      sum_pivots (hP p (by simp))]

/-- `v` is on the loop: the marks of the entries at `v`. -/
def EntryMarks (L : List (Entry V)) (v a : V) : Prop := ∃ p ∈ L, ∃ τ ∈ p.turns, τ.pivot = v ∧ (a = τ.left ∨ a = τ.right)

/-- **The load is at most `D v`** at every frame of the loop of `v` in which no end of an arc is an axis. -/
def LoadAtMost (x : V → E) (L : List (Entry V)) (v : V) (D : ℝ) : Prop :=
  ∀ f g, IsFrame (x v) f g → (∀ a, EntryMarks L v a → mark f g (x a) ≠ 0) → weightLoad L v (fun a => bit f g (x a)) ≤ D

omit [DecidableEq V] in
theorem generic_ae {L : List (Entry V)} (hL : ∀ p ∈ L, ∀ τ ∈ p.turns, τ.OnLoop x) {v : V} {e : E × E} (he : IsFrame (x v) e.1 e.2) :
    ∀ᵐ θ ∂(volume : Measure ℝ), ∀ a, EntryMarks L v a → mark (fr e.1 e.2 θ).1 (fr e.1 e.2 θ).2 (x a) ≠ 0 := by
  have h := hit_ae (T := L.flatMap Entry.turns) (x := x) (by
    intro τ hτ; obtain ⟨p, hp, h⟩ := List.mem_flatMap.1 hτ; exact hL p hp τ h) he
  filter_upwards [h] with θ h
  rintro a ⟨p, hp, τ, hτ, hv, ha⟩
  have := h τ (List.mem_flatMap.2 ⟨p, hp, hτ⟩) hv
  rcases ha with rfl | rfl
  exacts [this.1, this.2]

theorem load_le {L : List (Entry V)} (hL : ∀ p ∈ L, ∀ τ ∈ p.turns, τ.OnLoop x) {v : V} {e : E × E} (he : IsFrame (x v) e.1 e.2) {D : ℝ}
    (hD : LoadAtMost x L v D) : ∫ θ in (0 : ℝ)..π / 2, weightLoad L v (bits x e θ) ≤ D * (π / 2) := by
  have h : ∫ θ in (0 : ℝ)..π / 2, weightLoad L v (bits x e θ) ≤ ∫ θ in (0 : ℝ)..π / 2, D := by
    refine intervalIntegral.integral_mono_ae (by positivity) (load_integral hL he).1 intervalIntegrable_const ?_
    filter_upwards [generic_ae hL he] with θ h
    exact hD _ _ (fr_isFrame he θ) h
  simpa [mul_comm] using h

omit [DecidableEq V] in
theorem exists_frames (x : V → E) : ∃ e : V → E × E, ∀ v, IsFrame (x v) (e v).1 (e v).2 := by
  have : ∀ v, ∃ e : E × E, IsFrame (x v) e.1 e.2 := fun v => by
    by_cases hv : x v = 0
    · obtain ⟨f, g, h⟩ := exists_isFrame (v := EuclideanSpace.single 0 1) (by simp)
      exact ⟨(f, g), h.f_unit, h.g_unit, by rw [hv, inner_zero_right], by rw [hv, inner_zero_right], h.orth⟩
    · obtain ⟨f, g, h⟩ := exists_isFrame hv; exact ⟨(f, g), h⟩
  choose e he using this
  exact ⟨e, he⟩

/-- The total length is at most the total capacity. -/
theorem lengths_le {L : List (Entry V)} {P : Finset V} (hL : ∀ p ∈ L, ∀ τ ∈ p.turns, τ.OnLoop x)
    (hP : ∀ p ∈ L, ∀ τ ∈ p.turns, τ.pivot ∈ P) {D : V → ℝ} (hD : ∀ v ∈ P, LoadAtMost x L v (D v)) :
    (L.map fun p => p.weight * lengths x p.turns).sum ≤ (∑ v ∈ P, D v) * (π / 2) := by
  obtain ⟨e, he⟩ := exists_frames x
  rw [← sum_length hL hP fun v _ => he v, Finset.sum_mul]
  exact Finset.sum_le_sum fun v hv => load_le hL (he v) (hD v hv)

/-- **The counting theorem for arbitrary charges**, not strict. -/
theorem counting_le {L : List (Entry V)} {P : Finset V} (hL : ∀ p ∈ L, ∀ τ ∈ p.turns, τ.OnLoop x)
    (hP : ∀ p ∈ L, ∀ τ ∈ p.turns, τ.pivot ∈ P) (hw : ∀ p ∈ L, 0 ≤ p.weight) (hc : ∀ p ∈ L, p.price * (π / 2) ≤ lengths x p.turns)
    {D : V → ℝ} (hD : ∀ v ∈ P, LoadAtMost x L v (D v)) : (L.map fun p => p.weight * p.price).sum ≤ ∑ v ∈ P, D v := by
  have h := lengths_le hL hP hD
  have h2 : (L.map fun p => p.weight * p.price).sum * (π / 2) ≤ (L.map fun p => p.weight * lengths x p.turns).sum := by
    rw [← List.sum_map_mul_right]
    exact List.sum_le_sum fun p hp => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hc p hp) (hw p hp)
  exact le_of_mul_le_mul_right (h2.trans h) (by positivity)

/-- **The counting theorem for arbitrary charges**, strict: one charge with positive weight and strict price is enough. -/
theorem counting_lt {L : List (Entry V)} {P : Finset V} (hL : ∀ p ∈ L, ∀ τ ∈ p.turns, τ.OnLoop x)
    (hP : ∀ p ∈ L, ∀ τ ∈ p.turns, τ.pivot ∈ P) (hw : ∀ p ∈ L, 0 ≤ p.weight) (hc : ∀ p ∈ L, p.price * (π / 2) ≤ lengths x p.turns)
    (hs : ∃ p ∈ L, 0 < p.weight ∧ p.price * (π / 2) < lengths x p.turns)
    {D : V → ℝ} (hD : ∀ v ∈ P, LoadAtMost x L v (D v)) : (L.map fun p => p.weight * p.price).sum < ∑ v ∈ P, D v := by
  have h := lengths_le hL hP hD
  have h2 : (L.map fun p => p.weight * p.price).sum * (π / 2) < (L.map fun p => p.weight * lengths x p.turns).sum := by
    rw [← List.sum_map_mul_right]
    refine List.sum_lt_sum _ _ (fun p hp => ?_) ?_
    · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hc p hp) (hw p hp)
    · obtain ⟨p, hp, h1, h3⟩ := hs
      exact ⟨p, hp, by rw [mul_assoc]; exact mul_lt_mul_of_pos_left h3 h1⟩
  exact lt_of_mul_lt_mul_right (h2.trans_le h) (by positivity)

end ArcCharges
