import SignedOrders.Octants

/-!
# The checker is sound

READ THIS.  `Holds`: the meaning of a fact.  `step_sound`: each accepted step gives a true fact from true facts.  `sound`: no solution if the checker accepts.
-/

open scoped InnerProductSpace
open TriangleRules

namespace SignedOrders

variable {n : ℕ} {b : Frame} {x : Fin n → E} {P : Problem n}

/-- `<` or `=`. -/
def Rel (s : Bool) (p q : ℝ) : Prop := if s then p < q else p = q

theorem Rel.le {s : Bool} {p q : ℝ} (h : Rel s p q) : p ≤ q := by cases s <;> simp only [Rel, ite_true, ite_false, Bool.false_eq_true] at h <;> linarith
theorem Rel.of {s : Bool} {p q : ℝ} (h : p ≤ q) (k : p = q ↔ s = false) : Rel s p q := by
  cases s
  · exact k.2 rfl
  · exact lt_of_le_of_ne h fun e => absurd (k.1 e) (by decide)
theorem Rel.eq_iff {s : Bool} {p q : ℝ} (h : Rel s p q) : p = q ↔ s = false := by
  cases s
  · exact ⟨fun _ => rfl, fun _ => h⟩
  · exact ⟨fun e => absurd h (by simp [Rel, e]), fun k => absurd k (by decide)⟩

/-- The value of a signed ray. -/
noncomputable def val (b : Frame) (x : Fin n → E) (a : Fin 3) (p : Var n) : ℝ := lv b a (x p.1) p.2

/-- **The meaning of a fact.** -/
def Holds (b : Frame) (x : Fin n → E) : Fact n → Prop
  | .cmp a s p q => Rel s (val b x a p) (val b x a q)
  | .sum i s e f => Pair b i (x e.1) (x e.2) ∧ Pair b i (x f.1) (x f.2) ∧ Rel s (Q b i i (x e.1) (x e.2)) (Q b i i (x f.1) (x f.2))

/-- The rays solve the problem. -/
structure Sol (b : Frame) (x : Fin n → E) (P : Problem n) : Prop where
  oct : ∀ v, InOctant b (x v) (P.oct v)
  edge : ∀ e ∈ P.edges, ⟪x e.1, x e.2⟫_ℝ = 0
  rel : ∀ r ∈ P.rels, vv b r.1 (x r.2.1) = vv b r.1 (x r.2.2)

theorem Sol.pair (h : Sol b x P) {e : Fin n × Fin n} (he : e ∈ P.edges) {i : Fin 3} (k : excOf (P.oct e.1) (P.oct e.2) = some i) : Pair b i (x e.1) (x e.2) :=
  ⟨(h.oct _).interior, (h.oct _).interior, h.edge e he, exc_of (h.oct _) (h.oct _) (excOf_spec k)⟩

theorem Pair.symm {i : Fin 3} {v w : E} (h : Pair b i v w) : Pair b i w v :=
  ⟨h.right, h.left, by rw [real_inner_comm]; exact h.perp, by have := h.exc; simp only [Exc] at this ⊢; constructor <;> [have := this.1; have := this.2] <;> linarith⟩

/-- A pair with a chosen end first. -/
theorem pick_pair {i : Fin 3} {e : Fin n × Fin n} (h : Pair b i (x e.1) (x e.2)) (u : Bool) : Pair b i (x (pick e u)) (x (pick e !u)) := by
  cases u
  · exact h
  · exact h.symm
theorem pick_Q (i a : Fin 3) (e : Fin n × Fin n) (u : Bool) : Q b i a (x (pick e u)) (x (pick e !u)) = Q b i a (x e.1) (x e.2) := by
  cases u
  · rfl
  · change Q b i a (x e.2) (x e.1) = _; simp only [Q]; split_ifs <;> ring

theorem val_flip (a : Fin 3) (p : Var n) : val b x a (flip p) = -val b x a p := lv_flip b a _ _

theorem third (a a' : Fin 3) (h : a ≠ a') : -(a + a') ≠ a ∧ -(a + a') ≠ a' := by revert a a'; decide

/-- **Each accepted step is true.** -/
theorem step_sound (h : Sol b x P) {F : List (Fact n)} (hF : ∀ f ∈ F, Holds b x f) {s : Step n} {f : Fact n} (r : s.run P F = some f) : Holds b x f := by
  have get : ∀ {g : ℕ} {f : Fact n}, F[g]? = some f → Holds b x f := fun {g f} k => hF f (List.mem_of_getElem? k)
  cases s with
  | edge e k =>
    simp only [Step.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at r
    obtain ⟨e, he, i, hi, r⟩ := r
    have p := rule1 b i _ _ (h.pair (List.mem_of_getElem? he) hi)
    cases k
    · simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at r
      subst r; simpa [Holds, Rel, val, lv] using p.1
    · simp only [ite_true, Option.some.injEq] at r
      subst r; simpa [Holds, Rel, val, lv] using p.2
  | rel r' =>
    simp only [Step.run, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at r
    obtain ⟨q, hq, r⟩ := r
    have p := (rule2 b q.1 _ _ _ _ (h.oct q.2.1) (h.oct q.2.2)).1 (h.rel q (List.mem_of_getElem? hq))
    subst r
    simp only [Holds, Rel, val, lv, Bool.false_eq_true, ite_false]
    rw [p]
    by_cases c : (P.oct q.2.1).val ^^^ (P.oct q.2.2).val = 0 ∨ (P.oct q.2.1).val ^^^ (P.oct q.2.2).val = q.1.val + 1
    · rw [ite_eq_left c, ite_eq_right (by simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]; tauto)]
    · rw [ite_eq_right c, ite_eq_left (by simpa using c)]
  | refl a p =>
    simp only [Step.run, Option.some.injEq] at r
    subst r; simp [Holds, Rel]
  | symm g =>
    simp only [Step.run] at r
    split at r
    · rename_i a p q e
      simp only [Option.some.injEq] at r; subst r
      have := get e; simp only [Holds, Rel, Bool.false_eq_true, ite_false] at this ⊢; exact this.symm
    · exact absurd r (by simp)
  | neg g =>
    simp only [Step.run] at r
    split at r
    · rename_i a s p q e
      simp only [Option.some.injEq] at r; subst r
      have := get e; simp only [Holds, val_flip] at this ⊢
      cases s <;> simp only [Rel, ite_true, ite_false, Bool.false_eq_true] at this ⊢ <;> linarith
    · exact absurd r (by simp)
  | trans g g' =>
    simp only [Step.run] at r
    split at r
    · rename_i a s p q a' s' p' q' e e'
      split_ifs at r with c
      obtain ⟨rfl, rfl⟩ := c
      simp only [Option.some.injEq] at r; subst r
      have k := get e; have k' := get e'
      simp only [Holds] at k k' ⊢
      cases s <;> cases s' <;> simp only [Rel, ite_true, ite_false, Bool.false_eq_true, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or] at k k' ⊢ <;> linarith
    · exact absurd r (by simp)
  | zero g g' =>
    simp only [Step.run] at r
    split at r
    · rename_i a s p q a' s' p' q' e e'
      split_ifs at r with c
      obtain ⟨ne, rfl, rfl⟩ := c
      simp only [Option.some.injEq] at r; subst r
      have k := get e; have k' := get e'
      have t := third a a' ne
      have z := lv_zero (h.oct p.1).interior p.2 ne t.1 t.2; have z' := lv_zero (h.oct q.1).interior q.2 ne t.1 t.2
      simp only [Holds, val] at k k' ⊢
      cases s <;> cases s' <;> simp only [Rel, ite_true, ite_false, Bool.false_eq_true, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or] at k k' ⊢ <;> linarith
    · exact absurd r (by simp)
  | sums e f' u w g g' =>
    simp only [Step.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at r
    obtain ⟨e, he, f', hf, i, hi, i', hi', r⟩ := r
    split at r
    · rename_i a s p q a' s' p' q' k k'
      split_ifs at r with c
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := c
      simp only [Option.some.injEq] at r; subst r
      have k := get k; have k' := get k'
      have pe := h.pair (List.mem_of_getElem? he) hi; have pf := h.pair (List.mem_of_getElem? hf) hi'
      simp only [Holds, val] at k k'
      have o := rule4 b i a _ _ _ _ (pick_pair pe u) (pick_pair pf w) k.le k'.le i
      rw [pick_Q, pick_Q, k.eq_iff, k'.eq_iff] at o
      exact ⟨pe, pf, Rel.of o.1 (by rw [o.2]; cases s <;> cases s' <;> simp)⟩
    · exact absurd r (by simp)
  | back s u w g =>
    simp only [Step.run] at r
    split at r
    · rename_i i t e f' a s p q k k'
      obtain ⟨pe, pf, k⟩ := get k; have k' := get k'
      have o := rule5 b i a i _ _ _ _ (pick_pair pe u) (pick_pair pf w)
      rw [pick_Q, pick_Q] at o
      split_ifs at r with c c'
      · obtain ⟨rfl, rfl, ts⟩ := c
        simp only [Option.some.injEq] at r; subst r
        simp only [Holds, val] at k' ⊢
        cases t
        · simp only [Bool.false_or] at ts; subst ts
          have o' := rule5 b i a i _ _ _ _ (pick_pair pf w) (pick_pair pe u)
          rw [pick_Q, pick_Q] at o'
          exact (o'.2 (Eq.symm k)).1.1 k'
        · exact o.1 k k'.le
      · obtain ⟨rfl, rfl, ts⟩ := c'
        simp only [Option.some.injEq] at r; subst r
        have t0 : t = false := by simpa using ts
        subst t0
        have o := o.2 k
        simp only [Holds, val] at k' ⊢
        cases s
        · exact (o.2.1 k').symm
        · exact o.1.1 k'
    · exact absurd r (by simp)

theorem runAll_sound (h : Sol b x P) : ∀ (ss : List (Step n)) {F G : List (Fact n)}, (∀ f ∈ F, Holds b x f) → runAll P ss F = some G → ∀ f ∈ G, Holds b x f
  | [], F, G, hF, r => by simp only [runAll, Option.some.injEq] at r; exact r ▸ hF
  | s :: ss, F, G, hF, r => by
    rw [runAll] at r
    split at r
    · rename_i f e
      refine runAll_sound h ss (fun g hg => ?_) r
      rcases List.mem_append.1 hg with hg | hg
      · exact hF g hg
      · rw [List.mem_singleton.1 hg]; exact step_sound h hF e
    · exact absurd r (by simp)

/-- **The end is a contradiction.** -/
theorem end_sound (h : Sol b x P) {F : List (Fact n)} (hF : ∀ f ∈ F, Holds b x f) {z : End} (r : z.ok P F = true) : False := by
  have get : ∀ {g : ℕ} {f : Fact n}, F[g]? = some f → Holds b x f := fun {g f} k => hF f (List.mem_of_getElem? k)
  cases z with
  | less g =>
    simp only [End.ok] at r
    split at r
    · rename_i a p q e
      have pq : p = q := by simpa using r
      have := get e; rw [pq] at this; simp [Holds, Rel] at this
    · exact absurd r (by simp)
  | sums g g' =>
    simp only [End.ok] at r
    split at r
    · rename_i i e f i' s e' f' k k'
      obtain ⟨rfl, rfl, rfl⟩ : i = i' ∧ e = f' ∧ f = e' := by simpa using r
      have a := (get k).2.2; have c := (get k').2.2.le
      exact absurd a (not_lt.2 c)
    · exact absurd r (by simp)
  | octant e =>
    simp only [End.ok] at r
    split at r
    · rename_i e he
      have c : P.oct e.1 = P.oct e.2 := by simpa using r
      exact not_perp (h.oct e.1) (c ▸ h.oct e.2) (h.edge e (List.mem_of_getElem? he))
    · exact absurd r (by simp)

/-- **Soundness of the checker.** -/
theorem sound : Sound := fun n P steps z r => by
  rintro ⟨b, x, h1, h2, h3⟩
  rw [check] at r
  split at r
  · rename_i F e
    exact end_sound ⟨h1, h2, h3⟩ (runAll_sound ⟨h1, h2, h3⟩ steps (by simp) e) r
  · exact absurd r (by simp)

end SignedOrders
