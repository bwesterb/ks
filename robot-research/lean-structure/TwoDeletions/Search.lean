import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# The two searches, and why their answers are right

Sets of vertices `0, …, n-1` are numbers (bit `v` is set if `v` is in the set); `nb v` is the set of neighbours of `v`.  A search is a list of the vertices (or bases) at which it branches, in the order of
visiting; the checker follows it and returns the unused end of the list, or `none`.  Nothing is trusted about the list.
`run_sound`: no colouring of the part `S` in three colours after deleting vertices of `S` of total weight at most `bud`; `ks_sound`: no KS colouring.
-/

namespace TwoDeletions

/-- Follow a branch, unless it is closed. -/
def branch (open_ : Bool) (r : List ℕ → Option (List ℕ)) (s : List ℕ) : Option (List ℕ) := if open_ then r s else some s

/-- The three-colour search: `A B C` the classes, `D` the deleted vertices, `bud` the weight that may still be deleted.  A new colour is opened only after the earlier ones. -/
def run (n S : ℕ) (nb wt : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _, _, _, _ => none
  | _ + 1, _, _, _, _, _, [] => none
  | k + 1, A, B, C, D, bud, v :: s =>
    if v < n && S.testBit v && !D.testBit v then
      (branch (nb v &&& A == 0) (run n S nb wt k (A ||| 1 <<< v) B C D bud) s).bind fun s =>
      (branch (nb v &&& B == 0 && !(A == 0 && B == 0)) (run n S nb wt k A (B ||| 1 <<< v) C D bud) s).bind fun s =>
      (branch (nb v &&& C == 0 && !(B == 0 && C == 0)) (run n S nb wt k A B (C ||| 1 <<< v) D bud) s).bind fun s =>
      branch (Nat.ble (wt v) bud) (run n S nb wt k A B C (D ||| 1 <<< v) (bud - wt v)) s
    else none

/-- `f` is a colouring of `S`; the colour 3 means "deleted". -/
def Sol (S : ℕ) (nb : ℕ → ℕ) (f : ℕ → Fin 4) : Prop := ∀ v w, S.testBit v → S.testBit w → (nb v).testBit w → f v = f w → f v = 3

/-- The weight deleted by `f` outside `D`. -/
def rest (n S : ℕ) (wt : ℕ → ℕ) (D : ℕ) (f : ℕ → Fin 4) : ℕ := ∑ v ∈ (Finset.range n).filter fun v => S.testBit v ∧ f v = 3 ∧ D.testBit v = false, wt v

/-- `f` extends the state of the search. -/
structure Fits (n S : ℕ) (wt : ℕ → ℕ) (A B C D bud : ℕ) (f : ℕ → Fin 4) : Prop where
  a : ∀ v, A.testBit v → S.testBit v ∧ f v = 0
  b : ∀ v, B.testBit v → S.testBit v ∧ f v = 1
  c : ∀ v, C.testBit v → S.testBit v ∧ f v = 2
  d : rest n S wt D f ≤ bud

theorem bit_or {A v w : ℕ} : (A ||| 1 <<< v).testBit w = true ↔ A.testBit w = true ∨ w = v := by
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm (a := v)]

theorem common {x y : ℕ} (h : (x &&& y == 0) = false) : ∃ w, x.testBit w ∧ y.testBit w := by
  by_contra hn
  push Not at hn
  have : x &&& y = 0 := Nat.zero_of_testBit_eq_false fun i => by
    rw [Nat.testBit_and]; have := hn i
    cases h1 : x.testBit i <;> cases h2 : y.testBit i <;> simp_all
  simp [this] at h

theorem branch_some {o : Bool} {r : List ℕ → Option (List ℕ)} {s s' : List ℕ} (h : branch o r s = some s') (ho : o = true) : r s = some s' := by subst ho; exact h

/-- Exchanging two colours. -/
theorem Sol.swap {S : ℕ} {nb : ℕ → ℕ} {f : ℕ → Fin 4} (h : Sol S nb f) (σ : Equiv.Perm (Fin 4)) (h3 : σ 3 = 3) : Sol S nb (σ ∘ f) := fun v w hv hw a e => by
  have := h v w hv hw a (σ.injective e)
  change σ (f v) = 3; rw [this, h3]

theorem rest_swap {n S : ℕ} {wt : ℕ → ℕ} {D : ℕ} {f : ℕ → Fin 4} (σ : Equiv.Perm (Fin 4)) (h3 : σ 3 = 3) : rest n S wt D (σ ∘ f) = rest n S wt D f := by
  unfold rest; congr 1; ext v
  have : σ (f v) = 3 ↔ f v = 3 := ⟨fun h => σ.injective (h.trans h3.symm), fun h => by rw [h, h3]⟩
  simp only [Finset.mem_filter, Function.comp, this]

/-- **The search is right**: if it ends, no colouring extends the state. -/
theorem run_sound {n S : ℕ} {nb wt : ℕ → ℕ} : ∀ k A B C D bud s s', run n S nb wt k A B C D bud s = some s' → ∀ f, Sol S nb f → ¬Fits n S wt A B C D bud f := by
  intro k
  induction k with
  | zero => intro A B C D bud s s' h; simp [run] at h
  | succ k ih =>
    intro A B C D bud s s' h
    cases s with
    | nil => simp [run] at h
    | cons v s =>
      rw [run] at h
      split at h
      swap
      · cases h
      rename_i hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hv
      obtain ⟨⟨vn, vS⟩, vD⟩ := hv
      obtain ⟨s1, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨s2, h2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨s3, h3, h4⟩ := Option.bind_eq_some_iff.1 h
      -- a colour that a neighbour has
      have hit : ∀ {f : ℕ → Fin 4} {X : ℕ} {i : Fin 4}, i ≠ 3 → Sol S nb f → (∀ w, X.testBit w → S.testBit w ∧ f w = i) → f v = i → (nb v &&& X == 0) = true := fun {f X i} i3 hf hX e => by
        by_contra hn
        obtain ⟨w, h1, h2⟩ := common (by simpa using hn : (nb v &&& X == 0) = false)
        exact i3 (e ▸ hf v w vS (hX w h2).1 h1 (e.trans (hX w h2).2.symm))
      have add : ∀ {f : ℕ → Fin 4} {X : ℕ} {i : Fin 4}, (∀ w, X.testBit w → S.testBit w ∧ f w = i) → f v = i → ∀ w, (X ||| 1 <<< v).testBit w → S.testBit w ∧ f w = i := fun {f X i} hX e w hw => by
        rcases bit_or.1 hw with hw | rfl
        exacts [hX w hw, ⟨vS, e⟩]
      have none : ∀ {X : ℕ} {P : ℕ → Prop}, X = 0 → ∀ w, X.testBit w → P w := fun {X P} e w hw => by rw [e, Nat.zero_testBit] at hw; cases hw
      have c0 : ∀ f, Sol S nb f → Fits n S wt A B C D bud f → f v ≠ 0 := fun f hf F e =>
        ih _ _ _ _ _ _ _ (branch_some h1 (hit (by decide) hf F.a e)) f hf ⟨add F.a e, F.b, F.c, F.d⟩
      have c1 : ∀ f, Sol S nb f → Fits n S wt A B C D bud f → f v ≠ 1 := fun f hf F e => by
        by_cases z : (A == 0 && B == 0) = true
        · simp only [Bool.and_eq_true, beq_iff_eq] at z
          refine c0 (Equiv.swap 0 1 ∘ f) (hf.swap _ (by decide)) ⟨none z.1, none z.2, fun w hw => ⟨(F.c w hw).1, ?_⟩, (rest_swap _ (by decide)).le.trans F.d⟩ ?_
          · change Equiv.swap 0 1 (f w) = 2; rw [(F.c w hw).2]; decide
          · change Equiv.swap 0 1 (f v) = 0; rw [e]; decide
        · exact ih _ _ _ _ _ _ _ (branch_some h2 (by rw [hit (by decide) hf F.b e]; simpa [imp_iff_not_or] using z)) f hf ⟨F.a, add F.b e, F.c, F.d⟩
      have c2 : ∀ f, Sol S nb f → Fits n S wt A B C D bud f → f v ≠ 2 := fun f hf F e => by
        by_cases z : (B == 0 && C == 0) = true
        · simp only [Bool.and_eq_true, beq_iff_eq] at z
          refine c1 (Equiv.swap 1 2 ∘ f) (hf.swap _ (by decide)) ⟨fun w hw => ⟨(F.a w hw).1, ?_⟩, none z.1, none z.2, (rest_swap _ (by decide)).le.trans F.d⟩ ?_
          · change Equiv.swap 1 2 (f w) = 0; rw [(F.a w hw).2]; decide
          · change Equiv.swap 1 2 (f v) = 1; rw [e]; decide
        · exact ih _ _ _ _ _ _ _ (branch_some h3 (by rw [hit (by decide) hf F.c e]; simpa [imp_iff_not_or] using z)) f hf ⟨F.a, F.b, add F.c e, F.d⟩
      intro f hf F
      have e : f v = 3 := by have := c0 f hf F; have := c1 f hf F; have := c2 f hf F; omega
      have r : rest n S wt D f = wt v + rest n S wt (D ||| 1 <<< v) f := by
        unfold rest
        rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 vn, vS, e, vD⟩)]
        congr 2; ext w
        have := bit_or (A := D) (v := v) (w := w)
        simp only [Finset.mem_erase, Finset.mem_filter, ← Bool.not_eq_true, this]; tauto
      have d := F.d
      rw [r] at d
      exact ih _ _ _ _ _ _ _ (branch_some h4 (by rw [Nat.ble_eq]; omega)) f hf ⟨F.a, F.b, F.c, by omega⟩

/-- The search for a KS colouring: `ban` the rays with the value zero; at each step the rays of one base are tried. -/
def ks (nb : ℕ → ℕ) (bs : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | k + 1, ban, j :: s =>
    match bs[j]? with
    | none => none
    | some (a, b, c) =>
      (branch (!ban.testBit a) (ks nb bs k (ban ||| nb a)) s).bind fun s =>
      (branch (!ban.testBit b) (ks nb bs k (ban ||| nb b)) s).bind fun s =>
      branch (!ban.testBit c) (ks nb bs k (ban ||| nb c)) s

/-- **The KS search is right.** -/
theorem ks_sound {nb : ℕ → ℕ} {bs : List (ℕ × ℕ × ℕ)} {o : ℕ → Prop} (hi : ∀ v w, o v → o w → ¬(nb v).testBit w) (hb : ∀ t ∈ bs, o t.1 ∨ o t.2.1 ∨ o t.2.2) :
    ∀ k ban s s', ks nb bs k ban s = some s' → ¬∀ v, ban.testBit v → ¬o v := by
  intro k
  induction k with
  | zero => intro ban s s' h; simp [ks] at h
  | succ k ih =>
    intro ban s s' h F
    cases s with
    | nil => simp [ks] at h
    | cons j s =>
      rw [ks] at h
      split at h
      · cases h
      rename_i a b c hj
      obtain ⟨s1, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨s2, h2, h3⟩ := Option.bind_eq_some_iff.1 h
      have go : ∀ {v s s'}, branch (!ban.testBit v) (ks nb bs k (ban ||| nb v)) s = some s' → ¬o v := fun {v s s'} h hv => by
        refine ih _ _ _ (branch_some h (by have := fun q => F v q hv; simpa using this)) fun w hw ow => ?_
        rw [Nat.testBit_or, Bool.or_eq_true] at hw
        rcases hw with hw | hw
        exacts [F w hw ow, hi v w hv ow hw]
      rcases hb _ (List.mem_of_getElem? hj) with k | k | k
      exacts [go h1 k, go h2 k, go h3 k]

end TwoDeletions
