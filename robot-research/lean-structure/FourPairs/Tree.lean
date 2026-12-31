import FourPairs.Nogood

/-!
# The branching: every choice of one slot in each context needs a right angle
-/

namespace FourPairs

/-- A refutation.  The state is a list of right angles that occur, and possibly a list of which one occurs.
`leaf n`: the state contains the excluded set number `n`.  `row g t`: `g` is a choice of one slot in each context; one of its possible right angles occurs.
`opt s t`: the first of these occurs (go on with `s`), or one of the others (`t`).  `stop`: none is left. -/
inductive Tree
  | leaf (n : ℕ)
  | row (g : List ℕ) (t : Tree)
  | opt (s t : Tree)
  | stop

/-- In one context. -/
def together (L : List (List ℕ)) (a b : ℕ) : Bool := L.any fun t => t.contains a && t.contains b

/-- `e` and `f` are different, and join the same two contexts. -/
def clash (L : List (List ℕ)) (e f : ℕ × ℕ) : Bool :=
  !together L e.1 e.2 && ((together L e.1 f.1 && together L e.2 f.2 && !(e.1 == f.1 && e.2 == f.2)) ||
    (together L e.1 f.2 && together L e.2 f.1 && !(e.1 == f.2 && e.2 == f.1)))

def allPairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: l => l.map (fun b => (a, b)) ++ allPairs l

/-- Slots with the same residue have the same parity: then a ray is left in every inner pair. -/
def parity (g : List ℕ) : Bool := (allPairs g).all fun e => e.1 / 4 != e.2 / 4 || e.1 % 2 == e.2 % 2

/-- `g` takes one slot in each context. -/
def isRow : List (List ℕ) → List ℕ → Bool
  | [], [] => true
  | t :: L, a :: g => t.contains a && isRow L g
  | _, _ => false

def Tree.check (L : List (List ℕ)) (N : List NG) : Tree → List (ℕ × ℕ) → Option (List (ℕ × ℕ)) → Bool
  | .leaf n, st, _ => match N[n]? with
    | some g => g.es.all fun e => inE st e.1 e.2
    | none => false
  | .row g t, st, _ => isRow L g && parity g && t.check L N st (some ((allPairs g).filter fun e => poss e.1 e.2 && !st.any (clash L e)))
  | .opt s t, st, some (e :: l) => s.check L N (e :: st) none && t.check L N st (some l)
  | .opt _ _, _, _ => false
  | .stop, _, some [] => true
  | .stop, _, _ => false

variable {L : List (List ℕ)} {N : List NG} {H : ℕ → ℕ → Prop}

/-- What is known of the right angles `H` for the contexts `L`. -/
structure Setting (L : List (List ℕ)) (H : ℕ → ℕ → Prop) : Prop where
  symm : ∀ a b, H a b → H b a
  poss : ∀ a b, H a b → poss a b = true
  /-- at most one right angle between two contexts -/
  one : ∀ a b a' b', H a b → H a' b' → together L a a' = true → together L b b' = true → together L a b = false → a = a' ∧ b = b'
  /-- every choice whose slots leave a ray in each inner pair contains a right angle -/
  row : ∀ g, isRow L g = true → parity g = true → ∃ e ∈ allPairs g, H e.1 e.2

theorem Tree.sound (S : Setting L H) (hN : ∀ g ∈ N, ¬∀ e ∈ g.es, H e.1 e.2) : ∀ (t : Tree) (st : List (ℕ × ℕ)) (p : Option (List (ℕ × ℕ))),
    t.check L N st p = true → (∀ e ∈ st, H e.1 e.2) → ¬∀ l, p = some l → ∃ e ∈ l, H e.1 e.2
  | .leaf n, st, p, h, hs, _ => by
    rw [Tree.check] at h
    cases k : N[n]? with
    | none => simp [k] at h
    | some g =>
      simp only [k, List.all_eq_true, inE, Bool.or_eq_true, List.contains_iff_mem] at h
      exact hN g (List.mem_of_getElem? k) fun e he => (h e he).elim (fun j => hs _ j) fun j => S.symm _ _ (hs _ j)
  | .row g t, st, p, h, hs, _ => by
    simp only [Tree.check, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine Tree.sound S hN t _ _ h3 hs fun l hl => ?_
    obtain ⟨e, he, k⟩ := S.row g h1 h2
    injection hl with hl
    subst hl
    refine ⟨e, List.mem_filter.2 ⟨he, ?_⟩, k⟩
    rw [S.poss _ _ k, Bool.true_and, Bool.not_eq_true', List.any_eq_false]
    intro f hf c
    have kf := hs f hf
    simp only [clash, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at c
    obtain ⟨c0, ⟨⟨c1, c2⟩, c3⟩ | ⟨⟨c1, c2⟩, c3⟩⟩ := c
    · obtain ⟨h1, h2⟩ := S.one _ _ _ _ k kf c1 c2 c0
      rcases c3 with c3 | c3 <;> exact c3 (by assumption)
    · obtain ⟨h1, h2⟩ := S.one _ _ _ _ k (S.symm _ _ kf) c1 c2 c0
      rcases c3 with c3 | c3 <;> exact c3 (by assumption)
  | .opt s t, st, none, h, _, _ => by simp [Tree.check] at h
  | .opt s t, st, some [], h, _, _ => by simp [Tree.check] at h
  | .opt s t, st, some (e :: l), h, hs, hp => by
    simp only [Tree.check, Bool.and_eq_true] at h
    obtain ⟨f, hf, k⟩ := hp _ rfl
    rcases List.mem_cons.1 hf with rfl | hf
    · exact Tree.sound S hN s _ _ h.1 (fun e he => by rcases List.mem_cons.1 he with rfl | he; exacts [k, hs e he]) fun l hl => by simp at hl
    · exact Tree.sound S hN t _ _ h.2 hs fun l' hl => by injection hl with hl; exact ⟨f, hl ▸ hf, k⟩
  | .stop, st, none, h, _, _ => by simp [Tree.check] at h
  | .stop, st, some (e :: l), h, _, _ => by simp [Tree.check] at h
  | .stop, st, some [], _, _, hp => by obtain ⟨e, he, -⟩ := hp _ rfl; simp at he

/-- **A checked refutation**: the contexts `L`, the excluded sets `N` with their certificates, and the tree. -/
theorem refute {t : Tree} {M r : ℕ → ℝ} (S : Setting L H) (h : Weighted M r H) (h0 : M 0 = 0) (h1 : M 0 < M 1) (h2 : M 1 < M 2) (h3 : M 2 < M 3)
    (hL : ∀ a b, known L a b = true → H a b) (hN : N.all (NG.ok L) = true) (ht : t.check L N [] none = true) : False :=
  Tree.sound S (fun g hg => NG.sound h h0 h1 h2 h3 hL (List.all_eq_true.1 hN g hg)) t [] none ht (fun _ he => by simp at he) fun l hl => by simp at hl

end FourPairs
