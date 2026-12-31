import FiveMoreRays.Data

/-! # The search in pieces

`search 3` is one walk over the first rays, each followed by a walk over the second rays.  The second walk is cut into
segments; each segment is one theorem of a file `Run*.lean`. -/

namespace FiveMoreRays.Machine

noncomputable section

/-- What the search checks at a state before it goes on. -/
def node (S : Sy) (O : List En) (T : St) : Bool := and (allPartners S T) (allR (app T.qs O) (last S T))

/-- The part of `walk` with the members `a, ..., a+c-1` of the list. -/
def seg (f : St → List En → Bool) (S : Sy) (T : St) (a c : Nat) (L : List En) : Bool :=
  List.rec (fun _ _ => true) (fun e es ih a c => Nat.rec
    (Nat.rec true (fun c _ => cond ((fun A : St => f A (app es (news S A))) (push S T e)) (ih 0 c) false) c)
    (fun a _ => ih a c) a) L a c

/-- The list without its first `i` members. -/
def dropE (i : Nat) (L : List En) : List En := Nat.rec L (fun _ ih => List.casesOn ih [] fun _ l => l) i
/-- The first member. -/
def headE (L : List En) : En := List.casesOn L ⟨0, 0, 0, 0, 0, 0⟩ fun a _ => a

/-- The state after the `i`-th first ray, and the list of the next ones. -/
def st1 (S : Sy) (T : St) (L : List En) (i : Nat) : St := push S T (headE (dropE i L))
def ls1 (S : Sy) (T : St) (L : List En) (i : Nat) : List En := app (dropE (Nat.succ i) L) (news S (st1 S T L i))

/-- One piece: the first ray is the `i`-th, the second one of the `c` rays from the `a`-th on. -/
def piece (S : Sy) (O : List En) (T : St) (L : List En) (i a c : Nat) : Bool :=
  seg (search S O 1) S (st1 S T L i) a c (ls1 S T L i)
/-- The checks after the first ray. -/
def head1 (S : Sy) (O : List En) (T : St) (L : List En) (i : Nat) : Bool := node S O (st1 S T L i)

theorem seg_nil (f : St → List En → Bool) (S : Sy) (T : St) (a c : Nat) : seg f S T a c [] = true := rfl
theorem seg_zero (f : St → List En → Bool) (S : Sy) (T : St) (e : En) (es : List En) : seg f S T 0 0 (e :: es) = true := rfl
theorem seg_cons (f : St → List En → Bool) (S : Sy) (T : St) (c : Nat) (e : En) (es : List En) :
    seg f S T 0 (c + 1) (e :: es) = cond (f (push S T e) (app es (news S (push S T e)))) (seg f S T 0 c es) false := rfl
theorem seg_succ (f : St → List En → Bool) (S : Sy) (T : St) (a c : Nat) (e : En) (es : List En) :
    seg f S T (a + 1) c (e :: es) = seg f S T a c es := rfl
theorem walk_cons (f : St → List En → Bool) (S : Sy) (T : St) (e : En) (es : List En) :
    walk f S T (e :: es) = cond (f (push S T e) (app es (news S (push S T e)))) (walk f S T es) false := rfl

/-- The segments make up the walk. -/
theorem walk_of_seg {f : St → List En → Bool} {S : Sy} {T : St} : ∀ {L : List En},
    (∀ j < L.length, ∃ a c, a ≤ j ∧ j < a + c ∧ seg f S T a c L = true) → walk f S T L = true := by
  have one : ∀ (L : List En) (a c j : Nat) (hj : j < L.length), a ≤ j → j < a + c → seg f S T a c L = true →
      f (push S T L[j]) (app (L.drop (j + 1)) (news S (push S T L[j]))) = true := by
    intro L
    induction L with
    | nil => intro a c j hj; exact absurd hj (by simp)
    | cons e es ih =>
      intro a c j hj h1 h2 h
      cases a with
      | succ a =>
        rw [seg_succ] at h
        cases j with
        | zero => omega
        | succ j => simpa using ih a c j (by simpa using hj) (by omega) (by omega) h
      | zero =>
        cases c with
        | zero => omega
        | succ c =>
          rw [seg_cons] at h
          cases hf : f (push S T e) (app es (news S (push S T e))) with
          | false => rw [hf] at h; exact absurd h (by simp)
          | true =>
            rw [hf] at h
            cases j with
            | zero => simpa using hf
            | succ j => simpa using ih 0 c j (by simpa using hj) (by omega) (by omega) h
  have all : ∀ L : List En, (∀ j, ∀ hj : j < L.length,
      f (push S T L[j]) (app (L.drop (j + 1)) (news S (push S T L[j]))) = true) → walk f S T L = true := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons e es ih =>
      intro h
      rw [walk_cons, show f (push S T e) (app es (news S (push S T e))) = true from h 0 (by simp)]
      exact ih fun j hj => h (j + 1) (by simpa using hj)
  intro L h
  refine all L fun j hj => ?_
  obtain ⟨a, c, h1, h2, h3⟩ := h j hj
  exact one L a c j hj h1 h2 h3

theorem dropE_eq (i : Nat) (L : List En) : dropE i L = L.drop i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change List.casesOn (motive := fun _ => List En) (dropE i L) [] (fun _ l => l) = _
    rw [ih, ← List.tail_drop]
    cases L.drop i <;> rfl

/-- The whole search from the pieces. -/
theorem search_of_pieces {S : Sy} {O : List En} {T : St} {L : List En} (h0 : node S O T = true)
    (h1 : ∀ i < L.length, head1 S O T L i = true)
    (h2 : ∀ i < L.length, ∀ j < (ls1 S T L i).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece S O T L i a c = true) :
    search S O 3 T L = true := by
  have key : ∀ d (T : St) (L : List En), node S O T = true → walk (search S O d) S T L = true →
      search S O (d + 1) T L = true := by
    intro d T L a b
    change and (allPartners S T) (and (allR (app T.qs O) (last S T)) (walk (search S O d) S T L)) = true
    simp only [node, Bool.and_eq_true] at a
    simp [a.1, a.2, b]
  refine key 2 T L h0 (walk_of_seg fun i hi => ⟨i, 1, Nat.le_refl _, by omega, ?_⟩)
  have : ∀ (L : List En) (i : Nat) (hi : i < L.length), search S O 2 (push S T L[i])
      (app (L.drop (i + 1)) (news S (push S T L[i]))) = true → seg (search S O 2) S T i 1 L = true := by
    intro L
    induction L with
    | nil => intro i hi; exact absurd hi (by simp)
    | cons e es ih =>
      intro i hi h
      cases i with
      | zero => rw [seg_cons]; simp only [List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero] at h; rw [h]; cases es <;> rfl
      | succ i => rw [seg_succ]; exact ih i (by simpa using hi) (by simpa using h)
  have e1 : headE (dropE i L) = L[i] := by
    rw [dropE_eq, List.drop_eq_getElem_cons hi]; rfl
  have e2 : dropE (Nat.succ i) L = L.drop (i + 1) := dropE_eq _ _
  refine this L i hi (key 1 _ _ ?_ ?_)
  · have := h1 i hi; rwa [head1, st1, e1] at this
  · have := h2 i hi
    simp only [piece, ls1, st1, e1, e2] at this
    exact walk_of_seg this

end

end FiveMoreRays.Machine
