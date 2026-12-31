import CoveredGraphs.Sound

/-! # The same checker written for the kernel

The functions of `Statement.lean` once more with the bare operations `Nat.add`, `Nat.lor`, … and recursors, which the kernel evaluates several times faster; each is proved equal to the readable one. -/

namespace CoveredGraphs.Fast

/-- `List.foldr` by the recursor. -/
@[reducible] noncomputable def fr {α β : Type} (f : α → β → β) (z : β) (l : List α) : β := List.rec z (fun a _ ih => f a ih) l
theorem fr_eq {α β : Type} (f : α → β → β) (z : β) (l : List α) : fr f z l = l.foldr f z := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (f a) ih

noncomputable def tb (c k : ℕ) : Bool := Bool.not (Nat.beq (Nat.land (nat_lit 1) (Nat.shiftRight c k)) (nat_lit 0))
theorem beq_eq' (a b : ℕ) : Nat.beq a b = (a == b) := by rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq]
theorem tb_eq (c k : ℕ) : tb c k = c.testBit k := by unfold tb Nat.testBit; rw [beq_eq']; rfl

noncomputable def dig (P a : ℕ) : ℕ := Nat.mod (Nat.shiftRight P (Nat.mul (nat_lit 4) a)) (nat_lit 16)
theorem dig_eq (P a : ℕ) : dig P a = CoveredGraphs.dig P a := rfl

noncomputable def isPerm (n P : ℕ) (R : List ℕ) : Bool := Nat.beq (fr (fun a acc => Nat.lor acc (Nat.pow (nat_lit 2) (dig P a))) (nat_lit 0) R) (Nat.sub (Nat.pow (nat_lit 2) n) (nat_lit 1))
theorem isPerm_eq (n P : ℕ) : isPerm n P (List.range n) = CoveredGraphs.isPerm n P := by unfold isPerm; rw [fr_eq, beq_eq']; rfl

noncomputable def image (n P : ℕ) (E : List (ℕ × ℕ)) : ℕ :=
  fr (fun e acc => Nat.lor acc (Nat.lor (Nat.pow (nat_lit 2) (Nat.add (Nat.mul n (dig P e.1)) (dig P e.2))) (Nat.pow (nat_lit 2) (Nat.add (Nat.mul n (dig P e.2)) (dig P e.1))))) (nat_lit 0) E
theorem image_eq (n P : ℕ) (E : List (ℕ × ℕ)) : image n P E = CoveredGraphs.image n P E := fr_eq _ _ _

noncomputable def mem (x : ℕ) (T : Tree) : Bool := Tree.rec false (fun _ c _ _ hl hr => cond (Nat.beq x c) true (cond (Nat.blt x c) hl hr)) T
theorem mem_eq (x : ℕ) (T : Tree) : mem x T = T.mem x := by
  induction T with
  | leaf => rfl
  | node l c P r hl hr => rw [Tree.mem, ← hl, ← hr, ← beq_eq']; rfl

noncomputable def goB (n : ℕ) (T : Tree) (W : ℕ) (E : List (ℕ × ℕ)) (R : List ℕ) (l : List (ℕ × ℕ)) : ℕ → Bool :=
  List.rec (fun _ => true) (fun p _ ih P => cond (tb W (Nat.add (Nat.mul n p.1) p.2)) (ih P)
    (cond (isPerm n P R) (cond (mem (image n P (p :: E)) T) (ih (Nat.shiftRight P (Nat.mul (nat_lit 4) n))) false) false)) l

theorem goB_eq (n : ℕ) (T : Tree) (W : ℕ) (E : List (ℕ × ℕ)) (l : List (ℕ × ℕ)) (P : ℕ) : goB n T W E (List.range n) l P = CoveredGraphs.goB n T W E l P := by
  induction l generalizing P with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨i, j⟩ := p
    rw [CoveredGraphs.goB, lands, ← ih P, ← ih (P >>> (4 * n)), ← isPerm_eq, ← image_eq, ← mem_eq]
    change cond (tb W (n * i + j)) (goB n T W E (List.range n) l P) (cond (isPerm n P (List.range n)) (cond (mem (image n P ((i, j) :: E)) T) (goB n T W E (List.range n) l (P >>> (4 * n))) false) false) = _
    rw [tb_eq]
    cases isPerm n P (List.range n) <;> cases mem (image n P ((i, j) :: E)) T <;> simp

noncomputable def goA (n : ℕ) (T : Tree) (W : ℕ) (E : List (ℕ × ℕ)) (R : List ℕ) (l : List (ℕ × ℕ × ℕ)) : ℕ → Bool :=
  List.rec (fun _ => true) (fun p _ ih P => cond (tb W (Nat.add (Nat.mul n p.1) p.2.1)) (ih P) (cond (tb W (Nat.add (Nat.mul n p.1) p.2.2)) (ih P) (cond (tb W (Nat.add (Nat.mul n p.2.1) p.2.2)) (ih P)
    (cond (isPerm n P R) (cond (mem (image n P ((p.1, p.2.1) :: (p.1, p.2.2) :: p.2 :: E)) T) (ih (Nat.shiftRight P (Nat.mul (nat_lit 4) n))) false) false)))) l

theorem goA_eq (n : ℕ) (T : Tree) (W : ℕ) (E : List (ℕ × ℕ)) (l : List (ℕ × ℕ × ℕ)) (P : ℕ) : goA n T W E (List.range n) l P = CoveredGraphs.goA n T W E l P := by
  induction l generalizing P with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨i, j, k⟩ := p
    rw [CoveredGraphs.goA, lands, ← ih P, ← ih (P >>> (4 * n)), ← isPerm_eq, ← image_eq, ← mem_eq]
    change cond (tb W (n * i + j)) (goA n T W E (List.range n) l P) (cond (tb W (n * i + k)) (goA n T W E (List.range n) l P) (cond (tb W (n * j + k)) (goA n T W E (List.range n) l P)
      (cond (isPerm n P (List.range n)) (cond (mem (image n P ((i, j) :: (i, k) :: (j, k) :: E)) T) (goA n T W E (List.range n) l (P >>> (4 * n))) false) false))) = _
    rw [tb_eq, tb_eq, tb_eq]
    cases W.testBit (n * i + j) <;> cases W.testBit (n * i + k) <;> cases W.testBit (n * j + k) <;> cases isPerm n P (List.range n) <;> cases mem (image n P ((i, j) :: (i, k) :: (j, k) :: E)) T <;> simp

/-- The balls, as in `near`. -/
noncomputable def row (n c i : ℕ) : ℕ := Nat.mod (Nat.shiftRight c (Nat.mul n i)) (Nat.pow (nat_lit 2) n)
noncomputable def step (n c : ℕ) (R : List ℕ) (S : ℕ) : ℕ := fr (fun i acc => cond (tb S i) (Nat.lor acc (row n c i)) acc) (nat_lit 0) R
theorem step_eq (n c S : ℕ) : step n c (List.range n) S = CoveredGraphs.step n c S := by
  unfold step CoveredGraphs.step; rw [fr_eq]; congr 1; funext i acc; rw [tb_eq]; rfl
noncomputable def near (n c : ℕ) (R : List ℕ) : ℕ :=
  fr (fun i acc => Nat.lor acc (Nat.shiftLeft (Nat.lor (row n c i) (Nat.lor (step n c R (row n c i)) (step n c R (step n c R (row n c i))))) (Nat.mul n i))) (nat_lit 0) R
theorem near_eq (n c : ℕ) : near n c (List.range n) = CoveredGraphs.near n c := by
  unfold near; rw [fr_eq]; unfold CoveredGraphs.near
  congr 1; funext i acc
  rw [step_eq, step_eq]; rfl

noncomputable def okB (n : ℕ) (B : Tree) (R : List ℕ) (Q : List (ℕ × ℕ)) (c P : ℕ) : Bool := and (diag n c) (goB n B (near n c R) (edges n c) R Q P)
noncomputable def okA (n : ℕ) (A B : Tree) (R : List ℕ) (Q : List (ℕ × ℕ × ℕ)) (c P : ℕ) : Bool :=
  and (diag n c) (and (or (B.mem c) ((List.range n).any fun i => (List.range n).all fun j => !bit n c i j && !bit n c j i)) (goA n A (near n c R) (edges n c) R Q P))
noncomputable def all (p : ℕ → ℕ → Bool) (T : Tree) : Bool := Tree.rec true (fun _ c P _ hl hr => and hl (and (p c P) hr)) T

theorem all_eq (p : ℕ → ℕ → Bool) (T : Tree) : all p T = T.all p := by
  induction T with
  | leaf => rfl
  | node l c P r hl hr => rw [Tree.all, ← hl, ← hr]; rfl

/-- **What the kernel evaluates gives what `complete` asks for.** -/
theorem soundB {n : ℕ} {B T : Tree} (h : all (okB n B (List.range n) (pairs n)) T = true) : T.All (CoveredGraphs.okB n B) := by
  rw [all_eq] at h
  have e : okB n B (List.range n) (pairs n) = CoveredGraphs.okB n B := by funext c P; unfold okB CoveredGraphs.okB; rw [goB_eq, near_eq]
  rw [e] at h; exact Tree.all_sound h

theorem soundA {n : ℕ} {A B T : Tree} (h : all (okA n A B (List.range n) (triples n)) T = true) : T.All (CoveredGraphs.okA n A B) := by
  rw [all_eq] at h
  have e : okA n A B (List.range n) (triples n) = CoveredGraphs.okA n A B := by funext c P; unfold okA CoveredGraphs.okA; rw [goA_eq, near_eq]
  rw [e] at h; exact Tree.all_sound h

end CoveredGraphs.Fast
