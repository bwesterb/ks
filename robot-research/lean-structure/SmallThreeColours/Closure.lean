import SmallThreeColours.Interval
import CoveredGraphs.Fast

/-!
# A list of graphs that proves three-colourability

Let `G` be a square-free graph on `n` vertices, covered by triangles, for which the squared-cosine equations have a solution.  A state is a symmetric relation `R`: for different vertices `R u v` says that
`u v` is an edge of `G` already known; `R v v` says that `v` has been dropped.  Claim for a state: the vertices not dropped have a proper three-colouring.  Every entry of the list `B` gives a state up to
relabelling and one of three reasons:

* `colour`: a three-colouring of the known edges.  If it is not proper for `G`, some unknown edge joins two vertices of one colour; every such state is in the list.
* `vertex`: a vertex `v` with at most two known neighbours.  Either `G` has another edge at `v`, or `v` can be dropped and coloured last; all these states are in the list.
* `refuted`: the equations contradict the known edges (`Interval.lean`).
-/

open SevenAndThree (NoSquare)
open CoveredGraphs

namespace SmallThreeColours

/-! ### The checker -/

/-- The pairs `i ≤ j`, each with the places of its two bits. -/
def keys (n : ℕ) : List (ℕ × ℕ × ℕ × ℕ) := (List.range n).flatMap fun i => ((List.range n).filter fun j => Nat.ble i j).map fun j => (n * i + j, n * j + i, i, j)
/-- The edges `(i, j)`, `i < j`, and the loops `(i, i)` of the code `c`; `K` is `keys n`. -/
noncomputable def parts (c : ℕ) (K : List (ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ) :=
  List.rec [] (fun k _ ih => cond (Fast.tb c k.1) (k.2.2 :: ih) (cond (Fast.tb c k.2.1) (k.2.2 :: ih) ih)) K
/-- The parts without the vertex `v`, and the loop at `v`. -/
def dropped (E : List (ℕ × ℕ)) (v : ℕ) : List (ℕ × ℕ) := (v, v) :: E.filter fun e => cond (Nat.beq e.1 v) false (not (Nat.beq e.2 v))

/-- The state with the parts `E`, relabelled by `P`, is in the list. -/
noncomputable def lands (n : ℕ) (B : Tree) (R : List ℕ) (P : ℕ) (E : List (ℕ × ℕ)) : Bool := cond (Fast.isPerm n P R) (Fast.mem (Fast.image n P E) B) false

/-- For every `a` in the list that is not skipped the state `child a` is in the list `B`; the relabellings are the digits of `P`; then `k` with what is left of `P`. -/
noncomputable def go {α : Type} (n : ℕ) (B : Tree) (R : List ℕ) (skip : α → Bool) (child : α → List (ℕ × ℕ)) (k : ℕ → Bool) (l : List α) : ℕ → Bool :=
  List.rec k (fun a _ ih P => cond (skip a) (ih P) (cond (lands n B R P (child a)) (force (Nat.shiftRight P (Nat.mul 4 n)) ih) false)) l

noncomputable def loop (n c i : ℕ) : Bool := Fast.tb c (Nat.add (Nat.mul n i) i)
/-- What is reached from `i` in at most three steps. -/
noncomputable def reach (n c : ℕ) (R : List ℕ) (i : ℕ) : ℕ := force (Fast.row n c i) fun r => force (Fast.step n c R r) fun s => Nat.lor r (Nat.lor s (Fast.step n c R s))

/-- The colour class of `i`; `0` if there is none. -/
noncomputable def cls (M₀ M₁ M₂ i : ℕ) : ℕ := cond (Fast.tb M₀ i) M₀ (cond (Fast.tb M₁ i) M₁ (cond (Fast.tb M₂ i) M₂ 0))

/-- `M₀`, `M₁`, `M₂` are the colour classes.  For every vertex `i` not dropped: no neighbour has its colour; for every far `j > i` of its colour the state with the edge `i j` is in the list. -/
noncomputable def byColour (n : ℕ) (B : Tree) (R : List ℕ) (c : ℕ) (E : List (ℕ × ℕ)) (M₀ M₁ M₂ : ℕ) (l : List ℕ) : ℕ → Bool :=
  List.rec (fun _ => true) (fun i _ ih P => cond (loop n c i) (ih P) (force (cls M₀ M₁ M₂ i) fun M => cond (Fast.tb M i) (cond (Nat.beq (Nat.land (Fast.row n c i) M) 0)
    (cond (Nat.beq (Nat.shiftRight M (Nat.succ i)) 0) (ih P)
      (force (Nat.land M (Nat.xor M (reach n c R i))) fun m => cond (Nat.beq (Nat.shiftRight m (Nat.succ i)) 0) (ih P)
        (go n B R (fun j => cond (Fast.tb m j) (Nat.ble j i) true) (fun j => (i, j) :: E) ih R P))) false) false)) l

noncomputable def byVertex (n : ℕ) (B : Tree) (R : List ℕ) (c : ℕ) (E : List (ℕ × ℕ)) (v P : ℕ) : Bool :=
  and (Nat.blt v n) (and (not (loop n c v)) (and (Nat.ble (R.filter fun j => cond (Nat.beq j v) false (cond (Fast.tb c (Nat.add (Nat.mul n v) j)) true (Fast.tb c (Nat.add (Nat.mul n j) v)))).length 2)
    (and (lands n B R P (dropped E v)) (force (reach n c R v) fun W =>
      go n B R (fun w => cond (Fast.tb W w) true (cond (Nat.beq w v) true (loop n c w))) (fun w => (v, w) :: E) (fun _ => true) R (Nat.shiftRight P (Nat.mul 4 n))))))

/-- **The check of one entry.**  The two lowest digits of `P` give the reason. -/
noncomputable def ok (n : ℕ) (B : Tree) (R : List ℕ) (K : List (ℕ × ℕ × ℕ × ℕ)) (c P : ℕ) : Bool :=
  force P fun P => cond (Fast.tb P 1) (refuted n c (Nat.shiftRight P 2))
    (cond (Fast.tb P 0) (byVertex n B R c (parts c K) (Nat.mod (Nat.shiftRight P 2) 16) (Nat.shiftRight P 6))
      (force (Nat.mod (Nat.shiftRight P 2) (Nat.pow 2 n)) fun M₀ => force (Nat.mod (Nat.shiftRight P (Nat.add 2 n)) (Nat.pow 2 n)) fun M₁ => force (Nat.mod (Nat.shiftRight P (Nat.add 2 (Nat.mul 2 n))) (Nat.pow 2 n)) fun M₂ =>
        byColour n B R c (parts c K) M₀ M₁ M₂ R (Nat.shiftRight P (Nat.add 2 (Nat.mul 3 n)))))

/-! ### Soundness -/

section
variable {V : Type} {G : SimpleGraph V} {R : V → V → Prop} {n c : ℕ} {B : Tree}

/-- The code `c` describes the relation `R`. -/
def Code (n c : ℕ) (σ : V ≃ Fin n) (R : V → V → Prop) : Prop := ∀ u v, R u v ↔ (bit n c (σ u) (σ v) = true ∨ bit n c (σ v) (σ u) = true)

/-- `R` is a state of `G`. -/
structure State (G : SimpleGraph V) (R : V → V → Prop) : Prop where
  sub : ∀ u v, u ≠ v → R u v → G.Adj u v
  tri : ∀ a b d, G.Adj a b → G.Adj a d → G.Adj b d → ¬R a a → ¬R b b → R a b

/-- The vertices not dropped have a proper three-colouring. -/
def Colours (G : SimpleGraph V) (R : V → V → Prop) : Prop := ∃ χ : V → Fin 3, ∀ a b, ¬R a a → ¬R b b → G.Adj a b → χ a ≠ χ b

theorem Code.symm {σ : V ≃ Fin n} (h : Code n c σ R) {u v : V} (k : R u v) : R v u := (h v u).2 ((h u v).1 k).symm

theorem mem_parts {i j : ℕ} : (i, j) ∈ parts c (keys n) ↔ (i ≤ j ∧ j < n) ∧ (bit n c i j = true ∨ bit n c j i = true) := by
  have go : ∀ K : List (ℕ × ℕ × ℕ × ℕ), (i, j) ∈ parts c K ↔ ∃ k ∈ K, (c.testBit k.1 = true ∨ c.testBit k.2.1 = true) ∧ k.2.2 = (i, j) := by
    intro K
    induction K with
    | nil => simp [parts]
    | cons k K ih =>
      have e : parts c (k :: K) = cond (Fast.tb c k.1) (k.2.2 :: parts c K) (cond (Fast.tb c k.2.1) (k.2.2 :: parts c K) (parts c K)) := rfl
      rw [e, Fast.tb_eq, Fast.tb_eq]
      simp only [List.mem_cons, exists_eq_or_imp, ← ih]
      cases c.testBit k.1 <;> cases c.testBit k.2.1 <;> simp [eq_comm]
  rw [go]
  simp only [keys, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, Nat.ble_eq]
  constructor
  · rintro ⟨k, ⟨a, ha, b, ⟨hb, hab⟩, rfl⟩, h, e⟩
    cases e; exact ⟨⟨hab, hb⟩, h⟩
  · rintro ⟨⟨h1, h2⟩, h⟩
    exact ⟨_, ⟨i, by omega, j, ⟨h2, h1⟩, rfl⟩, h, rfl⟩

/-- `e` is the pair `u v`, in one of the two orders. -/
def Is (σ : V ≃ Fin n) (e : ℕ × ℕ) (u v : V) : Prop := ((σ u).1 = e.1 ∧ (σ v).1 = e.2) ∨ ((σ u).1 = e.2 ∧ (σ v).1 = e.1)

theorem Code.parts {σ : V ≃ Fin n} (h : Code n c σ R) (u v : V) : R u v ↔ ∃ e ∈ parts c (keys n), Is σ e u v := by
  rw [h u v]
  constructor
  · intro k
    rcases Nat.le_total (σ u).1 (σ v).1 with q | q
    · exact ⟨(_, _), mem_parts.2 ⟨⟨q, (σ v).2⟩, k⟩, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨(_, _), mem_parts.2 ⟨⟨q, (σ u).2⟩, k.symm⟩, .inr ⟨rfl, rfl⟩⟩
  · rintro ⟨⟨a, b⟩, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> dsimp only at h1 h2 <;> subst h1 h2
    · exact (mem_parts.1 he).2
    · exact (mem_parts.1 he).2.symm

theorem parts_lt {e : ℕ × ℕ} (h : e ∈ parts c (keys n)) : e.1 < n ∧ e.2 < n := by
  have := (mem_parts (i := e.1) (j := e.2)).1 h; omega

/-- **Relabelling**: a relation given by the parts `E` has the code of the image. -/
theorem code_image (σ : V ≃ Fin n) {P : ℕ} (h : isPerm n P = true) {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (hR : ∀ u v, R u v ↔ ∃ e ∈ E, Is σ e u v) :
    Code n (image n P E) (σ.trans (perm h)) R := by
  have inj : ∀ {a b : ℕ}, a < n → b < n → dig P a = dig P b → a = b := fun {a b} ha hb e => by
    have : perm h ⟨a, ha⟩ = perm h ⟨b, hb⟩ := Fin.ext e
    exact congrArg Fin.val ((perm h).injective this)
  have key : ∀ u v, bit n (image n P E) (perm h (σ u)) (perm h (σ v)) = true ↔ ∃ e ∈ E, Is σ e u v := fun u v => by
    rw [image_bit h hE (perm h (σ v)).2]
    refine exists_congr fun e => and_congr_right fun he => ?_
    obtain ⟨h1, h2⟩ := hE e he
    rw [perm_val, perm_val]
    exact or_congr ⟨fun k => ⟨inj (σ u).2 h1 k.1, inj (σ v).2 h2 k.2⟩, fun k => ⟨by rw [k.1], by rw [k.2]⟩⟩ ⟨fun k => ⟨inj (σ u).2 h2 k.1, inj (σ v).2 h1 k.2⟩, fun k => ⟨by rw [k.1], by rw [k.2]⟩⟩
  intro u v
  change _ ↔ (bit n (image n P E) (perm h (σ u)) (perm h (σ v)) = true ∨ bit n (image n P E) (perm h (σ v)) (perm h (σ u)) = true)
  rw [key, key, hR]
  exact ⟨.inl, fun k => k.elim id fun ⟨e, he, k⟩ => ⟨e, he, k.symm.imp And.symm And.symm⟩⟩

theorem lands_sound {P : ℕ} {E : List (ℕ × ℕ)} (h : lands n B (List.range n) P E = true) : isPerm n P = true ∧ ∃ P', B.Has (image n P E) P' := by
  unfold lands at h; rw [Fast.isPerm_eq, Fast.image_eq, Fast.mem_eq] at h
  exact ⟨(of_cond h).1, Tree.has_of_mem (of_cond h).2⟩

theorem go_sound {α : Type} {skip : α → Bool} {child : α → List (ℕ × ℕ)} {k : ℕ → Bool} : ∀ {l : List α} {P : ℕ}, go n B (List.range n) skip child k l P = true →
    (∀ a ∈ l, skip a = false → ∃ P, lands n B (List.range n) P (child a) = true) ∧ ∃ P, k P = true
  | [], P, h => ⟨fun _ m => (by cases m), P, h⟩
  | b :: l, P, h => by
    change cond (skip b) (go n B (List.range n) skip child k l P) (cond (lands n B (List.range n) P (child b)) (force (Nat.shiftRight P (Nat.mul 4 n)) (go n B (List.range n) skip child k l)) false) = true at h
    rw [force_eq] at h
    cases hb : skip b <;> rw [hb] at h
    · obtain ⟨h1, h2⟩ := go_sound (of_cond h).2
      refine ⟨fun a m s => ?_, h2⟩
      rcases List.mem_cons.1 m with rfl | m
      exacts [⟨P, (of_cond h).1⟩, h1 a m s]
    · obtain ⟨h1, h2⟩ := go_sound h
      refine ⟨fun a m s => ?_, h2⟩
      rcases List.mem_cons.1 m with rfl | m
      exacts [absurd hb (by rw [s]; exact Bool.false_ne_true), h1 a m s]

theorem reach_eq (n c i : ℕ) : reach n c (List.range n) i = ball n c i := by
  unfold reach; rw [force_eq, force_eq, Fast.step_eq, Fast.step_eq]; rfl

theorem near_of_ball {i j : ℕ} (hi : i < n) (h : (ball n c i).testBit j = true) : (near n c).testBit (n * i + j) = true := by
  unfold near
  have : ∀ l : List ℕ, i ∈ l → (l.foldr (fun i acc => acc ||| ball n c i <<< (n * i)) 0).testBit (n * i + j) = true := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons a l ih =>
      intro m
      rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true]
      rcases List.mem_cons.1 m with rfl | m
      · right; rw [Nat.testBit_shiftLeft, Nat.add_sub_cancel_left, h]; simp
      · exact .inl (ih m)
  exact this _ (List.mem_range.2 hi)

theorem loop_eq (n c i : ℕ) : loop n c i = bit n c i i := Fast.tb_eq _ _

theorem row_of_bit {i j : ℕ} (hj : j < n) (h : bit n c i j = true) : (Fast.row n c i).testBit j = true := by
  change ((c >>> (n * i)) % 2 ^ n).testBit j = true
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hj, h⟩

/-- What the colour check says about the vertices `i` and `j`. -/
theorem byColour_sound {E : List (ℕ × ℕ)} {M₀ M₁ M₂ i : ℕ} : ∀ {l : List ℕ} {P : ℕ}, byColour n B (List.range n) c E M₀ M₁ M₂ l P = true → i ∈ l → loop n c i = false →
    (cls M₀ M₁ M₂ i).testBit i = true ∧ ∀ j < n, (cls M₀ M₁ M₂ i).testBit j = true → (Fast.row n c i).testBit j = false ∧
      (i < j → (ball n c i).testBit j = false → ∃ P, lands n B (List.range n) P ((i, j) :: E) = true)
  | [], _, _, h, _ => by cases h
  | a :: l, P, h, m, hl => by
    change cond (loop n c a) (byColour n B (List.range n) c E M₀ M₁ M₂ l P) (force (cls M₀ M₁ M₂ a) fun M => cond (Fast.tb M a) (cond (Nat.beq (Nat.land (Fast.row n c a) M) 0)
      (cond (Nat.beq (Nat.shiftRight M (Nat.succ a)) 0) (byColour n B (List.range n) c E M₀ M₁ M₂ l P)
        (force (Nat.land M (Nat.xor M (reach n c (List.range n) a))) fun m => cond (Nat.beq (Nat.shiftRight m (Nat.succ a)) 0) (byColour n B (List.range n) c E M₀ M₁ M₂ l P)
          (go n B (List.range n) (fun j => cond (Fast.tb m j) (Nat.ble j a) true) (fun j => (a, j) :: E) (byColour n B (List.range n) c E M₀ M₁ M₂ l) (List.range n) P))) false) false) = true at h
    rw [force_eq] at h
    cases ha : loop n c a <;> rw [ha] at h
    · rw [cond_false] at h
      obtain ⟨h1, h⟩ := of_cond h
      obtain ⟨h2, h⟩ := of_cond h
      rw [Fast.tb_eq] at h1
      rw [force_eq, reach_eq] at h
      have none : ∀ {M j}, Nat.beq (Nat.shiftRight M (Nat.succ a)) 0 = true → a < j → M.testBit j = false := fun {M j} h lt => by
        have h : M >>> (a + 1) = 0 := by rw [Fast.beq_eq', beq_iff_eq] at h; exact h
        have := Nat.testBit_shiftRight (i := a + 1) (j := j - (a + 1)) M
        rw [h, Nat.zero_testBit, show a + 1 + (j - (a + 1)) = j by omega] at this; exact this.symm
      -- the vertex `a` itself, and the rest
      have both : (∀ j < n, a < j → (cls M₀ M₁ M₂ a).testBit j = true → (ball n c a).testBit j = false → ∃ P, lands n B (List.range n) P ((a, j) :: E) = true) ∧
          ∃ P, byColour n B (List.range n) c E M₀ M₁ M₂ l P = true := by
        cases h3 : Nat.beq (Nat.shiftRight (cls M₀ M₁ M₂ a) (Nat.succ a)) 0 <;> rw [h3] at h
        · rw [cond_false] at h
          have bitm : ∀ j, (cls M₀ M₁ M₂ a).testBit j = true → (ball n c a).testBit j = false → (Nat.land (cls M₀ M₁ M₂ a) (Nat.xor (cls M₀ M₁ M₂ a) (ball n c a))).testBit j = true := fun j k1 k2 => by
            change (cls M₀ M₁ M₂ a &&& (cls M₀ M₁ M₂ a ^^^ ball n c a)).testBit j = true
            rw [Nat.testBit_and, Nat.testBit_xor, k1, k2]; rfl
          cases h4 : Nat.beq (Nat.shiftRight (Nat.land (cls M₀ M₁ M₂ a) (Nat.xor (cls M₀ M₁ M₂ a) (ball n c a))) (Nat.succ a)) 0 <;> rw [h4] at h
          · rw [cond_false] at h
            obtain ⟨g1, g2⟩ := go_sound h
            refine ⟨fun j hj lt k1 k2 => g1 j (List.mem_range.2 hj) ?_, g2⟩
            rw [Fast.tb_eq, bitm j k1 k2, cond_true]
            by_contra q; rw [Bool.not_eq_false] at q; have := Nat.le_of_ble_eq_true q; omega
          · exact ⟨fun j _ lt k1 k2 => (by have := none h4 lt; rw [bitm j k1 k2] at this; cases this), P, h⟩
        · exact ⟨fun j _ lt k1 _ => (by have := none h3 lt; rw [k1] at this; cases this), P, h⟩
      rcases List.mem_cons.1 m with rfl | m
      · refine ⟨h1, fun j hj k => ⟨?_, fun lt b => both.1 j hj lt k b⟩⟩
        rw [Fast.beq_eq', beq_iff_eq] at h2
        have := congrArg (fun x => x.testBit j) h2
        change (Fast.row n c i &&& cls M₀ M₁ M₂ i).testBit j = Nat.testBit 0 j at this
        rw [Nat.testBit_and, k, Bool.and_true, Nat.zero_testBit] at this; exact this
      · obtain ⟨P, h⟩ := both.2; exact byColour_sound h m hl
    · rcases List.mem_cons.1 m with rfl | m
      · rw [ha] at hl; cases hl
      · exact byColour_sound h m hl

/-- **An unknown edge between vertices that are not dropped is far.** -/
theorem far (sq : NoSquare G) (S : State G R) {σ : V ≃ Fin n} (C : Code n c σ R) {u v : V} (a : G.Adj u v) (hu : ¬R u u) (hv : ¬R v v) (na : ¬R u v) :
    (near n c).testBit (n * (σ u).1 + (σ v).1) = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  have R' : ∀ x y, bit n c (σ x) (σ y) = true → R x y := fun x y h => (C x y).2 (.inl h)
  have two : ∀ m, R u m → R m v → False := fun m h1 h2 => by
    have n1 : u ≠ m := by rintro rfl; exact na h2
    have n2 : m ≠ v := by rintro rfl; exact na h1
    exact na (S.tri u v m a (S.sub _ _ n1 h1) (S.sub _ _ n2 h2).symm hu hv)
  rcases near_bit (σ v).2 h with h | ⟨m, hm, h1, h2⟩ | ⟨m, hm, k, hk, h1, h2, h3⟩
  · exact na (R' _ _ h)
  · obtain ⟨m, e⟩ := σ.surjective ⟨m, hm⟩
    have e := congrArg Fin.val e; dsimp only at e; subst e
    exact two m (R' _ _ h1) (R' _ _ h2)
  · obtain ⟨m, e⟩ := σ.surjective ⟨m, hm⟩
    have e := congrArg Fin.val e; dsimp only at e; subst e
    obtain ⟨k, e⟩ := σ.surjective ⟨k, hk⟩
    have e := congrArg Fin.val e; dsimp only at e; subst e
    have r1 := R' _ _ h1; have r2 := R' _ _ h2; have r3 := R' _ _ h3
    by_cases e1 : u = m
    · subst e1; exact two k r2 r3
    by_cases e2 : m = k
    · subst e2; exact two m r1 r3
    by_cases e3 : k = v
    · subst e3; exact two m r1 r2
    by_cases e4 : u = k
    · subst e4; exact na r3
    have := sq u k m v e4 (S.sub _ _ e1 r1) (S.sub _ _ e2 r2).symm a (S.sub _ _ e3 r3)
    subst this; exact na r1

/-- The relation with the pair `u v` added. -/
def plus (R : V → V → Prop) (u v : V) (x y : V) : Prop := R x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)
/-- The relation with `v` dropped. -/
def minus (R : V → V → Prop) (v : V) (x y : V) : Prop := (x = v ∧ y = v) ∨ (R x y ∧ x ≠ v ∧ y ≠ v)

theorem State.plus (S : State G R) {u v : V} (a : G.Adj u v) : State G (plus R u v) where
  sub x y ne h := by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [S.sub x y ne h, a, a.symm]
  tri x y d h1 h2 h3 hx hy := .inl (S.tri x y d h1 h2 h3 (fun h => hx (.inl h)) fun h => hy (.inl h))

theorem plus_self {u v x : V} (ne : u ≠ v) : SmallThreeColours.plus R u v x x ↔ R x x :=
  ⟨fun h => by rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩; exacts [h, absurd h ne, absurd h.symm ne], .inl⟩

theorem State.minus (S : State G R) (v : V) : State G (minus R v) where
  sub x y ne h := by
    rcases h with ⟨rfl, rfl⟩ | h
    exacts [absurd rfl ne, S.sub x y ne h.1]
  tri x y d h1 h2 h3 hx hy := by
    have nx : x ≠ v := fun e => hx (.inl ⟨e, e⟩)
    have ny : y ≠ v := fun e => hy (.inl ⟨e, e⟩)
    exact .inr ⟨S.tri x y d h1 h2 h3 (fun h => hx (.inr ⟨h, nx, nx⟩)) fun h => hy (.inr ⟨h, ny, ny⟩), nx, ny⟩

theorem val_iff (σ : V ≃ Fin n) {x y : V} : (σ x).1 = (σ y).1 ↔ x = y := ⟨fun e => σ.injective (Fin.ext e), fun e => by rw [e]⟩

theorem parts_plus {σ : V ≃ Fin n} (C : Code n c σ R) (u v x y : V) : plus R u v x y ↔ ∃ e ∈ ((σ u).1, (σ v).1) :: parts c (keys n), Is σ e x y := by
  simp only [List.mem_cons, exists_eq_or_imp, ← C.parts]
  simp only [plus, Is, val_iff]; tauto

theorem parts_minus {σ : V ≃ Fin n} (C : Code n c σ R) (v x y : V) : minus R v x y ↔ ∃ e ∈ dropped (parts c (keys n)) (σ v), Is σ e x y := by
  unfold dropped
  simp only [List.mem_cons, exists_eq_or_imp, List.mem_filter]
  refine or_congr (by simp only [Is, val_iff]; tauto) ?_
  rw [C.parts]
  constructor
  · rintro ⟨⟨e, he, h⟩, nx, ny⟩
    refine ⟨e, ⟨he, ?_⟩, h⟩
    have a := (val_iff σ).not.2 nx; have b := (val_iff σ).not.2 ny
    rw [Fast.beq_eq', Fast.beq_eq']
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2] <;> simp [a, b]
  · rintro ⟨e, ⟨he, k⟩, h⟩
    rw [Fast.beq_eq', Fast.beq_eq'] at k
    have k : e.1 ≠ (σ v).1 ∧ e.2 ≠ (σ v).1 := by
      by_cases k1 : e.1 = (σ v).1
      · rw [k1, beq_self_eq_true] at k; cases k
      · rw [beq_eq_false_iff_ne.2 k1, cond_false, Bool.not_eq_true', beq_eq_false_iff_ne] at k; exact ⟨k1, k⟩
    refine ⟨⟨e, he, h⟩, (val_iff σ).not.1 ?_, (val_iff σ).not.1 ?_⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [by rw [h1]; exact k.1, by rw [h1]; exact k.2, by rw [h2]; exact k.2, by rw [h2]; exact k.1]

/-- **The equations for the known edges** follow from those for `G`. -/
theorem sol (sq : NoSquare G) {d : V → V → ℝ} (H : ThreeColours.CosSystem G d) (S : State G R) {σ : V ≃ Fin n} (C : Code n c σ R) :
    Sol n c fun i j => if h : i < n ∧ j < n then d (σ.symm ⟨i, h.1⟩) (σ.symm ⟨j, h.2⟩) else 0 := by
  have A : ∀ {i j} (hi : i < n) (hj : j < n), adj n c i j = true → G.Adj (σ.symm ⟨i, hi⟩) (σ.symm ⟨j, hj⟩) := fun {i j} hi hj h => by
    unfold adj at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨-, -, h1, h2⟩ := h
    refine S.sub _ _ (fun e => ?_) ((C _ _).2 (.inl ?_))
    · have := congrArg Fin.val (σ.symm.injective e); dsimp only at this; subst this; rw [Fast.beq_eq', beq_self_eq_true] at h1; cases h1
    · rw [σ.apply_symm_apply, σ.apply_symm_apply]; exact h2
  have N : ∀ {i j} (hi : i < n) (hj : j < n), off n i j = true → σ.symm ⟨i, hi⟩ ≠ σ.symm ⟨j, hj⟩ := fun {i j} hi hj h e => by
    unfold off at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have := congrArg Fin.val (σ.symm.injective e); dsimp only at this; subst this; have := h.2; rw [Fast.beq_eq', beq_self_eq_true] at this; cases this
  constructor
  · intro i j
    by_cases h : i < n ∧ j < n
    · rw [dif_pos h, dif_pos h.symm, H.symm]
    · rw [dif_neg h, dif_neg fun k => h k.symm]
  · intro i j; split
    exacts [H.nonneg _ _, le_rfl]
  · intro i j; split
    exacts [H.le_one _ _, zero_le_one]
  · intro x y h; rw [dif_pos (adj_lt h)]; exact H.edge _ _ (A _ _ h)
  · intro x y z u h1 h2 h3 u1 u2 u3
    have hx := adj_lt h1; have hz := (adj_lt h2).2; have hu := off_lt u1
    rw [dif_pos ⟨hu, hx.1⟩, dif_pos ⟨hu, hx.2⟩, dif_pos ⟨hu, hz⟩]
    exact H.base _ _ _ (A _ _ h1) (A _ _ h2) (A _ _ h3) _ (N _ _ u1) (N _ _ u2) (N _ _ u3)
  · intro x y u h u1 u2
    have hx := adj_lt h; have hu := off_lt u1
    rw [dif_pos ⟨hu, hx.1⟩, dif_pos ⟨hu, hx.2⟩]
    generalize e1 : σ.symm ⟨x, hx.1⟩ = x'
    generalize e2 : σ.symm ⟨y, hx.2⟩ = y'
    generalize e3 : σ.symm ⟨u, hu⟩ = u'
    have a : G.Adj x' y' := by rw [← e1, ← e2]; exact A _ _ h
    have n1 : u' ≠ x' := by rw [← e1, ← e3]; exact N _ _ u1
    have n2 : u' ≠ y' := by rw [← e2, ← e3]; exact N _ _ u2
    by_cases t : ∃ z, G.Adj x' z ∧ G.Adj y' z
    · obtain ⟨z, z1, z2⟩ := t
      by_cases e : u' = z
      · subst e; rw [H.edge _ _ z1.symm, H.edge _ _ z2.symm]; norm_num
      · have := H.base x' y' z a z1 z2 u' n1 n2 e; have := H.nonneg u' z; linarith
    · exact H.pair x' y' a (fun z hz => t ⟨z, hz⟩) u' n1 n2
  · intro p x y q h1 h2 h3 u1 u2 u3
    have hp := adj_lt h1; have hy := adj_lt h3
    rw [dif_pos ⟨hp.1, hy.2⟩, dif_pos ⟨hp.1, hy.1⟩, dif_pos ⟨hp.2, hy.2⟩]
    generalize e1 : σ.symm ⟨p, hp.1⟩ = p'
    generalize e2 : σ.symm ⟨x, hp.2⟩ = x'
    generalize e3 : σ.symm ⟨y, hy.1⟩ = y'
    generalize e4 : σ.symm ⟨q, hy.2⟩ = q'
    have a1 : G.Adj p' x' := by rw [← e1, ← e2]; exact A _ _ h1
    have a2 : G.Adj x' y' := by rw [← e2, ← e3]; exact A _ _ h2
    have a3 : G.Adj y' q' := by rw [← e3, ← e4]; exact A _ _ h3
    have n1 : p' ≠ y' := by rw [← e1, ← e3]; exact N _ _ u1
    have n2 : p' ≠ q' := by rw [← e1, ← e4]; exact N _ _ u2
    have n3 : x' ≠ q' := by rw [← e2, ← e4]; exact N _ _ u3
    by_cases c1 : G.Adj p' y'
    · have := H.base p' x' y' a1 c1 a2 q' n2.symm n3.symm a3.ne'
      rw [H.edge _ _ a3.symm] at this
      rw [H.edge _ _ c1, H.symm p' q', H.symm x' q']; linarith
    · by_cases c2 : G.Adj x' q'
      · have := H.base x' y' q' a2 c2 a3 p' a1.ne n1 n2
        rw [H.edge _ _ a1] at this
        rw [H.edge _ _ c2]; linarith
      · exact H.path _ _ _ _ a1 a2 a3 n1 n2 n3 c1 c2

/-- A colour different from the colours of at most two vertices. -/
theorem free (F : Finset (Fin 3)) (h : F.card ≤ 2) : ∃ k, k ∉ F := by
  by_contra q; push Not at q
  have : F = Finset.univ := Finset.eq_univ_iff_forall.2 q
  rw [this] at h; simp at h

variable [Fintype V]

open Classical in
/-- **Every state in a checked list has a colouring.** -/
theorem states (sq : NoSquare G) {d : V → V → ℝ} (H : ThreeColours.CosSystem G d) (hB : B.All (ok n B (List.range n) (keys n))) :
    ∀ (k p : ℕ) (R : V → V → Prop) (c P : ℕ) (σ : V ≃ Fin n), State G R → Code n c σ R → B.Has c P → (Finset.univ.filter fun v => ¬R v v).card = k →
      (Finset.univ.filter fun e : V × V => ¬R e.1 e.2).card = p → Colours G R := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ihp =>
  intro R c P σ S C hc hk hp
  have h := hB.has hc
  unfold ok at h; rw [force_eq] at h
  -- one more edge
  have more : ∀ {u v : V} {Q : ℕ}, G.Adj u v → ¬R u v → lands n B (List.range n) Q (((σ u).1, (σ v).1) :: parts c (keys n)) = true → Colours G R := fun {u v Q} a na hl => by
    obtain ⟨hQ, P', hP'⟩ := lands_sound hl
    have C' := code_image σ hQ (E := ((σ u).1, (σ v).1) :: parts c (keys n)) (fun e he => by
      rcases List.mem_cons.1 he with rfl | he
      exacts [⟨(σ u).2, (σ v).2⟩, parts_lt he]) (parts_plus C u v)
    obtain ⟨χ, hχ⟩ := ihp _ (by
      rw [← hp]
      refine Finset.card_lt_card ⟨fun e he => ?_, fun q => ?_⟩
      · rw [Finset.mem_filter] at he ⊢; exact ⟨he.1, fun h => he.2 (.inl h)⟩
      · have := q (Finset.mem_filter.2 ⟨Finset.mem_univ (u, v), na⟩)
        exact (Finset.mem_filter.1 this).2 (.inr (.inl ⟨rfl, rfl⟩))) (plus R u v) _ P' _ (S.plus a) C' hP' (by rw [← hk]; congr 1; ext x; simp only [plus_self a.ne]) rfl
    exact ⟨χ, fun x y hx hy h => hχ x y ((plus_self a.ne).not.2 hx) ((plus_self a.ne).not.2 hy) h⟩
  have lp : ∀ v, ¬R v v → loop n c (σ v) = false := fun v hv => by
    by_contra q; rw [Bool.not_eq_false, loop_eq] at q; exact hv ((C v v).2 (.inl q))
  rw [Fast.tb_eq, Fast.tb_eq] at h
  cases h1 : Nat.testBit P 1 <;> rw [h1] at h
  · cases h0 : Nat.testBit P 0 <;> rw [h0] at h <;> simp only [cond_false, cond_true] at h
    · -- a colouring
      rw [force_eq, force_eq, force_eq] at h
      generalize Nat.mod (Nat.shiftRight P 2) (Nat.pow 2 n) = M₀ at h
      generalize Nat.mod (Nat.shiftRight P (Nat.add 2 n)) (Nat.pow 2 n) = M₁ at h
      generalize Nat.mod (Nat.shiftRight P (Nat.add 2 (Nat.mul 2 n))) (Nat.pow 2 n) = M₂ at h
      have q : ∀ v, ¬R v v → _ := fun v hv => byColour_sound h (List.mem_range.2 (σ v).2) (lp v hv)
      let χ : V → Fin 3 := fun v => if M₀.testBit (σ v) = true then 0 else if M₁.testBit (σ v) = true then 1 else 2
      have same : ∀ a b, ¬R b b → χ a = χ b → (cls M₀ M₁ M₂ (σ a)).testBit (σ a) = true → (cls M₀ M₁ M₂ (σ a)).testBit (σ b) = true := fun a b hb e ha => by
        have hb := (q b hb).1
        simp only [χ] at e
        unfold cls at ha hb ⊢
        simp only [Fast.tb_eq] at ha hb ⊢
        cases a0 : M₀.testBit (σ a) <;> cases b0 : M₀.testBit (σ b) <;> cases a1 : M₁.testBit (σ a) <;> cases b1 : M₁.testBit (σ b) <;> cases a2 : M₂.testBit (σ a) <;> cases b2 : M₂.testBit (σ b) <;>
          simp_all
      by_cases bad : ∃ a b, (σ a).1 < (σ b).1 ∧ ¬R a a ∧ ¬R b b ∧ G.Adj a b ∧ χ a = χ b
      · obtain ⟨a, b, lt, ha, hb, hab, e⟩ := bad
        have k1 := (q a ha).2 (σ b) (σ b).2 (same a b hb e (q a ha).1)
        have k2 := (q b hb).2 (σ a) (σ a).2 (same b a ha e.symm (q b hb).1)
        have na : ¬R a b := fun r => by
          rcases (C a b).1 r with r | r
          · have := row_of_bit (σ b).2 r; rw [k1.1] at this; cases this
          · have := row_of_bit (σ a).2 r; rw [k2.1] at this; cases this
        obtain ⟨Q, hQ⟩ := k1.2 lt (by
          by_contra q; rw [Bool.not_eq_false] at q
          have := near_of_ball (σ a).2 q; rw [far sq S C hab ha hb na] at this; cases this)
        exact more hab na hQ
      · push Not at bad
        refine ⟨χ, fun a b ha hb hab => ?_⟩
        rcases Nat.lt_or_gt_of_ne ((val_iff σ).not.2 hab.ne) with q | q
        · exact bad a b q ha hb hab
        · exact (bad b a q hb ha hab.symm).symm
    · -- a vertex with at most two neighbours
      unfold byVertex at h; rw [force_eq, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨q1, q2, q3, q4, q5⟩ := h
      generalize Nat.mod (Nat.shiftRight P 2) 16 = v at q1 q2 q3 q4 q5
      generalize Nat.shiftRight P 6 = Y at q4 q5
      obtain ⟨v, e⟩ := σ.surjective ⟨v, blt_iff.1 q1⟩
      have e := congrArg Fin.val e; dsimp only at e; subst e
      have hv : ¬R v v := fun r => by
        have : loop n c (σ v) = true := by rw [loop_eq]; rcases (C v v).1 r with h | h <;> exact h
        rw [this] at q2; cases q2
      by_cases new : ∃ w, G.Adj v w ∧ ¬R w w ∧ ¬R v w
      · obtain ⟨w, hw, hw1, hw2⟩ := new
        obtain ⟨Q, hQ⟩ := (go_sound q5).1 _ (List.mem_range.2 (σ w).2) (by
          have f : (ball n c (σ v)).testBit (σ w) = false := by
            by_contra q; rw [Bool.not_eq_false] at q
            have := near_of_ball (σ v).2 q; rw [far sq S C hw hv hw1 hw2] at this; cases this
          rw [reach_eq, Fast.tb_eq, f, Fast.beq_eq', lp w hw1, beq_eq_false_iff_ne.2 ((val_iff σ).not.2 hw.ne')]; rfl)
        exact more hw hw2 hQ
      · push Not at new
        obtain ⟨hQ, P', hP'⟩ := lands_sound q4
        have C' := code_image σ hQ (E := dropped (parts c (keys n)) (σ v)) (fun e he => by
          rcases List.mem_cons.1 he with rfl | he
          exacts [⟨(σ v).2, (σ v).2⟩, parts_lt (List.mem_filter.1 he).1]) (parts_minus C v)
        obtain ⟨χ, hχ⟩ := ihk _ (by
          rw [← hk]
          refine Finset.card_lt_card ⟨fun x hx => ?_, fun q => ?_⟩
          · rw [Finset.mem_filter] at hx ⊢
            refine ⟨hx.1, fun h => hx.2 ?_⟩
            by_cases e : x = v
            exacts [.inl ⟨e, e⟩, .inr ⟨h, e, e⟩]
          · exact (Finset.mem_filter.1 (q (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩))).2 (.inl ⟨rfl, rfl⟩)) _ (minus R v) _ P' _ (S.minus v) C' hP' rfl rfl
        let F : Finset V := Finset.univ.filter fun w => w ≠ v ∧ R v w
        have hF : F.card ≤ 2 := by
          have q3 := Nat.le_of_ble_eq_true q3
          rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)] at q3
          refine le_trans ?_ q3
          rw [← Finset.card_map (σ.toEmbedding.trans Fin.valEmbedding)]
          refine Finset.card_le_card fun i hi => ?_
          obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hi
          obtain ⟨-, w1, w2⟩ := Finset.mem_filter.1 hw
          change (σ w).1 ∈ _
          rw [List.mem_toFinset, List.mem_filter]
          refine ⟨List.mem_range.2 (σ w).2, ?_⟩
          have := (C v w).1 w2
          rw [Fast.beq_eq', beq_eq_false_iff_ne.2 ((val_iff σ).not.2 w1)]
          rw [cond_false, Fast.tb_eq, Fast.tb_eq]
          change cond (bit n c (σ v) (σ w)) true (bit n c (σ w) (σ v)) = true
          rcases this with h | h <;> simp [h]
        obtain ⟨m, hm⟩ := free (F.image χ) (Finset.card_image_le.trans hF)
        have nb : ∀ w, G.Adj v w → ¬R w w → m ≠ χ w := fun w a hw e => hm (Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, a.ne', new w a hw⟩, e.symm⟩)
        refine ⟨Function.update χ v m, fun a b ha hb hab => ?_⟩
        have old : ∀ x, x ≠ v → ¬R x x → ¬minus R v x x := fun x nx hx h => by
          rcases h with ⟨h, -⟩ | h
          exacts [nx h, hx h.1]
        by_cases ea : a = v
        · subst ea
          rw [Function.update_self, Function.update_of_ne hab.ne']; exact nb b hab hb
        · by_cases eb : b = v
          · subst eb
            rw [Function.update_self, Function.update_of_ne hab.ne]; exact (nb a hab.symm ha).symm
          · rw [Function.update_of_ne ea, Function.update_of_ne eb]
            exact hχ a b (old a ea ha) (old b eb hb) hab
  · exact (refuted_sound h (sol sq H S C)).elim

/-- **Three colours from a checked list.** -/
theorem colorable {A : Tree} (h0 : A.mem 0 = true) (hA : A.All (okA n A B)) (hB : B.All (ok n B (List.range n) (keys n))) (card : Fintype.card V = n) (sq : NoSquare G)
    (cov : ThreeColours.Covered G) {d : V → V → ℝ} (H : ThreeColours.CosSystem G d) : G.Colorable 3 := by
  classical
  -- the edges in triangles
  let T : SimpleGraph V :=
    { Adj := fun a b => G.Adj a b ∧ ∃ d, G.Adj a d ∧ G.Adj b d
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ k => k.symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  obtain ⟨c, P, hc, ⟨σ⟩⟩ := listA h0 hA card T (noSquare_mono sq fun _ _ h => h.1) fun a b ⟨h, d, h1, h2⟩ => ⟨d, ⟨h1, b, h, h2.symm⟩, ⟨h2, a, h.symm, h1.symm⟩⟩
  have ok := hA.has hc
  unfold okA at ok; rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at ok
  have C : Code n c σ.toEquiv fun u v => T.Adj u v := fun u v => by
    refine (σ.map_rel_iff (a := u) (b := v)).symm.trans ?_
    refine ⟨fun h => h.2, fun h => ⟨fun e => ?_, h⟩⟩
    have e : (σ.toEquiv u) = σ.toEquiv v := e
    rw [e] at h
    have := List.all_eq_true.1 ok.1 (σ.toEquiv v) (List.mem_range.2 (σ.toEquiv v).2)
    rcases h with h | h <;> rw [h] at this <;> cases this
  have S : State G fun u v => T.Adj u v := ⟨fun _ _ _ h => h.1, fun a b d h1 h2 h3 _ _ => ⟨h1, d, h2, h3⟩⟩
  rcases ok.2.1 with k | k
  · obtain ⟨Q, hQ⟩ := Tree.has_of_mem k
    obtain ⟨χ, hχ⟩ := states sq H hB _ _ _ c Q σ.toEquiv S C hQ rfl rfl
    exact ⟨SimpleGraph.Coloring.mk χ fun {a b} h => hχ a b (T.loopless.irrefl a) (T.loopless.irrefl b) h⟩
  · obtain ⟨i, hi, k⟩ := List.any_eq_true.1 k
    exfalso
    obtain ⟨v, hv⟩ := σ.toEquiv.surjective ⟨i, List.mem_range.1 hi⟩
    have hv := congrArg Fin.val hv; dsimp only at hv; subst hv
    obtain ⟨t, ht, hvt⟩ := cov v
    obtain ⟨w, hw, hne⟩ : ∃ w ∈ t, w ≠ v := Finset.exists_mem_ne (by rw [ht.2]; norm_num) v
    obtain ⟨m, -, m1, m2⟩ := third ht hvt hw hne.symm
    have a := (C v w).1 ⟨ht.1 hvt hw hne.symm, m, m1, m2⟩
    have := List.all_eq_true.1 k (σ.toEquiv w).1 (List.mem_range.2 (σ.toEquiv w).2)
    rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at this
    rcases a with b | b
    · rw [this.1] at b; cases b
    · rw [this.2] at b; cases b

end

/-- What the kernel evaluates gives what `colorable` asks for. -/
theorem all_ok {n : ℕ} {B T : Tree} {R : List ℕ} {K : List (ℕ × ℕ × ℕ × ℕ)} (hR : R = List.range n) (hK : K = keys n) (h : Fast.all (ok n B R K) T = true) : T.All (ok n B (List.range n) (keys n)) := by
  rw [hR, hK] at h; rw [Fast.all_eq] at h; exact Tree.all_sound h

/-- **The search of 073 for `n` vertices**, from a checked list. -/
theorem survivors {n : ℕ} {A B : Tree} (h0 : A.mem 0 = true) (hA : A.All (okA n A B)) (hB : B.All (ok n B (List.range n) (keys n))) : ThreeColours.Survivors n [] :=
  fun _ sq cov h3 ⟨_, H⟩ => (h3 (colorable h0 hA hB (Fintype.card_fin n) sq cov H)).elim

end SmallThreeColours
