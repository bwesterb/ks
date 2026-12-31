import CoveredGraphs.Statement

/-! # The checker is sound: `complete` -/

open SevenAndThree (NoSquare)
open SphericalMixtures (Covered)

namespace CoveredGraphs

theorem Tree.has_of_mem {x : ℕ} : ∀ {T : Tree}, T.mem x = true → ∃ P, T.Has x P
  | .leaf, h => by cases h
  | .node l c P r, h => by
    unfold Tree.mem at h
    by_cases e : x = c
    · exact ⟨P, .inr (.inl ⟨e, rfl⟩)⟩
    · have : (x == c) = false := by simpa using e
      rw [this, cond_false] at h
      cases hb : Nat.blt x c <;> rw [hb] at h
      · exact (has_of_mem (T := r) h).imp fun _ k => .inr (.inr k)
      · exact (has_of_mem (T := l) h).imp fun _ k => .inl k

theorem Tree.All.has {p : ℕ → ℕ → Bool} {x Q : ℕ} : ∀ {T : Tree}, T.All p → T.Has x Q → p x Q = true
  | .leaf, _, h => h.elim
  | .node _ _ _ _, a, h => by
    rcases h with h | ⟨rfl, rfl⟩ | h
    exacts [Tree.All.has a.1 h, a.2.1, Tree.All.has a.2.2 h]

theorem Tree.all_sound {p : ℕ → ℕ → Bool} : ∀ {T : Tree}, T.all p = true → T.All p
  | .leaf, _ => trivial
  | .node _ _ _ _, h => by
    unfold Tree.all at h; rw [Bool.and_eq_true, Bool.and_eq_true] at h
    exact ⟨all_sound h.1, h.2.1, all_sound h.2.2⟩

theorem mem_pairs {n i j : ℕ} : (i, j) ∈ pairs n ↔ i < j ∧ j < n := by
  simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Prod.mk.injEq, Nat.blt_eq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hab⟩, rfl, rfl⟩; exact ⟨hab, hb⟩
  · rintro ⟨h1, h2⟩; exact ⟨i, by omega, j, ⟨h2, h1⟩, rfl, rfl⟩

theorem mem_triples {n i j k : ℕ} : (i, j, k) ∈ triples n ↔ i < j ∧ j < k ∧ k < n := by
  simp only [triples, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Prod.mk.injEq, Nat.blt_eq]
  constructor
  · rintro ⟨⟨a, b⟩, hp, c, ⟨hc, hbc⟩, rfl, rfl, rfl⟩; exact ⟨(mem_pairs.1 hp).1, hbc, hc⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨(i, j), mem_pairs.2 ⟨h1, by omega⟩, k, ⟨h3, h2⟩, rfl, rfl, rfl⟩

theorem mem_edges {n c i j : ℕ} : (i, j) ∈ edges n c ↔ (i < j ∧ j < n) ∧ (bit n c i j = true ∨ bit n c j i = true) := by
  simp only [edges, List.mem_filter, mem_pairs, Bool.or_eq_true]

/-! ### Bits -/

theorem row_bit {n c i j : ℕ} (h : (row n c i).testBit j = true) : j < n ∧ bit n c i j = true := by
  unfold row at h; rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq] at h; exact h

theorem fold_bit {l : List ℕ} {f : ℕ → ℕ → ℕ} {g : ℕ → ℕ → Prop} (hf : ∀ i ∈ l, ∀ acc j, (f i acc).testBit j = true → acc.testBit j = true ∨ g i j) {j : ℕ}
    (h : (l.foldr f 0).testBit j = true) : ∃ i ∈ l, g i j := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases hf a List.mem_cons_self _ _ h with h | h
    · obtain ⟨i, hi, k⟩ := ih (fun i hi => hf i (List.mem_cons_of_mem _ hi)) h; exact ⟨i, List.mem_cons_of_mem _ hi, k⟩
    · exact ⟨a, List.mem_cons_self, h⟩

theorem step_bit {n c S j : ℕ} (h : (step n c S).testBit j = true) : ∃ i < n, S.testBit i = true ∧ (row n c i).testBit j = true := by
  obtain ⟨i, hi, k⟩ := fold_bit (g := fun i j => S.testBit i = true ∧ (row n c i).testBit j = true) (fun i _ acc j h => by
    cases hS : S.testBit i <;> rw [hS] at h
    · exact .inl h
    · rw [cond_true, Nat.testBit_or, Bool.or_eq_true] at h; exact h.imp_right fun k => ⟨rfl, k⟩) h
  exact ⟨i, List.mem_range.1 hi, k⟩

/-- A bit of `near` is a path of length 1, 2 or 3. -/
theorem near_bit {n c i j : ℕ} (hj : j < n) (h : (near n c).testBit (n * i + j) = true) :
    bit n c i j = true ∨ (∃ a < n, bit n c i a = true ∧ bit n c a j = true) ∨ ∃ a < n, ∃ b < n, bit n c i a = true ∧ bit n c a b = true ∧ bit n c b j = true := by
  have lt : ∀ i j, (ball n c i).testBit j = true → j < n := fun i j h => by
    unfold ball at h; rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with h | h | h
    · exact (row_bit h).1
    · obtain ⟨_, _, _, k⟩ := step_bit h; exact (row_bit k).1
    · obtain ⟨_, _, _, k⟩ := step_bit h; exact (row_bit k).1
  obtain ⟨i', -, hle, hb⟩ := fold_bit (g := fun i' m => n * i' ≤ m ∧ (ball n c i').testBit (m - n * i') = true) (fun i _ acc m h => by
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h; exact h) h
  have l := lt _ _ hb
  have e : i' = i := by
    rcases Nat.lt_trichotomy i' i with q | q | q
    · have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt q); rw [Nat.mul_succ] at this; omega
    · exact q
    · have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt q); rw [Nat.mul_succ] at this; omega
  subst e
  rw [Nat.add_sub_cancel_left] at hb
  unfold ball at hb; rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at hb
  rcases hb with h | h | h
  · exact .inl (row_bit h).2
  · obtain ⟨a, ha, k1, k2⟩ := step_bit h; exact .inr (.inl ⟨a, ha, (row_bit k1).2, (row_bit k2).2⟩)
  · obtain ⟨b, hb, k1, k2⟩ := step_bit h; obtain ⟨a, ha, k3, k4⟩ := step_bit k1
    exact .inr (.inr ⟨a, ha, b, hb, (row_bit k3).2, (row_bit k4).2, (row_bit k2).2⟩)

theorem adj_of_bit {n c : ℕ} (d : diag n c = true) {i j : Fin n} (h : bit n c i j = true) : (ofCode n c).Adj i j := by
  refine ⟨fun e => ?_, .inl h⟩
  subst e
  have := List.all_eq_true.1 d i (List.mem_range.2 i.2); rw [h] at this; cases this

/-- **An edge that can be added without a square is far**: no path of length at most three. -/
theorem far {n c : ℕ} (d : diag n c = true) {L : SimpleGraph (Fin n)} (le : ofCode n c ≤ L) (sq : NoSquare L) {i j : Fin n} (a : L.Adj i j) (na : ¬(ofCode n c).Adj i j)
    (nc : ∀ m, (ofCode n c).Adj i m → ¬(ofCode n c).Adj m j) : (near n c).testBit (n * i + j) = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  rcases near_bit j.2 h with h | ⟨m, hm, h1, h2⟩ | ⟨m, hm, k, hk, h1, h2, h3⟩
  · exact na (adj_of_bit d h)
  · exact nc ⟨m, hm⟩ (adj_of_bit d (j := ⟨m, hm⟩) h1) (adj_of_bit d (i := ⟨m, hm⟩) h2)
  · have a1 := adj_of_bit d (i := i) (j := ⟨m, hm⟩) h1
    have a2 := adj_of_bit d (i := ⟨m, hm⟩) (j := ⟨k, hk⟩) h2
    have a3 := adj_of_bit d (i := ⟨k, hk⟩) (j := j) h3
    by_cases e : i = ⟨k, hk⟩
    · exact na (e ▸ a3)
    · have := sq i ⟨k, hk⟩ ⟨m, hm⟩ j e (le a1) (le a2.symm) a (le a3)
      exact na (this ▸ a1)

/-! ### Relabelling -/

theorem fold_or {l : List ℕ} {f : ℕ → ℕ} {j : ℕ} : (l.foldr (fun a acc => acc ||| 2 ^ f a) 0).testBit j = true ↔ ∃ a ∈ l, f a = j := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]; simp [or_comm]

theorem perm_lt {n P : ℕ} (h : isPerm n P = true) {a : ℕ} (ha : a < n) : dig P a < n := by
  have e := beq_iff_eq.1 h
  have : (2 ^ n - 1).testBit (dig P a) = true := by rw [← e]; exact fold_or.2 ⟨a, List.mem_range.2 ha, rfl⟩
  rwa [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at this

/-- The relabelling as a bijection. -/
noncomputable def perm {n P : ℕ} (h : isPerm n P = true) : Fin n ≃ Fin n := by
  refine Equiv.ofBijective (fun a => ⟨dig P a, perm_lt h a.2⟩) (Finite.surjective_iff_bijective.1 fun b => ?_)
  have e := beq_iff_eq.1 h
  have : (2 ^ n - 1).testBit b = true := by rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact b.2
  rw [← e] at this
  obtain ⟨a, ha, k⟩ := fold_or.1 this
  exact ⟨⟨a, List.mem_range.1 ha⟩, Fin.ext k⟩

theorem perm_val {n P : ℕ} (h : isPerm n P = true) (a : Fin n) : (perm h a).1 = dig P a := by unfold perm; rw [Equiv.ofBijective_apply]

theorem code_inj {n x y x' y' : ℕ} (hy : y < n) (hy' : y' < n) (h : n * x + y = n * x' + y') : x = x' ∧ y = y' := by
  have e : x = x' := by
    rcases Nat.lt_trichotomy x x' with q | q | q
    · have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt q); rw [Nat.mul_succ] at this; omega
    · exact q
    · have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt q); rw [Nat.mul_succ] at this; omega
  subst e; exact ⟨rfl, by omega⟩

theorem image_bit {n P : ℕ} (h : isPerm n P = true) {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) {x y : ℕ} (hy : y < n) :
    bit n (image n P E) x y = true ↔ ∃ e ∈ E, x = dig P e.1 ∧ y = dig P e.2 ∨ x = dig P e.2 ∧ y = dig P e.1 := by
  unfold bit image
  induction E with
  | nil => simp
  | cons e E ih =>
    obtain ⟨h1, h2⟩ := hE e List.mem_cons_self
    rw [List.foldr_cons, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, ih fun e he => hE e (List.mem_cons_of_mem _ he), Nat.testBit_two_pow, Nat.testBit_two_pow,
      decide_eq_true_eq, decide_eq_true_eq]
    have k1 : n * dig P e.1 + dig P e.2 = n * x + y ↔ x = dig P e.1 ∧ y = dig P e.2 :=
      ⟨fun q => by obtain ⟨a, b⟩ := code_inj (perm_lt h h2) hy q; exact ⟨a.symm, b.symm⟩, fun ⟨a, b⟩ => by rw [a, b]⟩
    have k2 : n * dig P e.2 + dig P e.1 = n * x + y ↔ x = dig P e.2 ∧ y = dig P e.1 :=
      ⟨fun q => by obtain ⟨a, b⟩ := code_inj (perm_lt h h1) hy q; exact ⟨a.symm, b.symm⟩, fun ⟨a, b⟩ => by rw [a, b]⟩
    rw [k1, k2]; simp only [List.mem_cons, exists_eq_or_imp]; exact or_comm

section
variable {V : Type} {G H : SimpleGraph V} {n c : ℕ}

/-- **Extension**: `G` is `H` with some new edges, `H` has the code `c`; then `G` has the code of the image. -/
theorem extend (σ : H ≃g ofCode n c) {P : ℕ} (h : isPerm n P = true) {N : List (ℕ × ℕ)} (hN : ∀ e ∈ N, e.1 < n ∧ e.2 < n)
    (hG : ∀ u v, G.Adj u v ↔ H.Adj u v ∨ ∃ e ∈ N, ((σ u).1 = e.1 ∧ (σ v).1 = e.2) ∨ ((σ u).1 = e.2 ∧ (σ v).1 = e.1)) : Nonempty (G ≃g ofCode n (image n P (N ++ edges n c))) := by
  have hE : ∀ e ∈ N ++ edges n c, e.1 < n ∧ e.2 < n := fun e he => by
    rcases List.mem_append.1 he with k | k
    · exact hN e k
    · have := (mem_edges (i := e.1) (j := e.2)).1 k; omega
  have inj : ∀ {a b : ℕ}, a < n → b < n → dig P a = dig P b → a = b := fun {a b} ha hb e => by
    have : perm h ⟨a, ha⟩ = perm h ⟨b, hb⟩ := Fin.ext e
    exact congrArg Fin.val ((perm h).injective this)
  refine ⟨⟨σ.toEquiv.trans (perm h), fun {u v} => ?_⟩⟩
  change (ofCode n (image n P (N ++ edges n c))).Adj (perm h (σ u)) (perm h (σ v)) ↔ _
  have key : ∀ x y : Fin n, bit n (image n P (N ++ edges n c)) (perm h x) (perm h y) = true ↔ ∃ e ∈ N ++ edges n c, (x.1 = e.1 ∧ y.1 = e.2) ∨ (x.1 = e.2 ∧ y.1 = e.1) := fun x y => by
    rw [image_bit h hE (perm h y).2]
    refine exists_congr fun e => and_congr_right fun he => ?_
    obtain ⟨h1, h2⟩ := hE e he
    rw [perm_val, perm_val]
    exact or_congr ⟨fun k => ⟨inj x.2 h1 k.1, inj y.2 h2 k.2⟩, fun k => ⟨by rw [k.1], by rw [k.2]⟩⟩ ⟨fun k => ⟨inj x.2 h2 k.1, inj y.2 h1 k.2⟩, fun k => ⟨by rw [k.1], by rw [k.2]⟩⟩
  have hH : H.Adj u v ↔ ∃ e ∈ edges n c, ((σ u).1 = e.1 ∧ (σ v).1 = e.2) ∨ ((σ u).1 = e.2 ∧ (σ v).1 = e.1) := by
    rw [← σ.map_rel_iff]
    constructor
    · rintro ⟨ne, hb⟩
      rcases Nat.lt_or_gt_of_ne (fun e => ne (Fin.ext e)) with q | q
      · exact ⟨(_, _), mem_edges.2 ⟨⟨q, (σ v).2⟩, hb⟩, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨(_, _), mem_edges.2 ⟨⟨q, (σ u).2⟩, hb.symm⟩, .inr ⟨rfl, rfl⟩⟩
    · rintro ⟨⟨a, b⟩, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · obtain ⟨⟨q, _⟩, hb⟩ := mem_edges.1 he
        dsimp only at h1 h2; subst h1 h2
        exact ⟨fun e => by rw [e] at q; omega, hb⟩
      · obtain ⟨⟨q, _⟩, hb⟩ := mem_edges.1 he
        dsimp only at h1 h2; subst h1 h2
        exact ⟨fun e => by rw [e] at q; omega, hb.symm⟩
  have all : G.Adj u v ↔ ∃ e ∈ N ++ edges n c, ((σ u).1 = e.1 ∧ (σ v).1 = e.2) ∨ ((σ u).1 = e.2 ∧ (σ v).1 = e.1) := by
    rw [hG, hH]; simp only [List.mem_append, or_and_right, exists_or]; exact or_comm
  rw [all]
  constructor
  · rintro ⟨-, k | k⟩
    · exact (key _ _).1 k
    · obtain ⟨e, he, k⟩ := (key _ _).1 k; exact ⟨e, he, by tauto⟩
  · intro k
    refine ⟨fun e => ?_, .inl ((key _ _).2 k)⟩
    have := σ.injective ((perm h).injective e)
    exact (all.2 k).ne this

theorem goB_sound {T : Tree} {W : ℕ} {E : List (ℕ × ℕ)} {i j : ℕ} : ∀ {l : List (ℕ × ℕ)} {P : ℕ}, goB n T W E l P = true → (i, j) ∈ l → W.testBit (n * i + j) = false →
    ∃ Q, isPerm n Q = true ∧ T.mem (image n Q ((i, j) :: E)) = true
  | [], _, _, h, _ => by cases h
  | (a, b) :: l, P, h, m, w => by
    unfold goB at h
    rcases List.mem_cons.1 m with e | m
    · cases e
      rw [w, cond_false, Bool.and_eq_true] at h
      exact ⟨P, Bool.and_eq_true_iff.1 h.1⟩
    · cases hb : W.testBit (n * a + b) <;> rw [hb] at h
      · rw [cond_false, Bool.and_eq_true] at h; exact goB_sound h.2 m w
      · exact goB_sound h m w

theorem goA_sound {T : Tree} {W : ℕ} {E : List (ℕ × ℕ)} {i j k : ℕ} : ∀ {l : List (ℕ × ℕ × ℕ)} {P : ℕ}, goA n T W E l P = true → (i, j, k) ∈ l → W.testBit (n * i + j) = false →
    W.testBit (n * i + k) = false → W.testBit (n * j + k) = false → ∃ Q, isPerm n Q = true ∧ T.mem (image n Q ((i, j) :: (i, k) :: (j, k) :: E)) = true
  | [], _, _, h, _, _, _ => by cases h
  | (a, b, d) :: l, P, h, m, w1, w2, w3 => by
    unfold goA at h
    rcases List.mem_cons.1 m with e | m
    · cases e
      rw [w1, w2, w3, Bool.or_false, Bool.or_false, cond_false, Bool.and_eq_true] at h
      exact ⟨P, Bool.and_eq_true_iff.1 h.1⟩
    · cases hb : (W.testBit (n * a + b) || (W.testBit (n * a + d) || W.testBit (n * b + d))) <;> rw [hb] at h
      · rw [cond_false, Bool.and_eq_true] at h; exact goA_sound h.2 m w1 w2 w3
      · exact goA_sound h m w1 w2 w3

/-- `G` without the edges inside `t`. -/
def del (G : SimpleGraph V) (t : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬(a ∈ t ∧ b ∈ t)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun k => h.2 k.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem del_le (t : Finset V) : del G t ≤ G := fun _ _ h => h.1
theorem del_lt {t : Finset V} {a b : V} (h : G.Adj a b) (ha : a ∈ t) (hb : b ∈ t) : del G t < G := lt_of_le_of_ne (del_le t) fun e => (show (del G t).Adj a b by rw [e]; exact h).2 ⟨ha, hb⟩
theorem noSquare_mono (sq : NoSquare G) (le : H ≤ G) : NoSquare H := fun u v w z h a b c d => sq u v w z h (le a) (le b) (le c) (le d)
theorem noSquare_iso {W : Type} {K : SimpleGraph W} (e : K ≃g G) (sq : NoSquare G) : NoSquare K := fun u v w z h a b c d =>
  e.injective (sq _ _ _ _ (e.injective.ne h) (e.map_rel_iff.2 a) (e.map_rel_iff.2 b) (e.map_rel_iff.2 c) (e.map_rel_iff.2 d))

theorem third {t : Finset V} (ht : G.IsNClique 3 t) {x z : V} (hx : x ∈ t) (hz : z ∈ t) (ne : x ≠ z) : ∃ m ∈ t, G.Adj x m ∧ G.Adj z m := by
  classical
  obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hz
  rcases hx with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
  exacts [absurd rfl ne, ⟨c, by simp, h2, h3⟩, ⟨b, by simp, h1, h3.symm⟩, ⟨c, by simp, h3, h2⟩, absurd rfl ne, ⟨a, by simp, h1.symm, h2.symm⟩, ⟨b, by simp, h3.symm, h1⟩, ⟨a, by simp, h2.symm, h1.symm⟩,
    absurd rfl ne]

variable [Fintype V]

/-- **The list `A` contains every square-free graph all of whose edges lie in triangles.** -/
theorem listA {A B : Tree} (h0 : A.mem 0 = true) (hA : A.All (okA n A B)) (card : Fintype.card V = n) : ∀ G : SimpleGraph V, NoSquare G → (∀ a b, G.Adj a b → ∃ d, G.Adj a d ∧ G.Adj b d) →
    ∃ c P, A.Has c P ∧ Nonempty (G ≃g ofCode n c) := by
  classical
  intro G
  induction G using WellFoundedLT.induction with
  | _ G ih =>
  intro sq tri
  by_cases hbot : ∀ a b, ¬G.Adj a b
  · obtain ⟨P, hP⟩ := Tree.has_of_mem h0
    refine ⟨0, P, hP, ⟨⟨Fintype.equivFinOfCardEq card, fun {a b} => ?_⟩⟩⟩
    refine iff_of_false (fun h => ?_) (hbot a b)
    rcases h.2 with k | k <;> simp [bit] at k
  · push Not at hbot
    obtain ⟨a, b, hab⟩ := hbot
    obtain ⟨d, had, hbd⟩ := tri a b hab
    set t : Finset V := {a, b, d} with ht
    have cl : G.IsNClique 3 t := SimpleGraph.is3Clique_iff.2 ⟨a, b, d, hab, had, hbd, rfl⟩
    -- the graph without this triangle
    have out : ∀ {x y z : V}, (del G t).Adj x y → G.Adj x z → G.Adj y z → ¬(x ∈ t ∧ z ∈ t) := fun {x y z} h1 h2 h3 ⟨hx, hz⟩ => by
      obtain ⟨m, hm, m1, m2⟩ := third cl hx hz h2.ne
      have := sq x z y m h2.ne h1.1 h3.symm m1 m2
      exact h1.2 ⟨hx, this ▸ hm⟩
    obtain ⟨c, P, hc, ⟨σ⟩⟩ := ih (del G t) (del_lt hab (by simp [ht]) (by simp [ht])) (noSquare_mono sq (del_le t)) fun x y h => by
      obtain ⟨z, h2, h3⟩ := tri x y h.1
      exact ⟨z, ⟨h2, out h h2 h3⟩, ⟨h3, out h.symm h3 h2⟩⟩
    have ok := hA.has hc
    unfold okA at ok; rw [Bool.and_eq_true, Bool.and_eq_true] at ok
    -- its corners in order
    have sorted : ∃ u v w, t = {u, v, w} ∧ (σ u).1 < (σ v).1 ∧ (σ v).1 < (σ w).1 := by
      have n1 : (σ a).1 ≠ (σ b).1 := fun e => hab.ne (σ.injective (Fin.ext e))
      have n2 : (σ a).1 ≠ (σ d).1 := fun e => had.ne (σ.injective (Fin.ext e))
      have n3 : (σ b).1 ≠ (σ d).1 := fun e => hbd.ne (σ.injective (Fin.ext e))
      rcases Nat.lt_or_gt_of_ne n1 with q1 | q1 <;> rcases Nat.lt_or_gt_of_ne n2 with q2 | q2 <;> rcases Nat.lt_or_gt_of_ne n3 with q3 | q3
      · exact ⟨a, b, d, rfl, q1, q3⟩
      · exact ⟨a, d, b, by ext; simp [ht]; tauto, q2, q3⟩
      · omega
      · exact ⟨d, a, b, by ext; simp [ht]; tauto, q2, q1⟩
      · exact ⟨b, a, d, by ext; simp [ht]; tauto, q1, q2⟩
      · omega
      · exact ⟨b, d, a, by ext; simp [ht]; tauto, q3, q2⟩
      · exact ⟨d, b, a, by ext; simp [ht]; tauto, q3, q1⟩
    obtain ⟨u, v, w, e, uv, vw⟩ := sorted
    have mu : u ∈ t := by simp [e]
    have mv : v ∈ t := by simp [e]
    have mw : w ∈ t := by simp [e]
    have adj : ∀ {x y}, x ∈ t → y ∈ t → x ≠ y → G.Adj x y := fun hx hy ne => cl.1 hx hy ne
    -- the full graph on `Fin n`
    let L : SimpleGraph (Fin n) := G.map σ.toEquiv.toEmbedding
    let τ : G ≃g L := SimpleGraph.Iso.map σ.toEquiv G
    have τa : ∀ x y, L.Adj (σ x) (σ y) ↔ G.Adj x y := fun x y => τ.map_rel_iff
    have le : ofCode n c ≤ L := fun x y h => by
      obtain ⟨x, rfl⟩ := σ.surjective x; obtain ⟨y, rfl⟩ := σ.surjective y
      exact (τa x y).2 (σ.map_rel_iff.1 h).1
    have sqL : NoSquare L := noSquare_iso τ.symm sq
    have fr : ∀ {x y}, x ∈ t → y ∈ t → x ≠ y → (near n c).testBit (n * (σ x).1 + (σ y).1) = false := fun {x y} hx hy ne =>
      far ok.1 le sqL ((τa x y).2 (adj hx hy ne)) (fun h => (σ.map_rel_iff.1 h).2 ⟨hx, hy⟩) fun m h1 h2 => by
        obtain ⟨m, rfl⟩ := σ.surjective m
        have k1 := σ.map_rel_iff.1 h1; have k2 := σ.map_rel_iff.1 h2
        obtain ⟨z, hz, z1, z2⟩ := third cl hx hy ne
        have := sq x y m z ne k1.1 k2.1.symm z1 z2
        exact k1.2 ⟨hx, this ▸ hz⟩
    have nuv : u ≠ v := fun e => by rw [e] at uv; omega
    have nvw : v ≠ w := fun e => by rw [e] at vw; omega
    have nuw : u ≠ w := fun e => by rw [e] at uv; omega
    obtain ⟨Q, hQ, hm⟩ := goA_sound ok.2.2 (mem_triples.2 ⟨uv, vw, (σ w).2⟩) (fr mu mv nuv) (fr mu mw nuw) (fr mv mw nvw)
    obtain ⟨P', hP'⟩ := Tree.has_of_mem hm
    refine ⟨_, P', hP', extend σ hQ (N := [((σ u).1, (σ v).1), ((σ u).1, (σ w).1), ((σ v).1, (σ w).1)]) (by simp) fun x y => ?_⟩
    have val : ∀ x y : V, (σ x).1 = (σ y).1 ↔ x = y := fun x y => ⟨fun e => σ.injective (Fin.ext e), fun e => by rw [e]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, val]
    constructor
    · intro h
      by_cases k : x ∈ t ∧ y ∈ t
      · right
        obtain ⟨hx, hy⟩ := k
        have ne := h.ne
        simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all
      · exact .inl ⟨h, k⟩
    · rintro (h | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [h.1, adj mu mv nuv, adj mv mu nuv.symm, adj mu mw nuw, adj mw mu nuw.symm, adj mv mw nvw, adj mw mv nvw.symm]

end

/-- **The checked list is complete.** -/
theorem complete {n : ℕ} {A B : Tree} (h0 : A.mem 0 = true) (hA : A.All (okA n A B)) (hB : B.All (okB n B)) : Complete n B := by
  classical
  intro V _ G card
  induction G using WellFoundedLT.induction with
  | _ G ih =>
  intro sq cov
  by_cases tri : ∀ a b, G.Adj a b → ∃ d, G.Adj a d ∧ G.Adj b d
  · obtain ⟨c, P, hc, ⟨σ⟩⟩ := listA h0 hA card G sq tri
    have ok := hA.has hc
    unfold okA at ok; rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at ok
    rcases ok.2.1 with k | k
    · obtain ⟨Q, hQ⟩ := Tree.has_of_mem k; exact ⟨c, Q, hQ, ⟨σ⟩⟩
    · obtain ⟨i, hi, k⟩ := List.any_eq_true.1 k
      exfalso
      obtain ⟨v, hv⟩ := σ.surjective ⟨i, List.mem_range.1 hi⟩
      obtain ⟨t, ht, hvt⟩ := cov v
      obtain ⟨w, hw, hne⟩ : ∃ w ∈ t, w ≠ v := Finset.exists_mem_ne (by rw [ht.2]; norm_num) v
      have a := σ.map_rel_iff.2 (ht.1 hvt hw hne.symm)
      have := List.all_eq_true.1 k (σ w).1 (List.mem_range.2 (σ w).2)
      rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at this
      rw [hv] at a
      rcases a.2 with b | b
      · rw [this.1] at b; cases b
      · rw [this.2] at b; cases b
  · push Not at tri
    obtain ⟨a, b, hab, no⟩ := tri
    have ma : a ∈ ({a, b} : Finset V) := by simp
    have mb : b ∈ ({a, b} : Finset V) := by simp
    obtain ⟨c, P, hc, ⟨σ⟩⟩ := ih (del G {a, b}) (del_lt hab ma mb) (noSquare_mono sq (del_le _)) fun v => by
      obtain ⟨t, ht, hv⟩ := cov v
      refine ⟨t, ⟨fun x hx y hy ne => ⟨ht.1 hx hy ne, fun ⟨h1, h2⟩ => ?_⟩, ht.2⟩, hv⟩
      obtain ⟨m, -, m1, m2⟩ := third ht hx hy ne
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      exacts [ne rfl, no m m1 m2, no m m2 m1, ne rfl]
    have ok := hB.has hc
    unfold okB at ok; rw [Bool.and_eq_true] at ok
    let L : SimpleGraph (Fin n) := G.map σ.toEquiv.toEmbedding
    let τ : G ≃g L := SimpleGraph.Iso.map σ.toEquiv G
    have τa : ∀ x y, L.Adj (σ x) (σ y) ↔ G.Adj x y := fun x y => τ.map_rel_iff
    have le : ofCode n c ≤ L := fun x y h => by
      obtain ⟨x, rfl⟩ := σ.surjective x; obtain ⟨y, rfl⟩ := σ.surjective y
      exact (τa x y).2 (σ.map_rel_iff.1 h).1
    have fr : ∀ {x y}, x ∈ ({a, b} : Finset V) → y ∈ ({a, b} : Finset V) → G.Adj x y → (∀ m, G.Adj x m → ¬G.Adj y m) → (near n c).testBit (n * (σ x).1 + (σ y).1) = false := fun {x y} hx hy h no =>
      far ok.1 le (noSquare_iso τ.symm sq) ((τa x y).2 h) (fun h => (σ.map_rel_iff.1 h).2 ⟨hx, hy⟩) fun m h1 h2 => by
        obtain ⟨m, rfl⟩ := σ.surjective m
        exact no m (σ.map_rel_iff.1 h1).1 (σ.map_rel_iff.1 h2).1.symm
    have val : ∀ x y : V, (σ x).1 = (σ y).1 ↔ x = y := fun x y => ⟨fun e => σ.injective (Fin.ext e), fun e => by rw [e]⟩
    obtain ⟨u, v, hu, hv, huv, nouv, lt, eq⟩ : ∃ u v, u ∈ ({a, b} : Finset V) ∧ v ∈ ({a, b} : Finset V) ∧ G.Adj u v ∧ (∀ m, G.Adj u m → ¬G.Adj v m) ∧ (σ u).1 < (σ v).1 ∧ ({a, b} : Finset V) = {u, v} := by
      rcases Nat.lt_or_gt_of_ne fun e => hab.ne ((val a b).1 e) with q | q
      · exact ⟨a, b, ma, mb, hab, no, q, rfl⟩
      · exact ⟨b, a, mb, ma, hab.symm, fun m h1 h2 => no m h2 h1, q, Finset.pair_comm _ _⟩
    obtain ⟨Q, hQ, hm⟩ := goB_sound ok.2 (mem_pairs.2 ⟨lt, (σ v).2⟩) (fr hu hv huv nouv)
    obtain ⟨P', hP'⟩ := Tree.has_of_mem hm
    refine ⟨_, P', hP', extend σ hQ (N := [((σ u).1, (σ v).1)]) (by simp) fun x y => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, val]
    constructor
    · intro h
      by_cases k : x ∈ ({a, b} : Finset V) ∧ y ∈ ({a, b} : Finset V)
      · right
        obtain ⟨hx, hy⟩ := k
        have ne := h.ne
        simp only [eq, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
      · exact .inl ⟨h, k⟩
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [h.1, huv, huv.symm]

end CoveredGraphs
