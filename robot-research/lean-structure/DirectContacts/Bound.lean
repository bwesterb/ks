import DirectContacts.Count
import DirectContacts.TableCheck

/-! # Section 3: six supporting bases need at least eight contacts -/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies hiding cross
open FrameRings SixPaths PathsGenerate

namespace DirectContacts

open Table

variable {V : Type} {f : Fin 3 → E} {x : V → E}

/-- A base has a ray in every octant but the missing one. -/
theorem exists_ray (hf : IsAxes f) (h0 : ∀ v, Off f (x v)) {t : Finset V} (ht : (orthGraph x).IsNClique 3 t) {m : Fin 4} (hm : m ≠ missing f x t) :
    ∃ v ∈ t, octant f (x v) = m := by
  classical
  by_contra! hn
  exact hm (missing_eq hf h0 ht hn).symm

/-- The three cyclic orders of `Table.nx`. -/
theorem orders : ∀ o < 3, ∃ d : Fin 4 → Fin 4, Function.Injective d ∧ ∀ i, nx o (d i).1 = (d (i + 1)).1 := by
  intro o ho
  interval_cases o
  · exact ⟨![0, 1, 2, 3], by decide, by decide⟩
  · exact ⟨![0, 1, 3, 2], by decide, by decide⟩
  · exact ⟨![0, 2, 1, 3], by decide, by decide⟩

theorem nx_ne : ∀ o < 3, ∀ l < 4, nx o l < 4 ∧ nx o l ≠ l := by decide

theorem prune_sub : ∀ (n : ℕ) (S : List Edge), ∀ e ∈ prune S n, e ∈ S := by
  intro n
  induction n with
  | zero => intro S e h; exact h
  | succ n ih => intro S e h; exact (List.mem_filter.1 (ih _ e h)).1

theorem todo_mem : ∀ p0 : Pairs 4, ((p0.1.1.1, p0.1.2.1) : ℕ × ℕ) ∈ pairsL ∧
    (∀ q ∈ pairsL.map (fun q => (q.1, q.2, q == (p0.1.1.1, p0.1.2.1))), ∃ p : Pairs 4, q = (p.1.1.1, p.1.2.1, decide (p = p0))) ∧
    (pairsL.map (fun q => (q.1, q.2, q == (p0.1.1.1, p0.1.2.1)))).Pairwise fun q q' => (q.1, q.2.1) ≠ (q'.1, q'.2.1) := by decide

/-- **A numbering of six bases** in the order of the missing labels, all four of which occur. -/
theorem exists_numbering {S : Finset (Finset V)} (h6 : S.card = 6) (g : Finset V → Fin 4) (hg : ∀ m, ∃ t ∈ S, g t = m) :
    ∃ e : Fin 6 → Finset V, Function.Injective e ∧ (∀ i, e i ∈ S) ∧ (∀ t ∈ S, ∃ i, e i = t) ∧
      [(g (e 0)).1, (g (e 1)).1, (g (e 2)).1, (g (e 3)).1, (g (e 4)).1, (g (e 5)).1] ∈ types := by
  let e0 : Fin 6 ≃ S := (S.equivFinOfCardEq h6).symm
  let σ := Tuple.sort fun i => g (e0 i)
  have mono : Monotone fun i => g (e0 (σ i)) := Tuple.monotone_sort fun i => g (e0 i)
  have sur : ∀ t ∈ S, ∃ i, (e0 (σ i) : Finset V) = t := fun t ht => ⟨σ.symm (e0.symm ⟨t, ht⟩), by simp⟩
  refine ⟨fun i => e0 (σ i), fun i j h => σ.injective (e0.injective (Subtype.ext h)), fun i => (e0 (σ i)).2, sur, ?_⟩
  refine types_complete _ _ (mono (by decide)) _ (mono (by decide)) _ (mono (by decide)) _ (mono (by decide)) _ (mono (by decide)) fun m => ?_
  obtain ⟨t, ht, e⟩ := hg m
  obtain ⟨i, rfl⟩ := sur t ht
  rw [← e]
  fin_cases i <;> simp

namespace Setting

variable {T : Set (Finset V)} {k : Pairs 4 → ℕ} {a b : Pairs 4 → ℕ → V} {F : Pairs 4 → ℕ → Finset V} [DecidableEq V] (H : Setting f x T k a b F)
include H

/-- With six bases and at most seven contacts just one path is not direct, and it has two contacts. -/
theorem one_long (h6 : (bases k F).card = 6) (h7 : ∑ p, k p ≤ 7) : ∃ p0, k p0 = 2 ∧ ∀ p, p ≠ p0 → k p = 1 := by
  have h1 := H.direct_lt
  have c6 : (Finset.univ : Finset (Pairs 4)).card = 6 := by decide
  obtain ⟨p0, h0⟩ : ∃ p0, k p0 ≠ 1 := by
    by_contra! hn
    rw [Finset.filter_true_of_mem fun p _ => hn p] at h1
    omega
  have s1 := Finset.add_sum_erase Finset.univ k (Finset.mem_univ p0)
  have low : ∀ s : Finset (Pairs 4), s.card ≤ ∑ p ∈ s, k p := fun s => by
    have := Finset.card_nsmul_le_sum s k 1 fun p _ => H.pos p
    simpa using this
  have l1 := low (Finset.univ.erase p0)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), c6] at l1
  have := H.pos p0
  refine ⟨p0, by omega, fun p hp => ?_⟩
  have m : p ∈ Finset.univ.erase p0 := Finset.mem_erase.2 ⟨hp, Finset.mem_univ _⟩
  have s2 := Finset.add_sum_erase _ k m
  have l2 := low ((Finset.univ.erase p0).erase p)
  rw [Finset.card_erase_of_mem m, Finset.card_erase_of_mem (Finset.mem_univ _), c6] at l2
  have := H.pos p
  omega

/-- **Eight contacts.** -/
theorem eight (h6 : (bases k F).card = 6) : 8 ≤ ∑ p, k p := by
  by_contra h7
  obtain ⟨p0, k2, k1⟩ := H.one_long h6 (by omega)
  have hf := H.axes
  have h0 := H.off
  obtain ⟨e, einj, emem, esur, ety⟩ := exists_numbering h6 (missing f x) fun m => by
    obtain ⟨y, hy⟩ : ∃ y, m ≠ y := by revert m; decide
    obtain ⟨i, _, hi, -, h, -⟩ := H.end_jump m y hy
    exact ⟨_, F_mem hi, h⟩
  have ecl : ∀ i, (orthGraph x).IsNClique 3 (e i) := fun i => by
    obtain ⟨p, j, hj, h⟩ := mem_bases.1 (emem i); rw [h]; exact H.clique hj
  generalize hms : [(missing f x (e 0)).1, (missing f x (e 1)).1, (missing f x (e 2)).1, (missing f x (e 3)).1, (missing f x (e 4)).1, (missing f x (e 5)).1] = ms
    at ety
  have gms : ∀ i : Fin 6, ms.getD i.1 9 = (missing f x (e i)).1 := fun i => by rw [← hms]; fin_cases i <;> rfl
  -- the number of a base, the ray of a slot
  choose! I hI using esur
  have : Nonempty V := ⟨a p0 0⟩
  have exR : ∀ z : ℕ, ∃ v : V, ∀ i : Fin 6, i.1 = z / 4 → (∃ v ∈ e i, (octant f (x v)).1 = z % 4) → v ∈ e i ∧ (octant f (x v)).1 = z % 4 := fun z => by
    by_cases c : ∃ i : Fin 6, i.1 = z / 4 ∧ ∃ v ∈ e i, (octant f (x v)).1 = z % 4
    · obtain ⟨i, hi, v, hv, h⟩ := c
      exact ⟨v, fun j hj _ => by obtain rfl : i = j := Fin.ext (hi.trans hj.symm); exact ⟨hv, h⟩⟩
    · exact ⟨Classical.arbitrary V, fun i hi h => (c ⟨i, hi, h⟩).elim⟩
  choose R hR using exR
  have Req : ∀ (i : Fin 6) (v : V), v ∈ e i → R (4 * i.1 + (octant f (x v)).1) = v := fun i v hv => by
    have lt := (octant f (x v)).2
    obtain ⟨h1, h2⟩ := hR (4 * i.1 + (octant f (x v)).1) i (by omega) ⟨v, hv, by omega⟩
    by_contra ne
    exact ne_of_right hf h0 ((ecl i).isClique h1 hv ne) (Fin.ext (by omega))
  -- the contact number `i` of the path `p`
  let g : Pairs 4 → ℕ → Edge := fun p i => (4 * (I (F p i)).1 + p.1.1.1, 4 * (I (F p (i + 1))).1 + p.1.2.1)
  have gI : ∀ p i, i ≤ k p → e (I (F p i)) = F p i := fun p i hi => hI _ (F_mem hi)
  have g1 : ∀ p i, i < k p → R (g p i).1 = a p i := fun p i hi => by
    have := Req (I (F p i)) (a p i) (by rw [gI p i hi.le]; exact ((H.paths p).inA i hi).2)
    rwa [H.label_a hi] at this
  have g2 : ∀ p i, i < k p → R (g p i).2 = b p i := fun p i hi => by
    have := Req (I (F p (i + 1))) (b p i) (by rw [gI p (i + 1) hi]; exact ((H.paths p).inB i hi).2)
    rwa [H.label_b hi] at this
  have gd : ∀ p i, (g p i).1 / 4 = (I (F p i)).1 ∧ (g p i).2 / 4 = (I (F p (i + 1))).1 ∧ (g p i).1 % 4 = p.1.1.1 ∧ (g p i).2 % 4 = p.1.2.1 ∧
      (g p i).1 < 24 ∧ (g p i).2 < 24 := fun p i => by
    have := p.1.1.2; have := p.1.2.2; have := (I (F p i)).2; have := (I (F p (i + 1))).2
    simp only [g]; omega
  have gc : ∀ p q, p ≠ q → ∀ i < k p, ∀ j < k q, clash (g p i) (g q j) = false := fun p q ne i hi j hj => by
    rw [← Bool.not_eq_true]
    intro c
    obtain ⟨a1, a2, -⟩ := gd p i
    obtain ⟨b1, b2, -⟩ := gd q j
    simp only [clash, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, a1, a2, b1, b2] at c
    have eqF : ∀ {p q i j}, i ≤ k p → j ≤ k q → (I (F p i)).1 = (I (F q j)).1 → F p i = F q j := fun {p q i j} hi hj h => by
      rw [← gI p i hi, ← gI q j hj, Fin.ext h]
    refine H.jumps ne hi hj ?_
    rcases c with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · rw [eqF hi.le hj.le c1, eqF hi hj c2]
    · rw [eqF hi.le hj c1, eqF hi hj.le c2]; exact Sym2.eq_swap
  -- the choice of the paths as functions of the labels
  let c1 : ℕ → ℕ → Edge := fun u w => if h : ∃ p : Pairs 4, p.1.1.1 = u ∧ p.1.2.1 = w then g h.choose 0 else (0, 0)
  let c2 : ℕ → ℕ → Edge × Edge := fun u w => if h : ∃ p : Pairs 4, p.1.1.1 = u ∧ p.1.2.1 = w then (g h.choose 0, g h.choose 1) else ((0, 0), (0, 0))
  have cu : ∀ p : Pairs 4, ∀ h : ∃ q : Pairs 4, q.1.1.1 = p.1.1.1 ∧ q.1.2.1 = p.1.2.1, h.choose = p := fun p h =>
    Subtype.ext (Prod.ext (Fin.ext h.choose_spec.1) (Fin.ext h.choose_spec.2))
  have c1e : ∀ p : Pairs 4, c1 p.1.1.1 p.1.2.1 = g p 0 := fun p => by
    have h : ∃ q : Pairs 4, q.1.1.1 = p.1.1.1 ∧ q.1.2.1 = p.1.2.1 := ⟨p, rfl, rfl⟩
    simp only [c1, dite_eq_left h, cu p h]
  have c2e : ∀ p : Pairs 4, c2 p.1.1.1 p.1.2.1 = (g p 0, g p 1) := fun p => by
    have h : ∃ q : Pairs 4, q.1.1.1 = p.1.1.1 ∧ q.1.2.1 = p.1.2.1 := ⟨p, rfl, rfl⟩
    simp only [c2, dite_eq_left h, cu p h]
  have ed : ∀ p, ∀ y ∈ edges c1 c2 (p.1.1.1, p.1.2.1, decide (p = p0)), ∃ i < k p, y = g p i := fun p y hy => by
    by_cases c : p = p0
    · simp only [edges, c, decide_true, ite_true, c2e, List.mem_cons, List.not_mem_nil, or_false] at hy
      subst c
      rcases hy with rfl | rfl
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
    · simp only [edges, c, decide_false, Bool.false_eq_true, ite_false, c1e, List.mem_cons, List.not_mem_nil, or_false] at hy
      exact ⟨0, H.pos p, hy⟩
  obtain ⟨tp, tm, tw⟩ := todo_mem p0
  have gm : ∀ p i, i ≤ k p → ms.getD (I (F p i)).1 9 = (missing f x (F p i)).1 := fun p i hi => by rw [gms, gI p i hi]
  obtain ⟨D', E', hq, hD, hE⟩ := mem_patterns (ms := ms) (c1 := c1) (c2 := c2) _ [] [] (fun q hq => by
      obtain ⟨p, rfl⟩ := tm q hq
      by_cases c : p = p0
      · subst c
        simp only [decide_true, ite_true, c2e]
        have m1 := gm p 1 (by omega)
        have m2 := gm p 2 k2.ge
        have m3 := H.miss_last p
        rw [k2] at m3
        have mi := H.miss_inner (p := p) (i := 1) one_pos (by omega)
        refine List.mem_map.2 ⟨((I (F p 0)).1, (I (F p 1)).1, (I (F p 2)).1), List.mem_filter.2 ⟨?_, ?_⟩, rfl⟩
        · exact List.pair_mem_product.2 ⟨by simp, List.pair_mem_product.2 ⟨by simp, by simp⟩⟩
        · simp only [gm p 0 (Nat.zero_le _), m1, m2, m3, H.miss_first p, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, bne_iff_ne]
          exact ⟨fun h => mi.1 (Fin.ext h.symm), fun h => mi.2 (Fin.ext h.symm)⟩
      · simp only [c, decide_false, Bool.false_eq_true, ite_false, c1e]
        have m3 := H.miss_last p
        have m1 := gm p 1 (k1 p c).ge
        rw [k1 p c] at m3
        refine List.mem_map.2 ⟨((I (F p 0)).1, (I (F p 1)).1), List.mem_filter.2 ⟨?_, ?_⟩, rfl⟩
        · exact List.pair_mem_product.2 ⟨by simp, by simp⟩
        · simp only [gm p 0 (Nat.zero_le _), m1, m3, H.miss_first p, beq_self_eq_true, Bool.and_self])
    (tw.imp_of_mem fun {q q'} hq hq' ne y hy y' hy' => by
      obtain ⟨p, rfl⟩ := tm q hq
      obtain ⟨p', rfl⟩ := tm q' hq'
      obtain ⟨i, hi, rfl⟩ := ed p y hy
      obtain ⟨j, hj, rfl⟩ := ed p' y' hy'
      exact gc p' p (fun h => ne (by rw [h])) j hj i hi)
    (fun q _ y _ y' hy' => by simp at hy')
  -- all contacts of the pattern are real, the direct ones direct
  have rD : ∀ y ∈ D', ∃ p, k p = 1 ∧ y = g p 0 := fun y hy => by
    rcases hD y hy with h | ⟨q, hq, fl, h⟩
    · simp at h
    · obtain ⟨p, rfl⟩ := tm q hq
      obtain ⟨i, hi, rfl⟩ := ed p y h
      have := k1 p (by simpa using fl)
      exact ⟨p, this, by rw [show i = 0 by omega]⟩
  have rE : ∀ y ∈ D' ++ E', ∃ p, ∃ i < k p, y = g p i := fun y hy => by
    rcases List.mem_append.1 hy with h | h
    · obtain ⟨p, hp, h⟩ := rD y h; exact ⟨p, 0, by omega, h⟩
    · rcases hE y h with h | ⟨q, hq, h⟩
      · simp at h
      · obtain ⟨p, rfl⟩ := tm q hq; exact ⟨p, ed p y h⟩
  rcases refuted ety tp hq with hc | ⟨o, ho, hc⟩
  · -- a cycle of direct contacts
    simp only [cyclic, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true] at hc
    obtain ⟨hne, hall⟩ := hc
    generalize hS : prune D' 5 = S at hne hall
    have sub : ∀ y ∈ S, y ∈ D' := fun y hy => prune_sub 5 D' y (hS ▸ hy)
    let ι := {q : Edge // q ∈ S ∨ q.swap ∈ S}
    have fin : Finite ι := Set.Finite.to_subtype (((List.finite_toSet S).union ((List.finite_toSet S).preimage Prod.swap_injective.injOn)).subset fun q hq => hq)
    have non : Nonempty ι := by obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil S hne; exact ⟨⟨y, Or.inl hy⟩⟩
    let B : ℕ → Finset V := fun z => if h : z / 4 < 6 then e ⟨z / 4, h⟩ else ∅
    have Bg : ∀ p i, i < k p → B (g p i).1 = F p i ∧ B (g p i).2 = F p (i + 1) := fun p i hi => by
      obtain ⟨d1, d2, -, -, l1, l2⟩ := gd p i
      constructor
      · simp only [B]; rw [dite_eq_left (by omega), ← gI p i hi.le]; exact congrArg e (Fin.ext d1)
      · simp only [B]; rw [dite_eq_left (by omega), ← gI p (i + 1) hi]; exact congrArg e (Fin.ext d2)
    have oc : ∀ y ∈ S, (octant f (x (R y.1))).1 = y.1 % 4 ∧ (octant f (x (R y.2))).1 = y.2 % 4 ∧ Direct f x (B y.1) (R y.1) (B y.2) (R y.2) := fun y hy => by
      obtain ⟨p, hp, rfl⟩ := rD y (sub y hy)
      obtain ⟨-, -, d3, d4, -⟩ := gd p 0
      rw [g1 p 0 (by omega), g2 p 0 (by omega), H.label_a (by omega), H.label_b (by omega), d3, d4, (Bg p 0 (by omega)).1, (Bg p 0 (by omega)).2]
      exact ⟨rfl, rfl, H.direct hp⟩
    have key : ∀ z, again S z = true → (octant f (x (R z))).1 = z % 4 → ∃ q : ι, B q.1.1 = B z ∧ R q.1.1 ≠ R z := fun z hz oz => by
      simp only [again, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hz
      obtain ⟨y, hy, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hz
      · refine ⟨⟨y, Or.inl hy⟩, by simp only [B, h1], fun h => h2 ?_⟩
        have := (oc y hy).1
        rw [show R y.1 = R z from h, oz] at this; omega
      · refine ⟨⟨y.swap, Or.inr (by simpa using hy)⟩, by simp only [B, Prod.fst_swap, h1], fun h => h2 ?_⟩
        have := (oc y hy).2.1
        rw [show R y.2 = R z from h, oz] at this; omega
    refine no_core (ι := ι) hf h0 (t := fun q => B q.1.1) (u := fun q => R q.1.1) (t' := fun q => B q.1.2) (w := fun q => R q.1.2) ?_ ?_ ?_
    · rintro ⟨q, h | h⟩
      · exact (oc q h).2.2
      · exact (oc _ h).2.2.symm
    · rintro ⟨q, h | h⟩
      · exact key _ (hall q h).1 (oc q h).1
      · exact key _ (hall _ h).2 (oc _ h).2.1
    · rintro ⟨q, h | h⟩
      · exact ⟨⟨q.swap, Or.inr (by simpa using h)⟩, rfl⟩
      · exact ⟨⟨q.swap, Or.inl h⟩, rfl⟩
  · -- a set of slots that turns for ever
    simp only [Table.turning, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hc
    generalize rounds ms (D' ++ E') o 24 (start ms) = A at hc
    obtain ⟨⟨z0, hz0, hA0⟩, hall⟩ := hc
    obtain ⟨d, dinj, hd⟩ := orders o ho
    choose ix hix using Finite.injective_iff_surjective.1 dinj
    -- the rays of valid slots
    have val : ∀ z, valid ms z = true → ∃ i : Fin 6, i.1 = z / 4 ∧ R z ∈ e i ∧ (octant f (x (R z))).1 = z % 4 := fun z hz => by
      simp only [valid, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hz
      refine ⟨⟨z / 4, by omega⟩, rfl, hR z ⟨z / 4, by omega⟩ rfl ?_⟩
      have h := gms ⟨z / 4, by omega⟩
      simp only at h
      obtain ⟨v, hv, h'⟩ := exists_ray hf h0 (ecl ⟨z / 4, by omega⟩) (m := ⟨z % 4, Nat.mod_lt _ (by omega)⟩) fun h' => hz.2 (by rw [h, ← h'])
      exact ⟨v, hv, by rw [h']⟩
    have mA : ∀ z ∈ (Finset.range 24).filter fun z => A.testBit z = true, valid ms z = true ∧ out ms (D' ++ E') o A z = true := fun z hz => by
      rw [Finset.mem_filter, Finset.mem_range] at hz
      exact (hall z hz.1).resolve_left (by rw [hz.2]; decide)
    obtain ⟨z, hz, last⟩ := exists_last (S := (Finset.range 24).filter fun z => A.testBit z = true) hf dinj ⟨z0, by simp [hz0, hA0]⟩
      (fun z => x (R z)) (fun z => ix (octant f (x (R z)))) fun z hz => ⟨h0 _, (hix _).symm⟩
    obtain ⟨vz, oz⟩ := mA z hz
    obtain ⟨i, hi, zi, zo⟩ := val z vz
    obtain ⟨n4, nn⟩ := nx_ne o ho (z % 4) (Nat.mod_lt _ (by omega))
    -- its neighbour
    obtain ⟨y, y24, yA, yr, yo⟩ : ∃ y, y < 24 ∧ A.testBit y = true ∧ ⟪x (R z), x (R y)⟫_ℝ = 0 ∧ (octant f (x (R y))).1 = nx o (z % 4) := by
      simp only [out, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at oz
      rcases oz with ⟨v1, h1⟩ | ⟨y, hy, ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩⟩
      · obtain ⟨j, hj, yj, yo⟩ := val _ v1
        have yo : (octant f (x (R (4 * (z / 4) + nx o (z % 4))))).1 = nx o (z % 4) := by rw [yo]; omega
        obtain rfl : i = j := Fin.ext (by omega)
        refine ⟨_, by omega, h1, ((ecl i).isClique zi yj fun h => nn ?_).2, yo⟩
        rw [← yo, ← h, zo]
      · obtain ⟨p, i, hi, rfl⟩ := rE y hy
        obtain ⟨-, -, d3, d4, d5, d6⟩ := gd p i
        refine ⟨_, d6, h3, ?_, ?_⟩
        · rw [← h1, g1 p i hi, g2 p i hi]; exact ((H.paths p).contact i hi).2
        · rw [g2 p i hi, H.label_b hi, ← d4]; exact h2
      · obtain ⟨p, i, hi, rfl⟩ := rE y hy
        obtain ⟨-, -, d3, d4, d5, d6⟩ := gd p i
        refine ⟨_, d5, h3, ?_, ?_⟩
        · rw [← h1, g1 p i hi, g2 p i hi, real_inner_comm]; exact ((H.paths p).contact i hi).2
        · rw [g1 p i hi, H.label_a hi, ← d3]; exact h2
    refine last y (by simp [y24, yA]) yr (dinj (Fin.ext ?_))
    rw [hix, yo, ← hd, hix, zo]

end Setting

end DirectContacts
